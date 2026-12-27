import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s30836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 138546787123230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102158438002440724053245970) (lf 1117010363385823296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 7305658325498614562824) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9740205152082650513412) (lf 94568939257900) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653868811560468630) (lf 1117002666804314152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 141303956300021) (lf 8781388847497343172622) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14161207443) (lf 136347495456832) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1130537656955863062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 1135043453861691459) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 963869282075672628) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 140753059053672) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 100060054863902) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 1135023662652096542) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 963880277863219272) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 7305793433487435923464) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5167489035) (lf 1135002771931029550) (lf 5167489035) (lf 5167489035)) (node (lf 516139) (lf 1144031961552699432) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 9076536755975767752724) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 109964249792584) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 819750793988456494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1107975678689460260) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 8707908128071660404772) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 139646432772126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162635) (lf 954862083492184116) (lf 59928820162635) (lf 59928820162635)) (node (lf 1067481769849749676) (lf 1130538760359821392) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539279) (lf 1153035866970128452) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 136347495456798) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 95661806960680) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 9150548947436481200212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204444672243) (lf 1153049057083326472) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3154370575) (lf 1135014320561684532) (lf 3154370575) (lf 3154370575)) (node (lf 2056363) (lf 7379508371979579588652) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 7305649325995941199894) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782145159) (lf 963886874261880899) (lf 118209782145159) (lf 118209782145159)) (node (lf 127008023060679) (lf 7822320302841473335342) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 107763951951940) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7305793449980110340134) (lf 3326245) (lf 3326245))) (node (node (lf 2751766537) (lf 900815587817930782) (lf 2751766537) (lf 2751766537)) (node (lf 130305886822541) (lf 900819987475267638) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663150) (lf 1130538762238869612) (lf 139654017663150) (lf 139654017663150)) (node (lf 3473761) (lf 1153051260938453072) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764917767) (lf 109962102112296) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 100062001020968) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 698140414741495816) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957968363734) (lf 8707745985290935238668) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11879424137) (lf 1135014320695902262) (lf 11879424137) (lf 11879424137)) (node (lf 16980091053) (lf 94564442964012) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 1071941933398343700) (lf 843843) (lf 843843)) (node (lf 17249042680) (lf 7674593222366639472676) (lf 17249042680) (lf 17249042680))) (node (node (lf 1288081174635470870) (lf 1117010368419266646) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 5436416069) (lf 9150548926545760272430) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 17181311131) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277113) (lf 891820490170613828) (lf 3277113) (lf 3277113))) (node (node (lf 11068532865973856059428) (lf 1135006070465789982) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12322920488879407054862) (lf 109957605818432) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515)) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 25841409253391) (lf 1117002666804314142) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 138546787385408) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 8781397851398063046664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490004103) (lf 954857684640038947) (lf 13490004103) (lf 13490004103)) (node (lf 4362526761) (lf 963882476215304232) (lf 4362526761) (lf 4362526761)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 1153058410315284712) (lf 8781397854696597929998) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5704425491) (lf 138551552344128) (lf 5704425491) (lf 5704425491)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 747687708499165220) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 1153029267752779812) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 1144052856904466556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747652) (lf 1144013269854847028) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389500973) (lf 1071965573368102982) (lf 8389500973) (lf 8389500973)) (node (lf 3227975) (lf 1099009162774216814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 13086752798) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 1135024762163740702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098995421161226388) (lf 1135017065582428232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 1153029265873731592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11610988683) (lf 900818892459933748) (lf 11610988683) (lf 11610988683)) (node (lf 1548467) (lf 1135043453861691432) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 1130537656284774412) (lf 761941) (lf 761941)) (node (lf 114852565098911132447113276) (lf 8781397857995132813332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 47830836371463) (lf 1144024264971190339) (lf 47830836371463) (lf 47830836371463)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 96768164585510) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 1153051257985663012) (lf 3490077) (lf 3490077))) (node (node (lf 127005338427527) (lf 94562295316510) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 1135006070466150452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130533264412213352) (lf 1957999) (lf 1957999)) (node (lf 3178841) (lf 1153052359644790852) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 139648916504606) (lf 13221666949) (lf 13221666949)) (node (lf 7852171301) (lf 819754091852234792) (lf 7852171301) (lf 7852171301)) (node (lf 122609976533143) (lf 1135023662652194900) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672215) (lf 9003083039456151584776) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 95667109314694) (lf 100059853537315) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362575925) (lf 9297969755648862617644) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 1071941932995690510) (lf 1040479) (lf 1040479)) (node (lf 141304358953183) (lf 1153011674626949142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1237129) (lf 116561319559252) (lf 1237129) (lf 1237129)) (node (lf 1035937878814244998) (lf 9298059828740921819182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 114361021718608) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 9002902911963730853926) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 95663954444318) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 918834385984782390) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 1108016360619688046) (lf 7449944145) (lf 7449944145)) (node (lf 3162467) (lf 9076870070726705397868) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 112163272884264) (lf 13355786375) (lf 13355786375)) (node (lf 7986405415) (lf 109955995140136) (lf 7986405415) (lf 7986405415)) (node (lf 8120967241) (lf 1130494775062216712) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957162926262) (lf 9076861010750892507148) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14027202701) (lf 116553870213155) (lf 14027202701) (lf 14027202701)) (node (lf 4362592287) (lf 7527172396562072010796) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 140754333892628) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1144031961552699459) (lf 303139) (lf 303139)) (node (lf 4899512329) (lf 1135002771931267118) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093924) (lf 936856485035114564) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522875) (lf 140750643134532) (lf 3522875) (lf 3522875))) (node (node (lf 97318390292645) (lf 918834384642424862) (lf 97318390292645) (lf 97318390292645)) (node (lf 663629) (lf 954875276826345536) (lf 663629) (lf 663629)) (node (lf 9224480056519836713138) (lf 9076464691784659927048) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 11142328842320922066958) (lf 963882476215304222) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5704933397) (lf 1144052852273938496) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028021) (lf 882802293115224072) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1646729) (lf 94564442988588) (lf 1646729) (lf 1646729)) (node (lf 8120705077) (lf 1144026463994478632) (lf 8120705077) (lf 8120705077)) (node (lf 1728715) (lf 140746616168456) (lf 1728715) (lf 1728715)) (node (lf 140754200477928) (lf 9076861011850404134926) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12147925139) (lf 918844280247222307) (lf 12147925139) (lf 12147925139)) (node (lf 1728707) (lf 1135001672419639340) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 891802896575283236) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 8781541981979301953572) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682161262724) (lf 4295295006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249747592) (lf 900818887963639860) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 140750776918086) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391821) (lf 7674737355146901635140) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 116553870237726) (lf 2483134469) (lf 2483134469)) (node (lf 11879694508) (lf 139646433230878) (lf 11879694508) (lf 11879694508)) (node (lf 5839151175) (lf 9372081006510169096264) (lf 5839151175) (lf 5839151175)) (node (lf 69827109511255) (lf 8781541966586139164680) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13758472325) (lf 963869282075697204) (lf 13758472325) (lf 13758472325)) (node (lf 1564851) (lf 783720897457799212) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 738675560569667598) (lf 14832804045) (lf 14832804045)) (node (lf 141304224522429) (lf 9076680871163843870740) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10256777044238822162438) (lf 112161125564492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172896167502018) (lf 918829986595995694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1130517866820010022) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 882802295128490022) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981061849222) (lf 963864884028997662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 900819985864589366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 1130538761970434152) (lf 7449960495) (lf 7449960495)) (node (lf 3342681) (lf 1153035867104346182) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1006706695) (lf 95660598951971) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460757) (lf 963869282075574312) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 1144031961552781398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 6051171644292049518604) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14026924173) (lf 900819991971561526) (lf 14026924173) (lf 14026924173)) (node (lf 4094074925) (lf 819749696624312364) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 96767426330644) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099197104318) (lf 1107982275423682582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 1135023665269669972) (lf 1269899) (lf 1269899)) (node (lf 4899528773) (lf 918829987938271278) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 129754184507500) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 8707908129171172032550) (lf 3457325) (lf 3457325))) (node (node (lf 11745468587) (lf 819754091852234782) (lf 11745468587) (lf 11745468587)) (node (lf 7449747527) (lf 963870382258569270) (lf 7449747527) (lf 7449747527)) (node (lf 202317522370640) (lf 140753863925876) (lf 202317522370640) (lf 202317522370640)) (node (lf 3211625) (lf 1153055660998295662) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 117660831105064) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 6442975272) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248285167688) (lf 1130511267736879112) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147509) (lf 9076464695083194810382) (lf 8121147509) (lf 8121147509))) (node (node (lf 1712305) (lf 117653516083264) (lf 1712305) (lf 1712305)) (node (lf 8523341879) (lf 9298059827641410191404) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 138000521674774) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 891809494249029668) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 138549404860512) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 7379517383576880857140) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 1062957274601717828) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473729) (lf 1044949474571255888) (lf 3473729) (lf 3473729))) (node (node (lf 130304007577765) (lf 1135007169977434142) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1135019264605519936) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867061) (lf 7674584199774221926408) (lf 68727597867061) (lf 68727597867061)) (lf 3277175)))) (node (node (node (node (lf 1597575) (lf 4496621598) (lf 1597575) (lf 1597575)) (node (lf 105015240155303) (lf 1144026463994478622) (lf 105015240155303) (lf 105015240155303)) (node (lf 7852433429) (lf 7896161336625625464904) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 1062946278210371592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9597722763) (lf 95668450885678) (lf 9597722763) (lf 9597722763)) (node (lf 1405189058732671016) (lf 1144030862041055272) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1663131) (lf 96767426265100) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 7305649324896429572116) (lf 1040507) (lf 1040507))) (node (node (lf 14295408773) (lf 954873085252239432) (lf 14295408773) (lf 14295408773)) (node (lf 46734412128261) (lf 9372080991117006307372) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1130517866685792292) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 8781587017975575740452) (lf 3277077) (lf 3277077))) (node (node (lf 25841275035655) (lf 117653515862046) (lf 25841275035655) (lf 25841275035655)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1062963871671484496) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359055) (lf 8560226106682844512324) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630814725) (lf 10939531294) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 900814488306286632) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 963882476886474828) (lf 5839052823) (lf 5839052823)) (node (lf 113039213253971786519593014) (lf 8560226073697495678984) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 25840603750411) (lf 98962489499700) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466539) (lf 7895990184446622285868) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 138000521609230) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 9076897043945958047764) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 1117004870861127756) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 1116988373153087534) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130533259983028262) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 1062946280223637542) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 1144008871808172062) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1116992771199598646) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 1130534364192292972) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539291) (lf 1153055658313941062) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543626759) (lf 100066497314856) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574676) (lf 1144013269854748712) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510272597) (lf 1130480481410842632) (lf 6510272597) (lf 6510272597)) (node (lf 140204310323415) (lf 8707601870102859120652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1450127) (lf 107214598307894) (lf 1450127) (lf 1450127)) (node (lf 8389107757) (lf 900814488306450476) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 1130517865612050452) (lf 942181) (lf 942181)) (node (lf 141304291885304) (lf 9076870023447705403414) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 156136825651220) (lf 1144030866671910996) (lf 156136825651220) (lf 156136825651220)) (node (lf 44535120453641) (lf 954858784957300782) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032805) (lf 134152231018612) (lf 8121032805) (lf 8121032805)) (node (lf 3506479) (lf 9003083055948826001446) (lf 3506479) (lf 3506479))) (node (node (lf 15772016811) (lf 954862082686615582) (lf 15772016811) (lf 15772016811)) (node (lf 7449698319) (lf 9298276005921082507318) (lf 7449698319) (lf 7449698319)) (node (lf 7986913395) (lf 1152998479547695112) (lf 7986913395) (lf 7986913395)) (lf 3285391))) (node (node (node (lf 1122313) (lf 13087014952) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161190) (lf 918844280247222312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 1130517864806744072) (lf 1007709) (lf 1007709)) (node (lf 8121131113) (lf 7231862345302922264590) (lf 8121131113) (lf 8121131113))) (node (node (lf 5570207763) (lf 6442999872) (lf 5570207763) (lf 5570207763)) (node (lf 12819292335) (lf 9150503889449974857772) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1062934734277804054) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 1071953479344177188) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 139648916504672) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 9297978767246163886132) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1130537660042870852) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 1107999869354557520) (lf 3178821) (lf 3178821))) (node (node (lf 130303739076749) (lf 116553870213150) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 1117009263874179136) (lf 14027432137) (lf 14027432137)) (node (lf 112434676557187077582389300) (lf 9076536749378697986056) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 139646432968734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1135024762163740736) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 7674593206973476683784) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1188989886728839174) (lf 900814488306475052) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4362526773) (lf 1135017065582231592) (lf 4362526773) (lf 4362526773)) (node (lf 1810635) (lf 1071941932593037320) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 9002749776382260445198) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 136352529055808) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130538756467507222) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 1135043458626453624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455598217) (lf 98962489475124) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 1130531063107223622) (lf 8389501035) (lf 8389501035)) (node (lf 3342661) (lf 1071986465498316908) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 4295254046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 1144030862041055262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364932) (lf 9150548940839411433544) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513076) (lf 7674728314962298044424) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3020005381) (lf 819754099167117364) (lf 3020005381) (lf 3020005381)) (node (lf 1007679) (lf 136347495694376) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 1062934733606715404) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 792724803814735892) (lf 2072701) (lf 2072701))) (node (node (lf 30238650327059) (lf 1117002666804314179) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926681115943859833552900) (lf 7379517380278345973806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 140748495478820) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 9076843009546522525732) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952352403462) (lf 783720896249823262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 963869282746941492) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930401964) (lf 140751448006736) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293523) (lf 9076861041537218084932) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074117765) (lf 136352529055774) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 900815587817930792) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 9298122900026426048596) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 9003074032256896827400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9961448981879698046982) (lf 1144013269854748707) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056347) (lf 7527082324569524437036) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1130531059349127182) (lf 778327) (lf 778327)) (node (lf 14093884496544365527102) (lf 7674584207470803320854) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963870385950048390) (lf 963886881576763476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118210990497927) (lf 7896107279136445759534) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 138001864065092) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8781532975879558823974) (lf 3162407) (lf 3162407))) (node (node (lf 7046766629) (lf 918829986595848222) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 9150485880549023481910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630382) (lf 140753327054956) (lf 139654017630382) (lf 139654017630382)) (node (lf 3490145) (lf 1153055658985029712) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 109964249595944) (lf 4765048839) (lf 4765048839)) (node (lf 3691405351) (lf 1116992771199516712) (lf 3691405351) (lf 3691405351)) (node (lf 8120885321) (lf 1130485978969063432) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957968363702) (lf 1153035863212032012) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14026907785) (lf 109955995140131) (lf 14026907785) (lf 14026907785)) (node (lf 1564735) (lf 1116987273641459756) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 1130534358286712852) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 1288081174635470862) (lf 1135024764781297750) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729796874309) (lf 9298122879135705120814) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 17181925552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309881) (lf 936856486444400708) (lf 3309881) (lf 3309881))) (node (node (lf 11068532857727317475340) (lf 1144013269854748702) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920488879407022094) (lf 1117002666804314176) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880275) (lf 7231790284410349322248) (lf 16577880275) (lf 16577880275)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 1135017065582231582) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 139646433230912) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 9002758780282980319240) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1122437) (lf 954857684640227372) (lf 1122437) (lf 1122437)) (node (lf 8120705079) (lf 112156629106728) (lf 8120705079) (lf 8120705079)) (node (lf 1827019) (lf 1107970729612066824) (lf 1827019) (lf 1827019)) (node (lf 1153058410315284712) (lf 1044931880103510030) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3556941829) (lf 139648916504640) (lf 3556941829) (lf 3556941829)) (node (lf 1614019) (lf 9298122878036193493036) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 96768030367780) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 7674737337554715590692) (lf 3178765) (lf 3178765))) (node (node (lf 810742502000967812) (lf 95660598951966) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 936859236700815496) (lf 7527172400960118521908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 1130534361642156102) (lf 7315497005) (lf 7315497005)) (node (lf 3260743) (lf 140753461706862) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 109955995164702) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 1144031961552699422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002017000365523092) (lf 1144024264971386952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040562678857908) (lf 7674737322161552801800) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 13758472331) (lf 918833290969448500) (lf 13758472331) (lf 13758472331)) (node (lf 1548459) (lf 1144050653250650152) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 140754333827084) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 9002758786880050085908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47832447049751) (lf 1144024269602144328) (lf 47832447049751) (lf 47832447049751)) (node (lf 117111478853765) (lf 819750796135940142) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 138000521805862) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 9003083054849314373668) (lf 3522845) (lf 3522845))) (node (node (lf 819750800901554310) (lf 900814488306286622) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 1144013269855109172) (lf 51132727140365) (lf 51132727140365)) (node (lf 1040495) (lf 1071984265065775208) (lf 1040495) (lf 1040495)) (node (lf 3211609) (lf 1153055658179723332) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221798021) (lf 139646432993310) (lf 13221798021) (lf 13221798021)) (node (lf 7852171285) (lf 98960341893160) (lf 7852171285) (lf 7852171285)) (node (lf 135804116066455) (lf 1144030862041153620) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672183) (lf 9076870015751124008968) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9597722761) (lf 100066497396790) (lf 9597722761) (lf 9597722761)) (node (lf 4362575917) (lf 819749694476828716) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 1130534357884059662) (lf 778271) (lf 778271)) (node (lf 9445881521099734106334) (lf 792724803948953622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1220745) (lf 1117009266760155220) (lf 1220745) (lf 1220745)) (node (lf 8486466154191170060422) (lf 9371846805035894243374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 138002669371472) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 9076689888258703278118) (lf 3326247) (lf 3326247))) (node (node (lf 3154485291) (lf 1116988373152940062) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9150503894947532996662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726417) (lf 1130538762373087342) (lf 7315726417) (lf 7315726417)) (node (lf 3195235) (lf 9076897092324469669996) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134610055) (lf 116553870016547) (lf 10134610055) (lf 10134610055)) (node (lf 7986405399) (lf 112155286831144) (lf 7986405399) (lf 7986405399)) (node (lf 12691900407449786155080) (lf 96767426232328) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372058511608756486326) (lf 1153051256375050252) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1450121) (lf 116553870237760) (lf 1450121) (lf 1450121)) (node (lf 8523358271) (lf 7822320301741961707564) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 738675561106538518) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 9076545771971115532324) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 1144031966183538774) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1144009971320225838) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 1130517868833275972) (lf 128108541542600) (lf 128108541542600)) (node (lf 3350935) (lf 1044943977013116998) (lf 3350935) (lf 3350935))) (node (node (lf 130303739125925) (lf 954863182198259742) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 963882476215304256) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157)) (lf 3342709)))) (node (node (node (node (lf 1597573) (lf 98966985793588) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 112156629106718) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 7822338331533634011208) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 891809492369981448) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1006739467) (lf 1144008871808360492) (lf 1006739467) (lf 1006739467)) (node (lf 8120606761) (lf 963886874261880872) (lf 8120606761) (lf 8120606761)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 140754200461544) (lf 6125057704176870785044) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14295408787) (lf 918844288233209928) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 1144008871808598060) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130512369127571492) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 1153030367264423972) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 109955994943518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 9150485879449511854132) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 140754334302278) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457357) (lf 8560181070686570725444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 116561319460894) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1135043453861691422) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 954875277631717452) (lf 5839151127) (lf 5839151127)) (node (lf 69827109511223) (lf 9002902895471056437256) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13758734477) (lf 963877534721294388) (lf 13758734477) (lf 13758734477)) (node (lf 1564843) (lf 7379481350381815316524) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 738668412469018638) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 1153049057888632852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256777044239291965446) (lf 112156629106755) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412634141899923931268) (lf 954858784151830574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1044926383417786406) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 891809494383247398) (lf 3473695) (lf 3473695))) (node (node (lf 8486322024707295297670) (lf 94564442800158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 918834384642506806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 140753058881640) (lf 8523735143) (lf 8523735143)) (node (lf 3359067) (lf 1153049061244076102) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 98959536488483) (lf 1543577607) (lf 1543577607)) (node (lf 134702322458773) (lf 98962489376808) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1135043453861691488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421719) (lf 792723703766220812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171593) (lf 900827140072210486) (lf 1171593) (lf 1171593)) (node (lf 499765) (lf 9150404810258172526636) (lf 499765) (lf 499765)) (node (lf 6510321745) (lf 138000521658388) (lf 6510321745) (lf 6510321745)) (node (lf 9408965512754617893054) (lf 7674728322658879438870) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4093812749) (lf 1135023662652096579) (lf 4093812749) (lf 4093812749)) (node (lf 57729259987013) (lf 9150503890549486485550) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 138004548419692) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 1153049059096592422) (lf 3359023) (lf 3359023))) (node (node (lf 11611234443) (lf 98960341893150) (lf 11611234443) (lf 11611234443)) (node (lf 5436399631) (lf 1116992771199860790) (lf 5436399631) (lf 5436399631)) (node (lf 202317522337872) (lf 140754334679156) (lf 202317522337872) (lf 202317522337872)) (lf 3260777))) (node (node (node (lf 13355901063) (lf 6442778659) (lf 13355901063) (lf 13355901063)) (node (lf 135802505322663) (lf 136347495432232) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956272712) (lf 891797947497889800) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147497) (lf 6051207674188580175886) (lf 8121147497) (lf 8121147497))) (node (node (lf 936845489046913160) (lf 117660831105088) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 4228243487) (lf 9371846803936382615596) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130511268676403222) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 936845490522816548) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 138546787385411) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 7527091336166825705524) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 1130533261996294212) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1062963873080770640) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577741) (lf 1144014369366392862) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448841) (lf 1144026463994478656) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 8560027915313891016712) (lf 66528305913909) (lf 66528305913909)) (lf 3309943)))) (node (node (node (node (lf 1204363) (lf 95662008287262) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 963886874261880862) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 954873078608461896) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1098975075229401096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 954858784151683107) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405189058732654632) (lf 117654187327528) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9224371956932425629850) (lf 138000521592844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 7674584206371291693076) (lf 2072827) (lf 2072827))) (node (node (lf 14295670933) (lf 963880277192015907) (lf 14295670933) (lf 14295670933)) (node (lf 97926681115943860034904130) (lf 810743594733699118) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 1044925283906158628) (lf 16443580645) (lf 16443580645)) (node (lf 3162391) (lf 9002947946860493013028) (lf 3162391) (lf 3162391))) (node (node (lf 56628003282983) (lf 6442778654) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980235) (lf 918833286473154612) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1130533262801600592) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408207) (lf 8707800059272789360708) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 6442999838) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 1117004865827766348) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519461942) (lf 8707800026287440527368) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 2080497675) (lf 107214464090164) (lf 2080497675) (lf 2080497675)) (node (lf 1466523) (lf 783720899605282860) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 882790748645785614) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 6125057705276382412822) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159239) (lf 1135019264605519939) (lf 12282159239) (lf 12282159239)) (node (lf 5839069255) (lf 1135002771931004974) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 1098975077242667046) (lf 3195173) (lf 3195173))) (node (node (lf 2751782921) (lf 810743593928343582) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 1135007169977516086) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 1130537662727225452) (lf 139654017663206) (lf 139654017663206)) (node (lf 3318163) (lf 1153049061915164752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 4295295011) (lf 2617368583) (lf 2617368583)) (node (lf 1098977826827436180) (lf 100059853537320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5839167561) (lf 698136016694919176) (lf 5839167561) (lf 5839167561)) (node (lf 140204310323383) (lf 1153011673955860492) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1712271) (lf 1116992771199623222) (lf 1712271) (lf 1712271)) (node (lf 1024061) (lf 918828887084367916) (lf 1024061) (lf 1024061)) (node (lf 827459) (lf 1044920335634071572) (lf 827459) (lf 827459)) (node (lf 141304291885304) (lf 792724804888477732) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 156136825651212) (lf 117654187327555) (lf 156136825651212) (lf 156136825651212)) (node (lf 7047028807) (lf 9150539919346505515054) (lf 7047028807) (lf 7047028807)) (node (lf 8121032777) (lf 138005085290612) (lf 8121032777) (lf 8121032777)) (node (lf 3522863) (lf 9076870032243798425638) (lf 3522863) (lf 3522863))) (node (node (lf 1417261) (lf 963869282075574302) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 918844280247222336) (lf 7449665551) (lf 7449665551)) (node (lf 7852679251) (lf 6051171642093026263048) (lf 7852679251) (lf 7852679251)) (lf 3375473))) (node (node (node (lf 1188972292462395396) (lf 136350381572136) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1107989974220161174) (lf 954873077803057192) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778315) (lf 1044920334828765192) (lf 778315) (lf 778315)) (node (lf 8121131113) (lf 7305649321597894688782) (lf 8121131113) (lf 8121131113))) (node (node (lf 5570224147) (lf 13087014976) (lf 5570224147) (lf 5570224147)) (node (lf 17114325175) (lf 9371864818334892130348) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 1098975077108449316) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 139646433230915) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 900818886352961588) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1130538759554515012) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 140751448440912) (lf 3195205) (lf 3195205))) (node (node (lf 6936768500368374268044) (lf 117653516058654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027423944) (lf 1135023662652096576) (lf 14027423944) (lf 14027423944)) (node (lf 112434676557187077582258228) (lf 1153011673687425032) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 8707709976289488437388) (lf 918844280247222302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309199059) (lf 1144031961552699456) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 8560036922513145774088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1188989886728839172) (lf 918828892922937388) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 3691421737) (lf 1144024264971190312) (lf 3691421737) (lf 3691421737)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 9076536752677232869390) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7748434236364146507923) (lf 138549404860480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 9371900847131911159852) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 140747891458070) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 8560172045895129923620) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499013) (lf 1144050653250650179) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 1116991671687970868) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 1062958374113345606) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 1108015262517346412) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 10939269150) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 117654187327518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 9298122893429356281928) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618382004) (lf 8560172030501967134728) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5167751181) (lf 98966985769012) (lf 5167751181) (lf 5167751181)) (node (lf 11585104751533025017898) (lf 138546787385384) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794717) (lf 1130533258238197772) (lf 794717) (lf 794717)) (node (lf 14020088513050675216444) (lf 7231871355800711905300) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 47830836371475) (lf 1117002671837872200) (lf 47830836371475) (lf 47830836371475)) (node (lf 117111747322053) (lf 7527091332868290822190) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 140748495216676) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 1153049058962374692) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 810742494416699422) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 9298122882434240004148) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 140754334384208) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342675) (lf 1153051260133146692) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221601413) (lf 138546787147806) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 95663954444328) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 9371909876321398472788) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538359) (lf 9076861008551869251592) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745222795) (lf 1144013272338382900) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 7822230229749414133804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1062934733740933134) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 8560027923010472411158) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237141) (lf 116559172075604) (lf 1237141) (lf 1237141)) (node (lf 1035945575462789314) (lf 900815589428756526) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 108863463579718) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 9002893904764476096550) (lf 3211559) (lf 3211559))) (node (node (lf 57727112224777) (lf 954858784151683102) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 9298059833138968330294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 140754334613612) (lf 7449976937) (lf 7449976937)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 112155286634531) (lf 10134560903) (lf 10134560903)) (node (lf 4228309015) (lf 1135007169977434152) (lf 4228309015) (lf 4228309015)) (node (lf 6510256201) (lf 738675560167014408) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968232630) (lf 8707908114877520871436) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1450125) (lf 109964249595968) (lf 1450125) (lf 1450125)) (node (lf 4362592311) (lf 1135001672419377196) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130537656821645332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777367054) (lf 1135024762163740739) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 9371909855430677545006) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 891820488761327684) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 1044942877501489220) (lf 3359035) (lf 3359035))) (node (node (lf 11068532865973856059404) (lf 100059853537310) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712209) (lf 1135017065582231616) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 7305577260705321746440) (lf 16577880243) (lf 16577880243)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 1144024264971190302) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 1135043453861691456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 9076545756577952743432) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13490004101) (lf 963864884028997667) (lf 13490004101) (lf 13490004101)) (node (lf 8120623145) (lf 1117004865827602472) (lf 8120623145) (lf 8120623145)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415)) (node (lf 140754200477940) (lf 7305793436785970806798) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5704687637) (lf 139646432993344) (lf 5704687637) (lf 5704687637)) (node (lf 1630403) (lf 9371909854331165917228) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 138000521789476) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 8560181053094384680996) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682631049378) (lf 98959536488478) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8560226109437932765320) (lf 7822320306140008218676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1107994368239648838) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 1108019660563857524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 109964249595934) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 136347495694366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653250196) (lf 9298276015816687157320) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835723) (lf 954862087988478004) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548443) (lf 1144052852273938472) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 698139315632504846) (lf 761933) (lf 761933)) (node (lf 141304224719037) (lf 9076545763175022510100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10256632915856606773254) (lf 954875276826345507) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377247941) (lf 9150404811357684154414) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1153052357497307172) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531652258) (lf 918828887084204062) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162573) (lf 9298276004821570879540) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 1130534363923857512) (lf 8523735087) (lf 8523735087)) (node (lf 3277145) (lf 8560226107782356140102) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7231862348606289805445) (lf 139651063988254) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 900818886352863272) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 9372081013107238862932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775440087) (lf 9076897037348888281096) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1171597) (lf 100060054945846) (lf 1171597) (lf 1171597)) (node (lf 532541) (lf 7379517379178834346028) (lf 532541) (lf 532541)) (node (lf 8523603999) (lf 1107970730014720014) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106302) (lf 7305658333195195957270) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10067542152) (lf 1117009263874179139) (lf 10067542152) (lf 10067542152)) (node (lf 1035945575395639430) (lf 7822338317239982850094) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 127555161251944) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 1153030367398641702) (lf 3375405) (lf 3375405))) (node (node (lf 3154468875) (lf 1135002771930857502) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898083468) (lf 954863183003811894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 140754334629998) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3309923) (lf 1153055660864077932) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 116559171977256) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 116553870213160) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145634376) (lf 138000521560072) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2039929) (lf 6051198666989325418510) (lf 2039929) (lf 2039929))) (node (node (lf 1712265) (lf 116561319460928) (lf 1712265) (lf 1712265)) (node (lf 4228309039) (lf 900814489917128748) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130494776001740822) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1153012775078117412) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 136347495694403) (lf 352291) (lf 352291)) (node (lf 7047094345) (lf 9298276001523035996206) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425608) (lf 1044942876092203076) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375425) (lf 1062958375522631750) (lf 3375425) (lf 3375425))) (node (node (lf 103915728511141) (lf 100062001020958) (lf 103915728511141) (lf 103915728511141)) (node (lf 663625) (lf 112156629106752) (lf 663625) (lf 663625)) (node (lf 68727329415221) (lf 792723703497785352) (lf 68727329415221) (lf 68727329415221)) (lf 3211639)))) (node (node (node (node (lf 1204359) (lf 116561319460899) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1117004865827602462) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852433477) (lf 7896125307828606435400) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205941) (lf 936845488643768328) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5033271307) (lf 810743601377476654) (lf 5033271307) (lf 5033271307)) (node (lf 8120705065) (lf 116554675683368) (lf 8120705065) (lf 8120705065)) (node (lf 1728667) (lf 698140415009931276) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 792723704303091732) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 954873077803057187) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734412161093) (lf 9298276000423524368428) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 936838892849070116) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 8560226089090658467876) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 112155286634526) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 1044949473161969744) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490125) (lf 8781541999571487998020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 117653516083230) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 1144050653250650142) (lf 12282405043) (lf 12282405043)) (node (lf 6376054855) (lf 9298113888429124780108) (lf 6376054855) (lf 6376054855)) (node (lf 69826975260727) (lf 9076689871766028861448) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 918828891447050372) (lf 98962489376803) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 747682759824424974) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 9076861015148939018260) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84023517546408279781031942) (lf 112163273048140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670170696942895236) (lf 963865983540789294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1130531060959739942) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 936845490657034278) (lf 3490079) (lf 3490079))) (node (node (lf 2751782949) (lf 1116987273641295902) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 954863182198341686) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 140754334580840) (lf 8523735087) (lf 8523735087)) (node (lf 3391835) (lf 9076861042636729712710) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 98960543219752) (lf 2617319431) (lf 2617319431)) (node (lf 846776247694688404) (lf 1116991671687872552) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553853078) (lf 1144050653250650208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421687) (lf 7305649320498383061004) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11879440521) (lf 963870381587324982) (lf 11879440521) (lf 11879440521)) (node (lf 8389107765) (lf 9297978762848117375020) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1130511268542185492) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002361) (lf 1153029266813255702) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 156134677839884) (lf 1135023667417153620) (lf 156134677839884) (lf 156134677839884)) (node (lf 40136939708425) (lf 9371864819434403758126) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 130853696135278) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 9076861025044543668262) (lf 3408175) (lf 3408175))) (node (node (lf 15772000427) (lf 900818886352863262) (lf 15772000427) (lf 15772000427)) (node (lf 6376005647) (lf 1135007169977778230) (lf 6376005647) (lf 6376005647)) (node (lf 202317388120144) (lf 140754334695542) (lf 202317388120144) (lf 202317388120144)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 10939531304) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 138546787123240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248956256328) (lf 1130512367248523272) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147497) (lf 6125057700878335901710) (lf 8121147497) (lf 8121147497))) (node (node (lf 1204243) (lf 6442975267) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 7822338316140471222316) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 1130512368188047382) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1044931881579905060) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 138551552344160) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 7822239241346715402292) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1071964473856475204) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 1071971072335528016) (lf 3522881) (lf 3522881))) (node (node (lf 103915460010125) (lf 109955995140126) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 963886874261880896) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 8707601867903835865096) (lf 68727329169461) (lf 68727329169461)) (lf 3342711)))) (node (node (node (node (lf 1335435) (lf 98966985670686) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 116554675683358) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 9150539933640156676168) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 1107982274484158472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155085) (lf 95663954616366) (lf 1155085) (lf 1155085)) (node (lf 499755) (lf 1117010363385823272) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 8707601874500905631764) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283269) (lf 963880284506996808) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926090784102505085681668) (lf 7379508373079091216430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477)) (node (lf 3211543) (lf 9076734923155465437220) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 136347495235614) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772246155) (lf 9150503893848021368884) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598604) (lf 1130534362313244752) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3457359) (lf 8781587035567761784900) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 13087014942) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 954857684640038952) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 1135019264605683788) (lf 65426781003847) (lf 65426781003847)) (node (lf 113038991888536552793096246) (lf 1153035862943596552) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 2080497671) (lf 1116991674574110772) (lf 2080497671) (lf 2080497671)) (node (lf 2056371) (lf 9371729710346070769708) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 1130511268139532302) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 792723704437309462) (lf 2089087) (lf 2089087))) (node (node (lf 14429642887) (lf 1144026463994478659) (lf 14429642887) (lf 14429642887)) (node (lf 6912794631) (lf 1144009971319963694) (lf 6912794631) (lf 6912794631)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 1107982276497424422) (lf 3260709) (lf 3260709))) (node (node (lf 7046766631) (lf 819750793317302302) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 1144014369366474806) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 1108015261108060268) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3375457) (lf 8781713142954398154832) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 10939269160) (lf 4764852231) (lf 4764852231)) (node (lf 9002857884217955877012) (lf 900819985864507432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885333) (lf 698139315229851656) (lf 8120885333) (lf 8120885333)) (node (lf 140204310192311) (lf 882802293383659532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14027202703) (lf 1135007172595253302) (lf 14027202703) (lf 14027202703)) (node (lf 12685058221) (lf 954857684640202796) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1130531059751780372) (lf 827427) (lf 827427)) (node (lf 17249059068) (lf 7231871364596804927524) (lf 17249059068) (lf 17249059068))) (node (node (lf 52228882882575) (lf 117660831187030) (lf 52228882882575) (lf 52228882882575)) (node (lf 4899528713) (lf 9371900848231422787630) (lf 4899528713) (lf 4899528713)) (node (lf 8121032745) (lf 135251742646390) (lf 8121032745) (lf 8121032745)) (node (lf 3178809) (lf 9076897053841562697766) (lf 3178809) (lf 3178809))) (node (node (lf 59926403915789) (lf 98962489376798) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407054918) (lf 954873077803057216) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577896691) (lf 8559928836122088685576) (lf 16577896691) (lf 16577896691)) (lf 3408241))) (node (node (node (lf 1188989884648439812) (lf 138551552344104) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1107986125593821334) (lf 963880277192015912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696389844770111562) (lf 1130531058946473992) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 991349) (lf 7674584203072756809742) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 136347495432227) (lf 10134659219) (lf 10134659219)) (node (lf 17114325167) (lf 7896161321232462676012) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 1107982276363206692) (lf 3514795) (lf 3514795))) (node (node (lf 24741763391493) (lf 139651063988320) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455614601) (lf 918833285130879028) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 140750642700356) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 1062977067220303976) (lf 3227973) (lf 3227973))) (node (node (lf 8707709976289488486564) (lf 6442975262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1144030862041055296) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 792724803009429512) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 109957605818398) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 136347495694400) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 8707610875103090622472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1122439) (lf 918841537910636588) (lf 1122439) (lf 1122439)) (node (lf 8120623157) (lf 954875276826345512) (lf 8120623157) (lf 8120623157)) (node (lf 1810587) (lf 1098963530357309448) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 1153011674090078222) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 138546787147840) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 963864884700430380) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 140754333909014) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 8707745998485074772004) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1144052852273938499) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035209) (lf 1135006070465888308) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501005) (lf 1130533262130511942) (lf 8389501005) (lf 8389501005)) (node (lf 3211591) (lf 140753327489132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 4496818206) (lf 872488965) (lf 872488965)) (node (lf 8781442908838841073806) (lf 1117010363385823262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269653364884) (lf 1117002666804510792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150688575524852891828) (lf 8707745983091911983112) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9887797121270128132100) (lf 98960543318068) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564861) (lf 139646433230888) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 7305658332095684329492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30238650327047) (lf 1135017065582231619) (lf 30238650327047) (lf 30238650327047)) (node (lf 112713432342661) (lf 7822239238048180518958) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 140754334023716) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 9076861023945032040484) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 819749693805658142) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 1116991671688233012) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 1062977065811017832) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3424599) (lf 9003083072441500418116) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 138551552344094) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 1135002771930857512) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 1117009263874277460) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672231) (lf 1153051256106614792) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745222791) (lf 1144013269854871604) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 810742497369554988) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1130533258372415502) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 9076536757075279380502) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10134659209) (lf 116554675683395) (lf 10134659209) (lf 10134659209)) (node (lf 963880284776317062) (lf 9150485876150976970798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 138001998282822) (lf 15638257863) (lf 15638257863)) (node (lf 3260711) (lf 1153029267886997542) (lf 3260711) (lf 3260711))) (node (node (lf 7046766601) (lf 963865983540641822) (lf 7046766601) (lf 7046766601)) (node (lf 8707800064226900869260) (lf 9371846809433940754486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 1130537662861443182) (lf 7449976913) (lf 7449976913)) (node (lf 3539297) (lf 1153051262549065832) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 112161125400616) (lf 11208302727) (lf 11208302727)) (node (lf 3691307031) (lf 1144014369366392872) (lf 3691307031) (lf 3691307031)) (node (lf 8120967253) (lf 747682759421771784) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 9003074034455920082956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1712269) (lf 112163272884288) (lf 1712269) (lf 1712269)) (node (lf 4362592303) (lf 1144008871808335916) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130538756333289492) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 1135024766928781398) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 1116988373153349678) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 1130512371275055172) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391803) (lf 1062957276011003972) (lf 3391803) (lf 3391803))) (node (node (lf 11068532865973856010252) (lf 900819985864507422) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223437) (lf 1144024264971190336) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 954875276826345502) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1744981) (lf 1144050653250650176) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1153012773199069192) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13490004101) (lf 94564442800163) (lf 13490004101) (lf 13490004101)) (node (lf 4362510377) (lf 1135019264605519912) (lf 4362510377) (lf 4362510377)) (node (lf 1826971) (lf 140747891343368) (lf 1826971) (lf 1826971)) (node (lf 136905708437736) (lf 1153029266276384782) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10182981059645083369476) (lf 139651063988288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 1116987273641721900) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 882795697320525860) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 8707755005684329529380) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284114751620) (lf 100059182333982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 1130538759688732742) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 140753864360052) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 112163272884254) (lf 1409392645) (lf 1409392645)) (node (lf 11879702701) (lf 138546787385374) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 9372062992111659581512) (lf 1761367) (lf 1761367)) (node (lf 69827109511283) (lf 8707754990291166740488) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11610988677) (lf 963869287243235380) (lf 11610988677) (lf 11610988677)) (node (lf 2056381) (lf 6715398563727063498796) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 1130485979371716622) (lf 1024093) (lf 1024093)) (node (lf 141304224653501) (lf 1107982275289464852) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256777031044682629126) (lf 954875284275494988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289221) (lf 900815587818078254) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1130512369261789222) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 1153055656032239652) (lf 3408159) (lf 3408159))) (node (node (lf 1035923583015338118) (lf 954857684640038942) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 9372080995515052818484) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 1130537662458789992) (lf 909359) (lf 909359)) (node (lf 3293529) (lf 8707800060372300988486) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1105927) (lf 94568939094056) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 954862082686615592) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 1135024762163822678) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775440055) (lf 1153055654153191432) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11879440525) (lf 107214598045750) (lf 11879440525) (lf 11879440525)) (node (lf 8389140541) (lf 7822239236948668891180) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 1130494775867523092) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 891809493309505558) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 1117009268907638868) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 138004279984232) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 1153035864956862502) (lf 3391789) (lf 3391789))) (node (node (lf 7181033515) (lf 1144009971319816222) (lf 7181033515) (lf 7181033515)) (node (lf 5436432399) (lf 9150539923744552026166) (lf 5436432399) (lf 5436432399)) (node (lf 202317522370664) (lf 1130538762775740532) (lf 202317522370664) (lf 202317522370664)) (node (lf 3178857) (lf 1153056760375722092) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 116561319460904) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 117653516058664) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956272724) (lf 882790748243132424) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147509) (lf 6124985643284297842702) (lf 8121147509) (lf 8121147509))) (node (node (lf 14027202697) (lf 117653516058659) (lf 14027202697) (lf 14027202697)) (node (lf 4228309023) (lf 9150485875051465343020) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 96767426347030) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 882802294994272292) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 136352529055840) (lf 417827) (lf 417827)) (node (lf 5436416009) (lf 819754092523339828) (lf 5436416009) (lf 5436416009)) (node (lf 136355080093896) (lf 1130531062973005892) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408193) (lf 1107994371796418630) (lf 3408193) (lf 3408193))) (node (node (lf 97318390243469) (lf 1116992771199516702) (lf 97318390243469) (lf 97318390243469)) (node (lf 794705) (lf 1117004865827602496) (lf 794705) (lf 794705)) (node (lf 68727597867093) (lf 7305649318299359805448) (lf 68727597867093) (lf 68727597867093)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10939072542) (lf 1335431) (lf 1335431)) (node (lf 97318524510375) (lf 1135019264605519902) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704818709) (lf 9150503904843137646664) (lf 5704818709) (lf 5704818709)) (node (lf 136905641074869) (lf 1044931879700856840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2885804043) (lf 819750793317302307) (lf 2885804043) (lf 2885804043)) (node (lf 1405189058061565992) (lf 1135023662652096552) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 2056395) (lf 738675560435449868) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 7231862348601457147924) (lf 1024123) (lf 1024123))) (node (node (lf 12147925125) (lf 954873077803057219) (lf 12147925125) (lf 12147925125)) (node (lf 55531042086981) (lf 9372062976718496792620) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 936838890701586468) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 8707800041680603316260) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 116553870016542) (lf 30239724216359) (lf 30239724216359)) (node (lf 630859) (lf 9371846808334429126708) (lf 630859) (lf 630859)) (node (lf 139104127590573) (lf 1130531063778312272) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539277) (lf 1153030369411907652) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630683653) (lf 117660831105054) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 1144052852273938462) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 9371900864724097204300) (lf 7986667591) (lf 7986667591)) (node (lf 69826975031351) (lf 1153030365385375752) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 98966986031156) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 7822203208151649861676) (lf 2056383) (lf 2056383)) (node (lf 138553297895628) (lf 96767426281486) (lf 138553297895628) (lf 138553297895628)) (node (lf 9445872513900345000124) (lf 9076870022348193775636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 1117004865827602499) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172895966150788) (lf 95663954591790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 1062940781927301158) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 1044931881714122790) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 1135001672419213342) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 100062001102902) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1071986464089030764) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490139) (lf 1153051260267364422) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 100059182333987) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574692) (lf 1135006070465789992) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 1144052852273938528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 7674584201973245181964) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14026924169) (lf 100062001127478) (lf 14026924169) (lf 14026924169)) (node (lf 499757) (lf 9371765739143089799212) (lf 499757) (lf 499757)) (node (lf 843877) (lf 891797948303196180) (lf 843877) (lf 843877)) (node (lf 141304291885304) (lf 9076861016248450646038) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 156136825323532) (lf 1144030862041055299) (lf 156136825323532) (lf 156136825323532)) (node (lf 5436416071) (lf 7896161322331974303790) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 138004682637422) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 1153051258119880742) (lf 3457327) (lf 3457327))) (node (node (lf 11745452171) (lf 918833285130780702) (lf 11745452171) (lf 11745452171)) (node (lf 7449747471) (lf 1144014369366736950) (lf 7449747471) (lf 7449747471)) (node (lf 1990771) (lf 8707493781512778776584) (lf 1990771) (lf 1990771)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 6442999848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855784546461073558) (lf 139646432968744) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778333) (lf 936833943771676680) (lf 778333) (lf 778333)) (node (lf 991351) (lf 792723703900438542) (lf 991351) (lf 991351))) (node (node (lf 1543675923) (lf 10939531328) (lf 1543675923) (lf 1543675923)) (node (lf 8523341855) (lf 918828888426643500) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 1062946280089419812) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 139646433230883) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 819754094670823476) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1130534361507938372) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 1098992670099800144) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884133) (lf 112155286831134) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 116554675683392) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582389332) (lf 9002749773083725561864) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 100066497314846) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 1117009263874179102) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206597) (lf 9298113886230101524552) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 140749300629512) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3020005387) (lf 1116988373152940067) (lf 3020005387) (lf 3020005387)) (node (lf 1007677) (lf 1135024762163740712) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 1130517865075179532) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 9002749779680795328532) (lf 2056435) (lf 2056435))) (node (node (lf 954862087049461892) (lf 109957605818403) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681079912863791333380) (lf 810743596881182766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1098968479434702884) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 1153035864822644772) (lf 3277079) (lf 3277079))) (node (node (lf 88859811084653856798556166) (lf 138546786926622) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 9371864822732938641460) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 1130537660848177232) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490127) (lf 9076734940747651481668) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 136350381572126) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 94564442800168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 1144026463994642508) (lf 65426780905495) (lf 65426780905495)) (node (lf 113039213253971785714155574) (lf 8707908112678497615880) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 3154239495) (lf 1135006073083625524) (lf 3154239495) (lf 3154239495)) (node (lf 1400987) (lf 810742495222071340) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 891797947900542990) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 7231862349700968775702) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14429905047) (lf 1144026468625399884) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 7527172397661583638574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 140749300875302) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 95661806960670) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 7896107283534492270646) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 1108015258960576620) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408225) (lf 9076861048134287851600) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617434119) (lf 4496818216) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319459988) (lf 918834384642424872) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510272585) (lf 1130484879457419272) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 1098975075497836556) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1155209) (lf 1135007169977540662) (lf 1155209) (lf 1155209)) (node (lf 16980091061) (lf 963864884029161516) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 1130533258775068692) (lf 942183) (lf 942183)) (node (lf 17249059064) (lf 7305658340891777351716) (lf 17249059064) (lf 17249059064))) (node (node (lf 1288081172555022350) (lf 1117010363385823299) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57729259986953) (lf 963865984212058158) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 138005219508342) (lf 7047028777) (lf 7047028777)) (node (lf 3211577) (lf 1153055656166457382) (lf 3211577) (lf 3211577))) (node (node (lf 11068316684945203691532) (lf 1116991671687872542) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12322848423588385046542) (lf 963880277192015936) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662547) (lf 8781289765007005958152) (lf 16443662547) (lf 16443662547)) (lf 3457393))) (node (node (node (lf 9740205152082650513412) (lf 819749701120606252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974220062870) (lf 109957605818408) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 1062934733338279944) (lf 1827037) (lf 1827037)) (node (lf 991337) (lf 8560027918612425900046) (lf 991337) (lf 991337))) (node (node (lf 14161191059) (lf 136350381572160) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028284) (lf 954857685445673004) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 140749300858916) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 1135043456478969976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 954862082686713908) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 140754334285892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 1071984266475061352) (lf 3260741) (lf 3260741))) (node (node (lf 8707655931444491223180) (lf 136347495432222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 117654187327552) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187076642734132) (lf 7231871349203642138632) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b6785912b80ae3c748709126a2531fdc38080828dcf3c2c8948ee10a8205ac02b830501061c0c38487070ff21dac3dd86e70f1e1d2419f81a1085e10e41308ec31de63c2c02b830501ca036472b910b1cfa024c00580f5028544a6785805701061c243b5878f224e3c742a4817322523b0c13a81b0a2530c1421c833f0a723c648928ef2a24f0c1429e8437067d449610e908aa2471a1478f512184820a5a88fc7bb0e9144762828560a23700a40a28e9aa233167c27c8620a18f0c0c289841506411c5e38187f90e2e050c0a280f51d361064014824b021d11561868379218d114e229848908a9418e03a9062a22f100c22851158bba149c280511382963a6a888c41706411dd61858774a21f014c09880030101443613687eea21700ac0138e56887f14f421f833ea21343bc02b91078faa0204881c7bb0e0d09fe2a88069069509f613e82b104fd00d60b480348fdf05ac88147138fde1c4a882c16b0376067c8688080a20714d402f81a0a2030c341a250ff82d603dc13381a102621d1c87ec7d90e3d097e037834884b7097c154825aa1f71a6425f82f70d8243e67f38160a08b01d482250f7870243d628e85668c57121423f82fb0d9d1896325908c8b4f05c4021818a89d718ac27586248b47169c27485a2a1e720043a8c7e10ea143c62f885f317f543be2998560a1db1a0478f47fd8a56064a3aac2130ffa1ffc3aa50eb8bba188a7bac2f904ed3dce3b587d682ff05a401881dd02fd19a62ee86268ccb199427986689ee33dcc7ba85c51ee143a62a981b2902320443b4c2a50eee1da2873c6630cc209d422750e5880a17a23f2c7f90fc9438e0ba81d3004543868648082a1bf09a40d050dd802e140286dc30500c60cfa86cc73d0fcf1f643f350d7846a0b1286ac2ad057e07ea869c1730a9e1402868c5c30e011cee39d90cf8ff21c0a866c5c30f9d432e03f90c98f0a1fdc3804ff78d2e3fda863c03f0669178e280869f0bc6126a862c5430ad1430e0b4903f03054306181831ea17f1fdc3c250bd890e12641e250bb84d2297285cc16902fd42de2a185668bbf1a7c2ef4363860614241b1831e8bbf177c24d4035848e142c01a8180a16b14241b385608ebb0a5c3a187f70eb942ce30e86b6a16312c419283c4a15f1a74267865d0d9d42b617980c102c51eb617387aca15718643038500a1530b642c686a6a14f1354852c2ff21471f0c3e28772a1431a6c259860f0d751cc625585871fed1be637c8730a13f10640ac46b9896a1ae284ec69b0d6e1ae42ee85210a011ba600586e90dcd0d36039834ca1371a7432086cf091217a284cc4d50d86425e7f287bca0df0024000906e869b0c3422585510699425617e86d2a127147419850918a3e15aa847c50b02fd423617d86cca11705cc2a481aea113103c19a50878c7a13642b050858a3615a2841c23d0589420625883c8a0ff185c347507d846a09e23d6c2cf05fd1d7e838875e8ddb1bb43d68470a0f7155483cc30d027e0d3283bc2cb1fc11b4e34e86d28ec31f643b05039861605c402580229997100c24d47e986ee1bd2003c007000240e2378c6f10fd133266658cc9093541d6295804b066541ce3dd8780a073043c81c8470a0e31fe439d474186f61bd62a3906a84331bd43a0409b82a2026a10bc219042e0b12837c47120760c823d3c7d90f591cb63d3872ca0db0c341a3506b861a0d22834c54d0aaa0892831c30d20c5417682e872ca0cf16a411443df87be419637d8732a0c715541a450618aa606c282fc17303651e663cc905d90121ef282dc1130232008a82cc4b10849415e186834ca0ab410426a5053861a15541a6505182e615540d945d18b521742827c6d518111c3e3f7870ea09b20243cc47198fb21c62825c5dd0c4140e681c8716a0931a6c35c50478ff21dea822c55503611e7680487be8df71bec3ce474f8ffe1d3a821c7bd09a941067f987be8f4f20243fd46f98df21e9a81fc7810f761cfa81ec47120771dec81cc7f90f551c963df86f78dee1c940ac46cd8d3a1b3281bc77b0ff21f4281ac5f105aa1a92819c5770b3d201e40385d0a063152c2dd502f83a208922b8c5450acd15be2b784e70ae140b627984f90b7540ae27384e90b7540a637e8802a04f02742c09014900f201c40487daa04b0bdc4f35023823a0cbc2165021a006162440085d10fbf1bec3ef500385ae400a80fcfe50ff540767f9900ca0371a6426485ab0d7d4036169900ca0330ae4116501782ea05dc162501583a208027f0c6990b563f82809c7430fee1de2808c69b05c2166c35d500f8aba174a3e4c6970f91403634b84af0be21a92805c76f20131ffc3925007861e0c4424d4ff59fea1752802c1070bd6109a801c4af0b121a9a800c2351fff074416e82c49ffb12bc0ac4ffb9fe61dba3e4c4af0d491dd629383348b871fdc3a145c18b8213c42e146ff8dfe1dd23adc6ff0eb51b9637287c909c91d5e3f087568ea720243a94ff98806109a7fbc5d10d4e3fd63ee8ff38ffe1ff27f5c6991fd53fc617482ff02c63fbe3b68fed90121cb27f5c4cb0b560bdc3618fe982c63f9e40787358f8a1cd27f2c809100d3f8e16e81fc9fc30bac26486c31fbf0bfc394c80710121db237ec6fd0e513f761f78fdb897a13527ecc4a5059a05627ebc4c105d205827eac5af0ba53f4e2bf82bf0935) (ReplayFast.packedGroup 6 0x3b0c13381330a7e3c748a48f03005a020438387bb0e9244f478f41338376099c0b5854703421d0c3fb8701010200b4099406581fa019478a516581ee105c01b810ea247106423851138bba1982032cf0b2246019c770854100ca3b0c1338305009e444a8b1c5d9229544a628c8082a24737c4785804f225201c4035813d02763b840dd91471e3a448c6f881bb1cfa451c78e85450cce177478d867d028a3c6c2a08e9b04b600a412589df0182441289dc4f90b7d44a67858ec31be2013c89d8f1d22463c2c6f8914d1dc21524894513b84d644ea8a6c1bb0a8244c23bdc3030ef54116186854706fe0d223f9c17320891eae04285d90c7a45343a5442d8ca209f2214c429090210b23bdc417006e11c43d587af0ff21eec3bd87f30642136431e514780c6451a8b0c7210ed61ec2889c439067e1e2c3ec871f026203dc889515f8ca2114a07ec0fd22bb45646f8478986160cd2389c7130f11456e27485bea2b303ac77951578572088a8aac037082e03dc19081310ef21c6e3fb871aa2a7010408f44dd89ba135c8a8c26703410c7e1858045063d452e3c6914b0c79451e893911f010b05ac042514584d2099c8a38f1ca2871dec20b87f90f5611d2897c0f7026144b610d908aa25713d427b8022a23f447c3c651298ad215bc28e838aa1eb1dec3fc87030101437e1868519008a0ddc18fc3c1066504ce87a8f0281fb3c5407e90df026606ec7708549228a0c7c78550dfa28604ce26e84d721be3c740998ee100aa09a48944133826644ac78585490a0615ac1bb8f1f1e061a1c2898f1aa25744ac86fd12302651b9e2dd86418c82140231fc057224d09ce2f082c4826704cc2a3863e84e309c413982c48267437c099463f8a0615a2099cf0b026618fc77080570266137426b80010e0e1eec3a4819f040e345c2d78f188c7f05cc78580570dcd04ce78b850f1e060c2c09985470c7d04ce785813321bf1514896413380ae3c5c2868f1b00021c243b5878f224e3c742ee84db09ae1c24383876b0f761e3c3a4833f225e10bc21c81331dc103f678a90df01f9453e1bb856aa27714f489d514d8ed61fd23e5c7f90f9613928a5c7bb0fe544fe2a28568836305cc0d850dfa1be44fa3c0c02d082a431c2fb86f18de21e0286fd0df228645162a38173035e3bcc10d8e7d00a245143f48f02a28b00b403e87030ff21dec8638f1b0d0e3c7a8a1d0df0a8e4524781802d228a3b8402a85690a36450c78d5145a1be151c8a251498a8e43d61bb90f4a28b05cc0d78ef3043639f402891350a3a146c7818f1b005a450e863849f00f944fe0dd8ee0863f06ec7708ef302e60c7a89dc057060a10e419f87850f161fdc3ec87010e3e01f40018130a273006c05a50df9e1606ec7708ef302e6152418fd139035d03f678a80fd063e437c00087030ff21dec2a385190ad60ddc781802d1e3e0c0c19084150d0e3c6a86fc5470e2f14642b445b182d60154042c53f21bd020e2bb85a08003020c0008084863f3c54785830500ae0c7c77085410b6244b43418f1b22623b0c04187090e0e1dac3dd878f0e920cfc899842f04c21c5a68bc5770b7d236e2a185be8b633c2c2a0805722623b0c88d854102d6015c182807f0e061c2438387f90ed61eec3e5878f0e9244cc0cf8269040e16c218fcf1511b63c2c02b80830e121dac3c79127063d236e78a854902e63c2c02b80fd0dcf020c384876b0f1e06c48938f1d060a146413a8ec308720cfc29c90c51e3116c678e8545225e13e42eb84e50b6216fc78c41338cce09d476140fd9e2a3c5c37380fd1dc201542a3830d01061c0c38387f90f761dec3a4813311b6099c1348ec31e3a112c8a148db82d60684334c53f063f448c78e41338266015404187030ff21dec38387bb0e9245243b1831f1d8619a41348f1d0896345a334c05502d6068446d8297178614fc12083771e3a19a4781431f80aa020c38187f90ef61c1c3dd874922921c043fb871b0ec61c243b587b104ce0a5c120913e8267015404187030ff21dec38387bb0e9245243b1816b0a8e098409981a1052e3b0c270853f04823c748a2831f0cd244ea8a4c0550cda19dc78f8f1d227a09841338d17228f112c761513d82d606840ce853b040e3c6436385c081fb05cc78b80fd2089433e804872e9caf07641624d178a8e0c341a5866706ee177478191411e3503f62a3830d04c244f40998ec301fa3c0c31fc377069103f601680fd010a127e867877a863f0c3409f834a81fb0c0c0168321063e105c042840f075e3a6c3838e5701fa1eec0208763052e090408f413384c2014c04187030e121c1c38087f90ed61eec3fb877b0f621fd43b1871b05320a5c120913f228a3c7421d847108e604cc24f84c105d2345c78f463b8c7e137c31d4d179a2e1a1c78d85d90c7a18ec29b9098a28b151c186865122871a0c1a58f1b06ee3c0c8a0c02d218d44fe029807922823c0c181802d06420c7c334840f082e0ebc78e8e9b1cae10ec020913f026145060908547061a0ddc1a5842f029a11c40988049081e44fe07a811e8cd300b419090c7081e3c6c28d8668a27b19b433e8f1b0a3644d289dc3771e051b9e3738f14a273449410d91379e320f6c73e51358a9215a2899c16b0a820682898c16b04ce44a60d091290e8544be182816b0a82068419f8261085e199a870d0e1067d)) (q (ReplayFast.packedGroup 6 0x19c6134867089bb017c26e443f860a10fa3e2c169211d1f0e34b90a88f771a6c85947b98962408a354c6970d51060e0b48182830305a40c0431b86060c6a18ec30306390c8e1818322834705ac0d1419d82d6067219fc305067d067e0b5819e8d8b1a6436246c18d321b0235fc6990d7d1ede34b90028f6b1a5c81a46a58d2e1a92353c6970d4d1b0e34c86c28eef0d9c43d47378eee1cda395c7770e551e8e3e287a28f3f1f143e147958f8a1e7a3b5c7c50f291bce3b586f28e131dac38446eb8f761baa377c7bb0ddd1ebe3dd87ae8f271f843c947678ffe1d9a152c7ff05491e463ff87908f4b20243d247b38fb21fc2386c7f90e191b8e3fb86e289cb1f34272447d8f7211f23d2c7b308f91e8e3db847c8ecf1ed423e44018f4a1002375c7a308010a963b382a480171bac00546e38dc6002a377c6ef00151bce379800a9e3f1aac29091189e3b018c899427f861a09fa31fc35d0c7d097e186825e8ffb05c43fe45118d3e43920bfc51102fd1ae634d86b89e37132c8564035838600d278cc30b21253c5e2a49090820b053c08245e98d3e17a2365c69d0d951b3e34e86ce8da31a7436841af82e606ba0d6c1730359064e0b88192832305c40c8418d82e206320c7c171031d06ae0b981aa866f0c2c19b457f8d4215fa35bc69b0d6d1ad634d86b48d671a6c359434b861a0d2a11fc177047d1036188840c831705c40c546bb8d361aea3e4c2db0f910cce185833286630c2c19841b380e206ca1a2c55106893c56036912c9e170bec8574f0380ea4142779c30b20e93b8625a901087770eec1994ec385720acc13c4e9b804613d40d74e7d84421702390c403089901968ac80648d630d9c39041a18a6a05ac35881a0840b019c0b9821b035d07fe0ff82ab040937c61bc906a9a33431c81d8474888f0d9c2234347861a10bc1a34d1580d241aa43dc037088d216603487f58a9a41aa18fc523063d1f5e17c90008e971dac3a5478d837a44f2330c54b0cc11e1626790948ec715dc2804721806e42d481b84468db306f433a80850d6343342b041b382e609d4830406580ca37c40e381b28c73458409841b39be201941b981b28bbf01d48354447860614248884443805a02020d9c639085e3bcc6f880650cfe1e14221804f00aa014c0288ee11d8639f40b985550896086c78e81b304c2421c3b587090001110e2ef81450f0a019433f86391be23b0c3908f1d08860d0c03a8ee1228a2a043288a5c888718e4032867f0f0a37c476187211e3a1e342a88443088e177c1868ef31a3234543eb87630a5e14d478c8ee1043a06cc328865d0b7a15f42bd827109363c7c35886d88ec701943b18f731e051f5e6f887d50e0f1eec38380008f1b05cc770914510f6194442c45df8f0a37c4032867f0c7210bc7798e9b21321c24383876b0f761ec43eb87f50e92448c78d814d089611240398f1d0a6202148438561223a3b8413084d91e2e05cc2aa81b30bbe425478f86ab0db91e166f880650cfe18e421785571e160e44182853300ae0cfc3b1878d0f0a3c0c3dd87f70faa1c042b0911d0102140c78b831f22151ea61828f148c7343840a286388ec700b488390b48c7337c48448ee100aa019429a87a90cfe3a6c84c87070f761d240428f1d0aa21d8a2efc173043a15dc0d985bd04c21af431c41018bbe126c080840ca1c337c40328ec300a64224770853522611c8621d8720a1131d943d447638e0e1eec3b187090ed61f5c0328561223a140c2838f171e36177478f86810d56199c88786229ee701240328561223a140c2838f171e3617742109115066e163c87686208f5337c4032867f0aae3c2c1c8805721c23b0c3d48f1d21d23b847b9816b00ca14cc38487070ed61eec3eb8749223a067c78b820722411ea602b80650a6619fc89384370f1a1e1448e87bb0fee1f5438087a90ac242d404084710a063c0c0129088a1d33c2c779911b21d14386785843921c11c8633a826b0e42421e298908686430c0c190515182d6068289ec16b0a6a4542870c0650a660c146f8805721c144de16f82c4a24316bc78c854b1a2d19863638660a1d301c40b9827521d1446e10d821d226d443e1309120a10f1f5c3fa90868e431dac3848721221d43fe283867921dd426601480809ee7446c0404f1588720cfa3d5c5770d8e16ea3b2c07520a51d0e29085770d5616721a4cf730e110d16186807308960d2a19ac4b1084d01963a18f150a8e01941a7830d066a01a41a443358eca3b843a1830d00ca0d3c78a8df100aa06ec84c800d00e63b0c13383451e3a14fc21d83690ce243fc7818f1b1d3614742108334868b426400b800d0f5637c478a87430a8e0c34032834f1a3234541b48f030a3a0cd419984b1068a110c223864309360e6428043458e860c3478a8065069e0d123d5cdf100ca3c543d5851d06d23c0a3d5c7431e2a151c032834f0acd19c60dd80550a7e19c43d550998e8601941a786f51e291d9678a87430a8e0c34032834f00ea0d223a3c4bf21311d0e785806506ba457238fc513083617f2388c1bb04d21d7404246698fee1c42099c01b019103f640487650549019678a80fd00ca01d477080691be201cc761804f003204cc334871e868b151c1a2471f84ce06ec0b5854703421d0c3a387f70fb21c0438f8081221e00b42178f0306ee0d12099cee10376) (ReplayFast.packedGroup 6 0x45b47348027218e3f2c28d856b1f9f151c7e7424f849e3c9c8b0915d1f7d45861a790e91c8a45b4734802722ce1d047e4807f0e06411c8b0916b1f45458628b9092a2bb0d3c8ba424f9f92093c2a39160849f147c2b5824f1f7e45748bac37b1f9f3ed47e4853921d239148b68e69004e459c3a0807f0e020f6c2e18e911e2a3d542d7819e849f093c7d1915d0a3e43a4722916d1cd2009c8b38741075201fc38190470ad243042898fcf0d0e3f2a127c51f1f92093c8a28fbf0ad645ae1bb83d11f6945161c0856a849f147c025819122ba45140f687411f92151c2a48fb51eaa0f6c74883d11f7e0e047798789096215bc30b916b00d6093c8b8c11b04b1093e11a8237049e3fe40a1457f873215fa8a2c51f1f92063c0069171228a3d528b9c23504f545c67e4853b22da39a48b3874122e21c042e1819f041a03647485171a1d23914013807a8ebf1d7c14b5167a1d2391402a80511eaa3c547485159a2b20da48b3516d81d245b28b7c2070ffd45b67df8fc9019e0f5c748516b832a3b5c13e826714b945a6874836f1c8940068008e90a2cf14747d1513d8a760154898c20d225b01fc868819e8e833f248748e45225a00948988fc5227a1d047348045008601047d18f271d6a06dc28b8f551f0a3c54748805100fa1c0c82390eca29b3e8c87483691c891d067c291311f8a009400690e91c8a45147aa81b71e4e012c0238fa31d6a1d047da914d07a23efa8a6d1451eaa1d047da83db2299097e1bd825e8e8343a4722805500fa1c0c82387411f7e0ea473d51459e2a3a441ed91451f6945867da83d107b63efc8a6c0dd1d2144c687481c71c8944b67e490e91c8a44b47349131229a44f689e8f2722bb147c8acc34f21d239141ae91559f6a450e2a3856aa27b43a4722834f038a06dc7e28f55227a3ed403a86f4a27b43a41ae8e44a26343a4722802722623ed489e8e9100a201f4381870d228645360e38fc4a28743a4722809322863c9c0db8f5500ea45161eb87411f7d450e2a390e91c8a009c28f818f03b6029c1cf91431f460ea47df837b0ad5450e1bb8332a27b43a4722913d1f8a3e1478a81bb1ea944f603790e91c8a06fc7aa8f85043644ce2aa81aea2630f447df83db1d2203747c2512d81ca3e12891d0c900f94486371870b014d44761d48a78a237017c1339150a23314a40c85115846a0be413d511188fe1142835c4e720d5443e16e9014a21702cc1e3510982363fe2882c139020943fe28f818e843300e428b90ed048e1e0c10c8180a1db105c19050e981d63e12873c43906ae0cfa872c5490a3e43860d881af03221f5c0c750cd8a560642859c2b3040142be295818ea15b17247df508983de063a822c069208941863d484390ddb1bb43c55021807a062a800c3db1f693c8e03486f49e2314d40df819e879b01540df9098878f0f1c24183cc8cc31b1c3304e7b806e39ea786c221204504b607b812c8f5301843d44f058c0214023bdc6770ef53c062ec90c70c7a1ecc3bf4ec58872052475e4ec18b923be275fc23504a93aee82b8ef09d3307642804e858c2e108a741c5430e2d39ee20b831c9cf3146c73ac5451ce71a0c2b44e6d85f60b1272ac7a70f15394689384370f161e9c2394cb38a9a415a3c6c05f0f192efe3d287229237450c3bb40958122025208ac11502092456283867b0ac12446019908889a7144c190426d88763bf2005c7610015099601f851d0665025606f8094825f15143419112812b02540a48065025e09947288e791ce60ea45df8e7b087230540a58e6d082e134460c426580ca0254097814904ca42a40a5826d00b201941e98f011caa3a64181803301260ea407b8417063a1de43718911122a13462588411884a12441e2426580ca0254097826502960f4c7808f0d1caa3a640199089082e19fc3bf87a707de11d213fc067206909b61e98ec084cb019404a812f029201a413f834b029609f4132805908223c8c771826d215d10462088edd1d263bac181850904d610ec8aa441184ce06f452e42659d8a3afc7638ebb0a12016c36c412fa04201a48008f04812b05248568e511e22019404a8e7f0a3a42a473d87cd20c102567398cb3007e2efc73d830500c210e4299891b067e1e1c3c590fd0f4e39d426884d3029639b407b802f225e19fc09786e904ca11c404a816308221cdc23e4e7588e611b433c840f1d052efe739806904fe0d2c7428e7504da10ec13e8bbea15f10ec5df50ada00601941e980eb1de11dd604986e8884310843ba500380d241b2788c06520063c4485483571cf542a603490009e2342a403490030a3a1f347888064a15303ac801900100ca0d5c7784f1187a60f5c788500380ca42a403490029a270e6c04d4d119a22344c24d50a980ca41b4801509fa08e0c72849c3a92181423e28c856a9e0b0db41b08f04a1130ea41b150878a460cca330d02d0cc13a0e3c485271d0541d6130866aa0c30f4c1e88e80a0a33bd40de8edaa06b0874811c54f035d40861b083571e01404638c800aa0070db41ab8f0c869715541a550018a8e0d2a7e9c0b90dd13dce33f86b090f7129484f4101a00e0402404c55321cd1e061b487808fff015488247f986be4422398c6970e611fde34b90208db314d436c471180aa1c423f8c06322991f863508fd287770c2c1dd47d986b643fa3e6c5430ad5))) (q (q (ReplayFast.packedGroup 6 0x8d412c51678f46200a8acc62d024209f2722c4cd1c893fee7fd86a6a29f109c24883c8a29b161c1cb86a70ed71dac1d8513b872e0ec289bc11b084d43ce2a781ac8f971f2c3c34105880e0412874c1b71e6d43260d280c7044542de2d586c28c6318c436050ad899603040b250a98aba175281ec2db095e16043534fd38806113a7e5c5eb04b13f161cb83e09f7f01b401148078b5a201a7dac0b30401201e40386c29f4743cc0f04f8585ee3fa43604f558b6a1b0a3dac80b1fe61ed2793c2b903f93c3625385ef0d493b5e23d83b29d6b17bc3e44e91a03e1a92734c6370d8139161788dc18c661b026dfc549035924463ad87a08fd31e4c393476b8ed6200a3b4c52903191d7e400879307651c6e023818a8e0f0484316827a89c3375c0e08e5889bb147c0c644d380aa0d742a0808121920cfa24fc417006e40f419044478a3e108601e818e87ab0dfc85443ab8a3a453a1d1d11d04921d7a131c51b04c503fe07f802286cb15040cf43478c4e188411a91368267081c035813302850a6e383873e84c7150c127c6870ad1082e0149099093e111a104c41b09a5054e0368f0c80f701ec06c8f8480f7054c03d412d8a6a19fc85a407b841243a47228e9100a204b47d1802d00fe1c042e18703208e0d1c7aa807b1dae13748608f8501ca03c473483a91f7d01ee0a2807a84134534096c12d02a70d1c7aa90e903763912096c12d1cd208247e291591f7e45a40a94209a1d239141b98153a15a08240a98fc484131c143d3812d1cd201ec0248e91049e150c28e91591f7e45a41e98fb506ee1e242079101085e11c433690b682a71c042e183471eaa43a47228e9100a214d40a9412d80f601241a38f551d2243a4722812d1f8a06fc29a820908423f2c28383730cf23c441a4856084130d1c7aa90e91c8a04b47e285351d2206fc1a78f110e02170c028815382a645420c9c4f32275054e1a38f5500f6099c0a28ed6825b3a440968381032504b628e87cd049d01ee1a38f5521d2391474880511d6a00a40dd807b0e0604b48238ed702a6135c2a085351f6a3f1403987e9033b00a41b490ec82a73a448748e4500a20d1c7aa8eb5005206ec03d87010b861c0c823819f22a23e14104820b04c6054c7d1830301e23efc1b2821921da39ec793850307520e8c7348043031d054e7488f8502a63f1428e824f0a8603c42b581939b823efa0a9c3471eaa43a47228e9100a23ad401481bb00f61c042e1915104c6067c10582091f0a440c3ea87050ec21c0c83880351e4e06747d1804b0a5603c47df837102a619fc14d85610482136c1d1819282a73e140728e911d6a0d1c7aa90e91c8a06ec028802900f61c042e1915104c6067c10582091b7e39a40a980fd22c106767c2819d01e23efa0ced0e91c8a3ad401483471eaa06ec748805100f61c0c8238f8512220394734412d8e021c6c2e1870302d6446c13380f709c206747e9812c874743a47228eb500520d1c7aa81bb1d22014403d87030e1a05ac6df81db03de39a404980a70dd20e8c1d5815301f21da41ea847ca2c31db417f5001881e3f26295917a8e771cec0c04dc186ee0f4c7da4347868e3e122efc44920ad15f6295804b066d0d1e1a3824f043a153c8ad824f043a153c0d7800d035a43a4722824f1b8236f40e08f27031e06440f681e9046a0b1417d85c0868f093c10e854f1d220d1c7e29125001a01d403881ad1f6a177c2df85c10afa0bec13d82a9046a0644118820301d20f4c7df45dfa2b6093a1a3c24f0a9e3a448748e45068e3f241a7835f0bbe3ed27e4d0e91c8a01447888e691f923c9c01580809f9343a472281ef0086063c29584431f450d1e127821d0a9e37046de83471e4e06bc0d6800d0b8216fc17d84e90afa063c0c881ed21ad1d0627c84e90c4d0d1e381907121d2391401587c503b6093c10e8230849f45f4748824f1f8a0d1c793850b22ce45847348fc90a5e1d048748e4522da3c46013805100fd0d1e8748e451f921d041a38f5500aa459c8b08e691f9e3a447c2824f1f8a17248ba4347a2d63c4476b824f1f8a3f2403885c91f7e45f41a39000a2fb093c7e28fc90b923e148bac0dd1f7d45ae8b38741215b43a40008e449e23459c8748e4522c239a4013874100a602047e4824f1f8a42b438090bf0b8645d479390e91c8a014c8b38fc9049e3f1429787a91f6a3c441a3d16b1f460dd41a3516b8e06411c8b390e91c8a45847348027049e3f1428490ed218e3ad47e58559808e094c88c4347849e3f147e491030faa1c143d391670a5e1d04295804b0f1245ac2079167049e3f142ac834708e145ee0258788a2f31c048bbd0bf0f5145d61278fc50a1643a4722805322ce458473480271f9214bc3a0808122db440c3ea916b8cfe15828b3c24f1f8a43a41b98e449e23093c7e28fc921d2391403a806f1eaa3c447485161849e3f147e485c91f0a03a47df4f11841a3c428aec3750775093e1278f84a2b314741c083baa2ab012421043bb808a0eea3f4c7e91f454476124911c8acf146c3438566a26301cc37a50f58a2e430212fc54704bd3f3e29d80272261093e3a0916d1f9e3efc12790f50a3a3f241e89154a23b14540c050f59f7e39a48748e451f460f1c1b2911c9f9f43a4722915921ea3e8c28e8fcf228943d68748e4522da39a401391670e8243d412790e91c8a) (ReplayFast.packedGroup 6 0x236291803f070602328e8c13f0ca209ea46dc57711b5473e36a86b6a24718042f450a3a1463f72443c2ad057613748918886a3970ab415d85490ad2137444386112247011c12c50cb8056009c64b503980ae432c31f4f198a8616ea427c685191d1e0629183b901051d8e02b833e825b15dc869401182fe32640088d4d0cfe1e046358027038e0dcc00087032206411c83887d5025a0c2c1868d411a8a067629990b4825b19fc0ce8d410a12431c09690b51e323564694852d0a5e357429085dd02e61d8c6aa419d829e054481c819d1a16008c28581730ac214d469447818022353433f8c9902fe0afc1569123239605c40b981fb1a1634a4018850b038614d44308561109e1f443e780a5208e1e048608d4506f235028e5c0111a9a05fc89191cb0cfe053c0a8802306160c346a08d450a12052c0a48cd119de10e424f51cb807e00f401d8d411a1633440e18218a2470d9c89191caa39b0c2c186838ea3970d3c1b3836d225b35046a4912b8a460232891c03f1a813c6629886730ac1175e284850b1a82012c6854333830a07ea0cec04b0092342c01a8cd0811b0ee41994011993205fc24c814f090e0544008819d00460c2c6a0808d1a920f141d4830b1a8213ec28c8487092a35842ce86ab1ab2108c20a892e811b32640a8814f00220674011808d02fe14642eb4d2380ae2b0e0e080808baf15ac2b4830d1a8a0e1c6358057061635041a880330bad24b60dd8080833b0044046817f0a320674433c34f0ad506760ce8c6b193205c468581731a520ab415f81fb036a1264243884f10c202941c28387078a219a3c0c1731a52018c2a081711a16053c2e190bf0f520cfc677842f028609840da8f1c833b32640b88d0b006205cc69482ad057e07ec008808d02fe01e40db8055109e423c052834f10ce0fe407990bd06ee348c6a2408d829e0544895401182fe00940ce8d41011a31ac1b480110f0215242a385451a5235146ae8055110b448c31f478198d635041b485190ad615a41bd8d4500ae175e03e857386d21c0c3809047217e450431f8d590d06357214dccb707b63552008c19d1a8202346358369004a0044009817f0a3232646a490bd07520a6c2b985771d0614042ce866d0bae1a8c3008d590a261e022b9cd410606146424382bb092a35542b48d610d0e1a146ac84230bd235742898415218e17642808537125a1de42b986e48537151c442829b1a89221615f82b502a2150c2a48225019102360bf819d1a8200ec6688c99090e125420b8425110a352485e83a906c2023460948858a32123c24a83870ad6151c2a28d451aba11341a8843718311bd61ed8cb6833b05fc15f82ad009600fc0fd8d0b18d607040ce429b9a920f4c65b419d807e31ac012829b033a15242a385451a5235146ae8567886e134a14dc519064e0e041bb8d491a8a0f440418d54833b00fc63580490096342c2438495033a0ee487b8f190b46183c213419d804a35241b780010e0641c46b08567223a35620bfc8851aa232640ce8d41007e31ac0bf834f06ba0dcc37a417f807e31ac0258d0b03820a6c0bf419d9932354444280250932121c24a83130a1e0ebc1e58ac303ba342c01e804718d633442128369033a105c3c18c130e1201f402b805500a635146948cef20a60d0409f81b08deb1bd46a64ac3890e126418983cb193235441d78885055a0afc1008ac3008e44b28e4c05700f944b66688313090e12548964ac3890e126418983cb193235441d78885055a0afc1008ac318d6342c1d781c114751bd637a8d449587342c01d8cd1048e0ab415d8ac2a38f0d3c0004ac384aa2b0a896c425082e2bd2691c5412259347e69186871a3d45168a2804b007e31928a2cc6f007a343a442c2ad057e080424c814f090e05446a88c99238e342c0ee888507920f2c185802302e634a427b84ef109e06e48a28d4c910b342c0ee814f02a222141d683af1a923504185802302e613bc6948333070631ac0db884ea38f0ab415f8201110f053c0a88886a25b054406482072259221e0c7817109da008a442c14f02a2221444380228f7712cc16f87ba8ddb10dc3769126a38b02940ad51c386220c3422751c18a46148421151bf8d4246f62bd849aa37705d40b98222823b047430b8428a37312fc34c84a50ecd46de2018424a36b075c11451b386160c3c1e151b18c12186c280462789e6139c31351af87260e2c2a390569b830bc46e0479d8f3a13520f3c491091611420f1c1e7053a078a8d6c4bf0982280a8b3c69722cd46ae7f2916ca3530bf4115c649099e1b3a113c22b0566089a8d3c4cf0c9211428d2c3ff0f49459e8b386a6a33319748cc4bc397862e4c1458b7097870a441418bc2a34713ac7c751a185fa1b42394c7290d81467e2a981aca33b01b40d5421383960304109519b8b5a465a8ccc13f04f5465e17b84cd0d8546562ae8f80a32714940c74911842624441f04fcb820e3f2a8c8c4ab0d4d419e05b9066a317462c109518f8a4a06328c6c64b0d9d462e39a8758a313063429485250d75370625f8dc0a30f072c0f251859fca42da3e1c4ab0f850ece1cb83b2a307184435b5181834a3dd2318c4c50c6145fe2f587c8a2fb0bac36050b7899242da75ac8051d6945ee16a85f50d4945ae057916aa2eb074411782fd045145b626582f7216d45ae0548022a2d3)) (q (ReplayFast.packedGroup 6 0xe7c2ce8d0523621b1c2f446e98a661ea2000c53306be32548bc800085370a6c334c02719310a6e65b835f02860ad415f8223010a0f6c6aa8577194640e46ae41698a124302041c37100220afc15a91dd1a8a020c1038223034a01c46a683050022013c0a190cb00fe1c0433490bf0a660cfc0b48cb1192e33ac04980c3024a04ac42b86e282d30044027814300fe1c0485f8533067e0c14334870302d232dc64c8cef01261ba409280c281070dc4041829b1a89020e03c837101e6432c86a8011009e050c04285770f0247746a68d4100fe14243819047218216fc1cf84e70105115e32e845686e30dc40088075109e0ad403782bf044600340a180850dea316c4438d2898b70dd489548879aaa432c008804f033e1d24881807f110b35341b58d40833f14ec0cf820d196d213e15a801100de0afc03a8223009e050c04283710dea07cc6aa8d411a5232dc6a68c9906d63f3a0f9c37503e51bd62bb854d0b7d0dc615a801100de0afc03a822300e6050c0428d29196e353464c8cef1a92009c1b8913d1e22355438085770a9a170c8868d5d0b7a1b1c6b04537a0aa1a9a0f9c3b91de5050e042814303e614dc373cd3718d514de0e38d4c83e714640f981710932004400c884f0a8a14dc2bb86e71d0514de6aa8d3703e6126463580110a6e01d46a2806d0de9213e4278d3703e61264635801100e214da427c84f1a6e31ac2a48536909f14640f98499002200340c880191a6e31ac0b882bf056a0aec24a827b0e2e14dc03681ad045215dc28086050bd114de0dd8d288933010c6a841f39a6e31ac0e08d0a82ff34a468581b718d5050e0428c77028605fc69b8c6482ff050c63f8047198214640f8818d18fe14fc021817f09e2167c2d08611217a0fe42b7417f8a3207c40c68c7f0a7e010c84785690c22168c1fc90bc8287050c24c84871ae214dc63081f302fe0c3403a837706f6112c0e08d1d00860f1468441f398c214dc28c85490ad2050c341884f18fe07c4006888682ff14dc6308d891a6e35c40f9849902fe121c247849519920d3c0a18c5b21962212630c549206a087400c807123ae06b2442c051110a372262dcd71069e05fc24c848f090e125463f80470a7e00348928cc91b1237246708d7500a2105c3f7453798ce14642a485691ae20d3c0bf814318b631fc0f88047008614fc00680251a120e7c85e888706f61a0c6308ccd197e32ec6568537086e1dea630c05107b601f466b8d650e06105c84f4c5b8a3215242b4817f0286316c63080750fe6194482b4c618932123c243849518c1316e63385190a9215a46b8817f0932123c243849518de32c462d8d210a6e19b41a78549061a01d41bb90570896343c21780251e02347a637c1c1028507ce0a881f301d20e2c02283c10169319e0a1854904c206b410e81b1001a31fc427848f092a1fcc0bf8499090e31860e08cb118b70f6c688484f838234720a1c519028615242b4866d1ae20d3c69b817f091e12544278c6100e206cc89281b11916320c130853718b610bc226830d06ee112c63780251e02321c3438c8e98b7316c2a4905718e610dc8928c830a6e19b4639805d224e1e2c3d98c8f0c7a1a1c2ec8c86909f050c2a48d3702fe316c42787f3035a31cc10e83db1905213e69b81210a32050c2a48569056a0aec427827a828734dc0a1814d1a6e319a0a1cd370286319e6328c5d808e31fa0a1cd370286319429fc04b18fd050e69b8c5d0a3231bc63d8cc118ca31fc0068e7518ce053c15a82bb04f2322c0a182690a7e10bc3bd4cc19a6e0ab415d8c6504b207c426e4c7b9a6e0d3c1a88cf918e531de0428d3718ee346c6c28c7a98ef34dc69981790a4a31fc0f88047001a0094025818d206a31dc06e8cc1228a316c62e8c8318f6142433f8367093e10bc1ed905318e533066608051038e35b466d836900fa1c243c18e7b073e168c15682bb04b21aac0e38db298ef34cc006903502fe31da699cd3318f606f46334c7798ee369c6cc81c71b29369e0e38daa9b330f5c660c1c7198131de63b8c5b07ae320a684c1f10a4a472c2d14c659a1231940da8c668e3f1bc438f4d09838206ec6844d1b838e346a699c1c7037634ca6c2c1c3038e319268dcc7b0382346a6b8c549211d354629281f9031d34de07580df010e004267cc5192285331615684870b46168429086b69947152c2df4c7f83e2464a3f7c6770dd90eae2a383aa810b354404280f11b31112e0a7815102e601d40114085810a328c0728d508003071c00040859aa2021406c8cc482ff086c8f14085813a021463f83d31b0a01a4075817e810b0274042844b002201d43f7444b8896021410e91330fdf0f4c6c240859a6e06ec042444b87ae36da042c36f1e22434469b83d71b6e021467c83e50932121c04e83c9056a0aec1e98d850a9a099c3f78da704ee0eac52f83a91ae1021669b802700a247a41b78f110e061c0482383d31b0a112c2e1915104c20212225c4d70a6a14fc6d38dbd068a0ddc8498d70810b01440a783d31b0a01cc0a1844b010a01ea8f4c1bb1a6d479e1a7807ca3cb13340b151e382a201b406451e1895e0b6c35351df9a920f446a251dd9a9a0d7c6a2513380ea44ca8edc4af0d4d47663a88770a023404408751d78aee0ad415d85191d06434c322827aa3ab192422647f186ba1fc28e9c43909a5) (ReplayFast.packedGroup 6 0x3f8286ac61721a3046c12d50cba2521a4a85ec5b92129347e2dc85b71a3d42e636a864b0c561ada7f8c4c71fe142be803909ca13f187464750939aea1db2844caa5032e2da2833c1e707913d562648f54a0ab1fcc2295053827a0d0c2295039824209da383c70d0e0e0582812c48109220f2a808c17904b53f3e0bb8d229e470bac7914fcba32e419c8f24fbf8d4e40a41b84f859fe6402425783710d4e02742c0910e9e4f0b740c3861504ad3c8e37387fa9e3f0b3c6d34f119b663ff274cc14b04b53a0e0c3861504b539ee7f781609ceb053c11b8ffe9cd312bc16d815920521f226e4c7510e4d36de6e48db71545372614a828917a506be03881ae9b7b188412c4db7851629826d9d00b05fd369e7f691609b33096c6cac88708513626090814c9b0b0b9c17489c89aeb3fb478d4d6da2fe1a4a6b2c4e722b5330666082b90e05330666082009ac308d43814d5d851627b2688c2b905560afc6884d5985720aac12b4d558222008a6a8c39107720e3a6a6c4a70d51348611c85e88e3f159469042098e3e08226a4c25704b23516023818e9a83236417282fe9a6f162457b4d338472181484d4d298d4e32d665a88048f0b19243c24d23846e008a43cc8d9051221e2690c6150d1d347e16e8fff202e08e42804c9989620c9464c84229a3b3c6c179918a9a373fb40b14d1785b212ac2c686a710061bf43c04ce18cb63382688d0171d320b12687c2e905ca27b2684c04321fd34160e4820299fb08e41624045808a0cda677c067035533ae2dc850099c319542804cdb8b52174a66bc405084533460ea857e999b1f24662c1070bd610a2660c09d06e132fe263816299770ba40b14cb78b6e15fa65ac6ff05fd32c60219088995b04ac651c4c702c1326624883c2992f161c8c84c95823610a2647c3250851322e2808c87034e09e2643c6450c9e1402403c2f5100d1d1e34c874684170d4c10540d18a820342641c055125931ee1ae8d2292370d9c48d4c7785ea3d52639c2fb233131be2668f84879b0dcc1e64c6b80c2439a633c03721d91bae18486ea88030c242004c6585ae1e02386c4cd0e191ba617886e88a2f0b7c28b437185b60dc21b2c06306c93186253917a98b70da48a04209806e08222efc54d0bbd112e186844a910f012c8574265870a09921a5c07506951ff602587fc910b45b442bd0971fb9213e266870d02c218b409084508f8b12843d5c3f509a91e0625691c4863f3bcc18f81fa8e1b0bdc360470385b612bc8048ff302b23f2c3e446f585be046c30e82588dd3131473446e7899a3fb47f2816104d61b02334c617084d1906049802f2021175e17890248ae7425c36045718c2e44da28bc6110d690266112822901323efa21fc2dd1e4e095a1dec2cf1e190dc6257815a86c7192434643598b361ae2190c6470c810aee01e8c7e85370edc1df849a84331484096420b805a142429980810ff21c0c3809047217e0c8422e876283f300ac28587f88343010489c9152833f0e1479140d18f52447c88d40b58a9a16ea042c2670341020e30786b680030004373404f8072145c85c402580324372000c0830002050c04280d11a8a067c1058d49004a0a6c6aa80b5002207e402740b5810a000428c80b5010603446a2819f02860c7c10c8d408537082c06891de804b009c0128c98809f015c03f870107a642fc65b806b009d02d61058d49010a020c0688d45033e000403c8143071602d464c802707a240e46aa8d5d03f3150c3d58d60816b021404180d11a8a067c02b80010a32050c0a88025078202d40ed81f91a1601fc81c87031aba41c42a290b90a2a39cc6ac420b810a020c0688d45033e000428c8143041635040168d4500ae01fc81c8573227e357210cc02d00ae01fc81c85730ae23572105c3812255067e1a7835506b244b2068c083010a03441b783691a92316c6a040d181a201bc65b82b5061a020c22582bf044634a402a80010a8e050c042819f19323f3c105419f81a20ad4186808308960afc03782231a5201540008547010a050c01280810e02170c0cf820b9a2e3552068c30d0106112c69480550002050c042814f02a20044011802521be05c46a08d0b0a2e0da40408703208e41c487a90b9073e0342041c00d002201146a08369001a00440208cd10086342c0228d4102860862000c0850002020c1a7831f1109020e6a680010106011402081431a8233440668cb700a2082a041c00105360d8c041830d0896050c1b880850e06411c15d436381060c34225829b0002050c0a880b503b60d8c3e2873f22060dc603f805500a2033465a4363810a054405a81f91a150a6e00080250109020e0008085010615dc0a1808502a2351402b802500fe1c0c881904720e21f5414d82bb016a011402085d71a8233448778321041219b42078d591e3e331215dc39f077a0f046a483631a810a6e0a1808503b607e43e28d0a804b054401240d183b602d2012c02501a1020e0008d451aaa0f6c0418cb681a300b40158d411a160f040fc80b4810703448ef4001802200040368d2900020dc4334801100d6050c6a291d319dd013e677843f1ab900061b88d450106004402781431a9a0d7c14d80710002009c03f87030e021c3485f8cb7002201c40428525002e003400c82bb092a024c1ed86e919fa15dc2a790d30b7606440c781db014e)))) (q (q (q (ReplayFast.packedGroup 6 0x348e80b8d2305894b1e26084d4a58b28cc2338a20996b0b3c65a90f4a587130417492c189aa41740b152b9a5722fe42328be2a57f0a5414489ee9317262c14489bca57b26444ff828d13c94aee4d3828b13694ae6234846717b94ade230845917f14ad64ff92b388c227ea958ca0f08ce28526ded20d1b793f2e7f28fed03a208bc17c8fcaa55f409c8678cac802b0054006811ea48b180c92252ad98ca402e805920e9b9312cc6e45125814a162c8928c64a5570bac1748a30848702942c58242a43f487c40652a982f63a52945c4b321561ada8edc2db20123fcc1b891db013a4a2a80fd01f0d4d4a0e0bd8b82a48f04ec0d2827ca0671464290868a8bc34a0c2f04ba18a3240ca2f9cba10be62ea25d0c5f11741417e038905e94c3491c5308a53050629c293dd27b17514a9e26786d09cff0a3c1498c069bb7376c0e38e7ea54b165c30686b4a547133c8d052a18966108a94fc3151f414a7630b9170a53706fc79f4d899b12058210ac2f904291da63b4918f0b4e1ff438d9236974317bc5d05299963e0a0c5955297859e1a9a2f1c5510bc54a5617782f717ad0a960e582d1054934de69b8c3d0b162c4269bc5871a6d0d6617083588bc31784675529385c2180435b4ffda4921cba126c24d1ff94a460fd8577251f14942ce51178c92445a946c64b0da517ce2f98c48a51716040ff5289820e10aa943c65d222d49ae2f3840b047d17fe2ff86b497a72f4c5c1926b16ed2f4e943926b17a54a1e6038287176d4a1611e8278a27b0be489e528389fe008411f52819fda3f947e5527f859a0bfa93ec60f1dc1498e7fe87c9020e498a93dc28317a949e6813902918c149de924880aa4eb19443485273a4921dba938c5c11f15020e2598082a4df16ac2d78b6aa4db08ec13d526b85060a2c5d34bd385222f4a3ffc35d0a821ffa877c4b521dd49a62638c50a4cf183c34650ef8b2a18343594f0585f643ba35cc4b50d721adc2c785951e0949962a38500a30f0aa413d4dc98c1e1aca3c0cfe116d5090e8c38dc90f01077e12181dea4c717ac7fc52618e5e3c6a924c2db249135b67f98d6ca4bf101c202823ea4bb0694111426f84de088a92dc23b0589496628f81908a23180c28842159fda3f9438382b91f95084610a82a1042118c6806901f0c61495e328813f085a44cc2295255865a48da929c51f03fd49462c083c69cff070473f524fa45212448585185a30a1fea926c6130c0633aa126c24d0f91409e16984a9021a0562722c2db095e40247f98e449f970bdc7e54cad85de32b2722c371204e1a9a3dac4af0f6a3912335c5450cd5492e02590cca49340247f98ffd04961f22923d24716ee0a3c5db5247850a0a245c152458c2614028ebc09d095e0b6c8eb83708bff08040fe8043223117ee188830b08450106021804104a913662ff84d90bf5490e17590b6a4830b2c0f04ceb8b6e33aa6a4c2df1a921aea91fc259008e095a91ec4cd05ee058291dc2df0c3a12cc35d523985ee1b9a8f2c2f723c948de25883cb092210aa91acfe51c8948ce28d862109e615a2918c7df0e6545ee28c917aa45f45ec916c51f0a36096a333c5a9016e089a27cc4f909e2199a915c40324530c9482c52278a42167a912d1a10d9a133c911c5530ccd48860ba817304491b067f386c0a43f1f7c2e74fe9a32e0bdc2668fe8a43b14942cf4e578d42395a90dc40309620c9421152198a3215a490bc4f10b3d48569098071044533f634f8cfca42708a4111854f0361473e16f8611239d332e2588ccaa423155c2ea520f85960bfa498c931126a008a383c4cd05ee3fb47f28706a31b0bec8c6520d84aa14a412c520b839647fa354c4ab0b0e1aa26a4c2570a4a3522904cdc903c911de23b86a6a40f0bac17f4f5585ea3d52902c1cb03bd480e325827aa40312c41e1447788ee1b0a331c5510cc547fe2d78d1ca3fb35d43914c73846a31ca8fdc1c31e6d475e39591d69c0b37ac0e18e04a3f311fc21251f78926121421251258e4e1d440f150e98a8644920dcc1b91dea43a470b41b9837206fc0e28edaa30304ec8c051f59c3e3cfc0db8efe837337b40dc8dfca3e713d427d85baa3e3153c2de51efa3de1cac402917ea3df041c8f6c2db1ff9181620486430c0a34828f5c14908a547a60a38258a3c71e1426786e1234143e617b84cd21f2465a8c9cfed232546161789184a27b0bdc89e51df85e242da7c2c2db1f09477611a8276a29f02748a74fbf85b612bc7df51d7900a1aa28e9c72f02c1472e63691c5838e353a8cccd2b037631b28c9c4af05b60b7439187fb1ffa0dc48bf86a7020e027412c858105720802892c5450da5383e15c81fa9bbb44947074ddb9bb6070c6ee51919b6a070c693518b838e324a8bdc569218a151436651798a8a198a75ac2db1ffa1cac75a46e9898e0bdc374812b21f1456e64981bb1a7d454e083814ca2a3383c0e08eeca29f1bf41b85145846a192c13c5143816e3faa89ec1d1044640bc05b85a9227a47928a0c067036144fe1a78560a27b3f9c8cb4d1f85fa347a89cc4190d4944de2628c76a25b12ac1d686a6a257467c78181ab00e2114a892cdfb0372390286fc2351e4e1f5c34f90dea23f12c48a7510d89623fe2844d08917a943d616786a4a1df197436950ed8c5a1c32873c47702b1437e11a87d705f21a8464550dd859a) (ReplayFast.packedGroup 6 0x10541a8818308be387c237873c8de303a418a81a10a3a147c28186830d0a19b437880eb0e520a3c1448ac08e5311943944ac197523c9c5ea44d98a3e1a0c74c41838072060a237c7a70fce11bc26c842f07aa3ee2394d31b06d237ec7278039051e136486c81828de303c43788b0308ca2c42378cb1107ee4c5c86a8ac881d30c540d0851d0a32147c34186850e522b040be8ac50b16077437883f7038203a407780e11cc503a671e80e91bb12b1607580f11c760fdc1f986f198924c7c61e417d8342147428c851f0a061a0c342866d02fa3d9c9908351036a38647b68f3926260f520bec17d02f6162c0ee8b71158a1bc41b08f688de33ddc3788f6296e307047088e1b0de30c8c37884d8958b2b140718e5c958b0c8c3bf87e709b2038c72f4ac19dfe3c241b0836900ca03bc6fd47298a3a147c34186850e52297678484151e5d1ca628e851f0d061a140e0872901d63e3c20a8f688e534c6c20a8e4e8def384420a8e1a862b068428e85190a3e159434285171b92488487786f70e522974232828f173602941f983150b1639847cd80e91ecd29761478b99014a0fcc2c58e6b1f8203a47c347298e520a3c5624729851e119456346f78dee2b742328ae08def1bdc5bf8be902f6449237bc6f70b162df45f6817b07ee0fec03246f78dee0c542328bec8def3c1c23292828343146428f85650d0a1ca437b8be514d2145c6e4922121de2dec5ee8ad917b604340bd80a50b163a740d08e588def1ca428e85190aca1a0c34286f71506372491090ef14f628e45b88a788def1a1434185650a3e146428e8729051e2b0428b8a830512297431686510c961bda560cb951b9248848778b8d15822e2c5b8c58b261d1bde28b825b184a30c408390d5098a0b3460f917d09521bdc4054a5d978a145c5b847298a3a146428f85650d061a1460d8fd10e522974526828916e1297639486850d06159428f85190a3a306c7e8828f05062972394c64b0ca21a1434185650a3e146428e8c1b1fa218b499f8b970e522e3a99fc5650c96194434286830a3e146428e8c1b1fa218b499f828f15094cfe175933f08524d0299fc107267d4d063948c19094e17d465a533f85d63c427e8cb7b267e192c5f3902b0b563cb41248fd0a67f29a45bd82851761306e60d8d5921aa2f7498785870b122f6c56c82dd0166080a60dc25b020e435460d82e51e230b3c788533d9b663f6260dd33d18353c9e11a8f26a67b128c7ec933ba0124ce63df8fdc98372f0460d8235261e3c9c2c48aec8e530bac2628729240d4cde80491ec8f3b1e747ec53358a3a147c7848f1306d20f546fd53339c46380c1a8834b1c554cc60da8e02a65f38441a88e12a12f130426a90970e194c6e98d8e28a6574cac996c1b51bf54cae8a88e2906960d4471b53298922120c2114e3b80ca070471d530fa61e3f32993c14b08514c969928df5036a381a992c1c103763b92990c1c11ded3d7e01c81b526423d7c39f8415264741cc1915321830606d41248f5e9e9b3c4c0da8f4c8ae712fc2b9531f8962108c248920101d20f2a98ec4b10845430e01c84150492430a98dc1c11e114c660328fa11f864c5c01c84152187430c191531780ca09247e14f579e5206d47ab531586964c4e32887f29a33105468c531181e203941e3503fa07e0c8a987c4151f494c3686c84d89e273c4c1a88f08a4a31efc8048ff306e2478404e9250a61708d48b84ffb859e16247fd920ea613184479a530785fa1b32982c563071115fe2c7857ea607165430c86ba90231a640e5881118ed4b7e06091fe9ecb0b4c0ac406d80da422a1afcf6506d60d7c7b0509f8236427a105c057041507e60e281f898f700ac63d52a5859a4b7a910c2e1254932de0ec8cb68bbf01cc2ef5167857e00042c082ad0401213e17b884e8133488404c4f01859e459a742c66f1e0114de2518536823b194422640ff8c2e17ec08e8e8501fe10a2980c2d702b5457e09f915e9b2b046c30b8d9521a94b7e16b92dea5ff4bfc6128459183d4bfe22f84651885247697e891d08b22462771c1851dc54bf622f846512853a6e0b98e9aa5f73194565440b8222102a97cce1103763cc297bc4bf098212ec51552f59cda1352979c5550a014bc65fd845918050f064fd845913f101161e080449ecb3d941aa8f6aa5df4bbc53d845914f94bbe232845f15254bb616690a6a5d7385c70883531c254ba62488483084d3de616b81589e6b0b7c35d45738ae6135270ac4bf22f919c670a8f351ef219c47bb52e785620a9c12b52e5897e0bac85352e385d61d1a970c4a309422a3a96fc2db15c904562038114a5bb0b340ad5207859e481a882c5250b49102e2059104a5b7146c28f8256a5b314743c44fef9fde483a96bc2eb1969286e96b846108ce286a96bca1f08b2289a96ac2df23621aea3fcc67b0ff108de5ef8469180102c60588022822b08dc08a44218a4a1082882c23722094b4e17482fea5a32fbc6328ae2a59f2eec6568c02a59b40246324d558a460cc2022c523008900ee01d8d54a57b4af495fd2bf133a0a2c4c74ee3822e0132736d05d02c1381634e82351cd937ce6f981c7037a38126f9cdf3036a07047024df39dc606ec6f952cb85720aac12e52b7a56e3cdc0e38dfca56f06ec0de8e1697eb4adc600846717e901ae035806d23b94b2659a8cad1641)) (q (ReplayFast.packedGroup 6 0x431c6338dc70ab2338a4acc69b0d3a24fc4c489590b0e35cc20b841519be15646dd40d781b603c428f87cd01ad298e0768a631833307c6364a63974a298c6404ba5888e038e16082af01c5298e28f8339091a12142498c710a1e298c6448ba50ad21514211844d191a19be20a866f086e31025d2cba51cba32325d2cc8918e2147c19c803b0d421a7c2468485092605c43168423089a105421b8c191286158c2804a6398e2147c01d869f0d36156462f91f70c4219b43418c8d086e127a0d0c6a10d36167202dc497090a307c0d083ca8077016c01d834f14c63f2460d43c3892e12141e284990785298e5d28a63008e046c92c4ba594c60d3c2b7805b007619a49258c1a8cd31214249866894c7298c02d803b18fa0d746c14a6380b600ec1b9835b18e9038e07180ef04010aee1068ef281af355c1ed8cb880b703b41a7803b090a124c02d924b1f9215c42b780d71b020d6c6cb40d786da0d5c6c1405b80b60d841a88d8080b7359c1ab8d6a80770d3c24b84850076298c02d8f0701ae0aec07780e107923bcc5d240d7869e298c02d803d00d20c34160849702e23c2407180d70136008c789840b20053c4e16082af0316064429282009e130d3c01d8a6300b63c1c1b68d4a9e0f3b546b78ef31a9e03bc1064d1f9daa353a106c497090a14fc10683c894c70dcc76a803b1ade12341868171090a1a8424b82c30a56178c6d88e9d1a6a492c1208e28877735cc0f9cc1f1a8503d61348a6280b700ec638834f1daa31f41b68c79158a153464288870a563b5463e82c1055e07cc1dd8d1f040100ee1b38ed5069e0da463e806920d63b541b48c7d00d200f418681711d3a064469a803b06c2365a01dc16b04820c0c160849701ae038c6618ca10136016c011803b01ea337420b86409dab05c428f8e5a841317641044ec98a4a354a74ec6a10d3e0c349794e998b92355a747c5850635198e34f869d0cc53a1e33c90b49cc719e46bc47ffa06e1ce2099c3db1986337401481330ffd033e21784d307b6009c66180cf19412f0e5e18bb116f60a1c5f14e5f8d361a7436b4e5d8d0a324a72dc6a10d3e0c349324e19958a14ac18586a1092e0b0c246848502e2178c2a68e191b96171403d4e19958a153470c8db91a76141402a83730db1386629583130b8a172470c8d9b0b6245743a48ca52206009c1b98c829cb316ac5a54e4f8d3a47ca71dd1770f9d38de1d790c09c5319dc3884e199a6234b469781f31a71307e350869b183d380e3508dd98d3a02d268fc6a10d3617146408c1f83e24872221c36b08850d566bf83551925306e60d8c7106ba359a60dc35106d231d25d2c36706da35aa5ccc6751ba92dc60a48cf695ab34c40318d80959315346ab4ac58d421a7c0b8830b0a561402560c50d082a0e9c18d4a5d8a6614d469748678a12141c6bc47978f2e1cac63247e787ea161c29b475d882a144c2fe473d886e14f431e47398a6a1582394c68321d50826125820884df0ae413746f78b5a1d1a378c2e90982429a2fcc0c1241514ee16c85890a6d140e34e8d1e89bf130425192c089b3130429b44718ede40247f9887b0f9111be3ae8f1c887f10fc1ae836f1f6110fe71e83571c6d0c8e8a881bb2659060e0c18fb106c23e5a18ac05f0a8a219a0c1c33906ae060a12fc1b51e7d08360f78886840f10e423841a183de34220c0c54121b5017e0c0805f009e068428e8685040e03bc0c1420786c20d5c7cb41839f420d447d8405f8342147428c86850302017c7d283511f6d017e0c0805f0342147428f85030d061a143368f131ed20d4401c8fb9223a060c20a873f0b0e4c8a0c0c545009e159468a417d840e0d92027c05f0342147428c851f0aca140c34186850cda013c0be81811c9e37ec0c1c039082a0924986911c83031a1434185030aca147c28e81a100be14640278e2902fb0d741b48f091f5619b4015824903020e8c39c873d04c2170c3f385f909be3e5c1a287f31e8e446c76a40e9a1b20602027c04f1c8e0da47d2404f8cda013c1ae83691f2e3eac784834500563b541d1826104ce1fcc7a3404f8b12161c6fd8e4f1c5210540278039207d017e0d0851d0a3e15942a2868500be4c6c1b48351265637ec32881b522a238dc03a81b080bf147428f85450d0a017c78481b51ed23d1c78a827f22823a3c7d4865107aa0f6c7cb405f81d205f42c485870342147428f85650a061a0c2a2868506c20d4498c81830ca245047a68f5f1dda0d1403480e304be1fd452e8e5b1d0e3b2402f8f2d0066099c106853b0646404c0d1418386a2140c1ea933521863ee20bec1a10a3a146428f85450d0a3e947ab835100ce06c47db865107a903a60be80f1030603a418a81a10a3a147c2b2843f07ee302221fc065038206d471193331c060d4432887f31c55060e18a80e903421474341932709b22fec5c3845b050a300c3288bba82fb03a418a81a10a3a146428f8683030605f4572843f170e0a145dd86511806116c5fd93271bda092470d417d8a3e14740d0831501d2060c0be84d9170e05ec1428eef17760d4432883d51de105f628e851f0d0637b437b817c830707041b48eee81d30c540d0851f01d2060c147828915922b5486a86511606116c58541838a321bc4341851f087e03a418a81a10a3a140c342866d051e0a245bc8651174a3bfc7c78f690382) (ReplayFast.packedGroup 6 0x411c2c185010fa21b942a5819d0c5e3682103c0d11a9504d606883c30d421a6c09a928f1b3504d606b810701a20ce401d86a10d3e05c48fb82070a52135c20b8a7b10de04d2103c0d7020e47dc06883390076081c2ab8389082e29ea103c0d7020e47dc06883c3067200ec103849f083629ec1c483170635081e1d48a870836082c6d740d7890a124c06b85590846081a24fcdbb093232a221aca8f10d22a1c28085ef0ac62a321ddc41514f5081e10380d701a20f0c18b8d9b0ab2367c34d841506cb2a5c2c38a86863300cc71b43178d421a6c947420781ae081c1d383a906320c5a18dc51f0636329218cc0470a3e0c6424c831b9962354a18ccca518fe326a18bc3a9074e156401d831b14f60c5c18c814b06ca32a46508c590cf6015c883819c86cb156424c8da91b761fe4640431b81a20ce41c4420781a20f0c1038a86841721a4350869f056e0af40b8851f0a0215242a282791a7a373c1348a5e840f03441e18869007629e419c86a10d3e123424981710712147c28085630a8a2a34226845d1511035e068833900760abc34d82bd02e247dc06b85290a3e483467283891881035e19c86a10d3e123424980d7089a339c21b867710e229f454e8135a60a140206bccd90d421a741e8903119c5034601d8135040e14cc10585290ab2135c33680d10a121ac406b8ce70d0233a206bc3390d421a7c246869d092618b421b8a63089a21c45508ccf21a616ac67140d1841614a434f8559040e14cc09a833900761a84246849302e2335406b844f19e6018421c87a901a221c43c58d2d0a0243f42a9912f04d635ea06bc20b0a5215640b8803b01ae04d466a814906720e3c638805721321c0485f83650c7e35ea105c2070a6604d406b833900761a7c242869b0d3a124c0b8842310ce082c7318d790ac21f3c3e990bf0ec21ea4679831b083233540a3838f18e2310431f8763048235ec2178365052e139c83a431b9af2124c242842300760abc15e8a7b071e051c1dd8cd48417081c09a820b0a6600ec18d8415082e3224672867f028e42d471d8d008637081c4338493090a108c299813501ae0ce401d82af0d360af453d886b152e0e3c01e831b028e09640c88a4f0a4a10d47b98ce4886b14cc18287d90cf217b43e887cf0d621b948238e8f19bd0c6e34e8a990d362a5c29983390d2a1234249844f152610dc21c84350862340448a87d1208e0c6c25583970ece202c80d4207826a035c19c803b091a12142498d6f040e108c6d7841514f60e3c24f8147089e33dc21c8a92893f36bc15782bd19ba0eee12c824b149d081e06b8d6f026a0ce401d855909ae47dc66e841714f6127c1c7413581ae00ec09a83bb1ade31f402b8575040e156466e8417029a1bb46d881bb036634d2103c57501ae0eec6b7813518fa00b401d8daf082a316c3bc877f0f0642fc3d387090c7e081c6d88cf70366320c69a457581ae0eec33684d70cfa36ba26bc52918350eee29980d7067204d41c7803b092e12140e381bd0cfe472c6388c6912b2307c1dd85290ab232c48fb8c5f0796316420b83af18250eee6388339071e12142498423191210548308c1d18c606cc347413581ae00ec09a85290ab2306c24f83bb09ae06f46678cd3183e09fc66f85c519c50eee01d80d7026a15642948c1b093e0eec0de8d2d1a8609fc2e28d7689af00ec06b803d026a15642948c1b2232090424f866d0a661ddc3bc90bf0f52105c00384d701de357a26bc1bd10c61a0469f449f8cda35bc66e8417029233dc21c906109ae127a003c437000e1fba09ac0d7007604d46b78daf16e219f42898439093e052c66e4135826a06f469e8d5b183e09fc6dd85c51b8d04d609a8575007614cc33c81bd1a5a10548304575826a05240de8cec840b10dc83786ec826b124c2428423026a035c34782050cde357a102c0d70d1e123419c8493089a19e42428423183e09fc2ba85c51b9635dc21b87ca826b14cc01d8553036604d43d48cf104fe081467f83db195d04d62a9914104c2124c19c848d0366113c316867907ca00ec34d869d0f0e1e2c82390fd0f4e218c0308c430776105486380030269310e33c85330b8a418420a8d7704fe350a431c1b310c633c42e2827f19fd04d621c8c4508d6310c09a84a3212d218e6788c1f19f50d962e186a10d3e1a744318a850a02154c2a58d2d1aee16d41b24c41950629ec2fa8a4c986f1a6c34e86dc983309e40dd90ba94c7018c36c49898d421a744b5c21d23e1256660c8c8082d7071c64040ff9b52307c6a740d78a3e298c06b83f9034205ac2b181710d3e1a8428f8501003e0094242801324b203fc34e85bb12d6262461b85ab12b130de34d8d771b721054497858712a926264c486850d06374a4c4cdcf0d0e37524b5c339091a1a74249862d086e11344c485ab12d505ae06b851f183615a434e869b0dae0fe40d085450aea05ac6b1466f89261214211848d067218b42268d430cde356a3e5c415188115d624984850846123419c844d1b7635cc337807a82d7124c242851f1836108c5318c1f218a15a42a289890a5a44d402d83050aea30dc6bc8d2d1af614340b5863f0bb21f2a61bcc3718cd16c60dd85b0986f1a6c34e84150b5630dc2c38c4c98cf1a6c34e86d71ba5306e34f869b0ab247dc3104989807635dc6dc8dcb005a143c31f8787208e))) (q (q (ReplayFast.packedGroup 6 0x16e0de9146806f009456285cb006e016a068cd57016b0f446a3405b8b8e353c2a18d56806f01e41f280252496090456282bb0b8e016c1c8854d006d016e2a185450a92372c7148d3a8087172c6da40378b96171c6d64025825e010c76a803700f200941f2839320c5010e021812f1daa00dc012803b00b635bc69a802d0a1e0e9c02a90c10f061c24496405b816a010e0978ed5061a00dc01d86a10d3e05c40218d731b5200b402d8db90a9a14042948dbb01a234e429a81bf00aa01fc88187d512290346021812f00b636e403a90351aa5016e021812f1daa03446d44043808600941f283c30932054c09a81f2808700dc03c812f1daa00941f28393025e3b5401b802507ca0f0c01d8a790086054c6d481bf20c634e2021c12f1daa00dc0b88d4f1aa606fc2928e9d1a5500de01b80431daa016a021c0370086016e63a80eb006e351a021c04300b6034406b86a11bb236e206bc30d004a0f941e186a10d3e05c4292815315921402068c5c90049016e021802507ca0f0c6d481531a9d010e186802500761a8434f81710086016c05a8d6f1b5a153428085291b5e2b043bf87190292052c67b8cdd0496459205ac5cb0049016e01285cb18f9010e2e38025806e010c0688581016a009402d80ed18f9016e76a8ba518e9009605a8043006e035c6c18037056e0af40b480250a8a15242b18d8f1a5e09e433b81bb01e9009601b851f01a21a8434f81710a0200946a3851f006e359c02d8cb110d20ebc64e402582e21a7c350851f0a02004c87f8021003e009401b81bb1a8e34bc1178e9a82d300ec84880ff856e0af42a285491b1e306469740d7816a3b5434d869d0dba36d205ac03701ae02d46b38e031aed02d606b804301fe02d4097c037186e364a05ac6a10d3a03b405a8c8481ff035c021803701fe362c01680d10a0a00dc01d86a10d3a351c4c48d2f14ba015436c8d8f0a9645bc2de40ff81ae380c34d869d0dba373206bc0430b8a034601b80d11b0e307c6a340d19daa03fc350869d016a034460f8d731b7214bc0778c81005a035c6b9803b025e36ec2ac84d719be19b4358412fa18e40dc74340d7983e03bc0b540d182e2034406b8ec91d39035e69581bf01da2562068cd4301a21424186803b0d42125c161848d090a05c46ab8d530a5e14942b085e30ce6357a068c03b0fa2411c6a98499193600cc0b4839f062d010e1e18043043e366a021c0371b023b546cb820b006e360476a8d9701a2367c33c80431ad6142401d86a10d3a153409785bd1a9607bc10e8c9f1a621ffc18c40d1806e360476a8d97061a35ac35084970d3e0b0c246848502e214a42ac8e9d0bc6140466c852d1b4234c40de86750d61010e6b580371b023b546cb83c30d36010c64f80d71b360ebc0688d9f03422a3c2c48a3a825f071c0de8d4b18f209fc69840d78d421a6c88240d19ad60ebc06885eb1ad6121434d84930846105461a40d19ad60ebc2f584850926108c20a858915e9010e01b8d811daa365c021818f0a5212646cd83c301a2367c6b584850d36124c2118415150e28f42c68a9681a3071c63c80e11a9500de06883c3006e04bc06b82071b2d087e0a98d4a841717146ce42078d421a746a581531b3617146ce896b037a34c20d0c529031e00f40e38c7881af03441e1851f0342147c09780d701a20ce401d86a10d3e05c46cd82070a0215142a48da115aa082c64f8d0903de352a105c50f06321de485f9126840f04bc0688d9b0416367406b851f07861a741038cb1193e0ebc2d5893e840f04bc103420b8d42150c34e85ba825f1a8434e812f1e3204bc1058d4f0d3a0c6c10f85c086370f4c661420b825e082c4c480d107860c5c01b85cb1a7206fc64080d507a6331a105c0d107860c5c2e58d52833b0f4c65c412f87a2034406b83c3033a36b46ab851f062e36e41d3850f007632c4653803306321de43be8783217e1c3c384812f23923212097c51f1962329c24b848d090a124c22381db025e332404980a6825f00f492c803b055e1a7415e8f151a7615040318181085e449c6358dcb19fe04bc8f4419d87a203441e183170b9636e209ac3a91935035e06883c30d421a6c09a8d6f0a3e035c09a8d6f01a235ac350869d0b8e3c646bb41538d421a6c29281f10b4904d60688d6b006e0f441e98d77197a054c0de8d2c81af16746b9403781a200dc1e186a10d36035c6b985250b4a07c46a140d781a200dc6b580d70b9635ba06bc51f01a200dc6b586a10d3e05c42e38d770a86393c280403781a20f0c182803b0d421a7c34d869d02e2035c01b81350a1e067428f820b074e29e4547886910ca2a4486085010ef214b42b185430a8a2a342e385831b9618bc372420b833a147c09a80d7020e03441e1803b02e2082c8fb869f0d361884314866d0d0609046d08417000d082e08386a10d3e121434d84930856367c1dd841b086a161c54b419d826a035c08380d10786121434d8493033a14a4215820b0b96367c20d83648417365c6d783a708362a1a0cec1350a1e035c01b80d107860c1401d86a10d3e1a6c34e8171033a365c1d38a8f10d2219454890c10b0614043bc85c70a5a170c6d686e521a6152c69a8db10c6a3c720cec1350b9614cc09a850f01a20f0c182803b0d421a7c34d869d02e2081c6588c9f0b8a0ebc18c8d9d151e21a44328a910ef2) (ReplayFast.packedGroup 6 0x12bc18780f906161efc0be836481f303e40f780ff095e0c2c09981a10f7e3f6c1054133860204cc0f7821f12910c0607c83f901fd04ce0f784af026612f426a87bf057740247f991ed08321f2210fc31b125d03e615d81ef01fe0c3418583111f423e4407c83890d0a3e7c21b895d089a133c4be91f30b563e7207cc1ef061612bc10f80f9097a494426a421f83de12bc185821e81f30c340f7830b1f2235a46b584af0d461a5c18084b7200e12e426a87bd0f7e40247f991ed06e21f248f0802f0a1a0c5c0508585074a1e9407c85db0862104c3758401102a139419e86f2862f1f248f68419125d0aee0f784af02660d7c0f781330576027418c831706160b6c25784bd09aa1efc7f991e11e1a16041e38365834224ba18bc4af061624e418b83c6863307bc18d8132857707bc09980ff06320d9404e83f9063607bc15d436583de04cc257835f86e24024106431b85b612bc3f38c970b0e11ec3b5431983de12bc18bc58123c2200c3cf8fda85770aec25786a3061612dc18781a10f7d0c3e26a84c1105d0aee187830b079624e415d81071d6a47b4497872b100a1f242f585fa85770c2c1888467084a24ba10fc1a1041b1efc7ed413383de03fc186830b0266082e16d84af00420064009801f07f2453449841ef83de03fa103c949025e24d20f9c94308c2253a0f7c3e502d106868048ff3199a47b20b4c30b061a04ce048838a81ff2484257813301fe1354260882c81ff03fc3df413392420c3418883e50342202c39783e7122604bc0b48133123211fc233844d124a1924416884f125506861f282db061640247f9837123c202748968581078e244a0b5c16b0845067681491e082fb40247f991ed08361f220b5d1ef084905a6187830b23660f142c08153813a3efa09ac415082e39a2097c30f06160c440974133861e0c2c188891d025f12c42119201078a17ac2c091d681ff3fcc804830b0f9247b42f58107083210a448c40e9861a0c2c071c36f06ba3e4206bc515007203a43ae40d180a600ac56140cf880647e47e940b586be4baa03fc61d2615016e16c858909461a9a021c55f0ab6267201dc67b074500de01b8aa30abe309a01bc55d0ab629fa012c025006e016c01d840f008500ee02d8037004a2b1401d807f1b2e3b542a28549016901fe02d8037004a2b1401d807f1b3a15342a7854b016b360456a87ef1b4101fe01b805b1a9600dc02d80250a7e17146cd405b804a492c295869f0d36016c2ac80b50cda18840678e5f00fe032a067c025070202d43368e5f019502d601280d106ea034406b80cf004a492c02d8559006e2b1401d80b504820abc34d869d057a103c30b832501c62a8c5558aa925c212fc26a87030f7d038e0e381bd18be31d463480070aa63232068c0d7019e016c012924b00763f2430b8a811cbe462a067c025110e0344012924b04822b14295830b00761a8424b82c3091a12140b880cf01c63b5474e85e318fa34d43888db081c731d46c1838101fd033e012924b00b615641208ac50d3e0abc34d869d057a033c7e48dbd0702038c69a85530dba1a42071ccdd18fa00a43f881bb0e2211bc67b84d31b620984217854b026636b2067c0252496016c2ac8ac50a5a090401d840f0c2e4184071838119ba31f467b80071b62152c2a98dad1a6a06ec2378d4f019e098409940e3804a2b1401d8a811cbe36d42a4915a81af009444380d1811a038a065c67f1b69016e012805b1f9202d61fc857c80b7009492582af057a45c2021c57d041a352a01bc12f006e0094562805b0aa6010c09a853f02a5010e05a802524961a74065805b0086199424984850ae1010e0128ac500b6154c327855101ae010a065c12f0cfe0094562805b0c9a010c01d80911501016e05a812f0aae0094562924b00761234249907f01a2016c33f8a9d15020d04226405b81a202d4012924b025e155c83f8043006e0f94562803b00b605a415d853f06f2032c6c34169891a124c33f81530aaa11340488c2282a706f4695405b825e00dc0128ac5007615342a781350a7e016a09ac1bd1a71034621780d1008600941bc900281a3010c0688439086e052468140d19b1e10ec0a48cf4816b009429580d107ca15f410686a106161a7c8698d57004a14ac021845507ca15f410680b481a30f94012857d041a14ac021845501a20094295804308aa2b142a583e50afa0834097803b00b7351c695805b1abd04be0218037004a04bc1c28da90a7e353a097c3e5004a492c7e482bb02360abc15e82590c2e15bc6a7407f8cd215ba021c07f008604bc68f8d46825f01fc0218d47004a2b142a68e9880ff010c01b80250a5605c429f8d8719023b5474e8da9038e3862021c03707ca0094562833900860aec29f807f01970f446dc407f8a860e42021c025158a14ac18586a10d3e010c2a490d31d320f446d6404398da015c01b8025158a00ec34e8d531a56126464d80270086353c74c91c500fe1c042e1817d0b81010e2a183d11aad00de021803718da0094443858105820abc0218201025e351c01288870b020b0415780430402032c0ce412f804a221c1bc80b31de5010e01b83e5004a2b1415d8043070a3b542a18c7507a23212021c02524960f94106857d0d361a7402186170dba1a4a021c69b0d3a1b5c02140d7891a0adc34e82bd0926052413b844f0cc9)) (q (ReplayFast.packedGroup 6 0x147496d8dd306aa092452641e3a20631ea035c06b1ac505f634f869d22f103be5248a4b05162952035c0ef004a05f403591911b6a36940f18d3f04fe17246e641e3804a349c28585350cfe15843e887cf20e2170c01a878d19d2051c683406b802605f40128d270d421a7c15784850d360af4249806b1a7e06d443080e11baa1514280851b25b614746e984231881038615b82bd0c5a09e485d406b81c235c4035417d9b4a05f41b08d7e82fb36940be8497090a09941ab8d9319f203841e4417d86da36d2035cdc51b4a009469382c1092e0abc24283c91956080c1d681dd15d1010600982f903a208d43eb8e7502a2459c020802300d6497207cc2b905560952074c04b110e443c866404f8ade1514027856a819f05ec0f140b1802602ac05840218026149409640198bba4a12009c013004205f418683110032210c2308467106e20cc267844f07a205141af4019802600840be80f903e6130400c84a501d2033c0838fd920121efc23784d4819f004c010817d074a0d7c06740f980261304010817d00320c341888413099e113c0908fd71fda1ef407c845507ca0c2c26a40f981f2004c010817d0032249414588d288033d547f38f1a86171294009402180421db400c80e70615008600c80210617006400984a5059a1004048884d00260064186830b07160f94378440192560064426801302d30fac10340ff820e4cf2073c2eb24fd0066009856d121e05f44818019099e1184479401982d215b4487869d003203fc073900682d305a4200456d90521af42c187bd1fca15b48cb4583905213342c180128b7b1b7c3dd45bb8dbe0d622d2c1d1045e08a22c2c22f221d160e252857587de13522b6c5ab121d156625288848a5f12fc63b452b85ea1bda287c10702b107166ee81b7038a3d4a27fc1c7038637ea276d051036a47ea1d2c4ed09fe0c2c1d241f383e6119c22c89608a1b0b5c17a881089f74a04821449f8582127a27ac2f10e8d135e80f919689a703640668010896f0ba4907449f804a07f224ec2df2305090e16b8242893312947ee446f87de004a22bc1210239115627a84ed061a0c2c2b4838888570ba493f433d859e325a103c4a508a907be251842a82fb11bc10384a503de05f44a188ed059a12ec19e87c70dfe0bfc174883282fb11bc10384a508ae07bc22c88f3093240243df817d0679126618590271fb222cc20c84170c223eaa237c0e903de259c22c80e910fa0c2c4aa831711820a3c484445781d21b54484887d019e0a3c4604455859a1bc221ac6d506b110c63c987c088570b3c378441ba59a1efa209c4cf061a0c4409f8456880303e447243d181d2211a1d9c3e9072e1d7a1b2c02521c1047e0608d1c803f0fa41d9401386ca004c47d82cd003e0c2c188883d05d20bfc3b7900902b212b4254893520b22522009c8fb01d225d4166801f0026184416f811b129212a40ac872320121dbc010897d21723502010cfe52485004e010801306160c4408f860f25410f0e0b090cf204d0eee25a91ce875f18441d3c2df04b10e8e11a82fb2405007e07c83a3003e25d21d1c10706be252408688bb07460b7c4b7861104b208d443c88fa874b10a41af8622874719b41b2c0f9124213d4276830d061602442b4838e86bf0c2c18884b308490cf648e830d061613541f2838b012224720bec4b9097e130425d817c86370bec8a2431982423f5a067c909019e2554233898308b2259c186915f11c20a2443e40cf8616033c4c183178c2e3252067c30d061611844b3811b019e04fc14588e0861f0e5c8dc40ff91f603a448484b511ce0fd425988ed093a11fc186831108ce116448188f3089e03fc4148121023a233a180cff323c106863ca87e281cf03c4073801081f303e40d0834f09ea13b42b5830083430d3c27a84ed061a0d441b3836101f20682180c30d06160c047c9836d1f210c061ad83571f31087e1ae837306d23e4a105c35106b63892103c60f06160c4495041ef899e0c020c1c3671c59047626082ef25e903fe1868311023903a607f830d003e03a41a781490296034c27a84ed03060d841b38351034315ac7d64183861a0c2c0c1834f09ea13b40d08f911da60d6c21c8f990ada1a1c18a842908a64bf44ae41a1869e13b4186830b06ae0db47468f930f9a0f5c7ca40e981fe007c186830b01d205ac0cece2106ae388a0b5c36106a238aa074c0ff003e0da40744133833a47b207cc0f101da03e2097c4af0ed6478207fc0ed01e2007c07cc4ed09ea0d3c186830b0ad602d200fc0f90266007c09a8948803f04cc097897d01f207bc07f80210032004c00f816b096224c410f87dd0342004c010801f003224c44be86a309f613b407691f30b3a161c2d58fbc834347342ab85870b561732097c20b02660c34185831103421cbc0b5847f025e257422691c30cba048446c883d05de05820b5c30b062205aa097c30b03421f7409981ef01fe008400c8013003e04bc1fc89310b0e024490891cc825f04cc105840f03de0b6c25786a30d2e13ec276830d040e04bc1cb859d192e161c3fd8faf08621e92180c30d06224752105c133099620f2099c1ef095e3f6c105813301fe0c2c3df90091fe60dc48f0809d0b020fe41e3420b81f2082c3df821fa0123fcc1b883af23c1082e0f784af1fb505f61868311106e4754426413383de) (q (ReplayFast.packedGroup 6 0x4892157c2c1055d1ffe267909503b217ea3fcc4cf0bf61b3a3f8c6d501051f8e6ba87bc8fa70b842cd8fb48fa30bf416247cf819a07ea3e5c4a50f530b349724795859a4cf233cc679114a0a2445141b782e605c46ef8e89036e3a023bcc4a30bd91dde78d80c11fda1db417f829d23fd1dae40b88750d170fbc1034675859a12b40ac44338b5a43e21e8c3f5040d0e8690f919682cf1c6420788b7117e1dac3ca83a10f7a1efc7f690091fe63f6439c81070bd61ea445784bb1026059c40e82e902c63f5c02c812506bd0e863ca840f08660e842f583d10e7110ce0b981071fb21c8c216881d1fda3f9445782e91fae19d421d82fb0d150e863ca8697094a0b343bb815b0e461cac7f688050f52478445784bb09aa117c4548c8f103a22ac7eb83a108661e923bbc795059a1ddc391872b1fda20143bc87a988063fe4328881d08fe0c6422847778f2a103c16683d10eee47821e8c81302e6059c3fd8fed085a207445782e90982058c7eb8059024a0f423cac4a5059a228c1728cb505fe17b499e85eb0ede1dcc08390091fe61e7c1b887778eee1de645784a50976117c26a88a9225a323c4554777894a498c25888ab103a0eb4963476b8e32103c45b88bf117a19f440981671cd21ce43fd8fed103a0ba426081631fae016407b83d08e331ddc3b588b70e3222f23b5c77705221daa3bbc1730eee1de44a888bf08b2258c141842d11b91de63bc88ad103a1e1e16682e90efb11c417f4779a4f20a3c436477792e222dc93c89448ed725fc45e927912951d8e0b88431895e0b3417f843119691d861668da68ebf0b9c7fd475d9cf610aa3aac2e91ff51d260e585af0eaa1eda218c5eb0ede10c412d47459ffa058239fcda702c11b6636c887e8e73128c87a4667a3ca199c8cb471988ce22b2388c2e905ca207a387c4bf0d851bde3b6920e8adb051c2b3c56d0acd1bce0b9817104be3bfa375c2d90b120fdc29b46e58d86171c26a46d98b12237236bc6b11bd9167e27e84ef02e605c42cf93248d973bec79d81b71c351ae634282788d6306ec76d46959d561054752468b8e1a231233dc2e905d6212233cc285051e232a216c13f085919d6263817302ee32b40b09039114519be3078ff88cd3133c88b4665898e39ea331c6df2091190632c85b08c7f0fa47e246358c3a4422096c229025a088a317c21f02d618a61058e20893f08d4020869f004a127c10c82568c470c5c77990d48c430cec1f141d983b215fa2fdc6590ca603d22f6c2cf1a5100860e880208bc707442d2822f0043088c80a802103f517768048ff324c510c60839336876310c41d845b1899e1b2a2c1d0091fe647b480286a483d707ac0fb82c48adb09ac1338f3c8acf3b441348eca8ac30fa43984089811e022401144438d6e11fc24386cf202e09fa1a4c50900aa06fc22183490e71152e4438421078d142e05892548a07096c44392368a030b8494992212092164407a417d8a9641242bb817c892f150c847448d80de41b2242c5770a9a03d2237c3c70ffa019222ac64b0d21104e16792d2874b202c40790090e6a0e921e8c7fb10063fb437e83a582c60d7e8f6864106e1004e00992d486ab004c7e7434b8026348a190c01325150c460099244861b004c35c430b802633aa15ec01324990ade0098502855f004c68842ab8026437a14cc01319c10266009809884ff004c190412d802604b210cc013043109d60098c8a84cb004c64342558026416a101c013236107e6009916a83e7004c87141e38026434a0c8c013215505f6009909c81eb004c28040238026008a070c4cf0c921b2a034c0691be1035e01e819081a312fc3fd88031fca1e7c36185c909a9032e28c859e810b15248a0406b80ae0d747284035986e00d201cc0391d0900ee2d78e58806b0094693806b1926070401d80cb01a236d4285803501ae364c33183451a0e0dcc0298085262a34fa06bc02503f2349a01ac0251a4e03446da803b019601ac649803520c607e46c9403581a2375406b868b1b6a0094693806b1926070469f85b101c21d141b590711afe00d48aa8ce881af03446da803b019601ac64980251a4e07e46c987f3019600946938c93038203d469f40d18076032c0128d2700d6324c0e082af057a03446ea817d1ba6095c34682490bb22e4c45e871101ae0d7469f8d7f1b26147474e417d802603446ea806b1926009469381c100561a8434f851b02fa140472d85491b26159c69f417d81a237540358c930076032c0128d2702e634fc134871111a2091c1b48ce922aa35fa068c0130076009469386a10d3e0abc15e854502fa017c34183150a02374c12b82491151032e33680cb02fa19dc6ea403b8406032c0358c93040636d40f1817303e6364c74e80251a4e00ac0e082610076374c2938d7f06d60d2c21782b70d361a7415e813f1a0e09ec06886510e0a30bc61687610f4e0a6423984a325ad080e0f1817303e6364c74e80251a4e01ac64981c10056146c28e8dd31afe447439f907318b507ce00981e302e61a8434f82031b6a15240f9850084070ce40f180251a4e01ac649869f091a0adc34e82bd0926080c13d81f90cda2022101c0251a4e01ac64981e304ea2e640fc41e384c20094693806b1926070415b82bd1a7e09e413b83451b263c740f1874883e70094693806b1926070415782bd0a36) (ReplayFast.packedGroup 6 0x5c3ff4089802e022215ec01709090aae00b85fa82fb005c0be4299802e140213fc0170a15010600b80408163005c0584013802e004a13ac017064109ce00b831084cb005c1864255802e0c2a127c0170579080e00b82aa83f3005c14c41b7802e20220c8c01704fd05fe00b827482ef005c1324175802e09520b9c017040505c600b81f882cf005c0c840f5802e03d2011c017004503760f5818e819709cc35b401782ce037400b817302ee05c4276817502fe0a9c14a81b705be032c13c868512fe20fc1748762819705c406e801702e613b427e817f036e0b7c16e80cb049e0244992817505121b62127c01702e603740b884ed09ee13bc2b541b782fe0a9c0ba801702e603740b884ed02ce05dc14a828f0cf21ae445e417f82ce05d400b817301ba05c427684f709de05dc2b4856b0d0a1a1c048828f0512095c0bf91991146405c17c85e304fa207444a88c5024210ca0bac1b7002e05cc06e817109da059c27b84ef114a05d4343824f012215aa127c0dd002e05cc0b886cb04921b5a0dbc1b7002e05cc06e817109da059c27b84ef02ee093c12b41b7802e05cc06e817109da13dc2778569054e005c0db82df120a0b74440817301ba05c4276816702ee1a14343827904b6232c26c85890b3d136600b81730ad906de153801702e603740b884ed02ce05dc45281750d0a09e433c417581ba0a4c47f416781ba005c37940dd8ed62172064c2e90bd9007684987ac802f059c41280dd02ce13f427b8017003a16fc44c80c9018216bc07581b710b903760b3867b045e0bf442e888109b21b1447b82d702e605d40b883ef094a3f743df87c120121f7c0ad85d50ba607742d4806501ba08b2362c5570aba1cec36244d99102241416c858911ee0fbc26c470d81b208b20b3c83d02e21c343b5884721aa0a3c0b3470d907a05c438c870d107225c417484308e1b19ec41e8719059a03ac0b981710ed6211c18d8df306461c44343870c908f13dc27785690dc21b1241ec67b02e605c4075876b107a1b54191483d81d613dc277817302e21dac2b48df2902f0bfc3b9879f09311f0e1f784a31fed19ee3e188f70f8619ec252888510491f0e86e867b921625e41f784a5097a0b3433d90a68e8b0ad424786d08e771b5447f470d81fe096a362c17302e203ac0df458d895617b20e2c2d90f8616347d141bf838a377477681bf1e49178e34e82fb202d14a616e8e04898b3fb47f2923d22b21c321b2c4b50d75019e0c28354807b019c01e852906c9127e03a8816805714540158c7b0492070439d43bd80ea1fd21d2c645047a09ea18ac68d062a1a4a0a7c51b0a321aca092c14f03f2459a005c2f9045e46ec0e88223034a178c419883d22ce0b1416385a5093e16a441781db074a002c4c88a75149629cc257812514e2132c1f78fdd24f21f9c29b87bf14da29ac2c0900923b60af41de412594ee43e453a8a7723a229bc17b84cd095e217c42d81210252049413d862d0d8a202c40790090e6a1e7c1b891ed23ca024c01786e30e16029c3d58a7080170e9417c822f2376074411181a50bc620f42d285a9105e1314174800b15521d145568aa5094a4b8c1f280f323a2024454f845f15051d1617c822f2376074411181a50bc620bc3258aa504f6132c2528fdd024239b2005c2f9045e46ec0e88223034a178c2d2849f001612bc3a2812104f6192c52a8aa31fba210e92487be8e8b210c1748a5309961d12421c2e9052f3c7c7eb400b845e0be48dd81d10446169424f81a50bc616a4421826121f2465c383880f24ee1c8c39a885310aa0dc48f691e5012603dc017829700b2002a421c68b154d13161d282f9045e46ec0e88223034a178c419883d22ce0b1416385a5093e267411781d1131a0be48dd882f133e088c0d285e30b4a16a442189a105d649dc36191d1098a2662421c22f131a0be48dd882f133e49e44cb84af0b4a0af44cd8fdd07de12f429b87bf0fce160480491db132a0ef68f6924b0962409494443a585f208bc8dd81d10446169424f882f10860e944cf898d095e4034401879f1fba266a1d2c2f9045e46ec0e88223034a178c419883d22ce0b1416385a5093e16a441782e9108e21241488a5910a6215426686c321f21c1c257880f0e461fec0ac8735077a03dc8f280590749211e17c822f2376074411185a5093e20bc42348498522295a423c66d05221b845298f0b08c22942421c2f9045e46ec0e882230b4a127c4178a75149612bc80688030f3e3f74538483d85f208bc8dd81d1044606942f1883303f2053c16282c7016602742d2849f105e20f44cf8837132920f641e8843151e295c256815b0e460be410a8291155a2aa409b9202908720f47df85870d162a2a41eca7514d620de2c38fbe90670be4117869f0d3a169435081d1044640ac0f145e385f20aa411d823d03f2178a417c2f903a2088c0d2869b05c220bc0fc814f24b520be170869b05f207448b390830bc5127e16e849e905b133c32486d505fa1b3a40fc4cf103d20a616784a507de1bc20f5c02503d5082e1ae820a82d70da40b5426f856209ba40fc13f250d205e01290e48cdf12cc337407f85be01fa394c4b526050ace28d8728855f0acc15740d78a3e035a40ac59319a1204e1be88589023009468648098d3642ba13ac2f904e917860bb85e0849b0b4c12642c185fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10420d1c4b10c1e4ca42119201080a163c07a41818be62e9c62385f518a5035e1dc8d5481ab0b3c25186770cfa3a4470a4063897e1304511403b85ce429a01cc2cb25c900ae70f81bb1e7d001e01582090d0e142c2a28549000e3d740dd80eb1c99001e28586870072082401580d503de158c2a285490a86151c296866d086e018c003825b1dd207041238e0b23d62e3a003c43701aa158c2a4866d00760a14003840f082e3f247a2403b8a9214b4190877b1e8a492c01d888680c710dc03181b504d206043f7877b0f161e3c20787b30e9618ec0d185ad1e563f247d340d58a8a15247558eb9036a06ec1348e9f1bce0c8406b8447007707b48b4402b841200e40f7850b0ac615142a485430a5a19b4015803b01aa081475681bb1bd108161028de100ae070474990010fdd035606a822d1d520f6c737422d840a3adc1ed8e70840b018c21b85d904d2092201dc02b041200e40f786870a1615142a4866d085200ec1028545036a08b420a8e971d62035c223826903da45a4190422d836a018c2a2822d01ae1fbc750403b8076081634a8ead040a3a9201dc03b082a018c0dd87ef1bd100ee0dd8de28057082401c81ef0d0e142c2b1852d0cda1064830802b036a06ec01d824b04d610a45c6825b17ba10cc1448320845b096c2b185490a86111c0f481ed01aa45a412c83210562065c1168b4084d7082401c86870ac615142a1826b02923b1c2f18ed884d715146fc8ef32496221c7e481ed1dc20cd412c8489056243a436e402b83de19b420c82090072142c2a285490a8600ec1258f5b0b5e1a1c2b185450a92150c135828906423b0c219825b00562c7417c80d5045910ce2b1843303da45a49258429171910ce27884e709e613742cf823084d709ac2148bdc84d710cc1358fc88867096c5bd426b96f6096c7798887066a3b840f685fa841300e40f786870a8a152433682091e7a3cec01d8ea2841300e40f786870a161514296866d04123abc7c684190376418470e81491da108260f786870a8614b4336826900c610dc893878b0f1e1ecc3a5873d0c76068c2ec85ad1f1100ee20c824b000d00e60f786870a1615142a4852d0cda00e401d8063041206ec134832104fa051c2198e1a8493452c8934209807600e428585450a9206ec1048e1c807700e42a285491e7a00e40f786870a16158c2a2854909ce19b401d8209828e09f42b38320807700ec6fe42058a26081201dc05704d63cec3f7840f082a3f2497c403983de1a1c28585630a8a15242a384e70a5a19b40a5803b041200ac2b6826b1bd6382c12484370bb2145401c863d1bfe1fb402487e50a4217f2104c5430a9215142b1850b0d0e07bc0a5803b0cf208222b6c289028a114c21b8bde84133d6c7ac82091c12015c3f7840f082a3f247a1403b829607bc343850b0a8614b43368063036a06ec01d82690ada19e42198e488adb018c2198df68077142c0dd81b5029615142a184e71bf2392c01d8d448a43103c20a87891bfd09ae02b81c10dda3ba420784151dba01243c4402b9c1a3bac0158f5c841338240e08ee683df151c2a4850b0ada082429081ef028a09aa290c5210376142a33cc047007643fa290c5470a92142c2b6820903de150c7188e01036a37bc62e8e2f0b8e03c471542098a42384a0f7c56d0d0e142c2b185450a92150c2a3866d03de38047a48f4b1d4e07041048edf1e823bcc9258fc9110e3b8419a82dd0bf7122412c82b10da61b720f7c56d0d0e142c2a285430a8e19b40f781b5037638cc71a8de51bde082471085e38076221a2cfc23502fd07be0dd8e308077158c11781ef0daa00ea2c6c2b1203115b628580eb0ad909ae2a385450a923d2c766827d04d60c822b6c6870a8a15242a38f331ede06d41348ef10642035c223827d046a0b748f4452183763cca27bc7730f3e1db47f282eb097e128c372877883df07bc86e81ef0ac615242a1855709ee2f942d589f522da3fac40680b70fbe089c11785cf0b122b6227bc563165e10044fa41ef8ac615242a1856d03de2f9c5f28be1094627d4260853b09aa2b643de8fed05c63c6c59742e385fa16320f7c56d0ac615242a1859f0a4212f427b82cf094607bc29d90a713560b8c173858d138113de2b18557141613dc5a48fd524623c6a27bc5630a8a150c2858549260e13dc190831b051e2e522cfc56d0ac630c416785490a8630ac25184bd0a76429c57982e305ce2d2c2c6c22f205d15b62b183ef17c230ac290c5630a8a15242a18c29140e104c17484cb003a1db45a28fed260e058427b81210a41142e2b1854314fe29a42b68a851326142c25284c105d22a0c78f8ffb02c628e405b91751e36290a2b6c56314fe0fbc2b18a7f0f9629a2297c8570a5d148613e832088ef1f6c3ee8fe51fe611da285c5630a8a150c36a85b10d9a4234153832101060a249778a7e8a03036c7bd44f78ac6150c2ab84f70daa14041448a848a03490c2d5880d0fbe174c14483ef14fd13de27b8a0b09ee0b9416782ff0ee61e7c50384fd89463f7227bc2e505122a0c16782ff1fc21db45428fed0f0a32b453e43218ac615142a18bb106422f1c4f384ef16464c1c36a8bc510522f02277c2e90eed13662c3858c890b0fd47fa4433886e458c89343218ac643745d843118a4215e407a4017802e20ba092c01702490c3600b87f88617) (ReplayFast.packedGroup 6 0x1419081b7106a117c41584611082039c425864b053e05f20dbc005104e039c4258321058e21040db85fa858f039c002884b099e1924073800510960c84252856d0b5216bc84a881a853f0014073884b06060c1434b88450daa36446be83770d2106de145881f104105f619084a5097a0ec2004c4bd0fcd001619084c1094a0c2418381b7000a1a5c16d847d0f461cac40187c910f605f44754005836e00240028321094a254c2338459130218f44b241b7801200141638697036e259414f8981103e237c1458906853f00144b280090642129431e41b7858e0a7c34b800506421304252845f124e0cc43978fed20121ef40ad815909aa027408383e5249e06da198c2c70d2e0014190842f0c760a8c00484c1060a058465681210876237c325827d0eca3632163c321098210ca102c7bf0ae906de3d5893a82fb0c1c1848321094a130423e86ff25a5002600283210982039c2528309060e261c34b82db07be11f43d18205020e1cac40187bf02b61f2435384d5013a44b42f5887b0b020f9449e911f12ad00160028009080612cc1638331099e138c8e085210d6e181c0be85b10c8206da0bec17d057a1132290c4cf054e0ab436891bf0619138e267840309661a6c35990490c320a9c156830d237a1b42198c009058e039c198898501ce1eec463829112190cc607380090f76231c1698005064219bc486810705d24cf2163c331000a002427182c706410cc6073852d1202001400485210662207c14388cc8a43039c48644e3859a0b4c198c4b30c6a229a004c3210982129400485210a4e138c19845278a4e039c1908929122e1b5423389228a4f039c190846508d2255c36a894c8a43039c190852d0cf1138e3df90090f7a3fb41908fd71fb2136e090826a80130c842608009064210ce25283b1840a1efc198c5d909a9035e17083590662355429386b480130c8426084a506060c1414f8d7d1b22176426a8da30f7e0dd480480d71f92056c6e18d2503ba002417083590d6a149c19840098642222c2328882800b0c8400285e306420024163c4a50bb21bc203ec611041100261908005059a178a002c521064213042528309060e001403e8009020e056439190090f4a1dbc15182ff120101f6166890080130014290832112be117c49184c1094a0c241838009013a056c3918fed00f9002600285210642257c22f892309820b1c3e38008858f0014290832112be117c49184c1094a0c24183873700121ef403ec7a505460584034c12104d1002619084a509aa0f9492783e7126d001619084c101ce12941848307000a11f439b872b001224344b484331fb2117c090810704d224a2004c60f09660c8425286d50fe2372415382c702b2041c21484270a46122436786d10aee0642002c5210642167c22f829f0546183c19084c101ce00144868929001224f407f8c8e8013039c19083b10b16160444982e121410016307840f0d46138c1818009000a136c18286d50fe237246be8d911ba20aa415385230bee426c3f582bd0e121b3403e80691921167e190868b11e11486190866d0be614842cf88f08a43118419040e786420c2418391b90ede039c19084bf094a0c2418391b90f7e1354397880b0a42209a321c1071ec9086610c827c8bb30fbc190423d847a448a285c64d0c8603d2220c1070cdd0c8647c832121ba25ea1efc309060e142a190c8f90bb2251c1ef895b064211744b6432190760ba41ef895b098e17644a3832112e61b5422088d7048e22e481387231fda058478d86b911391106220832112e61b541ef895b107617644a392af11721844346444187be256c41d84c706120c14316864b0882235a2ecc32112e617644b688f90fe20b8444882a70daa183c154909b0966473c45c8dc910760a0c46b864b0c4a17e444e903304a9176619089730bb223e236bc091064a1b2e1fc83928bb30a4414588b900fe235a1efc32112e60f7c36a85d88af3102469043df8dae133c36782a705fa22742bc883b064225cc35b84b512660fa41ef457991f23c2c46b832112e60a0c45c86110d9506de34e86d10e8a0a9c0db849b0af241222ecc96d0bb223e236bc8f90c921b2e2ec896c8d8b165c35d432190760c8447c46b985fa0484115895b0256235c1d188b9051e21da109c5af05e6084a34ac3f9249d11060958cad0df211022b6c3ef0ad919ee363817c8bf717ec41846799202119c475463d87de15b41ef85a90f0a22821d8c303060e12841fa83b10f890f1619283f926520f1231dc96508c226022fec72f195915b67ee87990ad917ee23388408be717cc4af8467128117ce23084591299178e478845911d5145628a86c28bb30a2c14888d718e622e22cfc28b0522235403f88b08adb0c1418384bd07b914b636a890c87bf0bcc1ef4521a32e14561eb91e48a1747b42578bbe89e705d4011832f08490f7e06083de83db0b3c1f485af0e61054e19281ed0bd63264994858102a642c21efc305060e132c1ef8162802f08bc00b4433a47a0584174890c8857161c2f643a78e6a203c33b917c866b40243b7842a864312bc18483070d2e132c23e86ff082509ae08382698122053212cc58723c109262c3812e848f0b7c30890b880d31544034422d9896315c93c8baa841308d41d34205860e0c243b341ef85b614da0f6c4b11cd21f240838803229e)) (q (ReplayFast.packedGroup 6 0x21ec221882f099e08ac32485a90562137c1f484cb16b20a8c3918675204e041c1d78b1e88871b5404184df16be2cac5ac8cad255e1cbc58f9009088619d41588107075d21ee36a918d0c96189423f85e50a861a42359c60d0d66134e6db835f845e074417e82e1002e033406384d3202a1f941af85e304aa069c17146b389be2d9c14a8a448c1b1acc43d860c90fb1fa44d9487b908a26cc26f8abb047a21e65688289147d1836422860c8d67211436a860d961e0a5451f423da31a192c312848908fe16e42db823d01ea183481986b290ef0b6c2fa902720521aa243ac4af1ff521c65b3886f85222c7a436c28b17ad21ae0528ae090bf43a442f856882df0a54529416d82da05bc07e458b898e1cfa226cc650e4e1d4416b869b0b1621145388143019e1134420cb8303920b7c42048698b56135a433c4c3234921962d684d68b070b6c2c14227844e44023f4c4ad0b16029463287e9003d218e117901480430274010486186720f7242fc2e10b2e146c35d448d9f320da471c4227891a089a314c6ab19ae178a2a6c21f0c51089e2a69063044d21761c985470715216e2ae8cda90b303dc002480787de201a42bcf55166121560eb802290a7319456c484fa19e4b420f4c3f503d204c23e5c7e715c907a62c58ed681f307a407c444385ba1a7436a86110a2e48842c8844287cf0f9c3e5484d83ae2102161c9b90c2a273a101c20305860102425c2eb05d22862424c2e505d227a2423cbf1060a2b6a085d00d0ff63fb491e810b23c921162c582cb255a0a8422646679fca3fb491e866702424152420c2f921ad1e6606280c700451bbe1538e448bff0bf426791a10d9e194c2dc869b03a208bc17086ef0bc617fa377c2e105fa08bc0e88e750dde121c00091670b0202bc7f186bb0132061c30482548ddf0bf411781d10f32443c7f180af030e1bba40dd1df131d1fb64428ad68bef02dc2fb40e785b61284073454f8b0e07ba226cc65014a4822151d04d1fda0e5c1ee8339089a114c1fe81210f4a0a8c0b041af8a9e06ba0eac1710bc608040ff81d503e6062407a477b898204c2322c4bd0f89012602487ec878b12c41e240dd8a4a03722fbc3e7103514b636a85f682330464296449f85d21dea11ec6450479112e225849e8bbb0b6c2ee44438daa110a238c2db08e1010616e8040907f0fdc60b483d85ce0ba44e5483b85ce0bac17489ce90730f9c1f58bda906b0b7c0b986b69063161c94b47798b0e1de2417c6d501c11f2e17987ca90570b742bb461585ce483a1b5c6050c2a03d21a4c36b069115de7f98576904f0b6c3f34825a4ae44aa2bbd03d0aed1ece25087b290431294297431f9de60c7c0fe481d89fe390240dc4bd1f8920660a28149009a18f22ebc5d714191fd60d387f48baf175c85b48098a32494a3ffc4cf1e091fe61c8838b0a3a43123fac65f04f91fbe0e9809a8fdb421c8aa86ba8b3b08043f2859c8fd701940e093308927125424947e5840214940fd4493892649ac16247e39e061a142a4905f08a51f768fe90268fa30dcc1b38e228f97030437847b387ea14aa398c2db0e611eae5fe8467181d1ea63f18fdc8c6b12cc31a47a38bc64c223ccc4cf0b22165c15b82ab21291e3e08d922a8aa315442a2839081ff0b3407f47758d8e1dd23bdc2eb05ca27ca3bbc4b500251dd640a82aa8ee74cec813476ba0823f723b1c25506151d563708f0a8e97486c8f7922a8e7b133c36a918c8e7711f44f1470b8a6e1c2a396c9f9204e274a38ec451089a04f43fa471997fa409c5c4471197ba409c5bd46f997fa2e2493c8c108d8b0b8430686c48d6b1ad405680228de71a740e887d0808f08040ff804703e51bc626092c08ddf0adc04c46ed9672119c59946e78dce2e1460685f517f11b9e8788b870bde2dfa372d15f20c610b22ccc2eb0dce1ef2240c4812221164e2cc859301e91ad635a80228dc7184477046d98136079c1ce850a8d7f158c2b280f48d730cb498e46b583e6344a204c4090bd119e609f91148c7b04f431e466f97e22fa46308b7c8c8f27e423389fe8c83100c25885708c7b04e4011463b88ce2fea2fdcdc924ce163c0bb408385c2020a2fbd221032117ce2338afc854b064498341df8e9e0b2417381cb03be0a9214cc6d524420a6494982550c8e4c1a2f2c6d50531178e2cb859101e9176625f84768b6716bc31f427184e2179491145b185a6056a2cfc581204914b6197842889cb14b42724577a01233022b6d00d0e5a3c6a29ec4a7252d0d7e34f9082800b00141af4537800a1b8a272c00509c914b600286ee872b0e541e445278b661afc29e83dc8a430f940a944fd85aa1f9a27bce450f7d138e7f290ec89bf132c2d780c11e36419431f447785d63f7c63b40d188ee03442e7447d87de1ea2219c3ef214d106e84982fe88231dbc20943df81760c0c3df4331816e346c19840b980b202e4181d0091fe60c0a1d8c2f307de030426f43318ff619f439c43218b120b641f7853686130ba47f78f1a860f12bc3aa43058f6e200c3cf84fc8607001416d84af23da056c64b80f7005e4482163c4f7240d04c620d87c4821700142f88059201a39a440180f702161bf409883710eea1c7214fc55b07da3f520dbc327235d05f625880b1065e1042073c7230f7a1fec1b8912d09a90016002882701ce2084144881881cf) (ReplayFast.packedGroup 6 0x102415f920f0eda3fb40b081211fc231446568bd705f208d488a91dd1a92069c30891128813133493442bf80260b347f084d30ccd0aae00985f90bb5086687785fa83bf4024980815508f2077a01ed21b0e39004e01e80210432004c152c2a50b1e16543b182ab0c1215e2152c4b51e6a32dc3bb861b0b720c2a009c013105a2f4a0b9c6190d71004e25a87ff0cba16dc2dc82a5046a05cc00984090b2a1d8a152c82d02dd086601084b504320a948e785b2854b13941458512843300f439e8c7305d2483c3b687530ffe16a432e813f10e2072c107819504f90446304840d04aa41f40ec81a702e500f601084b5007a04448e78db684133fbc0b0411180420a942d9403d8222008410c82e9007a0484907876d1fda12e201ec20905be3afc11a920d05f612d48ee91730cb619ec0fc857f057e00f40a644b98996058210cc021043209940b7440d896a19ec0ec81f88787155c36b803684330ba40108219024213c436a864b231a138c93384b907861032278c12109ca0ba4148920f0cca2e8a10cc2fb096a1b3c3259187043104461748021059a0444354826509e2483c083876f20120564254811b0ca913c601082cd02221aa4152cbd304cb0bf436a90ef054a099415484f104aa076407a44f18daa180484d42a589e216e415246a9820e0ba425a85b3239e046c32a84a92016056232acc4705162f322d9c5f9253104462d9811105be08f40b745b382220b7c15482e909c6483c39b84c705f60ba43b68fed02c20484148827b0c9613922a9c11302ea02c4689440d8bf22d62088c2e9241e008408382e9059a1db43b78fed2012439c0b081210b660bec25a811b022247748b985530caa19ec354840d2092004c36483990fc11cde2fc8b5e8b670ba43b68fed059a041c3b7900921ce05840908021096a08640b7c5b302de2e9a367c4e30522139210cc2fb0daa192c85c83a50c4a086482446a98b1e16540fc466785963f845d545db85961e02289c5f9165513962fc8b6689c717e458f444f8b2a1dda226c39f004111060e5861523b249021ebd07714610ae633d86ce8503455c14042b78506409c8fe8b2a853b2dac3ee8c4a85330ac40fec2b9047204b2010c0210336284c5f68c3d03fa0a645f6829d17360b7411a870308210a765f6828f151507f65f682e9187a21d457b419b8042284c0108bed033630fc26682cd08ee2d4483b8af703fa0a665e482891515066e010819b17da0a641af81871b6d0a662778b50833700845f68af7096e1db47f6819b05322f246568c39105a0a2c61d4299847a30ec14a8a8a83cb157485483d70b9d066e0108bed15ee0c245a84021853227f4010819b0532302416d8587095621a20e7c107021a01f45c140cf82861a6c067884103c9066e010829913fa0a7422682b7045e12b42668699039e2edc3748bff03361c8c2208b830c0a45b4405880d101e1bec39a923d02420e5c1f485ab0ece0f741fe833908a6113c326847f0f4511068138f6508822fda226c9fd14e2301c22681cf051a2eda226cc07095a27f4570886b260211343919235176d0ade3f48ae0853b0a644fe84df166d0a6686e802083fb0bac7e59160839f450c00b419b89c6199a0ccc2cd08ed03ee2d783e9072e161c255869709960bcc31f89110f361e8414e81cd039e1e447f987670e6e1d6c00f913b0d52059410880330a26176c07d8199033613920c3c6d50531026617081d103fa405417e869d1cea061c04c85b90b6e0adc2438012847b1b5411e46b393360a244f646ab85f64a320c0c1812345174604380228b6739fc1488aa28a5b357451642bd88a6120415e90488a5303042d941af85f641f48b981af0da5020e0888117004500860418021181227f460584af09be1fa41f484cb166e2b841178529176e0bbc16d8587192e1fec4008fed0fbe058c05b85d122e914a660487e915c2161c000869d0fae2e0c43b8bf707d20e5c16d8697192e04bc3fd880306261e9437e83fd23da29c40838e7f03db192c2148425049e11fc84a4021810614b42568021145e28c42c381ed1f7e272404e81d1045e459c2f68d0f0a5218364ee842b851e266a010c4ad05d2137c30680210856315a010c4cb072e1aac6db82e9059a1acc6d382fd045e0ba42568163016e45d4418802117aa0a24552402185ba07442c380011f7e33f4010483185d205840908ba916ee161c6568f0117460ff48d346b384822982355c22f05d212b435582030d6610ac5d446b389960ba4147800b016e058c397924915491aae17482cd095a0bfc26583e905d21db43b787711fda3fcc3ef8163106202dc5528c5310b645d2306c2e9095a10ac5b4452d9a6e12b443e82e90fd217b45884083810627f460584df0fd22cdc570835f05c22edc2968c070daa1fc41d791a917ee2e0c9578bfe8a5b0a345384451824202dc22886c722e90a8e25982d305c23d940ad8107013a109c35590148107020c51884df0fd22dac58982a30a022f5c1448aa68a0308bc1018bab09a70a3c55342a38fd22c4c51884df16d60fa436f8c5510da08bc28080168107183404182a3075e277443d8443850627b21d7c6d50a2e18442c8852d0d190a8e51682a309a62722151c3e9059a16bc17382ff0ee21f7c807899a8107183435986d501060a6617e829908fe468436785b70a59020e36a8083095a))) (q (q (ReplayFast.packedGroup 6 0x117c5f1430b9fe6402416d837123da1a9c04e81070b02140a180c3f902a50aae3a782aa85ab0b2c90242d183a6344a164cb0108ca2bba15cc4a5059a0ade1f7803a853f0b9c14ec2cd102d08e630b929d26161a4c34682390cd509fe165847684f7185c886424d896a127201ec4cf0f0a1924127803c83bf0bcc85641d9896213ca0c5c065231e11ba010c1df03b208bc59b89fd00263024010858104f500860ec80f10042442c92581df045e2cdc4fe8b830026302478d872f20123fcc0c5824d064a11e213dcf1b06021cba0ecc1df17062b84538817b00420394078840900ca0fb40ec8be084970bec3258215826e49b20ecc01318122b842c48b8305aa078c5fb818b205207620efc1df116a004c5d489dd042a076c1178b1f14c205bc92b8ba30477131c10cc2e90f5a1db43b78fed02c602e40b0421583be004c5d489dd060e2b1a0efc1df002607961478aa483c742c41928399078e489c1e241df83be0ba421541df8592073a05dc0bb00b20c0a0ecc5f51a99073e93982fe837b073c0de81c71c0d073e7a881bb1c7d07260e481c1038638fa0e4cf21038e37d20cdc19b0fa212320cdc36106da0dbc712418d9c720d6c715411195c2044459b411f8d3608bc00b87d7018e0492082c487091e0ae43a24013820a047c0cd80130dc6004c17080b30b36218c0c68401166e2c7c0d7c28f1489063630689fc83172fdc8138b82823f041435e80130b76066a082c1050316302a082c1050316004c351904f06b2066a082c19b0316302c0098ee1096a02cc2cd82e110c60d646038b37020a2edc08f923b0c362fdc53889fd032e0bb42d784cb018211741088bff0eb21d4c3ba87350fb60594807812107ca419a08fcbd3020b004c1ac82e10b3602cc4318b37096a16bc6038ee10d36041417d89fd031a01fc304861b14e215740d783470392047a0d7c2fb091e217c0d786611b55063600982e10b3602cc4318b3713fa06343e981c925bd063600982e10b3602cc4318b3713fa02cc98892df249634120c5c18b00260b840c6819b0dc602cc2cd83592142218c36a8c4b14620adc5d5418d9b6e062e0c5801305c2066c371859b06b2428436a8a311756140414e418b83160b340098c55145a0d7c174841b16cd062e009866d0316066c770835900261b7c1af81058ffe31cc40f81048317066c00983590cda1b7c1af859b059a062c51289c905ce0bfc3b887df053e0794503910b064a077a0c5c01306b219b436f835f09de2d7c437807f08ba2d62082c6270e8216fa067c401181502d62bd81e2802b08ec08981048027004c5708015002627f200ac01500260f0c01084b5019e184413293091a92302c2c0858f0b2a08d45db86e917fe142c34785570169033e0098a710042301c2ae80cf054a2ffc22e8bf7213e118c5f040cf896a302c15f8581016b16ac1d04015802627f422683c314c2004c01082f9019e076415491d1002a1ff4810818b031a463c2d384dd078e003427383f920ae02d45f0401585f20aa48e88bff170629c40bd802104ca302c10a821917ee073c9548145002a3af413d84390c9e3aea10aca7102f60aa417c80210d5e1ab410a8efb0e46092c81392a917ee05140a5844304f637b402781c71de907665388265181612d45c19189042a05ec16887230e9a409c5fb860f21421ca477d85810b1e092c0f0817725520724923830b02e9033e0098b8314e205ec01082651816033c15481d90d5e1ab424b91ab0316063438d8723001e003413f902717ed076617c82651816133417b821921de2fdc81387231fda058409083a51eea05fc10e81d8892f00841328c0b0d5e1ab48d58723204e2fdc221847997c203c41f68064819f09946058b8323560be4538817b05a21c8c3a6902717ee183c85087290b02163c06781e102ee02740e4868f078a35c424b870c861703142a94173880605cc267830b0ec6194c303803c889b004c206444387f23262206ca711cfe2e0a204c7fd231e4c421ebc3f901e50f0e00985f9166d04462fc89fc8027004c43c8013059a04447f08b128223004c1e1844d15ee0f5c0888ac687af004c2268af7078609941488b0e8787004c55d82e7059a106c4d942bf85be4c2433141dd87da1882088c4b5046a352416f82fd0c360442009c1dd00260f5a0eec0130042077415f82650a590afe009802103ba099451683c3054a0afa1e1c013004207741328a2d144a0f0c03f81de87870774009802104ca28b415fc29113b907760098021096a0afc0ee91cf18e614b215fc013004212d40ee91cf144a28b42318a07213e077a155d0112481077e22e8a1c83bb004c0ee844313b9064636a90ef0fe2183c6e482a9054e426c2c7819101ea1b342a1868883bb004c01084b505f627244ee82e70396077436a864b0c4a08642d48a1d204e1c8c3a9820f032a09e4154904911b61a420eec01313920b3401086150ede1dc43ef90091392277451681df204e16bc50e81dd03cb0f941fc8fd50ab6281a0eec09d03ca16040ee83c708de0c941f68a0683cb0f0c2e7401389960b347f082e90042004c15f920f0eda3fb40b081210ede402415582cd0c6a312c254815902b6041c04e81e50c22053412d80ed0a9507961748021096a483c3b68fed02c61dc43ef82df0dbe3154824858103ca2a9a155c2ab00260ba401084b5059a) (ReplayFast.packedGroup 6 0x459c37941fd85ba074411780b301560aac10087e503fa008a1efc5ab09e902f605e83de88f713543df90091ef111e624f920e835321741c985690a36146464c4077835201da055c1d7018a0e6c055809a88e30fe485841fd818e07f2227c4e709d2113a22ece13038e3daa10fc81b1341007e2c3801e84170b7c3f841838a9a087c10581828897450407944318daa145a199ce1f25363e02044c0890682354218cc85524250bb616b84a502b10aae11781d105ba0cca13fcd590445090e02d89ae841f44dc5fe41cd88d22baa09ac08b0ba104be16684c105ce185437b876f08e23fb4804845d1fad04565f38469181d04265818467162903fe606846917c902fe4da8467135d00be0178115010e02fc07f8109025e13045f5882718050426084812f85e60b34103879505fe0fd41fb81070eda0c6460a4109894a2fac1fa82430a562b7c1d78c0481ff27ec50882e701fe1de451440ff87ea1284173824325da26c41d792f6817f00bc08a8087017e0bcc07f8109025e0b7416682070f2a0bfc1fb81070eda1dbc7f68fd70242053404880eb0aee3092097c4a509820b3417f90a70f2a1db43b783e507ee041c7f690091fae056c090809d029a02442a584311849042617984c105be184437183bb06ca1604166879508ee0bfc0838b0d0ede072c15540ff81fe130416f861107760d946028581100d02fe05f8a29094627ec85187ac817f27ec37183bb13624bdc13f8a2a805f021c14f8087022a079c01740a78b120b64432402f8896280416d802f13ee0fd42c387e708f604bc1898317026a27e2017c44b14020e7c2528823097a0fbc29d84d50b5e26a43de87bf05ba1d4c8048d61132247b41b889e5032e041c01782ed041e084413d81cd017e27e405381090e15112e252844b13ee0fd4121852b13520ebc501444b894a0eec2978a0281f7030407d41ff816607fa1b1c30704310a5e0f38086822b021c0f381148473214c5ed41e7894a1ea208ac087022a0a7c4fd4115810e045414f89ff14020b6c32384690236100c4fa9229001300244fb4115810e0a7c08a4185859a1762091ca2300c6066208ac6350c8d03fe1d88c02810f001458d80050d1626ea002c18501fe0d8c08a81e710760a5c002847909820b3c16e86a30dba021c11c82c716b9021e92b8b270c821f9c5924005830a03fc1b1811503ce20ec14b847909820b3c002844b010d001607f8185022a079c14b883b0d461b7423c8f230e7217ac346862d21f631bc14492390246049c42887230009112e5ae87e70c822d5214bc115030a03fc1b181e705ba125c22c89c724ae262a0f3c44b137d04560c280ff06c6123c0f382e9059e130425182970f0e045444b84879e3e3f5c2438162822b061407f8363091e079c3c384b7010f0ba416784c10fce3c7c7eb8163195a048405b8b57169e045408d86170f72021c0a644b7830a03fc1b1848f03ce1e1c17484c11e3e3f5c0b181210246049c334889b0822001214bc2e90746048414b449d9e3e32b20f3c48f05b613043f38b3103ce2ccc08d86170c82323c59a845f165d079e0f384591669079e26082db0fce2cc405984a30c0a31cc3248b2108ca2cbc1fc81e702420fbc08e41e783ce120422983c90682164a247c9bf05ba123c24bc9c50c2e4c2c4c5448f937e123c22c89c6891f31cc4c5444b967a128c442436381fe0d8c414830515610d8e18289a281ff061407f836316761a2c4e6441b859a0ba48524363875e1b8c252841b06c611f41e88b5486c713043718b310f8a1ef47f684090c221b5412383632591106e37184a5137e270c16683f5075e4b944e740ff830a36540c2848f01fe1a2c59d40ff8836125c07f84b9093a12dc30882df046a457c328842d247e095c225868e896f130425b8ab5155e2af42cc87c4896f0ba425b88450eda081c1e18b54893b184416f83650b2a163c24e40ff85d211645ae86e9164e03fc03e44b985d22d9455c84b7040e0f0c3b6449d85d21814285868f01ea151c22981210ec23f5a24bc6110daa0eec1b1849708b22adc4228b4c892f2ae44228b4e88371304252841b07761022003c0070d1d123e25289bf139a268c42289c30776123623e89ce88bb0e940b143199fda0c6413443a187d613520c2c3a1094611742608185113e2ce417482cf1e3e3f5c0b18479090f0e94208d009082111e6167877c874b016442c8158830b0e8422e84c108c211a4233847905ba121c17482cf1e3e05840b187e7024202dc1d2811b022a123475f8269029a061459f8087810e1ad2246c48f091a0c045a1448f85162c92246c78f05162c8a243c6ed08de2cbc16d874b0fce2cc223cc4c1094611e417482cf1ff61f9c55c8ab3156e1e3c55a447988361bb4237878f165d024e049830288bb26fc4e580d5139e11844e38c73051626f21e1c4c11fda3f9428a43a187420f0c22e8b6d08c22d8a22ec47908c2117c22c8b4716b6427c03f8b5308ba2cb223cc46f16c2119c5ab807f05162ca2237cb3908c22cd222ec4a107330fd41cc43c3939611844e343a187420f0c5b68b3b052a291a226c13f0cbe09f42aa845288372cc40988ab08813221459e43c38c6a0e961f783a5040e2ce21d2c467040e2cca1d0c9cb139a18d423389c4873304ac08e435b85ae143a11fc5e7047d0d1e1b891e1013a167a11bc23708c2)) (q (ReplayFast.packedGroup 6 0xbc002805908b23654184808f1769027e1208007005e016425d842f000a027c03f824704020664152409f8482001c017845f00b2028c1dd809f213e2b343748af281470904003802f08b2016421780890146082c1e88af4814701641208007005e365404fc42f05920a9202cc059013e09040038005094a028c0878a330ebe27fa087c241000e0426230802e80b3016430e809f0482046c003802f0976028c230845f0852282419281311429028e120809f000e00bc2178108813f12941208007005e1184051800505e60164217809f039a1a5c16c812f021d07362308309181904be30a876d02da04ba087c2371a2e0c045f7409f8482001c017845f08c2028c00282f300b2046c20784bb013e2bbc2f58c8f07ce2be204fcb1505b6027c3e440f7813e1eda051c241000e001402c802f0c3a48ec2c080a301ee11040bc90d081ef118403f842f046e2ee484f884f1959028e1208007005e117c2308059085e0afc577909f0399018e30a91d905a901661208007005e10bc50d8241000e0014017842f00b20c245fa40598482001c269802e800f001c6ca800700b2129403180a301ee08a40878a33144e345c25d8a1506161efc22f84d50a422822087c00701ee08a4051806300b211841828a2881ef016495e40a38146001c02c89b5257608a407b4063800e01fc31a923b0f76187416f84b30d36046c0314109936a03de23089b08147016400389a901460c1450040a393fe18d49594059800e365402c409f8ff6200c7f686fd07490166345805880c71b7c17e8429084e221c2918489092a1014965825d04aa1b4c27c82710b42163405587b9018e0d5202cc4c1094a15d400382af00b208d403f82f9057e1b8408d87bd0f7e1c1c7f98063245e016c3708c0d14ea46542ae83ef0a050166157800709820afc2528059021213541cc83e5046e345c0a98bef08c22faa02cc007055e0afc26085750f821f7c3df90090f7a3fb491d85810982103c12082d718ca056c0ac80a3013e01641778a5b17722ecc854909f07ee2ec202cc16302c2016407b810f0e2a14dc464812b11dd0abe34583648453102c08d823505f2460409f86790fea36640a686570c3e037c04580eb01a60abc07a8023045215ec04d4365800e18d4260811b06ca0c141e043a582c23fb434b816302da0e921e0c13117e248ac07f436589822b8c57282db0f9611a41b243999806118460641098f7e04247f9805b180604ac5dd436595b248ac56d410989821ef43df8fed1fe63f5c0b082ef17761edc56540bf977a023e374845917f902265658adb07322b7a031c05b1821001e0448063000e26e408484f1017d001e0318089135e1294084808f089e269c22c84651362001c4d683f507bd023e03180bf0113042404484f100c61294047888505490b2622c86e9159d0a9658284591619080656e845915bd023e25281090112113c26080630a1e106c04787ed059a0ba41e1408f960a119400387c515f502260318109011e022463982a50972080414581cd87a22be2044c0630112023e26985f30591022603181cd02120b7c34d840b011208d48c084a1092e04fc04780228113129403184b906ca02247ee436580c6080215fcae308c22b7a044c28b0b322c5a031c089094a042416b82bf09e2113c1b2849f00c60f0497b844f093e0b5c21943c1800e211483b8a1880c7119403183f7214d0d9615f8089021211341b283c0889b042404482bf09e246b409889f686cb0d944fc846513e90afe04484a50212121c50d884525620a9425a86df057e163c41a844d214611e2243c0890c8d113e16f869b094201f21e1d16106b71304252859909aa0ba41e140898d160d6c04484a5110a2ff21b2c6050c220b7c22783650b1e142c126c6bf0d1d0226084835b090e119422c84a5098204c44428088800f181430882df049a113c1b2858f01ea142c00340898c220b7c5f98c0517ce113c0558365081618142c780f50d7e0222243c35b08ce12944428c0e86b71a2c08484f106b6121a278c2fd0daa18448e78265086211fc86586d0890f13045fa8131054a2fa21adc4a505fa130408484870daa18448e784311a6611fc1f786d109aa09543df852520120d6c12d4487821213042338bf502620a945f74109894a13c408489af136e3f7428987be8213121c08484f10a2e1e1c1638b048a2f121c2788515894a143e4428ae6890f042426084f1094a090416d850f05d21e1c44484868a270b6c8048ff322720562287c4f104022b7422c846515be137456c410989e21294572810908fa2c62084c4f11606042422c846516161374578410989e20422281c0f11f7513fe30286490f0a16e42db825506d648b434744f189e20c149628a2108b211945008a291416137483b8a3689e3129418284f109fe1a2c280c885182113fe18284e908b211943458c0309ba2f92279c63b181913c618284e908ce1a2c60644e98d162fea272c49f05fd138e328867889bb181432487850e3e0952164c4d31611073616484670399134e22c8461160112e6567846715a50c2e7f9917f0615095e12b8025094112de54c8467155506c63f981b10a920e42251c81d038213fc79244a1846a4604041849782a22132247c499094a1c92047c08f0299080656e846715c501de0a58077010507f634e82fd1cea0b7411780b303fa) (ReplayFast.packedGroup 6 0xbdc1798b3c814b12943b940a3810e409c5994015826e0052044d0092492409c510406985fe0a4441e406397e20f9c59d405b967603dc5f2403d88022cba01ccb3d01ee2f9a002c03d000a029401c805b15b6137c558405b898204c42fc8b30807b00140528039007a079c558403d800a029401c80a300b600f40c883050bf22cea01ec063022600f2031c5f9165e11a459c405b894a17e4204403d8bf211ba002c4a5014a130401c80a3000a00f402d806315b62afc1fa87c509fa0b4c3df8ae5201202240ac92d1020e11842348adf0472207c97d80690239018e02d84c1026203fc5f5881f1766129426083ef00c6135408e8bef0f7e0484234900917b609ac17640ff898204c4252846117de018e26083ef108e135482e820a80b7129428784a5098204c44428bf2807b129405280390146001402d8abf05a614547ee87bf2012056c0ac809d020e1a5456c845f08d22b7c01e8ae280b7029426080390146016c03180ff022a0c146014115800a117c08a8091064a0c041fc838b03c629d42d3876507de1faa08ac30517c903fe089803d07de14ec07f4063894a06440b98237064a0fe47ee87bf20120bb4097930080b7129402d84c107de14ec280405b815612c403186df00b608dc048832507f20e4c42e814f0ad1016e02d85590229018e25284c100c6183c10a820f08be22145f34215896212947fc83ef020e11ea107c55918090226416823d0111082e416823d17d632b45d94201827605320e6c885177904663b2838e814b00e405189a9094a04644fb87970149046608c89bf1042280c25284bd06423f7450087bf032240244ff82ed08c211a408381cc8233046425e8321140209940b992b4823302ac50191ad094a0fbc1908fdd0b5613d450087bd0f7e27947f2900920360bb43168107023227fc2308469039b27ec91589f48233027c3078118822702441fc832507161a7420184cf2456016c1a1811300ff054403f41cb8c96027a01cc68b007100f6201803c80b7024419283f924560e2c1a181748073028c01c81cb00b6211414f89c280b712940bd818b0d7a016c0e5c29f1345016e02d8fdc821f0a7c4e540398146001401c810f094a072c4d681cd136e07a625e84fc839b11f44dc82830522269c11e89b4839721140f4884b1092207c5088461142a08f41828a168073028c0e58201041e0b940e6820b0072117c10a84690806207c01e89ee842b12f43758a288073129401c420f83960734252820b032205cc1078291144d083e22f80399fba0fbc01c420b85d6073414789a08397129405581cb1fb9080625281e9a146483a0e6c005134a0a7417582e513c6274440f89db060a11844f0819113bd016e3df87c71fe61bfc02d8615058627341488191139504be083809d09a100e63df8ff32012016c1478039052226840978fd925ba2824083809d0d29072e3df8005134a0a0c23e89a71372072c14889b483973fcc80484b10322192c4db809f0b060cbc1a3412f8322267a07bc2f301820fac37840d19e362cd2051c0d10146129407b812f13f103de00280f7094a1dcc091412f8f522cca091c7a9010d034605180d1024627e456e877b17d1048e252800502461c9c80487930f7e02942608574814b26a44fb80a503d1048e091812e81a3028c25281cb15ba00145bf89f9060a3f7444283ef09d21efc5fe900904ca16c495c809d01a1072e05184a5000a03dc002933908ce40242899027170e2e1413281c5910a2e220d1c4a526761c4207bc4a526761cb2051c68b0146129400280f7021d062e252883b097a0fbc97640a38146129407bc0f71fb9028e00289d9134a119c4ef80a3060a0a7c4f08265010d05ee14f8086825f409c55f412398ca0bb45f4810d16f9043e4d2884513ad03461fc80d081ef1efc8049027051e265a068cadd14da05ec0c540a3934a41dc4f1409fa48e0be410a802280ff12c424d839b03b101f61f7857280c7183c0488443064a0fe442e85950345016617885ab0e1d001e12c858709090016252807d0482001c017800500fe027c22c80a30482001c017845f013e001403f81cb00fa016425d811b0c2e4354974817901a20b9c16590a70882018c1f28581013a0eb48408ffb142d034650089f5038a323c4fb40a394421d7c4fc409f813e028c02c409f8482001c017800500fa01fc06880591b2a027a068c241000e00bc22c807f00fa016425d800501a2435491d86f502f2160411984410a1a280a068c12313f1027e22c8a231442090c2c485ad05ea0b64068407f80fa01641208007005e12ec00289a900fe26dc167809f135e046c30b87e7007626b41fb8c8f1355027e120800708b200ba03fc241000e01f402c809f005e0b7c3f88459135d01f6252807f0482001c017845900fa001402c84bb085e4a946ca82f301ee0bcc97892ff0c2a1e54047c0910eda041c7f68d8880ff0904003800505e6016401784bb085e01fc04f83a3024205847f6876d24fe023a04fc241000e001402c802f097610bc04782cd1b2a11dc152408f9b2a080203fc07d0482001c00282f300b200bc6ca8459085e0804581849d159d01f62528241000e00bc0028059013e1164051808f00fe01f40838f790e4640247f2876f0c2a083a051c61105be1b541dd91cf08621a4c23f91290da20ac4973923f21fd023e04f8241000e)))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3c8900906be000417084670b623d9404e810722ce218c379858102060a1c5d98bb5227612cc1898424817b001401d806906be0004148829501dd01a605e80690012130425280cb07de13543de8fe5039a37043d540cb817a032c145829514cd032e2ac8008817b01a405e80090982001401d811f002e02dc09782e902c60a540be84b680d302f400282e1001200ec02184a5096616f436f90490b2209d403481c505160a5452440bd8012129414880bd110a1eaa05ec043000a00ec004829105c212cc36f90490b2209d403484a5050e0732034c1d1045e024417c8017034e41a406d87f904490026002803b045e12940048069017a090409e9338817b00240348a33097a27fc166804313be49e450f83010fce2852034c009000a00ec03489ff00020d7c4ef828313dd01a60048a35047a0026002803b019601a44e980bd14020b6c0d481fd001106a6002803b00d202f450080cb13a60b7411786db140606a44f28dc11c8a202a0d4c22f1ac6010205ec0050076032c03489d3000216f40d440698196001401d8069017a0664145846713d5066616e81d1045e010401287cf1065041623e89f281ef047c7f089e280d3032c002803b03a208bc021809100d203dc34e82fd020a066410a811b03cf39d43cc92150299066614589d0820b03dc002881f020a11844ed40f7800a03dc082828b13e603544f84105842a08bc00a879910660102034c0cb094a01a436f87bb0e75032e12082910196045414880cb14024034401879f00860c0432289f681970a4412080050076074411784a505c21f4c4fb819906be12f423389f90966032c3e287bf20120a8c24a925f0de5032e1af82fd05c2074408290490d6e1bcc06585970bc20b041714199852206640d4c46713f10666002803b0522280c8d681d1045e1f4c4fb82e10086024425986df2092165c2c882750f8a1ef47f28dc113ca0be40d38991044a43141994185812206a20bdd2a30b6e0c320b9c0f3044606940b8410f818e03140488175002a1e6419591af08520e4c09f91b705661202034c03b000a0d7c1458295131d00ee03484a50f5201a401d868b167101a601d8069053e27fa034c9cb007700ec14b8068817b119c4ec4069807605ec05e403b80d2079c034846700761a2c599403b808600ec03484a508c21a2c1f78b351fba207c3df8b212012047426d8f6480d31294034829f07de16bc7ee87c10fbe403c4c84069894a26fc85180688213271c40f89c480771294002820f0dbe0424087808708c200bc0e284c1094a0b3420088c3007608641fa8baf06b22e7a087c109094a0a4408781698f522cf2087c109052203fc252810b87de1d1c2da84088213042c043810913a606144f1410b821620ec50182f5137d042e2528291097a0fbc26a87bd1fca280c36185b5137d03de4f080d513c502f64e98461005d010e25280050216010c05e80f7097a043c61682db1fba1f9c60b81fd10862e4a07bc043017a042c08780f68247391499c40f781ee001411784a502461a2c5f28b7b1fba0b7427b4123894a0a445f2876b2019043e0858043017a00141af8001178503de002822f094a3f743df8ff301ee282c8068e4505ba275207bc35f13ce0a2c4fa40bd8086129405e80f70f522d1a07bc0bd094a048c05e8043094a1ea411940bd808627d414f89c08087010c234820f021e03dc0b4815b094a23f46068bb907ee3f7408e80bd0de103de2348043021e056c00280f7021612f417e81d1045e129400087d3046e0fec1d086f10f7e02dc8049175044616e40b9809d25ba16c45c24173845e112a087c043000a03dc0858469097a08bc01a835f0dc23c2c113810f07ee081c0208b84821f15bc37084a507ee13540b98a731802157c087417390860a3c554415b85de0ba45dc40438216001407b846907d612f411784a509aa1efc02189df000204f2021c10b01ee11a400289ff045e11941418a1f13de0d7c0ad881f0dc215bc021833b044e3eca087c33b1f6503de0878469094a05cc07b8b3882e705a4087c46913fe11a4087415b944e207c50f4069859a01a2085c005021608bc11c86df02b630bc2b791951509056e11c84a5110a129423e89f4821708e40858be7053e2d2a085c239097e042c5a3819917c5042e11c86df000a05cc230802f02b60d6411f88e316f6042c5f2423f897e0b3406a84771691056e2528461005e12fc0ad82d3046614ac23b883884670a4459741738dbe08e4002817306b208ca11cc23f0471090e25f84a509f508fe25f84a508d20fdc26a87bd1fca45b411ec4a508fa27fa024c4b3084e0124211423988d2303c1fb8207146908de1f8883e846727d406a8a0a845300140e892811f960a9c7228c0d06b62f6209eca331f0a277a04cc85717e5000634e822f05fa085473a80990f3216042cb829900023ffa03fc69d099e100c3348139027a01fc0ec414f8ac6053a0eec4c303b9003e006800e81ff0ba407f4215815e0aaa082c2ad0209083e0ed8004805f09040174103820608fa056c0ad05a105f626683a6801f003c0be420b8992149a065c69f0195042e3da810a83530fe419281a883c721742b48392832341142294173940a28343d989c082b72e2c04387b3172d053e3268690817f02fc6024131970a11845c0412f96fe119c5c2411593a627e493c8a0081ff) (ReplayFast.packedGroup 6 0x1fc4024803901320ff4187402f8d16005a003cb3b16622904597855f000d005e0028017045e002401d8069137e26441f785af008610d450082db0f86160407789f501220fe4885832513f2116401789fb249620943f54043800a005c117804280d3021c0c5404b81220fe419283c508e20f1c42e8603062100ee0028017045e002401d83ef137e27dc2d7804b0e622802025c9f713220fbc00282e10096280c1d787f10daa274c06a807d050a2792025c7b3137d00ee0028017045e01a401d4017894a001406b81d100960fbc25e801701661f4c50084d503de1efc2c09009221e03a43964017809612f44fb80e70096001406b89f7097a0fbc00484a5030e280c2d584d509ea1ef44f2904d0bee005a025c0d70096041400281d10fa603dc25e8005094a0fbc26a87bf1c8a0b7404482bb13b1022604487be820b00140e887d301ee12941f7820d01d312c405990091fe639148ed858303ee03a41a340f7800a129423e8a3703fa04544f0404b81ae012c07b82cd094a12f47ee87bf05761f9c50740f7894a4ce400290091fe639148ed8fd90f9207d40fb81070bd603a4214404b859a00140e88009094a043c048804b01ee288423e848f146e041c086869d05fa278410a820303cd03de0048005030e0b342528fdd02261ef43df8fe52012409c07b81050512087a025c10f059a001400484a500963f7423e848f0f7e28dc08390090d3a0bf496e809d022a278416e8215253a3a0c8878e750f320a6208ac28f133d012e004800505c242842c084b30d8a183c0c3809103a212947ee87bf20121e4496e8fd9013a041c0fd8429084e012c1898407080a1e64096801701e60ac408283e5253a0a0c89d89d6821f00240878115141611945104115800a12941f78009030e12f426a87bf20123f643de8fe5059a044c08680f708ca175a089c47d1445043e1f7800503a212940878109097a041c3ce410f88fa28dc0878649099e1e14201871c821f282c22f8a2882130b84307831f0851040e3e48ef31989035e00484a5000a010c04383ef097a035c21a8a0101de27d426a83010f7e20ac08a40ef81de11944fc40ef80fe117c4fd40d78086021c25e89f701ae039e4138a0081af010c04383ef0012001417086d50fe248844fc80d508b227ec324882f20a6064c15e814f0272075206ac9f913ee0fec4fa80d7253d021e25e82b9000a01a405984a5010e0fbc26a87bf20123f648138283020e27144de86950212117c4e04069897a0b3400484a5000a0adc034407d8daa192c22a862b0ac61792034c4a5010e0fbc4e184d509fa1efc4e6900905c2409c3f889c48087129401d83ef137e14ac501403b894a0a7c246400980d20024002803b045e010c04880e700fa02cc1fc81fd030a03cc05b810e80fb01f403480090982001401d822f094a0fbc26a87bf01aa0b74722820718190356034800901ce0fbc077807d098203545f78b8509fa040a06ac4a509820fbc26a87bf1fe603545ce833d175903be03e80690012130401d8005033203bc5f78b8509fa3032077c2070011039e0348009000a00ec11780430122129407380b307f202ac0c280f3016e031c08782150046102c0778bf4821f12940778b85014a2fe2077c3ef2585039e004868b00fa01a400484c1000a00ec1178bef181a303c073864504521efa06ac283179607a45ec407d800a00ec0e8822f0fa601a400484c100860244252807d02b603bc17e800107de135437887bd0f7e02dc7f690090f2245d40b085b70b720484087811301aa2e12089d027179e0a0c5fc410f85c20744259827502ce1aec2c085970c5204b41898405054644ec5ce40ef80fa01a4004815b098212941f784d50f7a3f9407790b7181d03be00487bd1fda13040b081210f7e4024021809101ab454c7ec407d800a00ec0e8822f00d20024252835f05f2005c1f780b704864b0c607406980121304002803b03a208bc252806900fa1a7417e80d501de043c16e82151cea0fbc3cc831909aa088c90a80750f7e39141cc84cf1fa613ca087c0690dc203bc06a807d0012010c081810f07f2054c27586e707de3f0a087c4c1094a0fbc26a87bf1fe640348f0858716f9040e370803b05fa00242608043094a2eec1cc84f31fba0fbc26792a702261ef408e85a917e24134090839710c23f4a077c0d50076001403e8069001208bc02181990dc23c2c077818509d61b9c7c740ef89820fbc0778b870a9e2df2077c4a509820fbc26a87bf1fe640342308c0281ab01f403480090982001401d82cd05160a5406a80ef03fa297c3f38a6481df010c004828b05220b342608b7908ce1f9c5ba830116e50356004800500760ba414a829100d213040cc800b0662295a05ecc11104e2fca03ec00501de0b7403480bd01aa00ec11784a500fa048c60840ef80d202f406a80090982010c230807d1712304437c8c0505a61f9c3a58bf280fb002425280bd00d203540e682ef0c6601f206ac28b052a29941638a66817b01a400480050076074411782f9033202f41f784c1094a135412187bf1712407460840cb85f207441178091002a043c0b940bd85220a5452c80d514ad01a600480050076074425282e100d20bf4000835f017a0fbc0658b6f02620bbc08e84cf0bfe124c22886f08197002425284c100760014034822f03a21f4c05e83ef09aa)) (q (ReplayFast.packedGroup 6 0x34da121c00517a509060028d0e847f00146db423d800a422211cc005123508de0028bd0846700144474229800a2aea113c005139108960028b68843f00144bb4219800a30f2107c00518750836002846c840f00142394205800a11aa100c00508e907de0028b2a83eb00145e441f3800a2f020f7c005176d07a60028bd483cf00145eb41e5800a30ca0eac005143907360028bf6838b001462341af800a31220d4c005160d068e0028c20833300145124193800a2ffa0c5c005189d06260028a06830f00145094181800a27b20bfc00513b905f600289fc82ef00145164173800a23d20b7c00517d905a60028be082cf0014603415b800a22d20abc0051705054e0028ba8829f00145d5413d800a2b4209cc005162104c600289b2825f001457b412d800a2b82093c00515fd048e0028b0e823f0014439411d800a291208ac005147d044e002899a82230014538410f800a2a92086c005154d042e0028a94821300145454105800a29fa081c005154503f60028b3681ef00145b340ef800a28ba073c0051851035e0028c0a81ab001451840d1800a315a067c00516d5032e0028b12817f001448f40bd800a309a05dc005172102de0028b44814b001457640a383a24a4480a40078996001a04cc6592179025e0028c0881131a7c35080f4810f147c2b44043854e42ca009c00500fe04440028b3713fa010c0028b83002630242b68c068087001459b8bff13fa2e0c00285af0182137c78d8bed0e5e1ccc80486fb204e07745fb804317c102060028c0b181218c4603407f80120014009807e801300145308005001222d45d189dd098e0ba418384130eda1dbc7f68cbf001702ec0b04009800a0204043828f24922a6c4cd800b0e5e131c0044087800a021c183842a810f00141478a3e8103020493987ac810300140d7407f83ca2ea203ec00524de49c203bc6e11dfd01a6048856e80c70014629405b800a004a02cc00502de1032024c00517c22e441488c26807b001493d403b800a060201cc005166e033c4fe402f869e020200bc0b701b60e541f04009816e32ea003c52920ca077a002c3ef002e00bc01c8005000e08bc01d81d10fa600241fc803d03fa012426084a509aa1efc8ed8e4503ee492c885404997f602945c3403d87de00f2004c005000e0744117803b0fa600240558039005e005c26084a5041e0fbc26a87bf20123fcc01e81fd034601a48ed8e450f923f2415481f70bd60d1c65b80490576130425284d50f7e3fcc3e4900923da0b6c34b87bd11d22dfc5da824505de047409380fd0de2025c18140498c96027c2f4818902fd00f626084a509aa1efc280803d1f0a1be201ec1d10982129426a82430dde1efa01dc039000a001c117802f002e130400484a507de13543de87bf1fda3fcc01e8049007601640028bfb014a2e1c10184dd259d00ee024802f002e130401d80bc8093002401e8091002e1304252802f07de13543df90090072001400381d1045e0b840c3803b0e32085410181cd017e0474302840b02421e640a6810702ae02743f288630db2178c1a08076807b005c26084a5005e0fbc26a87bf1fe600e40028007045e002401e81870092016672282dd04b219ba024cbfb08ca2f9201ec02f007200ec5f3846517f900ee00b84c1094a00bc1f784d50f7a3f94002803b000d00e60048005007200f4021c0b3009500f60028007045e005c26084a5007a0fbc26a87bf20123fcc72291db23da1f2416e81070bd6492c214403d8072001c017801709820024252800507de13543de87bf1fda402401e8501110a010c02492ce8087024411782030c962e1c0658f65020e053406d917504de16dc1278511049900f600b84c1094a00bc1f784d50f7e1e4480480070012001417081872142183c2c0803d17e644ec18983170852190c5c4403d801200140038187002e130425284d50f7a3f94017803b9f9601640e64039800a001c11780170982129401c803b01d2081201dc005000e074411780390fa600240178017094a2f94280807f007500e60028007045e00bc00b84c1094a20e426a87bf20123fcc021801709821294017883909aa1efc8048009000a001c1178039110a00f43728048807b2f9401dc45f180500e631181d1094a061c08481071eca0712003c03b000a001c0598009009600140048017000e49f4258802f094a016c01e803909321ef403e80631fda32b404c40638c9612c43df90091fe6160c3e48489068e17ac355832d0f9a1a3a01ec4a5000a49f402d84b109821af401e85c10dba205403181cd0dd20e8403ec7bd0f7e3fb42ee80d080c70c542f5861304e61f240bb87fb0d2215242624007800e00ee1f7802f002e130425284d50f7a1efc7f690090075001e003802f002e0024252800500fa021c03183ef0012024401780170982129400284d50f7a1efc7f690091fe647b41b887c9020e02742f592e908520cac0b480890132047465681210cd2034204cc3b11641022600a814d0402048401181f302be02dc04d408785c21fc40b4407d805e005c25282f70d7a042a034c46517f501266088bbb08ae19a2021d1db020647b2003c02f002e1304252883909aa1ef43df8fed2012001c01dcf1b0145001e00b84c1094a00bc41c84d50f7a3fb4004800500763c6c003403b8982129441c84d50f7a3f943df82e10c1e) (ReplayFast.packedGroup 6 0x29e01a8412814b08d402d827906360be4068821f01ae0d8c06740a3872203640044093871a18bc0044049826205f402482cd00b6005400080ef04060a5c2724049826205f4113805b002a03bc14b87ac801300240b4403585d221d43b6876f003b3fb4005c4cb05d2002c65d4009806a016c073818905d2007404980b703e621d4052801500920104004409385120412024c015017a00d402480b7052202ec020823e809302f40248093051607ca049c05b01ce0b7411a870324c20622047c4c705d20b3c34b8ff105fe1db43b78fed02da40240b083710252024a004c6e5001101be25780a70171010e0378cb28003085434e82fd1cea1e640e88015000207f416e80a9008606042d280a3013a023c04b812583d20a24087408f895e023c084816f051207d2021c12500850666132816e832f0b4c1668156816b04ac0c5409b83ae46d404d8223205640b405a41959d823bd20c6cf7d0b8e3dfa0c1cef703863df20c0c2f9219105ce08781151a2e04220b5c2f90501056634c869701a104ee0ab81cd24f2025a07fc6dd00f903ee2e0829c81d70fe412240b98b5a466c87c8fe90172202a071c56b211e147498840d981b20dbc1b683571c5903660c6837306ba3eb205fc11102e6025c07e80d902f9023e2c383b304b1005602d80bf045e005407e8225044e00142658f11011e104a00ac01501c605f40ea805b01de1eb415d876e81c708bc010801700b600540718097039a0b6c07581671e1a1fec7f6827481d7030426585af04ea1ccc39a8757101e084463b8195032e035c18d81ee81c7016c117801d01f101b6899806d072102fe117805b054608bc07580f100b603ec01082dd002a076c07f80bf1f92147c2b5854702d6038c0ce40bf81d6076c117801501e2008416e805b01f603fc027801702761b7434380bf25ce133c36981519aca1f3209dc43f22660c8a07fc19b1f92005c6f98825017d03ee37080370ade3904151836f1f7503e615680ee81eb090407e82f302f9036607d816e817f016c05f80170abe036407e819302fa16bc1f680c10ba606840ee40d9800a036411282cf05120bfc0fb8d610edd036627781d508b6066200bc113022213bc08e4015802a046c010401581d608bc00b8159002a120c258802105ba03940a680d901e204843f7863d01ea185c985818281eb12c40f18039083e45a201cc42910ba42141c9401581ca008400b81bf0652056407580d901e2005420184270c1603e40a6863d0136122c1ce80f50aa20d04390401580420b7402d81bf002e1a540ac80eb045e07c421385710bd6078c00a81d3030203e40a684af0276008c0a88e05007203fc65a41f180420b74075841d26160534090818380b608bc0c18181000a132c3ae41e380b6060411f816f09be03f20dfc01701d610a401083170c3e03c40f1415981d60cac0ac8020802f06fc00b80eb045e016c010815901e20cbc15241bf81d608bc25984b100420fec152401781d608bc02d802101ca03c415284d1037e1b8400b41bf8ae24354248853f0791005e11780eb004203c415282a3087e418c1d5822f01e203ac1578017055638f41b68e40802f0394075822f022200e400b81f1037d0abe089855f07da3eea155c2ab055b13bc11242ab803a0fb408e81bb1e9d0a8e0c481690546039a152c6230ade1b8401b8e411f760dbc0e9818102d20a8e00e80b683a703bc10c84df044902a60e980a901360e742ce429fa3be07ba14ec6dd1f150a66997836906ba3d8214bc82b0edd0a1e8c287b6850b016c09c4257846a095c8b4423b9fea47820d1c4e7242d061633f8200815f04e42f7812280cf016c370404385ba0b141a58067015e010a0c1c17d02de07bc0c985fd00b6025c7f98258830303bc0be8187095e161c00285ec817f039c0c480bf034605a411d80b682b302bc771415583de0a340b340ad81fa065c0f740438552383a00bc0fd02fa12c4192827502d2132c2d780c10e660fb437d81dd07c6005c0c98339015a133c31e8fd2807b060401e80428097045414a81228087010c02582e900b608641668db30ce9010e02d809702de47b4395880504b100f60c0805b007a1b84021809700c60b3419a8159095206bc0aa81850add0556189805b0306039c2ad81548307024436540438626060401e804282ab3acc0a583691c81010e021804b882247b2021c1671cd204cc75a85eb0be216042c481cd02ae04b408d80b3246d00f6189803d009647b409987230b0216247f69311025a02cc88581ff008603b406d83f904ea05a40e885a504463c5c1de818280970ba41898f11007b016c04b82cd066a05640aa84a9013a06bc18b804b00fe1b9401e42759e3603f2139c193195a07ba0c0c181085e016c077817d059a01fc8f690090e561dbc40291e10b021edc64b87ad0262061c11380b30b0906060cc805b01de47b43958805095e05f416683130d4a17ac139817704ea05fc93c828303aa06042018423027e194488842758626016c077817d059a12bc8f6872b100a1a94139817720121dbc13a824105fd09d6271925684e717ac2f885ef02fe32540ea403f870a00fc3c442718cfe08e2002c0051b090086002802084d700143594265800a21aa116c005045901ae002806a806f001401b425d800a3462127c00514c1093600292aa848f001494a4245800a))) (q (q (ReplayFast.packedGroup 6 0x10e475e80471dea19fc0e381b302063b6c05480b98faa440c1e680af828a3a52054c7d91df61a0477f4077808e00c4777805700f201dc1c08ef50cfe02a203bceff06720194051851d0d0a02bc3c587a7031a064433e840f00ee3bea057c16b0a7215041e98ef91db639dc3638e7c815314cc0c6808b9caa05aa03bc05b2095011e77e867700d500e620a8c5b207605b2018c02d00ae00c43c1870923cd00c619c807906260e3c62d8efb004219b4341806b1df9008602d8076803f0a540844015846a0b7400a916703a2085488782f901ba07ea00ec2e9059e0c1c17f808f0eda1dbc446801c8033016c00c801f0152008442282188043008400f801900b60054025817280430084045801f003200e4207805b002a02bc2718245008e05cc01888010fbe042a057c01900b60054122801f000a00e425385ec8153007c00c8039002a0a1409784a7050a161c0648130803f0054096805b012e005400c805b048a00e425382d90d4e20043c9816f0332007a045c08b02fa022c135409d827a0a2408a408b8032016c00a85a3048a022c01c840f013a025c0b78111094e0b6435388010fbe02bc05c8031015203c205cc1ef00b6025c012828701ad02be088840f02ce1b842f7855d1f9a48cc7e3409d80b6022c183812481170054142812d05d2006426c812e8033016c00c802101de005409c82d7012e4b4c04582e90eda08947f6810f013a07a411a82f90e0e0344071818b194604841d1804a813b4b4c3b68fed195a062c04e8fe101a10276012828d00c5022e00a805b003204e418480968033005404580190b1204b200cc08b002a04b400c8039094e0b6c35387fb0ea6022c109817c8117006401c84a700b600541738ffb05ce129c119813101720d8c65a80cb098e065c05740198072129c00a8019044e00d609887b710061bf440087df0ea2016c0ce80ab0b1205f416d85ed25ba04cc1508241049a012c04e810703c2072c0bc808b009a0c9c0854019802a0b6c01c84a700320ba49698ffb046600d200cc039002a0b6c09687b710021f7c3a887fb1fca3fb402d80fd033a16242538697004204cc08384cb22da042c00c80d701220aa4153811b01c6064c43380a502c6057c150812103c20e8c13b81790436069c12d90851bb502961ec83cf0fed00662c48133020e1edc3fd8fe51fda050c20784cb22da035c34e82fd023608d412b8e57042e483400c8dbd03f2029208dc1ef195a064c01281548217056c078c1690ba900e601c810b0336071414a81cc8073066c01c40e5825a06a47f881308073005402d8021033a1b8408d81a1012203c40728039249e221c19482450b46128c89a8f568343016c0ce80370096025c096858902b608ea025c2950096018c1838176833b04540878111060e044a0aac23f02aa04420cdc02100b600540cd8d95024f06bc093830703a9066e6ca81cc82ab08fc0aa41179e66045c7984197804a06a20c8c34f041906361a7820683130d3c18e4185869e43020c0c34f040905b61a7820082d70d3c19f400986d200220b4c55f001105861b3800882b70fb4004415386de00220a8c463001105061ae800882530d5c004411986a6002208bc351001104161b9800881cf0db400440e3804a1d5200fc4ab003d03861b98184810f152404340d9802a07fa01fc51d007d031e2578582817f00340db407b86c20022012c07b01b2016c012881f027501ee3248025004201ec06c80c7032e02fc3c285a901c215840c3842d04961b9405580b1044204d41eb40e185d2009405f80e1032e073a070c17f02b6029a06cc025049d031e0a080c7034a05aa05fc02500b6054c04b828f021d026613a817c80f7009492b824e808f0cf4122853d03c900960238c73004a13fc32481ef01fa016c04b817d225601ec2b38121017e077c13d872f05760732023c02509fe31cc07a805b01f20b3c34b887505fe0124005c76d0ede3fb40b6800a804b016c3248107004a1374639840b20a603d40238f1101f1011e02d817d012e03f4060874904ea04b439782dd002a05c47f9903d008d0096267802501321e142db836b0c0a095432480d920c6087434780090a3a041414c40d9804a000426780990f0a16dc1b5860504aa192417e80d90816045c34787990a3e09fa06cc10700b61a3c5d0851d001203c4071803d07da09147cd4025899e192406c8025054e094436981510d1d036608b811b18e603640048649085e03843f1868700f6005c08292d901cd04160a3819081cf4be41b08670804b31cc324802501c31a3c129912b00f613b400b402581b2002426786490d0e054436982b1056a4b9c96d802500f615ac2a38453028e0a6206cc22b054e0ac407086490d22150c96d856a80f70054118403180b60054048834f0b4609140b9807b0062039406c407b839206f42be81188063016c00a8173048a168c04880311c8e07040738f288063159402d8015048a168c0108091069e19b4342868700f6039c12d8117066e04146fa8e43006209747134105837607040358ee50eca3c3a073c015012215f487f800d01e246ba06cc66d1cd613846eb857d038e3984732802d0d0e097473340cf887210dc76840bd9d9e10ec7b740b79ee202dc0c640758aaa01d483c40bb888a112414d40b79ee217242e58f8281530fcc0044025804a3bcc7e483b51995) (ReplayFast.packedGroup 6 0x3fa013c6dd004d001e372806700321b94003403585b6325c40087df0f261fec8268fe50b0e1a5c256839722da0fa42d584c9106e406c1058f550c7e44ec3d285cd07ba028408c843d00ba030c389816a80670ba41044031848e09340be402f81e6024c02280b68023033c05e400f9c22384c08c8e16800f15bc01b8f80800b001c002805b001e038c03f800100960672007c01900b6001c00280e301f201fc00b802d052a05da003c00502ce001c0ab82930221001e02d8097003200140b382fb000e000409681110dc216248ca917b1f0d001e0be80fd05e631cc0c9805b012e030400387490259001e00c9193197d0016002817d001e0e8c090801101fa00bc003816e805f00441d1831b00e2006412580b1005e03f48118111211605a42d78f7e805f02441fc806d01e5004600c805b012e192c12580250406044409685890f6e345c400816f0fbe02ac085809f026a0fe405f400f800a192c0128013032605f4263801900b6025c257869704960bec09d800f02de09641f48587072e09243fd813306261e9408383fd03d9003e92380b1015612c4008809f02ea04d40ec832f001e053402684910796036c13781eb0ed1007600c84af05b63fcc64b87b702de03a40964005803a016c0128013074604840148005002600640168875009100b616692d3060e1dbc047882b035100a600282cd01de162c0c5401d859a016c012801900fe080c6ca83a3024e0484254801d01de0ba4265873e803b01fc00e80491a2e00d40c340158032016c00a80fa804f168c1228f86803f05bc00f820e8013035c31b81ee800700cc6f680030cda009c08281530282002477a80651de23bbc2a390f6804f000c03b80331bda00c40138ef5000600f40198ded06ee3bbc0148efb18b610543bf87a7032100a60138e791de9009e33f8003806637b40148ebd000609841338edb0fe600c2001c0331bda00e477a81c7020a00a475e8053000600bc38087050b861e9c3c6818d1db610bc21c87651de1000e0198ded00723bd408280291d7a014c0018027005a394c777804308723bc41ba8065008e038420780450b963bda023c105038e028a021c639031900e60198ded00523af402980391dfa09b40358ef1008606341bb87b11dde1c2401691e6808700cc6f680391dfa01ac778800907563bba01cc0331bda010c0dd8edb007205040048ef11dde4c548a44039806637b402383771dde00e40544047806600c46f64043806637b40188043006637b41bb8eef00723bec3418102808700cc0274029806637b401880331bda010c777800900523bd41bd8073005a014402391e680a300cc6f680511cee00a477a80551db601cc845804300ae031440c876480af010c7778057006637b4016800923ce014403d4057806637b40218eef00121c143d3808b02d9011e38287a7031a10bc8d7404380523bd40198ded008600cc6f680291dea0ddc018c0311de1010e0a091311de100a60198ded038e010c3ea802900ad010e0238061006637b40828043064a155c4088d0b227e141c2828efb1dee35441dc80bb076e0efc03281010bbe0652030c5350a623b6c0d98efc805300cc6f68029015d015e3d79103006637b408280611db60634017842f0eca015c7784061806637b40828055005d011e021839f006637b40828eef008e01840168509216a40dc0c24043806637b4082855700863bbc1c7807506923b6a03ac0750fe5018601981c71bd9011e2ab80331bda04141c78531069a3bf2021c0331bda04142ab804300623bc41ba806500c23b6c0dc8079008d01860198ded020a010c0188ef106ea01942ab81c703663bf42988061227e01e628281951dee1d0c77f4061806637b40e381050faa440c8e34043806637b40828efb0a0e010c778837500e6071c0238edb20f606c2023c0331bda041429a80b9227d010e01980311bd900ce023803306f202347784033808e00cc021837f0cfe3bd2021c0331de2011c0308389008614e477c867d1df6098c77f4043808e01847788eef008601940a48ebd18d61e2c3d38078811b018403283d301a639da045c417015d01e60648417032100ce77780331ca601e4778806100ca0f4c03dc0cd1ced01e6023837f1dea052c1388e9480673bbc02380430066018403283a900f2105c0644079830240ec0c4403d8cda00f2021c061085e025403280471d8a3bc41bf804303290186023838706fa0e0c77a8ef11dde09c474a8079008e0e1c77a867f07063bbc1be8ef10a6609c474a81471d7a0634030808a80f310e40a38ebc808f011c778812901da0192023cd15008e01944098ef90a8e3bd40b08eef011a01e2023c07b01ce3bbc0cf8ef4807b011c0a8803d06fe3b14778403d807a01de33b8efc807b05440238ded00623bc41bb8eef00ee041c01e404782a23bd43398efd1dea19fc02340798b8a3bda023c0471d7a10e47788ef500f20de477782390193052c74a40799d7a10e4778842f0eca06e408140478292011c6f6407780f2011e0188ef1008e0d12018c0310281011e018834d1de100c6023803100ee10e475e81b30d6102a673c8efa81471ec438491c6806300c475e843900ed00c6054814500ae3a54014802f0e0a1e9c0188efb083219f40b6407980f20532018c04700f215440188eef0672028c28e8e72815300c4777838100ee)) (q (ReplayFast.packedGroup 5 0x16c010801d048a004c6ca8023004a1fcc0d68cef233a06ac87984e7005e00341fc818f0f12000c00740258016006495b8f37012205a2011c05b007208f2010c05b03390076005801900b600740d681ab09ce068c006818f03050076005801909da4adc048842102d23df200dc0250011004600c820300020022005c00b00ce004404380690a92006438b8f870042387c0e080308017002c0028037001600ac0088549003615ac02f851b0d19000e0e080028037002c00881a505f2001400c805b003a006c05580c5004e05c404d401d802215242b2808900160694002804505b6016c00e8269010605d409d8fe1045900760d28005008a00ac00c805b027e04dc0d9876500461a342f587c90ff63f9400e83f9004e010403f804302f9007604880050032016c1c580bf0656009c020807f0275002e00e80090022021400c805b1b7e1fcc01e802523c615bc00580670ff203ac7c3403d806600a4027812c8053013404e401d80120074000824e803b36fc008c019003a00a406f8809012205242b590450a8a114c13e8010805300740148068802300642b38011046d00ae02d80050db900a600e8029001200941ea84470032000c02d819d049e02446ca803f007900a600e84470032000c02d8005033a1b7412f401d803a006402d80050dba00ac00280450032016c0ce810d008e44f4089401d82aa007407a800900320094009802900960b6c01c882b0e5e1dbc17f80988097016c07780b503d100e602d92a5005200240128013009e01240728229025a08cc0ae836280530024012801301ea00a40278049007208a409682330352131c1b14039803220ac26591d28053016c0148096803b002400e804b000200e4019804f024604b4145813c80730004033801900b600e428f91f50339012e02c801d8012016c0128033009e012c03f817d03de064c09d8cad003a1cba027c7b70ff63fb4026827302f90136120887480970024000809d025900ce004805b01de025c0f4818b00fe131c095800100660a12023c113023e0474037810c80730bf40bd403180b6043c2c385890212036408a400b80b64862004c045001200c401c800b01aa0a2c0bb828302fe0a1c024400b859e016c0ac830700164b4a01cc04500120b3c7f081e6806f016c01b400983de05f401c8193025600c465180390326002406b84c900621b0201cc0d7008a011c0e68045095e0b6c0be80d703de006402d86dd007216ac14380351016135c096816f1fe616040598c6102ae443c03e40478806011c2588039018e202a023c03502dd011602d809721ba0342021d16d01ad00f60da81168073490c14f40378032) (q (ReplayFast.packedGroup 3 0x52003c00500b6001c03f817d0326035c0ab82f70101001e0228067000e003c00f803501ae053c147810c801f0064005805b0dae00ea006c00300ce003a001c00b000600ac0029275001a003e005801900b606747c08169038e024470f400d808a002c006807f02fa010c6b6880a801b004401b40038036000c0198697095e093c0088d95005207340be81ef032604b41ff82ef0256131c3db87fb1fda1e9405281648007006402d800303b6004c00b8049001a009411e802d0159003600587f3035a33bc8ce81ab21e6467c273800d001e0e441c7907f07f20cda007c019001611740b48e8b07b63dfa001c00b0032) (ReplayFast.packedGroup 2 0xc02d8001000a018c0bb8167060e048a002c0670016006402d8f810aba0672000c003000a090c00480670002001c0b3800b0032465400b40078012000495f84ef01ee0a2c0fb400580060014022800d000e035c06a821f014d001e0038005008a00d42d5801f0166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30836 : (runProg 6 (evenMask 217) (s30836,get4 s30836 0) p30836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1145,(R (R Z5266 u79 79) u96 96),Z1145,Z1145⟩,⟨Z2107,(R Z5740 u96 96),Z2107,Z2107⟩,⟨Z2973,Z6809,Z2973,Z2973⟩⟩,⟨⟨(R Z165 u12 12),(R Z4326 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1412,(R Z5379 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3079,Z7091,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z447 65),(R Z4543 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6284,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩,⟨⟨Z907,Z4723,Z907,Z907⟩,⟨Z1856,(R Z5602 u96 96),Z1856,Z1856⟩,⟨Z2734,Z6572,Z2734,Z2734⟩,⟨Z3639,(R (R Z7677 u24 24) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4207 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z5296 u79 79),Z1193,Z1193⟩,⟨Z2182,(R Z5774 u112 112),Z2182,Z2182⟩,⟨Z2993,Z6839,Z2993,Z2993⟩⟩,⟨⟨(R u14 Z256 14),Z4415,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1474 29),(R Z5407 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7213,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R Z4572 u112 112),Z512,Z512⟩,⟨Z1736,(R Z5521 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6394,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,Z7552,Z3430,Z3430⟩⟩,⟨⟨Z960,(R (R Z5207 u79 79) u84 84),Z960,Z960⟩,⟨Z1927,(R Z5633 u112 112),Z1927,Z1927⟩,⟨(R Z2783 u120 120),Z6624,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3688,(R Z7747 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4243 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z5329 u84 84) u96 96),Z1307,Z1307⟩,⟨Z2215,Z5840,Z2215,Z2215⟩,⟨Z3026,(R Z6873 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u39 Z320 39),Z4464,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1497 93),Z5433,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z7311,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z558,Z4651,Z558,Z558⟩,⟨Z1799,Z5544,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z6454 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,Z7588,Z3496,Z3496⟩⟩,⟨⟨(R u28 Z1003 28),(R Z5225 u79 79),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1969,(R Z5667 u112 112),Z1969,Z1969⟩,⟨(R (R Z2837 u103 103) u120 120),Z6684,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3761,(R Z7811 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4274 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R (R Z5358 u84 84) u112 112),Z1360,Z1360⟩,⟨(R u44 Z2248 44),Z5966,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3046,Z6996,Z3046,Z3046⟩⟩,⟨⟨(R u72 Z391 72),Z4508,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1535 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z6218,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7493,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4684,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u44 Z1829 44),Z5574,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2652,(R (R Z6490 u24 24) u64 64),Z2652,Z2652⟩,⟨Z3585,(R Z7643 u24 24),Z3585,Z3585⟩⟩,⟨⟨(R Z1117 u24 24),(R Z5245 u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2001 39),(R (R Z5712 u96 96) u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2928 113),Z6751,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,(R Z5274 u79 79),Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6814,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z176 76),Z4341,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u28 Z1418 28),(R Z5384 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u108 108),Z7103,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4548 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6350,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z7530 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z928,Z4732,Z928,Z928⟩,⟨(R Z1865 u108 108),(R Z5607 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2749 56),Z6586,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3645,(R Z7682 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4212 u79 79) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,(R Z5301 u79 79),Z1198,Z1198⟩,⟨(R Z2186 u108 108),(R Z5781 u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R Z6847 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z276 72),Z4430,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1485 93),(R Z5415 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6092,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3183,Z7223,Z3183,Z3183⟩⟩,⟨⟨Z530,Z4587,Z530,Z530⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R Z6402 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R Z7560 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z981,(R (R Z5211 u79 79) u96 96),Z981,Z981⟩,⟨Z1937,(R Z5645 u112 112),Z1937,Z1937⟩,⟨Z2787,Z6656,Z2787,Z2787⟩,⟨Z3725,(R Z7765 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1322 28),(R Z5340 u84 84),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2233,(R Z5845 u112 112),Z2233,Z2233⟩,⟨Z3031,Z6878,Z3031,Z3031⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4469 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1501 29),Z5441,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6154,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3243,(R Z7319 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4656 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1814 u103 103),Z5549,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6462 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,Z7602,Z3505,Z3505⟩⟩,⟨⟨Z1042,(R (R Z5230 u79 79) u112 112),Z1042,Z1042⟩,⟨Z1974,(R Z5675 u112 112),Z1974,Z1974⟩,⟨(R u56 Z2846 56),Z6694,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3765,Z7844,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4280 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1369 28),(R (R Z5363 u84 84) u96 96),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u44 Z2259 44),Z5980,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3050,Z7029,Z3050,Z3050⟩⟩,⟨⟨(R u72 Z395 72),(R Z4525 u96 96),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1556 29),Z5464,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z6232 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7498,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4691,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1833 44),(R Z5579 u112 112),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6538,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3596,(R (R Z7651 u24 24) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z1122,(R Z5249 u79 79),Z1122,Z1122⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5718 u96 96),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2942,Z6762,Z2942,Z2942⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1171 u24 24),(R Z5279 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2140 44),(R Z5752 u96 96),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2985,(R Z6819 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R Z4351 u112 112),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u28 Z1426 28),(R Z5389 u84 84),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2322 109),(R Z6027 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7165,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),Z4553,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6366,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5197 u79 79) u84 84) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1869 u108 108),(R Z5612 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,(R Z6599 u64 64),Z2769,Z2769⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4227 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R Z5306 u79 79) u112 112),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2191 44),Z5788,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3005,Z6852,Z3005,Z3005⟩⟩,⟨⟨(R u72 Z286 72),Z4447,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1489 93),(R Z5420 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3200,Z7255,Z3200,Z3200⟩⟩,⟨⟨(R Z536 u12 12),(R Z4602 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1759,(R Z5533 u96 96),Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z6420,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,(R Z7568 u24 24),Z3463,Z3463⟩⟩,⟨⟨(R Z986 u84 84),(R Z5216 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1945,(R Z5653 u96 96),Z1945,Z1945⟩,⟨(R u39 Z2803 39),Z6668,(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3732,(R Z7775 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4257 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1352,(R Z5346 u84 84),Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R Z5856 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3035,Z6887,Z3035,Z3035⟩⟩,⟨⟨(R u72 Z383 72),Z4474,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1505 29),(R Z5449 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2440 44),(R Z6186 u24 24),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3261,(R Z7341 u24 24),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4666,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1820 44),(R Z5554 u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),(R Z6474 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5235 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1983 39),(R Z5693 u112 112),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6707 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨Z3794,(R Z7850 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4292 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1401,Z1401⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5992,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u28 Z3056 28),Z7051,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4531 u96 96),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u29 Z1566 29),Z5471,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z6248 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7503 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4702 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5588,Z1837,Z1837⟩,⟨(R (R Z2680 u84 84) u120 120),Z6550,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3617,(R Z7661 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z1134,(R Z5256 u79 79),Z1134,Z1134⟩,⟨Z2041,(R Z5723 u96 96),Z2041,Z2041⟩,⟨Z2959,Z6798,Z2959,Z2959⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4191 u79 79) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,(R Z5284 u79 79),Z1179,Z1179⟩,⟨(R u44 Z2152 44),Z5768,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2989,(R Z6824 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z221 65),(R Z4378 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R Z1438 u12 12) 28),(R Z5402 u84 84),(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u109 Z2326 109),(R Z6054 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7206,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z500 76),Z4564,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1730,Z5508,Z1730,Z1730⟩,⟨(R u113 Z2549 113),Z6372,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z7542,Z3417,Z3417⟩⟩,⟨⟨Z942,(R (R Z5202 u79 79) u84 84),Z942,Z942⟩,⟨(R u109 Z1905 109),Z5618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z6610,Z2779,Z2779⟩,⟨Z3680,Z7742,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4234 u79 79) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R Z5317 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),(R Z5802 u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3021,Z6857,Z3021,Z3021⟩⟩,⟨⟨Z314,(R Z4451 u112 112),Z314,Z314⟩,⟨(R u93 Z1493 93),Z5425,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z6124 u24 24),Z2382,Z2382⟩,⟨Z3208,Z7290,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z542 76),Z4612,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1765,(R Z5539 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6432,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7573 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z993,(R Z5221 u79 79),Z993,Z993⟩,⟨Z1962,(R Z5660 u96 96),Z1962,Z1962⟩,⟨Z2831,Z6676,Z2831,Z2831⟩,⟨Z3741,(R Z7795 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4266 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1356 u92 92),(R Z5351 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2243 44),Z5956,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3042,Z6954,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4496 u112 112),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1509 29),(R Z5454 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6204,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7393,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4672,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1825,(R Z5567 u112 112),Z1825,Z1825⟩,⟨(R u56 Z2639 56),(R Z6482 u24 24),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3542,Z7627,Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5240 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1993 39),Z5705,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2895 49),(R Z6730 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4296 u84 84) u112 112),Z141,Z141⟩,⟨(R Z1408 u92 92),(R Z5373 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),Z6000,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3066 44),Z7085,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4535 u96 96) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1590 93),Z5478,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6274,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R Z7508 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z883,(R Z4706 u112 112),Z883,Z883⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3632,(R Z7665 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z1140,(R (R Z5261 u79 79) u96 96),Z1140,Z1140⟩,⟨(R u72 Z2069 72),(R Z5735 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2968,Z6804,Z2968,Z2968⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1146,(R (R Z5267 u79 79) u96 96),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R Z5741 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,Z6810,Z2975,Z2975⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z4331,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u28 Z1414 28),(R Z5380 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,Z7092,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),(R Z4544 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5492,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6288,Z2522,Z2522⟩,⟨Z3352,Z7523,Z3352,Z3352⟩⟩,⟨⟨Z908,Z4724,Z908,Z908⟩,⟨Z1857,(R (R Z5603 u96 96) u112 112),Z1857,Z1857⟩,⟨(R u56 Z2736 56),Z6580,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3641,(R Z7678 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4209 u79 79) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R Z5297 u79 79),Z1195,Z1195⟩,⟨(R Z2183 u108 108),Z5776,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2994,Z6840,Z2994,Z2994⟩⟩,⟨⟨(R u14 Z264 14),Z4422,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1476 29),(R (R Z5409 u84 84) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z6082,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7215 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z524,Z4579,Z524,Z524⟩,⟨Z1737,Z5522,Z1737,Z1737⟩,⟨(R u113 Z2554 113),(R Z6398 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,Z7555,Z3451,Z3451⟩⟩,⟨⟨Z962,(R Z5208 u79 79),Z962,Z962⟩,⟨Z1928,(R Z5638 u112 112),Z1928,Z1928⟩,⟨(R Z2784 u120 120),(R Z6627 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3704,Z7761,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4244 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,(R Z5330 u84 84),Z1315,Z1315⟩,⟨Z2229,Z5841,Z2229,Z2229⟩,⟨Z3028,Z6875,Z3028,Z3028⟩⟩,⟨⟨(R Z321 u8 8),Z4465,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1498 93),Z5434,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6148,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3235 u64 64),Z7312,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4652,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1800,Z5545,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z6456 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z7593,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z1004 28),(R Z5226 u79 79),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1971,Z5669,Z1971,Z1971⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6687 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3762,(R Z7816 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4276 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1362 28),(R Z5360 u84 84),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u44 Z2250 44),Z5968,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3047,(R Z7015 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u72 Z392 72),(R Z4513 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1553,(R Z5461 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2502 49),Z6220,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4686,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨Z2662,(R (R Z6492 u24 24) u64 64),Z2662,Z2662⟩,⟨Z3586,(R Z7644 u24 24),Z3586,Z3586⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5246 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2002 39),(R Z5714 u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2933 113),Z6754,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,(R Z5275 u79 79),Z1165,Z1165⟩,⟨(R u109 Z2122 109),(R (R Z5746 u96 96) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z6815,Z2982,Z2982⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z4343,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u28 Z1420 28),(R (R Z5385 u84 84) u112 112),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u92 92),(R Z7112 u24 24),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4550 u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6354 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z7531,Z3372,Z3372⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5194 u79 79) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1866 u108 108),Z5608,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2750 56),Z6588,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3647,(R (R Z7684 u24 24) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4215 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,(R Z5302 u79 79),Z1199,Z1199⟩,⟨Z2187,(R Z5782 u112 112),Z2187,Z2187⟩,⟨Z2998,Z6848,Z2998,Z2998⟩⟩,⟨⟨(R u72 Z277 72),Z4434,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1486 93),(R Z5416 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6100 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,Z7224,Z3195,Z3195⟩⟩,⟨⟨Z531,Z4588,Z531,Z531⟩,⟨Z1753,(R Z5527 u112 112),Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z6404 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z7561,Z3458,Z3458⟩⟩,⟨⟨(R Z983 u84 84),(R Z5212 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1939,(R Z5646 u112 112),Z1939,Z1939⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6658,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,⟨Z3726,(R Z7767 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1323 28),(R (R Z5341 u84 84) u96 96),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2235,(R Z5846 u112 112),Z2235,Z2235⟩,⟨Z3032,Z6879,Z3032,Z3032⟩⟩,⟨⟨(R u72 Z380 72),(R Z4470 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1502 29),(R Z5443 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6156,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3258,(R Z7320 u24 24),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4662,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z6464 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,Z7603,Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5232 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5677,Z1975,Z1975⟩,⟨(R u56 Z2852 56),Z6696,(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3767,Z7846,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4285 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1370 28),(R (R Z5364 u84 84) u96 96),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u44 Z2263 44),(R Z5982 u24 24),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3051,(R Z7030 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4527 u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1557 29),Z5466,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6238,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,Z7499,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R Z5580 u112 112),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),Z6540,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3613,(R Z7654 u24 24),Z3613,Z3613⟩⟩,⟨⟨Z1128,(R Z5251 u79 79),Z1128,Z1128⟩,⟨(R u39 Z2035 39),(R Z5719 u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,Z6793,Z2946,Z2946⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),(R (R Z5280 u79 79) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2146,Z5754,Z2146,Z2146⟩,⟨Z2986,(R Z6820 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z195 1),Z4367,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1428 28),(R Z5397 u84 84),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7202,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z489 76),Z4556,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1712,(R Z5502 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6368,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,(R Z7538 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z934,(R (R Z5198 u79 79) u84 84),Z934,Z934⟩,⟨(R Z1870 u108 108),Z5614,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,(R Z6600 u64 64),Z2770,Z2770⟩,⟨Z3675,Z7735,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4228 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5310 u79 79),Z1254,Z1254⟩,⟨(R u44 Z2193 44),(R Z5797 u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3006,Z6853,Z3006,Z3006⟩⟩,⟨⟨(R u72 Z289 72),Z4448,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1490 93),Z5421,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6115,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3205,(R Z7282 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z537 u12 12),(R Z4603 u112 112),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1761,(R Z5535 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6426,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R Z7569 u24 24),Z3464,Z3464⟩⟩,⟨⟨Z988,(R (R Z5217 u79 79) u112 112),Z988,Z988⟩,⟨Z1948,(R Z5654 u96 96),Z1948,Z1948⟩,⟨(R u39 Z2804 39),(R Z6670 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩,⟨Z3733,(R Z7786 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4261 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1353,(R (R Z5347 u84 84) u112 112),Z1353,Z1353⟩,⟨(R Z2239 u108 108),(R Z5866 u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3037,(R Z6947 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4476,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5451,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u44 Z2446 44),(R Z6188 u24 24),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3263,Z7354,Z3263,Z3263⟩⟩,⟨⟨(R u14 Z688 14),Z4667,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1821,Z5556,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z6476 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,(R Z7622 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1984 39),(R Z5699 u112 112),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6708 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4293 u84 84) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1404,(R (R Z5370 u84 84) u96 96),Z1404,Z1404⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5994,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3060 44),Z7054,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u72 Z402 72),(R Z4532 u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u29 Z1567 29),Z5472,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6256,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7504 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4703 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1838 44),Z5589,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,Z6552,Z2681,Z2681⟩,⟨Z3618,(R Z7662 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z1137,(R Z5257 u79 79),Z1137,Z1137⟩,⟨(R u56 Z2042 56),(R Z5724 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2962,Z6800,Z2962,Z2962⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4199 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R Z5292 u79 79),Z1180,Z1180⟩,⟨Z2156,(R Z5769 u112 112),Z2156,Z2156⟩,⟨Z2990,(R Z6826 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z244,Z4393,Z244,Z244⟩,⟨(R u28 (R Z1439 u12 12) 28),(R (R Z5403 u84 84) u112 112),(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u109 Z2328 109),(R Z6056 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7207,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),Z4565,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1733,(R Z5510 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z6378,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3422,Z7543,Z3422,Z3422⟩⟩,⟨⟨Z943,(R (R (R Z5203 u79 79) u84 84) u112 112),Z943,Z943⟩,⟨(R u109 Z1906 109),(R Z5620 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6612,Z2780,Z2780⟩,⟨Z3682,Z7743,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4235 u79 79) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R Z5318 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),(R Z5808 u112 112),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3022,Z6858,Z3022,Z3022⟩⟩,⟨⟨(R u39 Z315 39),(R Z4452 u112 112),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1494 93),(R Z5426 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6130,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,Z7307,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z546 76),Z4615,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u39 Z1770 39),(R Z5540 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z7575 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u28 Z997 28),(R Z5222 u79 79),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1963,(R Z5661 u96 96),Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),Z6680,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3756,(R Z7807 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4269 u84 84) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1357 u92 92),(R (R Z5352 u84 84) u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2244 44),Z5958,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3043,(R Z6958 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4503,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5455 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2493 49),Z6210,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7489 u24 24),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4675 u112 112),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u44 Z1826 44),Z5569,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2645 56),(R Z6484 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3543,Z7628,Z3543,Z3543⟩⟩,⟨⟨Z1095,(R Z5241 u79 79),Z1095,Z1095⟩,⟨(R u39 Z1996 39),(R Z5708 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2901 49),Z6734,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4302 u84 84),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1409 u92 92),(R Z5375 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2303 45),Z6006,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u28 Z3067 28),Z7086,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4536 u96 96) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1592 93),Z5480,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,(R Z7509 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z894,(R Z4707 u112 112),Z894,Z894⟩,⟨Z1850,(R Z5598 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6564,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3633,(R (R Z7666 u24 24) u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1142,(R (R Z5262 u79 79) u96 96),Z1142,Z1142⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5736 u96 96),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2969,(R Z6805 u64 64),Z2969,Z2969⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1147,(R Z5268 u79 79),Z1147,Z1147⟩,⟨(R u109 Z2115 109),(R Z5742 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,Z6812,Z2976,Z2976⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z4334,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u28 Z1415 28),(R Z5381 u84 84),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,Z7093,Z3083,Z3083⟩⟩,⟨⟨Z455,(R Z4546 u96 96),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5493,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6290 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3355,Z7525,Z3355,Z3355⟩⟩,⟨⟨Z926,Z4727,Z926,Z926⟩,⟨Z1860,(R Z5605 u96 96),Z1860,Z1860⟩,⟨Z2742,Z6582,Z2742,Z2742⟩,⟨Z3642,(R Z7680 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4210 u79 79) u96 96),Z35,Z35⟩,⟨Z1196,(R (R Z5298 u79 79) u112 112),Z1196,Z1196⟩,⟨(R Z2184 u108 108),Z5777,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2995,Z6842,Z2995,Z2995⟩⟩,⟨⟨(R u14 Z267 14),(R Z4426 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5410 u84 84) u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6084,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3181 u64 64),Z7217,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z525,Z4580,Z525,Z525⟩,⟨Z1749,Z5523,Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R Z6399 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R Z7556 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z979,(R Z5209 u79 79),Z979,Z979⟩,⟨Z1934,Z5641,Z1934,Z1934⟩,⟨Z2785,(R Z6628 u64 64),Z2785,Z2785⟩,⟨Z3706,(R Z7762 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4247 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,(R (R Z5335 u84 84) u112 112),Z1317,Z1317⟩,⟨Z2230,Z5842,Z2230,Z2230⟩,⟨Z3029,Z6876,Z3029,Z3029⟩⟩,⟨⟨(R u72 Z329 72),Z4466,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1499 93),Z5436,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6150,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z7314,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4654 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1812 u103 103),(R Z5546 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6458 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,Z7594,Z3500,Z3500⟩⟩,⟨⟨Z1005,(R Z5228 u79 79),Z1005,Z1005⟩,⟨Z1972,Z5670,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R Z6688 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4277 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1366 28),(R Z5361 u84 84),(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨(R u44 Z2253 44),Z5974,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3048,Z7022,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4516 u96 96),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1554 29),(R Z5462 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6224,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨(R Z750 u13 13),Z4687,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1831,Z5576,Z1831,Z1831⟩,⟨Z2668,Z6534,Z2668,Z2668⟩,⟨Z3589,(R Z7646 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5247 u79 79) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2030,(R Z5715 u96 96),Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z6755,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5276 u79 79),Z1167,Z1167⟩,⟨Z2133,(R Z5750 u96 96),Z2133,Z2133⟩,⟨Z2983,Z6816,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z180 72),Z4345,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u28 Z1422 28),(R Z5387 u84 84),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7128,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4551 u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6356 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5195 u79 79) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1867,Z5610,Z1867,Z1867⟩,⟨Z2754,Z6595,Z2754,Z2754⟩,⟨Z3649,(R Z7685 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4216 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,(R (R Z5304 u79 79) u112 112),Z1200,Z1200⟩,⟨(R Z2188 u108 108),Z5786,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨Z283,Z4442,Z283,Z283⟩,⟨(R u93 Z1487 93),(R Z5417 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6102,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3197,Z7225,Z3197,Z3197⟩⟩,⟨⟨(R Z533 u12 12),Z4593,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1755,Z5529,Z1755,Z1755⟩,⟨Z2575,Z6412,Z2575,Z2575⟩,⟨Z3460,(R Z7563 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z984 u84 84),(R Z5213 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1940,Z5650,Z1940,Z1940⟩,⟨(R u56 Z2796 56),Z6660,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3729,Z7770,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z87,(R Z4252 u79 79),Z87,Z87⟩,⟨Z1327,(R Z5342 u84 84),Z1327,Z1327⟩,⟨(R Z2236 u108 108),Z5852,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3033,Z6881,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4471 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5444,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2398 45),Z6162,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3259,Z7323,Z3259,Z3259⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4663,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1817 u103 103),Z5552,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6470 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,(R Z7604 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u29 Z1056 29),(R Z5233 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1976,(R Z5688 u112 112),Z1976,Z1976⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6700 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3773,(R Z7847 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4286 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,(R (R Z5366 u84 84) u96 96),Z1380,Z1380⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5984 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3052,Z7039,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4528 u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5468 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6244,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z7500 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4699 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1835 44),Z5584,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2678 u84 84),Z6546,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3614,(R Z7655 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z1132,(R (R Z5253 u79 79) u112 112),Z1132,Z1132⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z5720 u96 96) u112 112),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2953,(R Z6794 u24 24),Z2953,Z2953⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),(R Z5282 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2150 44),Z5755,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2987,(R Z6821 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z201 1),Z4370,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1431 28),(R (R Z5398 u84 84) u112 112),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2324 109),Z6038,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R Z7203 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z495,Z4561,Z495,Z495⟩,⟨Z1723,Z5506,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6370,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,Z7540,Z3412,Z3412⟩⟩,⟨⟨Z936,(R (R Z5199 u79 79) u84 84),Z936,Z936⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2777,Z6606,Z2777,Z2777⟩,⟨Z3677,Z7737,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4231 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),(R Z5311 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2194 44),Z5800,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3012,Z6854,Z3012,Z3012⟩⟩,⟨⟨(R Z298 u78 78),(R Z4449 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6118,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z7285,Z3206,Z3206⟩⟩,⟨⟨Z538,(R Z4604 u112 112),Z538,Z538⟩,⟨Z1762,(R Z5536 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6428,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R Z7570 u24 24),Z3465,Z3465⟩⟩,⟨⟨(R u28 Z991 28),(R Z5219 u79 79),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1951,(R Z5656 u96 96),Z1951,Z1951⟩,⟨(R u39 Z2807 39),(R Z6672 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3735,Z7789,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4263 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1354 u92 92),(R Z5349 u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2240 u108 108),(R Z5867 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3038,Z6950,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z385 72),Z4491,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1507 29),Z5452,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6196,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3291,(R Z7361 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4668,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1822,Z5558,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6478 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3538,Z7625,Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5237 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1986 39),(R Z5700 u112 112),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6712 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4294 u84 84) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1406,(R (R Z5371 u84 84) u96 96),Z1406,Z1406⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5996,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u28 Z3061 28),Z7082,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z406,(R (R Z4533 u96 96) u112 112),Z406,Z406⟩,⟨(R u29 Z1568 29),Z5474,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6260,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7506 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4704 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6554,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R Z7663 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z1138,(R (R Z5258 u79 79) u96 96),Z1138,Z1138⟩,⟨(R u56 Z2044 56),(R Z5732 u96 96),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2965,Z6801,Z2965,Z2965⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4202 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R (R Z5293 u79 79) u112 112),Z1181,Z1181⟩,⟨Z2170,Z5771,Z2170,Z2170⟩,⟨Z2991,(R Z6827 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z247,(R Z4403 u112 112),Z247,Z247⟩,⟨(R u29 Z1470 29),(R Z5405 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7210,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z505,Z4568,Z505,Z505⟩,⟨Z1734,Z5511,Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3424,Z7544,Z3424,Z3424⟩⟩,⟨⟨Z957,(R (R Z5205 u79 79) u84 84),Z957,Z957⟩,⟨(R u109 Z1917 109),Z5622,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u120 120),Z6616,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3684,Z7744,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4236 u79 79) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R Z5320 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,(R Z5809 u112 112),Z2203,Z2203⟩,⟨Z3023,(R Z6862 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u39 Z318 39),Z4458,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1495 93),Z5430,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6132,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3211,(R Z7308 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z547 76),Z4619,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u39 Z1784 39),(R Z5541 u96 96),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3493,(R Z7576 u24 24),Z3493,Z3493⟩⟩,⟨⟨(R u28 Z998 28),(R Z5223 u79 79),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1966,(R Z5662 u96 96),Z1966,Z1966⟩,⟨(R Z2835 u120 120),Z6682,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3758,Z7808,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4270 u84 84) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1358,(R Z5353 u84 84),Z1358,Z1358⟩,⟨(R u44 Z2245 44),Z5962,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3044,(R Z6972 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z389 72),Z4506,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1531 93),(R Z5457 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z6212,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7491,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z742,(R Z4676 u112 112),Z742,Z742⟩,⟨(R u44 Z1827 44),Z5571,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2646 56),(R Z6486 u24 24),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3581,Z7630,Z3581,Z3581⟩⟩,⟨⟨Z1114,(R (R Z5242 u79 79) u112 112),Z1114,Z1114⟩,⟨(R u39 Z1998 39),(R Z5710 u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4308 u84 84),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1410 u92 92),(R Z5376 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6008,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u44 (R u28 Z3068 28) 44),Z7087,(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4541 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1594 93),Z5488,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R Z7510 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z895,(R Z4708 u112 112),Z895,Z895⟩,⟨Z1851,(R Z5599 u96 96),Z1851,Z1851⟩,⟨(R u113 Z2720 113),(R Z6567 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3635,(R Z7673 u24 24),Z3635,Z3635⟩⟩,⟨⟨Z1143,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1143,Z1143⟩,⟨Z2083,(R Z5737 u96 96),Z2083,Z2083⟩,⟨Z2970,(R Z6806 u24 24),Z2970,Z2970⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R (R Z5272 u79 79) u112 112),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R (R Z5744 u96 96) u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6813,Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z4336,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u28 Z1417 28),(R Z5383 u84 84),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2317 109),Z6018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,(R Z7094 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z459,(R Z4547 u96 96),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5494 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6292 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7526,Z3357,Z3357⟩⟩,⟨⟨Z927,Z4731,Z927,Z927⟩,⟨Z1863,(R Z5606 u96 96),Z1863,Z1863⟩,⟨(R u56 Z2748 56),Z6584,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3644,(R (R Z7681 u24 24) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4211 u79 79) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,(R Z5300 u79 79),Z1197,Z1197⟩,⟨(R Z2185 u108 108),(R Z5780 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2996,Z6843,Z2996,Z2996⟩⟩,⟨⟨(R Z270 u8 8),(R Z4427 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1484 93),(R (R Z5411 u84 84) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z7218,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z529,Z4583,Z529,Z529⟩,⟨Z1751,Z5525,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6400 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,Z7559,Z3455,Z3455⟩⟩,⟨⟨Z980,(R Z5210 u79 79),Z980,Z980⟩,⟨Z1936,(R Z5644 u112 112),Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z6654,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3719,Z7763,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4248 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1321 28),(R Z5338 u84 84),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2232,(R Z5844 u112 112),Z2232,Z2232⟩,⟨Z3030,(R Z6877 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u72 Z332 72),Z4467,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1500,(R Z5438 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6152,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,Z7318,Z3242,Z3242⟩⟩,⟨⟨(R u76 Z593 76),(R Z4655 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1813 u103 103),Z5548,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6460 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3503,(R Z7596 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u28 Z1009 28),(R Z5229 u79 79),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1973,Z5671,Z1973,Z1973⟩,⟨(R u56 Z2843 56),Z6692,(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3764,(R Z7836 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4278 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1368 28),(R Z5362 u84 84),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u44 Z2254 44),Z5978,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3049,Z7028,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4520 u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5463 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6228,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z7497,Z3319,Z3319⟩⟩,⟨⟨Z830,Z4688,Z830,Z830⟩,⟨(R u44 Z1832 44),(R Z5578 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2675 u120 120),Z6536,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3591,(R Z7647 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5248 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z2032 39),(R Z5716 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),Z6761,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),(R Z5278 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2136,(R Z5751 u96 96),Z2136,Z2136⟩,⟨Z2984,(R Z6817 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z182 76),(R Z4349 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u28 Z1424 28),(R Z5388 u84 84),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2321 109),(R Z6026 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7136 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4552 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6362,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,Z7534,Z3375,Z3375⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5196 u79 79) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1868 u108 108),Z5611,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2768,Z6596,Z2768,Z2768⟩,⟨Z3651,(R (R Z7686 u24 24) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4220 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z1230 72),(R (R Z5305 u79 79) u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2189,Z5787,Z2189,Z2189⟩,⟨Z3000,Z6851,Z3000,Z3000⟩⟩,⟨⟨(R u72 Z285 72),Z4446,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1488 93),Z5419,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6108,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3199,(R Z7236 u24 24),Z3199,Z3199⟩⟩,⟨⟨(R Z534 u12 12),Z4596,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1756,(R Z5532 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6416,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R Z7565 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z985 u84 84),(R Z5215 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1943,Z5652,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6664,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,⟨Z3730,Z7771,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z88,(R Z4254 u84 84),Z88,Z88⟩,⟨Z1341,(R Z5345 u84 84),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R Z5855 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3034,(R Z6882 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z382 72),(R Z4472 u96 96),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1504 29),Z5447,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z6184,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,(R Z7334 u24 24),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4664,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z6472 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,(R Z7611 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5234 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1981 39),Z5690,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6704,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨Z3793,(R Z7848 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4288 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1400,(R (R Z5367 u84 84) u96 96),Z1400,Z1400⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5990,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z7040,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4529 u96 96),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u29 Z1565 29),Z5470,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6246 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z7502 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1836 44),(R Z5587 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6548,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3615,(R Z7658 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z1133,(R Z5255 u79 79),Z1133,Z1133⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5722 u96 96),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2958,Z6797,Z2958,Z2958⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4190 u79 79) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1175,(R Z5283 u79 79),Z1175,Z1175⟩,⟨(R u44 Z2151 44),Z5758,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2988,(R Z6823 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z206 1),Z4373,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z5401 u84 84),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u109 Z2325 109),Z6046,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7205,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),Z4563,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1729,Z5507,Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z6371,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z7541,Z3413,Z3413⟩⟩,⟨⟨Z941,(R (R Z5201 u79 79) u84 84),Z941,Z941⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5616,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2778,Z6608,Z2778,Z2778⟩,⟨Z3679,(R Z7740 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4232 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R Z5312 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),Z5801,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3018,(R Z6855 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4450 u112 112),Z300,Z300⟩,⟨(R u93 Z1492 93),Z5424,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6122 u24 24),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3207,Z7288,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z541 76),Z4611,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1763,(R (R Z5537 u96 96) u112 112),Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z6430,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R Z7572 u24 24),Z3467,Z3467⟩⟩,⟨⟨Z992,(R Z5220 u79 79),Z992,Z992⟩,⟨Z1956,(R (R Z5658 u96 96) u112 112),Z1956,Z1956⟩,⟨Z2828,Z6674,Z2828,Z2828⟩,⟨Z3739,(R Z7790 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4265 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1355 u92 92),(R Z5350 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2241,(R Z5868 u112 112),Z2241,Z2241⟩,⟨Z3041,Z6951,Z3041,Z3041⟩⟩,⟨⟨(R u72 Z386 72),(R Z4495 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5453,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2490 49),Z6198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7390,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4671,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u44 Z1823 44),Z5566,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,(R Z6480 u24 24),Z2628,Z2628⟩,⟨Z3540,(R Z7626 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5238 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1987 39),(R Z5701 u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2893,Z6726,Z2893,Z2893⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R (R Z4295 u84 84) u112 112),Z139,Z139⟩,⟨(R Z1407 u92 92),(R (R Z5372 u84 84) u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2297 45),Z5998,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 (R u28 Z3062 28) 44),(R Z7083 u24 24),(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4534 u96 96) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1569 29),(R Z5476 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,(R Z7507 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4705 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,(R Z5593 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6556,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,(R Z7664 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z1139,(R (R Z5259 u79 79) u96 96),Z1139,Z1139⟩,⟨(R u56 Z2047 56),(R (R Z5733 u96 96) u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2967,Z6803,Z2967,Z2967⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4206 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,(R Z5295 u79 79),Z1184,Z1184⟩,⟨Z2179,Z5772,Z2179,Z2179⟩,⟨Z2992,(R (R Z6828 u24 24) u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z255 14),Z4409,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1472 29),(R Z5406 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z6072,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7212,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4569 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1735,(R Z5516 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6390,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,(R Z7545 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z959,(R (R Z5206 u79 79) u84 84),Z959,Z959⟩,⟨Z1924,Z5624,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z6620,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3686,Z7746,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4242 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R (R Z5322 u84 84) u112 112),Z1304,Z1304⟩,⟨Z2209,(R Z5810 u112 112),Z2209,Z2209⟩,⟨Z3024,Z6869,Z3024,Z3024⟩⟩,⟨⟨(R u39 Z319 39),Z4462,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1496 93),(R Z5432 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6134,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z7310,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4620,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1789,Z5542,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R (R Z7577 u24 24) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z999,(R (R Z5224 u79 79) u96 96),Z999,Z999⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),Z6683,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3759,Z7810,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4271 u84 84) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1359 u92 92),(R Z5354 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2247 44),Z5964,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,(R Z6979 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4507,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1533 93),(R Z5458 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z6216,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7492,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4683,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1828,(R Z5572 u112 112),Z1828,Z1828⟩,⟨(R u56 Z2647 56),(R Z6488 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3582,(R Z7631 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5244 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1999 39),(R Z5711 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2927 113),Z6744,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4322,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1411 u92 92),(R (R Z5377 u84 84) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 (R u28 Z3072 28) 44),Z7089,(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4542 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5489 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R (R Z7511 u24 24) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z906,Z4722,Z906,Z906⟩,⟨Z1854,(R Z5601 u96 96),Z1854,Z1854⟩,⟨Z2731,(R Z6568 u64 64),Z2731,Z2731⟩,⟨Z3637,(R Z7674 u24 24),Z3637,Z3637⟩⟩,⟨⟨Z1144,(R (R Z5265 u79 79) u96 96),Z1144,Z1144⟩,⟨(R u45 Z2084 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2972,Z6808,Z2972,Z2972⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30836 ok30836)
