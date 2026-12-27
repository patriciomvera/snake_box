import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 7674584203072756809742) (lf 57349)) (node (lf 88255274378863047984037892) (lf 954870335600754742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 7822203208151649861676) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 1130493675819008012) (lf 15638241477) (lf 15638241477))) (node (node (lf 22541129293831) (lf 3408175) (lf 8560027923010472411158) (lf 22541129293831)) (node (lf 90068884478223274941366282) (lf 16644333688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 7822320302841473335342) (lf 128107132035269) (lf 128107132035269)) (node (lf 1126030764565946538) (lf 1130531059885998102) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 6420178585566483398790) (lf 3178857) (lf 9076861023945032040484) (lf 6420178585566483398790)) (node (lf 864786797510852752) (lf 9298122862643030704144) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1744981) (lf 105565330604086) (lf 1744981) (lf 1744981)) (node (lf 17248952553) (lf 1130517868833275972) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 10940039198) (lf 1044942872669372484) (lf 12282159251)) (node (lf 31339772813353) (lf 9150548917749667250206) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 138551887888456) (lf 761941) (lf 761941)) (node (lf 1117028512710705334) (lf 675614715594063880) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1335431) (lf 3244303) (lf 1107963581578133518) (lf 1335431)) (node (lf 56628003282983) (lf 12885426211) (lf 56628003282983) (lf 56628003282983)) (node (lf 2105537) (lf 9297978762848117375020) (lf 2105537) (lf 2105537)) (node (lf 7986798663) (lf 698139315632504846) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 3350935) (lf 882787995034877974) (lf 110510650499205)) (node (lf 11611234445) (lf 8264898028930557345808) (lf 11611234445) (lf 11611234445)) (node (lf 120960239304844) (lf 8855446057362144362542) (lf 120960239304844) (lf 120960239304844)) (node (lf 132507057823917) (lf 1130517866685792292) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026940559) (lf 3457393) (lf 1153029267886997542) (lf 14026940559)) (node (lf 8929043885775664726162) (lf 8264898036627138740254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 129752774836294) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659209) (lf 11275624488) (lf 140751447654470) (lf 10134659209)) (node (lf 499755) (lf 9297933724652820332584) (lf 499755) (lf 499755)) (node (lf 1826975) (lf 9298239994716249522262) (lf 1826975) (lf 1826975)) (node (lf 141303956283625) (lf 74771488768008) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 747678905762365460) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 963886881576763476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111478853765) (lf 8855392013067104190508) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820872) (lf 140754333843470) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140957195) (lf 3227975) (lf 747687701855387684) (lf 1140957195)) (node (lf 11142328850567594852366) (lf 95667175669776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 7822284277342989189172) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 137999849930790) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3391869) (lf 9076870032243798425638) (lf 14161191059)) (node (lf 103915996881045) (lf 7379508364282998194206) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120885333) (lf 116561118134336) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028069) (lf 1071984265065775208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1288081174635470870) (lf 11544059948) (lf 9076897090125446414440) (lf 1288081174635470870)) (node (lf 1466539) (lf 8264961092519480180776) (lf 1466539) (lf 1466539)) (node (lf 942187) (lf 698139315229851656) (lf 942187) (lf 942187)) (node (lf 141304224522429) (lf 1107960283043250184) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 8560172037099036901396) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 1135024762163740707) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436416071) (lf 7379508373079091216430) (lf 5436416071) (lf 5436416071)) (node (lf 128108474212521) (lf 1071941933398343700) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603750411) (lf 3342681) (lf 8560172045895129923620) (lf 25840603750411)) (node (lf 16174669997) (lf 7822284257551779889168) (lf 16174669997) (lf 16174669997)) (node (lf 16174948553) (lf 116560312827956) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662138960) (lf 114359611818040) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295408773) (lf 1008913528579162128) (lf 17180442680) (lf 14295408773)) (node (lf 65424633159703) (lf 9150449838557864919070) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844770111562) (lf 8855392028460266979400) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2023543) (lf 140754334679156) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 819754099167117364) (lf 1335331) (lf 1335331)) (node (lf 8389107757) (lf 8855392010868080934952) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851)) (node (lf 1157563659344150720) (lf 9076545758776975998988) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 286727) (lf 3490055) (lf 1153012773601722382) (lf 286727)) (node (lf 95119098552453) (lf 12214362166) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 95669054717996) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 137998105100300) (lf 16443547845) (lf 16443547845))) (node (node (lf 40134926016521) (lf 3424565) (lf 747680005273993238) (lf 40134926016521)) (node (lf 11745452171) (lf 16912449603) (lf 11745452171) (lf 11745452171)) (node (lf 127557309112516) (lf 9298059828740921819182) (lf 127557309112516) (lf 127557309112516)) (node (lf 68727060930605) (lf 1130537656955863062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3309929) (lf 882796790993584166) (lf 44531361898505)) (node (lf 1080969475363504272) (lf 9298167898639304491024) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 64327135043605) (lf 8855337975369133785142) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1130533261996294212) (lf 1990771) (lf 1990771))) (node (node (lf 14429708439) (lf 783718705078321192) (lf 8560226106682844512324) (lf 14429708439)) (node (lf 66524279136297) (lf 9150593953745941037086) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 117661971955796) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393785) (lf 7674584199774221926408) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1597579) (lf 3522833) (lf 6051207677487115059220) (lf 1597579)) (node (lf 56628540203047) (lf 954873077803057187) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1130494775464869902) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3473729) (lf 936831191234428950) (lf 13490069641)) (node (lf 12684992653) (lf 6641602564839673528336) (lf 12684992653) (lf 12684992653)) (node (lf 14966988943) (lf 9150666020136072118318) (lf 14966988943) (lf 14966988943)) (node (lf 16980484325) (lf 1071946881670430756) (lf 16980484325) (lf 16980484325))) (node (node (lf 114908697043081) (lf 3277173) (lf 1071947978161831974) (lf 114908697043081)) (node (lf 29140480991253) (lf 7084324430306089467934) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 7822320312737077985344) (lf 5839052823) (lf 5839052823)) (node (lf 68727329300533) (lf 138005084799046) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302683) (lf 819749701120606252) (lf 1108013059601662022) (lf 1302683)) (node (lf 1007679) (lf 8264925063722461151272) (lf 1007679) (lf 1007679)) (node (lf 17248821471) (lf 138552827412566) (lf 17248821471) (lf 17248821471)) (node (lf 140754200461544) (lf 140746615619592) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 9002758786880050085908) (lf 11074084997)) (node (lf 1384489) (lf 1117009266760155220) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 8265105209906579554348) (lf 15369543813) (lf 15369543813)) (node (lf 108807751488355205487591464) (lf 1130493676355878932) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3020005381) (lf 3162443) (lf 8781397866791225835556) (lf 3020005381)) (node (lf 12819226791) (lf 8264952072126085890064) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078722576) (lf 9298023803242437673012) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 1062940781927301158) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 107756837699640) (lf 7748434236364146507923)) (node (lf 1098981675319574692) (lf 9150395795362336374814) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510256201) (lf 117660629778496) (lf 6510256201) (lf 6510256201)) (node (lf 136905641205941) (lf 140754334580840) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12819095695) (lf 954870335063883822) (lf 1153056760375722092) (lf 12819095695)) (node (lf 2056363) (lf 8265006128515753967656) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1130493675550572552) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 9076734907762302648328) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 1071938082557181972) (lf 2617434119)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528713) (lf 7379517380278345973806) (lf 4899528713) (lf 4899528713)) (node (lf 136904835670185) (lf 140747891441684) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879698046982) (lf 3539291) (lf 1071946878650204196) (lf 9961448981879698046982)) (node (lf 16174817455) (lf 105562780467216) (lf 16174817455) (lf 16174817455)) (node (lf 16174948497) (lf 8855446060660679245876) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363561) (lf 129752774836280) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 9663963152) (lf 140751447654456) (lf 1237015)) (node (lf 135801968418983) (lf 7896107270340352737310) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 8855401035659521736776) (lf 1810587) (lf 1810587)) (node (lf 13798705064517816729654) (lf 9076428662987640897544) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 417827) (lf 954870335466537012) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 8855401018067335692328) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 1130534357481406472) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 882782497476739084) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 882783596988366862) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 954868685058244672) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3211577) (lf 8707610882799672016918) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 7084261372214724771856) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249731208) (lf 8855392014166615818286) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091627) (lf 1130494776941264932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023080250851336) (lf 3244397) (lf 1062940778772758566) (lf 1225023080250851336)) (node (lf 3557187603) (lf 131951059927056) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206597) (lf 9298113876334496874550) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 1130538759554515012) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 864783498371137576) (lf 1153049061109858372) (lf 100615985488019)) (node (lf 66524816023593) (lf 9298239963929923944478) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 8121131113) (lf 747672308692598792) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 872488965) (lf 3195157) (lf 738671706507608084) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910847266882) (lf 105564659515436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781927) (lf 137998239318030) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3178821) (lf 1098960780235685910) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899871886) (lf 138550143057966) (lf 14899871886) (lf 14899871886)) (node (lf 9298240007368016167084) (lf 140748495478820) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187977) (lf 3252619) (lf 8560226090190170095654) (lf 1187977)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254830145746) (lf 9150485886046581620800) (lf 135254830145746) (lf 135254830145746)) (node (lf 112434528969722038816768052) (lf 17181925446) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 156134677839884) (lf 954870334929666092) (lf 1108016358136594502) (lf 156134677839884)) (node (lf 1548467) (lf 7084360464600666636328) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 136354475212896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056427) (lf 9002893888271801679880) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 81368558534676) (lf 13221601413)) (node (lf 31338833174537) (lf 14227767331) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 9150593961442522431532) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915977) (lf 137998641856532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940485) (lf 3244369) (lf 90164651556900) (lf 9731940485)) (node (lf 16040583343) (lf 98965710602256) (lf 16040583343) (lf 16040583343)) (node (lf 1712273) (lf 8855337974269622157364) (lf 1712273) (lf 1712273)) (node (lf 1974385) (lf 1107976778201088038) (lf 1974385) (lf 1974385))) (node (node (lf 3556941829) (lf 864780748316999696) (lf 1107993268392067128) (lf 3556941829)) (node (lf 1098981675319459988) (lf 7896026205547059920926) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549291054145634376) (lf 123158187999296) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 139104664330421) (lf 1108015258960576620) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1581215) (lf 1080971124630487086) (lf 1581215) (lf 1581215)) (node (lf 4362575925) (lf 7896107275837910876200) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 137997836550152) (lf 1876131) (lf 1876131)) (node (lf 141304224751809) (lf 1153051256106614792) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 11342749833) (lf 15033172035) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 1130493676490096662) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745239183) (lf 3473761) (lf 8560226089090658467876) (lf 11745239183)) (node (lf 16174653609) (lf 9298059812248247402512) (lf 16174653609) (lf 16174653609)) (node (lf 5839151123) (lf 9150666023434607001652) (lf 5839151123) (lf 5839151123)) (node (lf 17248952559) (lf 138005084799032) (lf 17248952559) (lf 17248952559))) (node (node (lf 47830836371463) (lf 756694358199435294) (lf 1099008059235991608) (lf 47830836371463)) (node (lf 135801968320663) (lf 109961766567966) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 8855446071655795523656) (lf 2056403) (lf 2056403)) (node (lf 136905775440055) (lf 666607515399782408) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1466531) (lf 1116991674574110772) (lf 1466531) (lf 1466531)) (node (lf 1135012671898681516) (lf 9298167911833444024360) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852630117) (lf 1130538755527983112) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 140746884169740) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1044913185855422478) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1080969474624847936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223011896) (lf 98967589650476) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274535) (lf 1107970729880502284) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3391803) (lf 1044917583901818902) (lf 110510650499207)) (node (lf 11068532857727317475340) (lf 9297870661063897497616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027366541) (lf 8855401021365870575662) (lf 14027366541) (lf 14027366541)) (node (lf 139104127639725) (lf 1130511269615927332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956877) (lf 3162479) (lf 140748628885542) (lf 9731956877)) (node (lf 12148170899) (lf 6346436652957855711262) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 9150593966940080570422) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16309182643) (lf 114359611818054) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 963862685005709347) (lf 1153055658179723332) (lf 118208171532423)) (node (lf 11511308769138242404392) (lf 138549069316126) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101321431) (lf 136353669906516) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466164280) (lf 9002758780282980319240) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 8560027921910960783380) (lf 1409392645)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 9150485875051465343020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642313) (lf 1062934733740933134) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3293509) (lf 1153035863883120662) (lf 11476770955)) (node (lf 61026049777679) (lf 6641611572038928285712) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 9150404814656219037748) (lf 1712209) (lf 1712209)) (node (lf 1648379043718709350) (lf 137999849816102) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1543675923) (lf 3449251) (lf 1153049059096592422) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 7895990176750040891422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254830145686) (lf 8265096213702441074752) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905641320629) (lf 140751448268880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279072875734794252) (lf 1116987273641295907) (lf 1153049061915164752) (lf 1279072875734794252)) (node (lf 1564851) (lf 8855247895680004816936) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 138554572243056) (lf 827427) (lf 827427)) (node (lf 14020088513050138345532) (lf 1044909887320539144) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1098959680723943444) (lf 1105927)) (node (lf 57728185999397) (lf 1008923977362178134) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 131952938975276) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1044920335634071572) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3178841) (lf 1107975676205924388) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9150404794865009737744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 8265096207105371308084) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 107762541953080) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925139) (lf 954852740864573456) (lf 129749620408376) (lf 12147925139)) (node (lf 31339772698647) (lf 7822284265248361283614) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 136352327729216) (lf 778333) (lf 778333)) (node (lf 9298276040563618382004) (lf 1108016360619688046) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1581201) (lf 1135014320159031342) (lf 1581201) (lf 1581201)) (node (lf 4094074925) (lf 9298059825442386935848) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 137997836664840) (lf 1892515) (lf 1892515)) (node (lf 141303956250849) (lf 1153002877862707212) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 6125057705276382412822) (lf 11208351879)) (node (lf 1044928033423917192) (lf 16107462768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047094345) (lf 8855301942174068244526) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 137998776074262) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3162467) (lf 9076734923155465437220) (lf 96217938911367)) (node (lf 12953395345) (lf 9150539902853831098384) (lf 12953395345) (lf 12953395345)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 17181925432) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777044238822162438) (lf 954852741804097566) (lf 140753461166136) (lf 10256777044238822162438)) (node (lf 1107986125593821334) (lf 9150539910550412492830) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321749) (lf 9298239987019668127816) (lf 6510321749) (lf 6510321749)) (node (lf 1117028513516142806) (lf 9076464691784659927048) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 29140078338053) (lf 13087703092) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 136350717116456) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 698136016963354636) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1153055654421626892) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 747675607227482126) (lf 90117)) (node (lf 88255274414891845003001860) (lf 963870386754863158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 7895990184446622285868) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 747682759690207244) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133315338247) (lf 3457327) (lf 8707601875600417259542) (lf 40133315338247)) (node (lf 11745468587) (lf 16643981379) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 7896107279136445759534) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1062934734277804054) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3211625) (lf 1153051257985663012) (lf 1187857)) (node (lf 1080969475363537064) (lf 117657408552976) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 7852433477) (lf 7822320307239519846454) (lf 7852433477) (lf 7852433477)) (node (lf 16175145169) (lf 1044942876092203076) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429642899) (lf 10603749406) (lf 1071964470836248644) (lf 14429642899)) (node (lf 66524279136309) (lf 9298122870339612098590) (lf 66524279136309) (lf 66524279136309)) (node (lf 1024093) (lf 8855401042256591503444) (lf 1024093) (lf 1024093)) (node (lf 1112522164304265398) (lf 6125057697579801018376) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597575) (lf 3408145) (lf 140747018387470) (lf 1597575)) (node (lf 30239321546759) (lf 12886237248) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 100067101294636) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1130485979371716622) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520453) (lf 3375425) (lf 7674728322658879438870) (lf 11342520453)) (node (lf 12684992677) (lf 9150341744470226436112) (lf 12684992677) (lf 12684992677)) (node (lf 129756332327052) (lf 9150593962542034059310) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980517101) (lf 1044925283906158628) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 3482023) (lf 936839987327451174) (lf 14026940559)) (node (lf 1482805) (lf 9150341752166807830558) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 9298276005921082507318) (lf 5839151175) (lf 5839151175)) (node (lf 68727597867093) (lf 138004547862598) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237129) (lf 13087604776) (lf 1062977062656868422) (lf 1237129)) (node (lf 1007677) (lf 94569274638376) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 131955757547606) (lf 1843297) (lf 1843297)) (node (lf 140754200477940) (lf 936823494652919816) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 7231871355800711905300) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 1008922875703066708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 9150539918246993887276) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487820840) (lf 698140415546802196) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3020005387) (lf 3260743) (lf 7231871364596804927524) (lf 3020005387)) (node (lf 11142328850567594819598) (lf 7084360451406527102992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271053890756680) (lf 7896071253637961613364) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192090799) (lf 1130517866820010022) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 3416479) (lf 9076897053841562697766) (lf 12013723795)) (node (lf 134702859460757) (lf 7822230222052832739358) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510272585) (lf 8855401031261475225664) (lf 6510272585) (lf 6510272585)) (node (lf 139104933028053) (lf 1130534363923857512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1288081174635470862) (lf 13087637548) (lf 9076870070726705397868) (lf 1288081174635470862)) (node (lf 1466523) (lf 8855256902879259574312) (lf 1466523) (lf 1466523)) (node (lf 876579) (lf 698140414741495816) (lf 876579) (lf 876579)) (node (lf 9445872513900345131228) (lf 140746615734280) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 9076680871163843870740) (lf 1543626759)) (node (lf 10920940896786378424328) (lf 14362632278) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 8264952088618760306734) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 1130534358286712852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25840603750407) (lf 3359067) (lf 1153029267752779812) (lf 25840603750407)) (node (lf 12953444521) (lf 8855301925681393827856) (lf 12953444521) (lf 12953444521)) (node (lf 14027399313) (lf 8855401024664405458996) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792527921232) (lf 138002668585016) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14295670933) (lf 1080971122617221136) (lf 1044949469739221048) (lf 14295670933)) (node (lf 93694038668630720082395158) (lf 9298023791147809767454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 9150539933640156676168) (lf 1827037) (lf 1827037)) (node (lf 13798705064518622167126) (lf 140753998405750) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 1024061) (lf 9150539916047970631720) (lf 1024061) (lf 1024061)) (node (lf 1990819) (lf 1062934733338279944) (lf 1990819) (lf 1990819)) (node (lf 1157563658807279808) (lf 1153012773467504652) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 78070023651342) (lf 548871)) (node (lf 99517145063557) (lf 900825489529700416) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 936833944040112140) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740061023700435124228) (lf 3359031) (lf 747680006213517334) (lf 9740061023700435124228)) (node (lf 15772016811) (lf 16913031292) (lf 15772016811) (lf 15772016811)) (node (lf 114362699776136) (lf 109962840309806) (lf 114362699776136) (lf 114362699776136)) (node (lf 68726792429613) (lf 1130538756467507222) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361882121) (lf 3342697) (lf 91264163184678) (lf 44531361882121)) (node (lf 1080969475229286544) (lf 123154966773776) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 102762974726246480931749908) (lf 9150485880549023481910) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159239) (lf 810740302842593320) (lf 9002947964452679057476) (lf 12282159239)) (node (lf 35737953542185) (lf 9298167906335885885470) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810645) (lf 9150593983432754987092) (lf 1810645) (lf 1810645)) (node (lf 8121147497) (lf 9002749773083725561864) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1335443) (lf 3358995) (lf 6124994653782087483412) (lf 1335443)) (node (lf 56628003266567) (lf 954873083104755784) (lf 56628003266567) (lf 56628003266567)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 85221681070094) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3506497) (lf 1044917583901933590) (lf 13490266249)) (node (lf 15906349229) (lf 7084324422609508073488) (lf 15906349229) (lf 15906349229)) (node (lf 16040730767) (lf 131953073193006) (lf 16040730767) (lf 16040730767)) (node (lf 139104127590573) (lf 1130534359360454692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187981) (lf 3309941) (lf 1098969576328708134) (lf 1187981)) (node (lf 64324987412517) (lf 7379472335485979164702) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667543) (lf 7896107289032050409536) (lf 7986667543) (lf 7986667543)) (node (lf 68727329169461) (lf 138005219033158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 864785697394393132) (lf 140753058463814) (lf 1269907)) (node (lf 417835) (lf 9297942731852075089960) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 9150666047623862812768) (lf 15101305041) (lf 15101305041)) (node (lf 1024123) (lf 882780298453483528) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 9076545763175022510100) (lf 13221568645)) (node (lf 31338833174565) (lf 1117009268907638868) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 9150548925446248644652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 747682760227078164) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 9002758795676143108132) (lf 9887652990688889487364)) (node (lf 11745419407) (lf 8855247882485865283600) (lf 11745419407) (lf 11745419407)) (node (lf 1712329) (lf 105565196386356) (lf 1712329) (lf 1712329)) (node (lf 16040943791) (lf 1130533259983028262) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 3539325) (lf 936856480001851448) (lf 1220629)) (node (lf 1098981675319574676) (lf 9297969747952281223198) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967253) (lf 8855446067257749012544) (lf 8120967253) (lf 8120967253)) (node (lf 136905641074869) (lf 1099008061853302892) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14966841503) (lf 1008901984982138926) (lf 14966841503) (lf 14966841503)) (node (lf 2056347) (lf 8855301938875533361192) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 747682759421771784) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 1153035862943596552) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 1098959680724058132) (lf 4764917767)) (node (lf 11342766217) (lf 1135030262339436640) (lf 11342766217) (lf 11342766217)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 140747421474836) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387275) (lf 3318163) (lf 1098968476817080356) (lf 96216999387275)) (node (lf 16174669969) (lf 7822320286348798918672) (lf 16174669969) (lf 16174669969)) (node (lf 132506252353737) (lf 9150593965840568942644) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 138004547862584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650327059) (lf 10939924496) (lf 1099005860212703288) (lf 30238650327059)) (node (lf 135801968418967) (lf 8855337962174994251806) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 9150548940839411433544) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 1152998479547695112) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351843) (lf 963877534721294388) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 117659019165736) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 1098963530357309448) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 8560172033800502018062) (lf 1106053)) (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 8855247897879028072492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152083120300038) (lf 3277113) (lf 1153012774138593302) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246156182241290) (lf 9150539919346505515054) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177963) (lf 90170355810340) (lf 16175177963) (lf 16175177963))) (node (node (lf 1225023080250834952) (lf 3260781) (lf 1071947978161717286) (lf 1225023080250834952)) (node (lf 7717953587) (lf 9298275985030361579536) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 116560447045686) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 140750642962500) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 900812295390167080) (lf 9076861041537218084932) (lf 118208171532435)) (node (lf 11511056563710617616424) (lf 131951999451166) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510338135) (lf 9298239993616737894484) (lf 6510338135) (lf 6510338135)) (node (lf 66528306077753) (lf 7231871349203642138632) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 7231862348601457147924) (lf 1409359877)) (node (lf 100617059377319) (lf 1135017065582231587) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953868501719538221060) (lf 7896107278036934131756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 936833944174329870) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 2885787659) (lf 3195205) (lf 1107967979624644630) (lf 2885787659)) (node (lf 1433647) (lf 9150359758868735950864) (lf 1433647) (lf 1433647)) (node (lf 15973613710) (lf 7379517383576880857140) (lf 15973613710) (lf 15973613710)) (node (lf 1957999) (lf 140748495216676) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 3277175) (lf 1153035864956862502) (lf 14026940553)) (node (lf 64325255864341) (lf 9150359766565317345310) (lf 64325255864341) (lf 64325255864341)) (node (lf 122060220809366) (lf 9298059838636526469184) (lf 122060220809366) (lf 122060220809366)) (node (lf 112434676557187076642734132) (lf 1130531063778312272) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 156136825323532) (lf 1008900880973791267) (lf 1108019656671526982) (lf 156136825323532)) (node (lf 1548459) (lf 7379508369780556333096) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 138553498501216) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 9076680864566774104072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 936830091722686484) (lf 11074183301)) (node (lf 57728185999399) (lf 14228414548) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 9298167914032467279916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915945) (lf 1130511268542185492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11611021453) (lf 3342673) (lf 936838887815708708) (lf 11611021453)) (node (lf 16040452239) (lf 7379517363785671557136) (lf 16040452239) (lf 16040452239)) (node (lf 15101206729) (lf 9150485879449511854132) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 1130538757541249062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 900799095143424016) (lf 140750642249784) (lf 5704425477)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 9150666030031676768320) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 134705544077493) (lf 1130538762238869612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1843359) (lf 1116988373152940067) (lf 1843359) (lf 1843359)) (node (lf 4362575917) (lf 8265042157312772997160) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 882790748243132424) (lf 1925351) (lf 1925351)) (node (lf 141304224686305) (lf 9076870015751124008968) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 9076861015148939018260) (lf 10134560903)) (node (lf 15637749925) (lf 15033983072) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 7822284274044454305838) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 747682760361295894) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938911371) (lf 3490145) (lf 8707800041680603316260) (lf 96217938911371)) (node (lf 12953428113) (lf 109960827043856) (lf 12953428113) (lf 12953428113)) (node (lf 14430150867) (lf 131953475846196) (lf 14430150867) (lf 14430150867)) (node (lf 16175194321) (lf 135250333057080) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447049751) (lf 774708756708950046) (lf 1108015258624950328) (lf 47832447049751)) (node (lf 855784546461073558) (lf 7896161313535881281566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 9150593976835685220424) (lf 1728667) (lf 1728667)) (node (lf 136905775308983) (lf 7231790284410349322248) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 140747891343368) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 1153035863212032012) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1062927584633339918) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1116998271643877440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 7084369473998944649260) (lf 1581247) (lf 1581247)) (node (lf 7986864231) (lf 1130538755796418572) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520455) (lf 3440955) (lf 1098960780235571222) (lf 11342520455)) (node (lf 11068532865973856059404) (lf 86871082516496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906513037) (lf 9150548926545760272430) (lf 15906513037) (lf 15906513037)) (node (lf 15906726061) (lf 90170355925028) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956873) (lf 3285391) (lf 882796791127900198) (lf 9731956873)) (node (lf 16308936883) (lf 6715371534432717832222) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 9298167919530025418806) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 138002668585030) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 963877533915988008) (lf 1044949469739221062) (lf 118209782210711)) (node (lf 11511308769138242388008) (lf 6641602578033813061672) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1843423) (lf 138552693194836) (lf 1843423) (lf 1843423)) (node (lf 141303956300021) (lf 9076545756577952743432) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 9002749779680795328532) (lf 2483134469)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295834821) (lf 109962706092076) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642281) (lf 1071941932995690510) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3342661) (lf 9003056025554968707094) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 7379481334988652527632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192777) (lf 9297978767246163886132) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 882796796832153638) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10109185075051545919507) (lf 3187075) (lf 9076861025044543668262) (lf 10109185075051545919507)) (node (lf 99517816152213) (lf 8264925058224903012382) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 8855392024062220468288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576213) (lf 140754334384208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 9076861048134287851600) (lf 1302559)) (node (lf 1564843) (lf 9150395800859894513704) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 138555109113976) (lf 942183) (lf 942183)) (node (lf 114852565098911132447113276) (lf 1062924286098456584) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1107966880112902164) (lf 1006706695)) (node (lf 57727112224777) (lf 1080981565829988387) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528773) (lf 9298276000423524368428) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 1130531059751780372) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 17043571204107) (lf 3211609) (lf 140748494667812) (lf 17043571204107)) (node (lf 11745468585) (lf 9297978747454954586128) (lf 11745468585) (lf 11745468585)) (node (lf 15101206673) (lf 8855392017465150701620) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 138001863180344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295408787) (lf 954870333050617872) (lf 130849266253880) (lf 14295408787)) (node (lf 65424767508519) (lf 7896071241543333707806) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 138551351017536) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 1130538762373087342) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1843345) (lf 11678277678) (lf 1843345) (lf 1843345)) (node (lf 499765) (lf 109962437656616) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 936833943771676680) (lf 1990891) (lf 1990891)) (node (lf 141303956250817) (lf 7674584201973245181964) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 738672806019235862) (lf 11208417415)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 9150449847353957941294) (lf 5436416009) (lf 5436416009)) (node (lf 7315742795) (lf 1130511268676403222) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480967) (lf 3195235) (lf 1153035864822644772) (lf 10671480967)) (node (lf 16174817449) (lf 9298113855443775946768) (lf 16174817449) (lf 16174817449)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 17248952557) (lf 107762541969476) (lf 17248952557) (lf 17248952557))) (node (node (lf 10256777044239291965446) (lf 954870333990141982) (lf 1108019656671526968) (lf 10256777044239291965446)) (node (lf 1107989974220062870) (lf 9298113863140357341214) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389402717) (lf 131954818023496) (lf 8389402717) (lf 8389402717)) (node (lf 1117028513516142774) (lf 1153002877594271752) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 55528894341157) (lf 864791194952532022) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 138549740404776) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 698139315498287116) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 666610814874189838) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 747675608167006222) (lf 155653)) (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 1130494775330652172) (lf 15906676933) (lf 15906676933))) (node (node (lf 22541129293829) (lf 3506479) (lf 9002749780780306956310) (lf 22541129293829)) (node (lf 11611234443) (lf 16644595832) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8855337970971087274030) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 1130533258909286422) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9346855575561) (lf 3228009) (lf 9076897052742051069988) (lf 9346855575561)) (node (lf 1080959579624636560) (lf 8855446040869469945872) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 5704818709) (lf 7896107283534492270646) (lf 5704818709) (lf 5704818709)) (node (lf 17248952529) (lf 1130531062973005892) (lf 17248952529) (lf 17248952529))) (node (node (lf 10671546503) (lf 13087522846) (lf 1107993268392083524) (lf 10671546503)) (node (lf 35737953558569) (lf 117658348077086) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305045) (lf 9150548947436481200212) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 7231862342004387381256) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3457297) (lf 1153049057485979662) (lf 1204363)) (node (lf 56628540153895) (lf 12885450816) (lf 56628540153895) (lf 56628540153895)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 738675560569667598) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 3408193) (lf 8560172038198548529174) (lf 13490004101)) (node (lf 11611185293) (lf 9297915697060171284496) (lf 11611185293) (lf 11611185293)) (node (lf 129757137731724) (lf 9298167915131978907694) (lf 129757137731724) (lf 129757137731724)) (node (lf 139104396091565) (lf 1130531060825522212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731940489) (lf 3178869) (lf 1044926379994955814) (lf 9731940489)) (node (lf 31339638579237) (lf 9297915704756752678942) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151127) (lf 136351656640566) (lf 5839151127) (lf 5839151127)) (node (lf 68727597867061) (lf 130852286480454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220745) (lf 783720904101576748) (lf 1071984262045827142) (lf 1220745)) (node (lf 516147) (lf 6715398561528040243240) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 9298276023513268551766) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905708437736) (lf 1098953083654176776) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 747678906701889556) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 1008922877850550356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369674949) (lf 9298113870836938735660) (lf 15369674949) (lf 15369674949)) (node (lf 108807456308923179341512744) (lf 1130485979774369812) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140957189) (lf 3293511) (lf 747687702794911780) (lf 1140957189)) (node (lf 11745452199) (lf 7379508356586416799760) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052884049936) (lf 8265006135112823734324) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194343) (lf 1044926383417786406) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3441021) (lf 1153055656166457382) (lf 14161207443)) (node (lf 134702322458773) (lf 7896017198347805163550) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967255) (lf 9150548936441364922432) (lf 8120967255) (lf 8120967255)) (node (lf 139104933028021) (lf 1130537662458789992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10671546511) (lf 810743601377476654) (lf 9076897092324469669996) (lf 10671546511)) (node (lf 2056371) (lf 9150404808059149271080) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 1130485978969063432) (lf 942147) (lf 942147)) (node (lf 9445872513900345131196) (lf 8560226073697495678984) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 936830091722801172) (lf 2617368583)) (node (lf 11342766245) (lf 14362001475) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 9297969756748374245422) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803241) (lf 1130537656821645332) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961376916589078724614) (lf 3391835) (lf 936838887815823396) (lf 9961376916589078724614)) (node (lf 11745435793) (lf 9150449830861283524624) (lf 11745435793) (lf 11745435793)) (node (lf 16175079633) (lf 9298122882434240004148) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 127553751547960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 1134986279256350736) (lf 1062963868517138488) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 105563719991326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 9298113886230101524552) (lf 1810643) (lf 1810643)) (node (lf 13798705064518622036022) (lf 140754334695542) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 319523) (lf 900818892459933748) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 9298113868637915480104) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 1130533257969762312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157561459784024256) (lf 1107962482066391052) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 1107963581578018830) (lf 155659)) (node (lf 125906229469349) (lf 900827140743299136) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 7674593214670058078230) (lf 9740205138888510980100)) (node (lf 15771984011) (lf 6198817656675055681552) (lf 15771984011) (lf 15771984011)) (node (lf 127556839309448) (lf 7896161322331974303790) (lf 127556839309448) (lf 127556839309448)) (node (lf 13429734148749317144620) (lf 140754333909014) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1224988445433233416) (lf 3178861) (lf 936839987327336486) (lf 1224988445433233416)) (node (lf 1466419) (lf 9150666003643397701648) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 109963377180726) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679251) (lf 1130534361507938372) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 819747502097350696) (lf 9076734940747651481668) (lf 14429642887)) (node (lf 66524816023605) (lf 123155906297886) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353237) (lf 9298167936022699835476) (lf 16980353237) (lf 16980353237)) (node (lf 66528440295481) (lf 9076536749378697986056) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7158066364012550996100) (lf 3424531) (lf 9002686729286012026900) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 954873085252239432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9150449846254446313516) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 882790748645785614) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 1062931982679851030) (lf 7379454313395251101828)) (node (lf 15906218125) (lf 7822194185559232315408) (lf 15906218125) (lf 15906218125)) (node (lf 16040845455) (lf 9298276001523035996206) (lf 16040845455) (lf 16040845455)) (node (lf 15906676909) (lf 1130537657895387172) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 3342709) (lf 1107976775717666854) (lf 14026940557)) (node (lf 64324987412501) (lf 7822194193255813709854) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 8265042170506912530496) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187077582389332) (lf 17181139014) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269899) (lf 900814494413422636) (lf 1108015258624950342) (lf 1269899)) (node (lf 11585104751533025017898) (lf 95668786282536) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17248821469) (lf 131956428636256) (lf 17248821469) (lf 17248821469)) (node (lf 2072827) (lf 7674728314962298044424) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 1153012774004375572) (lf 10000375941)) (node (lf 22542605918217) (lf 1135023662652096547) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687883271) (lf 9298122878036193493036) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803303) (lf 1130494775867523092) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940491) (lf 3178833) (lf 9076545771971115532324) (lf 9731940491)) (node (lf 16040452263) (lf 9150395787665754980368) (lf 16040452263) (lf 16040452263)) (node (lf 1843409) (lf 7822320306140008218676) (lf 1843409) (lf 1843409)) (node (lf 16040911023) (lf 1130534359494672422) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556941843) (lf 3383707) (lf 1044942872669356088) (lf 3556941843)) (node (lf 1098977826827436180) (lf 98966650126366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120868937) (lf 9150593972437638709312) (lf 8120868937) (lf 8120868937)) (node (lf 139104664461525) (lf 1130537662727225452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 1080959575597105187) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 105564391079976) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 1130494775062216712) (lf 1990885) (lf 1990885)) (node (lf 141304224751857) (lf 1153049057083326472) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 1107966880113016852) (lf 4765048839)) (node (lf 15637749927) (lf 15033172003) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 8264961095818015064110) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063144) (lf 140754333892628) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731956875) (lf 3375457) (lf 1107975676206039076) (lf 9731956875)) (node (lf 12953428137) (lf 7896107262643771342864) (lf 12953428137) (lf 12953428137)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 130852286480440) (lf 16175194345) (lf 16175194345))) (node (node (lf 47830836371475) (lf 9664225296) (lf 1108013059601662008) (lf 47830836371475)) (node (lf 105015642742935) (lf 9150485867354883948574) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 9298122893429356281928) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 1152999579059339272) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 8855446054063609479208) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 1130537656016338952) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1153029266142167052) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1153029266276384782) (lf 1138821)) (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 9150395803058917769260) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986815079) (lf 1071941932861472780) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152083120300036) (lf 3309881) (lf 882787994900561942) (lf 9740205152083120300036)) (node (lf 11068316684945203691532) (lf 7822131135164449013776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14832771269) (lf 9298113871936450363438) (lf 14832771269) (lf 14832771269)) (node (lf 132507057873069) (lf 137999715598372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 3309933) (lf 1098969576328593446) (lf 79724190736521)) (node (lf 3691405331) (lf 136349106503696) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 117659958689846) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 140750642700356) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 900827139132686376) (lf 1153051260133146692) (lf 118209782145171)) (node (lf 11511308769138242404404) (lf 9298275992726942973982) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510338079) (lf 131955623329876) (lf 6510338079) (lf 6510338079)) (node (lf 8121131065) (lf 747672309632122888) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 738671707447132180) (lf 2483101701)) (node (lf 100616656707719) (lf 1135017070347386952) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 8265042159511796252716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1044920335231418382) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3227973) (lf 140747555258390) (lf 2885804043)) (node (lf 25841409253391) (lf 9297933711458680799248) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783577230) (lf 7822239241346715402292) (lf 130856783577230) (lf 130856783577230)) (node (lf 62129856929839) (lf 140754334023716) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940553) (lf 3309943) (lf 8781695105466144456742) (lf 14026940553)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 109964048269376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028083) (lf 1062963871671484496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 156136825651220) (lf 1008900885470511148) (lf 140753863868486) (lf 156136825651220)) (node (lf 1548443) (lf 7822230227550390878248) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 9298276037806919712880) (lf 942181) (lf 942181)) (node (lf 14020088513050675347516) (lf 1153029265873731592) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 1044916484390191124) (lf 13221666949)) (node (lf 57727112241161) (lf 14227767363) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 123156845821996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608430249) (lf 137998641971220) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988677) (lf 3424597) (lf 1044925280483213348) (lf 11610988677)) (node (lf 96218744414351) (lf 7896026197850478526480) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 9298059832039456702516) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 140748629696550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704687637) (lf 900809545336029200) (lf 114354578571320) (lf 5704687637)) (node (lf 31339772796967) (lf 9150404802561591132190) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248285167688) (lf 131954281152576) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9298276040563618513108) (lf 140754334613612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15100797073) (lf 1135002771930857507) (lf 15100797073) (lf 15100797073)) (node (lf 532541) (lf 8855337967672552390696) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 1130511267736879112) (lf 1990887) (lf 1990887)) (node (lf 141304224686273) (lf 9076897037348888281096) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 9076897043945958047764) (lf 11208302727)) (node (lf 128104447385737) (lf 1117024662070427760) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899512329) (lf 7896071250339426730030) (lf 4899512329) (lf 4899512329)) (node (lf 9150666052578913616040) (lf 1130494776001740822) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671480971) (lf 3514795) (lf 8781587017975575740452) (lf 10671480971)) (node (lf 16174817453) (lf 8265096187314162008080) (lf 16174817453) (lf 16174817453)) (node (lf 16309199059) (lf 9298276004821570879540) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347177) (lf 138005219033144) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777031044682629126) (lf 810737553727979550) (lf 140753326932024) (lf 10256777031044682629126)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021967398977690) (lf 123158724870216) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 135805995245751) (lf 666607516339306504) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 12080930868) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 131952670539816) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 140746616168456) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 9076861010750892507148) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 1071934784022298638) (lf 1138823)) (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 8264961094718503436332) (lf 17248559295) (lf 17248559295)) (node (lf 7449927751) (lf 140747891376140) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3473723) (lf 1107967979624529942) (lf 13490004103)) (node (lf 11068532865973856010252) (lf 6715371526736136437776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15906414733) (lf 9298122879135705120814) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091621) (lf 137999715713060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956873) (lf 3309935) (lf 8781532975879558823974) (lf 9731956873)) (node (lf 12282388627) (lf 7379454321087469649950) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 127553751547974) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 1008898681950502947) (lf 1071971067906097222) (lf 7896026205551422750854)) (node (lf 516157) (lf 8264916056523206393896) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 123159664394326) (lf 1827031) (lf 1827031)) (node (lf 136905775554793) (lf 1153012773199069192) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 9076536755975767752724) (lf 4630618117)) (node (lf 127005338427527) (lf 963886874261880867) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369576645) (lf 7896161321232462676012) (lf 15369576645) (lf 15369576645)) (node (lf 62129453998121) (lf 1130534357884059662) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 765696608578928779) (lf 3162439) (lf 9076861016248450646038) (lf 765696608578928779)) (node (lf 11142328850567594852390) (lf 7822203192758487072784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750363153) (lf 100067638165556) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503521126143666995246) (lf 1130511269750145062) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 3219847) (lf 1153051258119880742) (lf 10134659219)) (node (lf 134702322573477) (lf 95668115193886) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272597) (lf 9150539929242110165056) (lf 6510272597) (lf 6510272597)) (node (lf 139104664576181) (lf 1062977065811017832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1288063580368977934) (lf 1135001672419213347) (lf 1153055658985029712) (lf 1288063580368977934)) (node (lf 1564827) (lf 9297969753449839362088) (lf 1564827) (lf 1564827)) (node (lf 843843) (lf 698134917183275016) (lf 843843) (lf 843843)) (node (lf 141304224719085) (lf 1071931485487415304) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 140747420925972) (lf 1543577607)) (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 136350985551916) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 1062934734143586324) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 17043571204103) (lf 3277145) (lf 882795691616272420) (lf 17043571204103)) (node (lf 12953444525) (lf 100065222246416) (lf 12953444525) (lf 12953444525)) (node (lf 16174948497) (lf 9150539922645040398388) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662171752) (lf 10402447416) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136283283) (lf 963877532305375248) (lf 134148203790392) (lf 117110136283283)) (node (lf 65424767508503) (lf 8265006123018195828766) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 7896161336625625464904) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 140754334629998) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843393) (lf 11677491246) (lf 1843393) (lf 1843393)) (node (lf 8389107765) (lf 7896161319033439420456) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1130517864806744072) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281824) (lf 1153011673955860492) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 747680011046158471) (lf 3506477) (lf 738672806958759958) (lf 747680011046158471)) (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 9298023799943902789678) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 137998776188950) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 3228003) (lf 9003056033251550101540) (lf 11745222791)) (node (lf 16174620817) (lf 116557896908816) (lf 16174620817) (lf 16174620817)) (node (lf 16309182611) (lf 8855301946572114755638) (lf 16309182611) (lf 16309182611)) (node (lf 16175177937) (lf 138001863196740) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517546408279781031942) (lf 1080971123556745246) (lf 140753863868472) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 116558836432926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 9298276015816687157320) (lf 794717) (lf 794717)) (node (lf 1117028513516011702) (lf 6124994647185017716744) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 88253503491431971867082756) (lf 900819991971561526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 6641611587432091074604) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 1130484879725854732) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 675618014128947214) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 9076545759876487626766) (lf 155655)) (node (lf 99517413531813) (lf 12215148598) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 9297942734051098345516) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 85221546852364) (lf 15906676901) (lf 15906676901))) (node (node (lf 40133315338245) (lf 3391797) (lf 9076536757075279380502) (lf 40133315338245)) (node (lf 15772000427) (lf 16912769148) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 9150485876150976970798) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 1130534358420930582) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898509) (lf 3260777) (lf 1153055656032239652) (lf 44531361898509)) (node (lf 1080969475363537040) (lf 9150593946049359642640) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 7852433429) (lf 8265042165009354391606) (lf 7852433429) (lf 7852433429)) (node (lf 9445818464107210014928) (lf 1062957274601717828) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282224791) (lf 774711505823563816) (lf 140750642266180) (lf 12282224791)) (node (lf 66524816023607) (lf 8855446048566051340318) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843421) (lf 9298122900026426048596) (lf 1843421) (lf 1843421)) (node (lf 8121147509) (lf 738665110377365512) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1335435) (lf 3490065) (lf 9076861011850404134926) (lf 1335435)) (node (lf 30239724199943) (lf 13087801408) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 747682759824424974) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342585993) (lf 3440961) (lf 1153029266813255702) (lf 11342585993)) (node (lf 15906218149) (lf 92368640737296) (lf 15906218149) (lf 15906218149)) (node (lf 129757137633420) (lf 123156980039726) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177901) (lf 1062939682415673380) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 3195253) (lf 1062940778772873254) (lf 9731940489)) (node (lf 31339638579221) (lf 92369580261406) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667591) (lf 138550679928886) (lf 7986667591) (lf 7986667591)) (node (lf 66528305913909) (lf 138004682096710) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10067542152) (lf 810742501865848876) (lf 1099005860212703302) (lf 10067542152)) (node (lf 516139) (lf 7822203205952626606120) (lf 516139) (lf 516139)) (node (lf 15101321425) (lf 136353804124246) (lf 15101321425) (lf 15101321425)) (node (lf 140754200477928) (lf 1107960283043135496) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 8560036929110215540756) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1080980471888609364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 116559775957036) (lf 14295801989) (lf 14295801989)) (node (lf 108807751456828358694338600) (lf 738675560972320788) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020038157) (lf 3342663) (lf 7674593222366639472676) (lf 3020038157)) (node (lf 11745452175) (lf 7822230214356251344912) (lf 11745452175) (lf 11745452175)) (node (lf 1513271053890756624) (lf 9150449850652492824628) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192058031) (lf 1130531060959739942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 3473789) (lf 1153056755678101542) (lf 14161436819)) (node (lf 846776247694688404) (lf 8264952079822667284510) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120885321) (lf 9298122889031309770816) (lf 8120885321) (lf 8120885321)) (node (lf 136905641205973) (lf 1130538761970434152) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14966579351) (lf 954858789453594670) (lf 1153055660864077932) (lf 14966579351)) (node (lf 1400987) (lf 100066832859176) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 738675560167014408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 8707800026287440527368) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 1044916484390305812) (lf 4764852231)) (node (lf 92919941079177) (lf 14362894422) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028807) (lf 98967723868206) (lf 7047028807) (lf 7047028807)) (node (lf 132506789159081) (lf 1130538756333289492) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 1044925280483328036) (lf 9961448974183116652550)) (node (lf 16174669993) (lf 9298023783451228373008) (lf 16174669993) (lf 16174669993)) (node (lf 15101206673) (lf 117659824472116) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363565) (lf 138004279394360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087049461892) (lf 1134996725959720976) (lf 1098992666072973368) (lf 954862087049461892)) (node (lf 100617327796375) (lf 7822320294045380313118) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 116561655005256) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 5534653800828964536328) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 352291) (lf 954862087988478004) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 116559507521576) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1071941932593037320) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 140746884055052) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 140747018272782) (lf 548883)) (node (lf 99517413499013) (lf 954868679756480547) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 1130531059214909452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760605864921497911300) (lf 3178809) (lf 8560036930209727168534) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 6641539514444890226704) (lf 1417261) (lf 1417261)) (node (lf 127557309112456) (lf 8265096203806836424750) (lf 127557309112456) (lf 127557309112456)) (node (lf 13429788191944845590572) (lf 747687708499165220) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1225023080250851340) (lf 3195245) (lf 1044926379994841126) (lf 1225023080250851340)) (node (lf 3691421747) (lf 9298239956233342550032) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 8265096208204882935862) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 1130537660042870852) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 864783491727163427) (lf 1153035866970128452) (lf 14429905047)) (node (lf 66524279119913) (lf 9150666011339979096094) (lf 66524279119913) (lf 66524279119913)) (node (lf 2072797) (lf 123159530176596) (lf 2072797) (lf 2072797)) (node (lf 8121147449) (lf 1153011673687425032) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1089541) (lf 3178773) (lf 6125057704176870785044) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 963880284506996808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 85221681184782) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3547567) (lf 1071939182068809750) (lf 1138699)) (node (lf 130303739076749) (lf 7895981161854204739600) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728464) (lf 136351119769646) (lf 15973728464) (lf 15973728464)) (node (lf 16980484269) (lf 1130538757407031332) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 3211639) (lf 140748629000230) (lf 14026940557)) (node (lf 31339638464533) (lf 7895981169550786134046) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 8855337980866691924032) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582258228) (lf 17180876870) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 4093812749) (lf 954857689941966892) (lf 140753326932038) (lf 4093812749)) (node (lf 1564861) (lf 6715425583125804515368) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 9298276029010826690656) (lf 17248821457) (lf 17248821457)) (node (lf 2056435) (lf 8560172030501967134728) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 882786895388934164) (lf 11074117765)) (node (lf 57727112241189) (lf 1135023665269669972) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 117659287601196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789404873) (lf 85222083723284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988683) (lf 3211601) (lf 1153012775078117412) (lf 11610988683)) (node (lf 12819226767) (lf 9297969740255699828752) (lf 12819226767) (lf 12819226767)) (node (lf 1974481) (lf 7896107282434980642868) (lf 1974481) (lf 1974481)) (node (lf 1080995317913796782) (lf 1130537658029604902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704425491) (lf 116559171977283) (lf 1098986069003108408) (lf 5704425491)) (node (lf 9002857884217955877012) (lf 7379517371482252951582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967241) (lf 9298167925027583557696) (lf 8120967241) (lf 8120967241)) (node (lf 139104664461493) (lf 1108015261108060268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302673) (lf 1080959579020197934) (lf 1302673) (lf 1302673)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 85221278416904) (lf 1876163) (lf 1876163)) (node (lf 141304224751841) (lf 9076861008551869251592) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 79187223900077411688054791) (lf 3457321) (lf 140747421040660) (lf 79187223900077411688054791)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 738675561106538518) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956871) (lf 3408225) (lf 140748494782500) (lf 9731956871)) (node (lf 11611218065) (lf 9150485859658302554128) (lf 11611218065) (lf 11611218065)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 138004682096696) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238650327047) (lf 13087408144) (lf 140753058463800) (lf 30238650327047)) (node (lf 135802505322663) (lf 9298059819944828796958) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 117661166649416) (lf 1826971) (lf 1826971)) (node (lf 136905775440087) (lf 6124985639985762959368) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 9150593959243499175976) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 1107970729612066824) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1044912086343794700) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 936826793187917838) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028280) (lf 9297969755648862617644) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274567) (lf 1130537656284774412) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907719) (lf 3359035) (lf 82468070162454) (lf 9731907719)) (node (lf 11068532865973856059428) (lf 9150296708473952649232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906513093) (lf 116559910174766) (lf 15906513093) (lf 15906513093)) (node (lf 16980484331) (lf 882795697320525860) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956877) (lf 3342701) (lf 1107976775717552166) (lf 9731956877)) (node (lf 12282405043) (lf 138548129792016) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 8855446061760190873654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 140754334285892) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 954855490918711336) (lf 1153052359644790852) (lf 100615985488007)) (node (lf 11511308765289750364200) (lf 136350046027806) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054815) (lf 9298276022413756923988) (lf 6376054815) (lf 6376054815)) (node (lf 8121032761) (lf 8781397851398063046664) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 7674584206371291693076) (lf 4630585349)) (node (lf 127005875314855) (lf 13422362659) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 1130531059349127182) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3260741) (lf 9076734915458884042774) (lf 9597722763)) (node (lf 34637770711055) (lf 94567664025616) (lf 34637770711055) (lf 34637770711055)) (node (lf 15973728398) (lf 8264961099116549947444) (lf 15973728398) (lf 15973728398)) (node (lf 62129856897071) (lf 91269867438118) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1712273) (lf 3424633) (lf 9003056034351061729318) (lf 1712273)) (node (lf 93091568025198314593337380) (lf 94568603549726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135254360342678) (lf 7896161332227578953792) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905641320661) (lf 1130537660848177232) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 156136825651212) (lf 1080958479508570156) (lf 9003056057440805912656) (lf 156136825651212)) (node (lf 2056381) (lf 8264952085320225423400) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 136355548954736) (lf 827459) (lf 827459)) (node (lf 14020088513050675216444) (lf 936823494653034504) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 1062930883168108564) (lf 13221798021)) (node (lf 31338833158153) (lf 14228676692) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 9150666019036560490540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 1130517865612050452) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774698310208405636) (lf 3539285) (lf 1098968476816965668) (lf 774698310208405636)) (node (lf 131403384938639) (lf 8855256889685120040976) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 109963242962996) (lf 14027399313) (lf 14027399313)) (node (lf 62129856913489) (lf 140754334040102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981059645083369476) (lf 900827137522073616) (lf 127550328717368) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 100066161770526) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248956272712) (lf 9298276011418640646208) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9298276040563618513076) (lf 1130537662861443182) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15101075615) (lf 1135002774548742190) (lf 15101075615) (lf 15101075615)) (node (lf 8389140541) (lf 9150485872852442087464) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 85221278531592) (lf 1892547) (lf 1892547)) (node (lf 141304224555201) (lf 1153055654153191432) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 1153055654958497812) (lf 10134610055)) (node (lf 15637749897) (lf 1135039060579942512) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 85222217941014) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3539297) (lf 9002947946860493013028) (lf 11745222795)) (node (lf 16174653585) (lf 8855391997673941401616) (lf 16174653585) (lf 16174653585)) (node (lf 14295916691) (lf 136351522422836) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 17181139000) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777044239291965458) (lf 819744752982736926) (lf 1108016358136594488) (lf 10256777044239291965458)) (node (lf 1107989974220161174) (lf 8855392005370522796062) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 9150666034429723279432) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 9002677715489687502856) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139809902597) (lf 12080144436) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592303) (lf 9298275998224501112872) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 140754333794312) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1153051256375050252) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1098956382189174798) (lf 1204359)) (node (lf 30239724216359) (lf 1135014321366990912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581245) (lf 9150404810258172526636) (lf 1581245) (lf 1581245)) (node (lf 7449927719) (lf 140754333827084) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 3506491) (lf 140747555143702) (lf 9731907717)) (node (lf 11611234469) (lf 7379454313390888255504) (lf 11611234469) (lf 11611234469)) (node (lf 129757137731780) (lf 117659421818926) (lf 129757137731780) (lf 129757137731780)) (node (lf 16175177957) (lf 936838892849070116) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187983) (lf 3408241) (lf 9002893904764476096550) (lf 1187983)) (node (lf 16308953267) (lf 7822176178857304195102) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 9150666024534118629430) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329415253) (lf 138004279394374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237141) (lf 1008898686447255592) (lf 1107999865461932102) (lf 1237141)) (node (lf 499763) (lf 9150359772062875484200) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 9150666042126304673878) (lf 14967038111) (lf 14967038111)) (node (lf 141303956300009) (lf 882780298319167496) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 1153011674492731412) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 963886879429279828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495621) (lf 8265096202707324796972) (lf 13490495621) (lf 13490495621)) (node (lf 66527500509225) (lf 140747891392526) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3211591) (lf 9076897045045469675542) (lf 1155085)) (node (lf 11142328842320922066958) (lf 9150368766067990708240) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843385361) (lf 7379562419573154644020) (lf 62127843385361) (lf 62127843385361)) (node (lf 1648378493627318318) (lf 91269867552806) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12013707411) (lf 3375485) (lf 9003083055948826001446) (lf 12013707411)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167561) (lf 9298113881832055013440) (lf 5839167561) (lf 5839167561)) (node (lf 134706483601589) (lf 1130533264412213352) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288081172555022350) (lf 1135001675037114412) (lf 9076861061328427384936) (lf 1288081172555022350)) (node (lf 2056383) (lf 7379517376979811090472) (lf 2056383) (lf 2056383)) (node (lf 843811) (lf 698136016694919176) (lf 843811) (lf 843811)) (node (lf 141304224653501) (lf 1098953083654291464) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 882786895523250196) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 1117010368419266646) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 138550008840236) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 1130533258775068692) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 25840603766799) (lf 3293529) (lf 7674728330355460833316) (lf 25840603766799)) (node (lf 11745468561) (lf 7379562399781945344016) (lf 11745468561) (lf 11745468561)) (node (lf 15101206729) (lf 9298113875234985246772) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171728) (lf 16844898360) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147925125) (lf 1008895936393117712) (lf 135247849635896) (lf 12147925125)) (node (lf 30239992635415) (lf 8855301933377975222302) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 8265096218100487585864) (lf 1007711) (lf 1007711)) (node (lf 9298276040562678857908) (lf 1130538762775740532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123158188507280) (lf 13087653934) (lf 123158188507280) (lf 123158188507280)) (node (lf 499757) (lf 8265096200508301541416) (lf 499757) (lf 499757)) (node (lf 1925283) (lf 1044920334828765192) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281792) (lf 747674507715854348) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1122313) (lf 3359023) (lf 7674584207470803320854) (lf 1122313)) (node (lf 7181033515) (lf 1135043456478969976) (lf 7181033515) (lf 7181033515)) (node (lf 7047028745) (lf 105564793733166) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1044920335768289302) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 3309923) (lf 1153049058962374692) (lf 11745353871)) (node (lf 16174817425) (lf 9150548910053085855760) (lf 16174817425) (lf 16174817425)) (node (lf 8929188018558074372242) (lf 9298023804341949300790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314385) (lf 936856485035114564) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 936856480001867844) (lf 10671546515)) (node (lf 35737953558581) (lf 8855401012569777553438) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 136352864600136) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 675614714654539784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414894044227608610) (lf 954863187500105782) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 7379481350381815316524) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 738675560435449868) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 738668408912248846) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p39484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eca16ac0810106018408182cb095614840f6819f031e496c8c140bb81760b5408052798bfe19b2925c00b0002492a93bc58b094949ce18b83748fd71fac2ba527187ae1052931c2a3042d48ce30a9262a253495c44851278fea23742aa4831800e00044188396a1670a3c18348638bf6002c0008505065e10dc91983968d7f246c44946bb86a6042c040808300ba017c030805b00b2002400088630d7642a47fe90a121160b2c0f68247047e1844318862b04ca42cc855907d212e17bc3c6864712061fbc42d82010526125c85646bb86a6042c040808300be018402d80590d76405c89182cb03da091c11f862f0c5609940cf919d233643948aa925520c91aee43183530206017c030805b00b21aec88d8ebf200a3b0421581c50d7e0404254819f002a0094822819d224e1204300849524e5449e02f80612216016c80284a91d823afc040807f224a1e5c24a85750a5e13cc48c86090c1a44ac3d282790a0e2f8a48cc42b24e11afe02f80610d76016c80282c7059e07147608ebf06a6040c02c84a90d7e06740a18145079a15d420f87eb8b56077a35fc05f00c2016c35d900510c6446c07b84a905a644a41598ec11d7e020402c80090002060c93a90c5092a15d4297912d0c36125c8938679052617d410088590fd6246435f5275885607ac02b802ca4e7112c936c4f30ae91aee43183530102020c081806100b60164004800103da1aec123823f0c2218c431591832022408480c82651ffe402c2f7878d0c8e240c3f7885b04020a4c936518383da0164123862b0c5e18c411f81c5020212a40cf8015004a067429884f324e6460c8c0905f2292099492a90dca4e7175c2e492718996112a35dc86300c2016c15982cb20220b3435d901ca4df0204041806100b6015c02a8fff24aa3fea35dc1ed06a60204041806100b601640cf8ffb201649ac12286310c56408480c878f0d7649b624b901aa4d70204041806100b609b413290191ffe495619792549063055c4188890a4ab002400086130f2e17bc92a52698b1615d292ec00700024972418c93d1061499e49d89189c7b0f940ef492b8ff224aa71dce3d1c7615d2932c4cd03bd498e2f7832f24ab191c1019249a4ae240a35dc61b0bd21b4c33c864712021fac48c86ba963323ac45c486396320d4c924810b0102020c02f806100b2448c8aa81ed048e18bc315919d10c6466a924cb1906a60204041805d00be018402c9249211607b412386310c5e18ac85990af2156495484b52498102020c081805f00c201640cf9249038a0404012802709560674290925b24c344bc210925f8b5e077a92dc059000e0004123823f0c6218ac132925b22ae419c8d490e70a0a1e3c197925d82ae486c2aa525b801200042f69217236243a4834915b0f1a0cbc28285550406496646d9257927a216a90bc86322be1e2c90b52558f1a485a924c0810106017c030805b00b240147fd900b03da091c282862f0c5640749249018a48b168c2ab4b1996320d4c02e805f00c2016c92a924490c71e5c90b47fd8ffa218a92ac10b00be01840cf925724aa448a92bc19f0206017c030805b24aa401492b81c503bd495e02f80610b5e44ba92ac0810106018402d805903da0b34165901d1ff6402c2829249203218ac929c26d048902f60d680bca4a3040c0ef524f8a0a4922926c2c9058a0f32924c00b000217b430987972491492e2f692498c8e485421b52478aaa487421b52459ffa0b2c8455243920e48d648d88dca44f0ccc66e484fa44e213a58cd235021602040e880c7163149062c384cd09412c6602d805d03ba2c6291ed23d109d2c6616e8b1905c62e740de857d0b2a201e427880711da169291ac081246a0fec1fa80c7246f48dc63f523f8c62091291ec94d11d948ee0ad8161005948d61fe83fb246948e62c58518a45348a42d2523798620b6c5e64b1985ba0b8c58c5235a46a074459e523583a20b8c5935233916624f444848199262206290bc613242d20d648d8834922324c448852318e1e1d5290dd21b106148be3d687c8a45b24f4459522b908a23ba43cc94310f148a64a088eea44f253449f5225917223ac43052238b1e129a910c6690921487e2aa921d9166486e49e88daa433222449c8846a42f002c00085ed086a191c90ac8b3127a240a909c72507ba1eda908c67f0d61251644489391289483e314866a8ceb17243bd46738ce6172433a520da3a22522905c62d0ef524860b284470a3d20064008920a3f30f7c8fc520587b64812904c1ef03e20f32903c7ad07de1abc3e551ed8f5647b2902c7ab0b061c943db5203914a21164a18844904f47c420848039006209a438c7eb10e20a02900c8a5110f250c44351ff885a15d24aac95712aa00b28fec0d5041e0ac248fc91f0dc547ee0a5871d0a3547e62c186890f7147de18b91f585060fac1e651f38b0606d28f8c941114947be1038308a3db160c3db51eb8c12112a8f4c85923cf24ec43248ad8822201640288ac91f31fac47c85c69107248c441487f929a21fa8f2c13d0059478e279851aa3c31b7c3dc891f923e25064a18940a3bf0fe420a91dd8386476e45191d9929a213a42ac8f510a9475e1fb91d587aa105406391d3915606dc8e8c8031095473e06381b7021e106642289431045105e20c839d082d47362be83d50369472e2ca83f90381) (ReplayFast.packedGroup 6 0x482c2edc5db0d9d4ba62f490f30bda4b9e24e90dea5cb17a432352e3a5ba191a970c64725bf49ec96ed02112014b6e019819f206d4b6621185f70a0610da96bc8131142231c93d52d5884a114229cc4251186114229bc5370ad614e229ac4f30a694b4e38786090bc94b460d29036a59f141421b52cda57e4b069608178a3d710ac8f552cb80ba05e40028090a59300dc04852c786c24ada485c8a11216190a962c03500623f6a961c42508aa05d4960c35111854afe310852d08a94af694f806110232424048837b91d620421bcc37907720dea95dc06301620042802c1e320094ae63aa831b0eb14ade0f292aca56b07941ad8253045e485c32452b392622082958c1e504a208b492ad25501214abe2f185d5059601e412152ad8c3201a411752ab83ca04e41ac822f02f24aa64348351923620f20b2c20b02ca0d361a883b106994a9e2ce8530a54b4a8c66483e118154a8e1eb83d107a6305a3afc1eb009e084a3acc75f0b9a1d6243dc92310f54a8639287271a7d4a7e30b8646a53b09f4160529b8c1a086a287c50f0ae94a5605b80d6a523101c1b951b7a52246dc94a52998b924a5e2e586cea52b4a448b151b78f2a46da949c8a1121548463029210a247185c30c91228403078c01d829304014a463cb879122cd4a3e387920aa51b02dc08047818f5a1f823bec77d0baa1e02446c93911194a2e3bd877906e214ca944c4f50e354a1e45f9285927a249a941c1ef050a00b28d8c06123614a061ad822ea4ff00842f2527d8c4a49ee212845285a30b4436752798f221e5c8bd527185a60474184526f884a01b422a526b90be24a648d8928a4c70c5c1e6526183da18bc2f2525b845e49568f3880aa49f0ed42ba52478b3612c242dc85b246724f44065217a3ce24028f0d021119946c62128453011e46a645e893b1015469623e84631bb14676778832f1cc9235649c88d4a30b1eac8f0518380aa112a874c6270cd942be0f19225040910461fb8410926f0f5420947ff8ffe24da3dac3d70f6941b62118434a0cb10942275021927622f280fc569094140761ad8bbea037078c10047b58f561ed2805c7af2015405e21185ed08de10d2805c7110ae9401619785ef007e080a7ffc5ed08e6191a7fec1e500d20d641168865872e219449d888e9ff71d443e34e2f8312167c0e648938b1610ec250486387ee49c241bc74d0e761792418c3d70af6164c3fcc5a5082a23cc47a88aa8feb1eb42c687430f951fbe28381b48f93163c3e447eb80221fbc3f646bb8016000492342d58c0609a433740bb8bde0802004c10b00ba018402d80bb21523ff400484ab215d002605d805d00c2016402f908b00b63ff41659069215600243cb9096801302ec02e806100b2017c845805b1ffa0b2c83490ab0c26042c8548103001242d4041c4210e0a0c22004c0bb00ba018402c805f2116016c7fe82cb20d242ac08590a90d760204041810300120004132907d212e17bc3238903120e1fbc3fa885b112608041cc828f0526103418386fd2159091e3fc88368177042c04080830206017c030805b00b2002400082d5202e448c0e282cb03da02ec0809069004a466c3f5919d0c5e091c121837104ca45548cf90e50c2a1e342f7864712061fbc42d8203065e067c83247eb80b241a48cd8f1b1e321acc257859d033a067c1b6836720ca45541e69255083e485c87242d580be018402d82d5200a040c0e292608a23143428885748c37168c0ef42d580c2016c02c81ed05aa186c80e82cd0c5e41a4123824320320dc480590210c2a1e34431461b80c2016c16a87eb06e2402c810861b0f0a1e343c49019203e1c0c315826d24f1186e16a806100b61fac1b890210c36402c1b3836d03da1aec02c883120d2218c80c82430b92406a418c05b00c2402c1b3836d1c6238bc0f68233106249323f5c2d520da0b540f680590fd6091c11f861110c51fae030805b05aa1aec805805b00c2067c7fd81ed00b21fac80c926b178b18ac12247eb8c6a018402d8e311c5e07b4040808300b2067c7fd926b0fd649541228bc5249a3ffc2ea86310f4a050c19e8320a0db07b4030805b00b2067c7fd900b0f1e49ac91f9020a037018402d8e311c5e0204041819f1ff6493c3f5925520220f347ff926f053e085a431c06100b6016483490190d7602040418103001200041328fff201617bc3238903120e1fbc3fa885b112608041cc828f0526103418386fd203520c620f806100b638c471780810106040c0cf8ffb0fd64064381830b23ee0a8c7ff8863065e460c80847eb8102020c030805b249e49548088fff24de183493142d58d760204041810300c201640e280bb05aa0b2c08084ab0952005401281ad033e06741b8836d06ce41a441891b1234a3c9c8ad878d0fd520c602c906920da3cac76f8e551e3e1e3c418506d80b241a41e687eb20da1e2c3c79156a0d307b4315826d048520c60f6924f24aa3bf474e860d04ca246410c8501064620c23f5c103001200041e6841f0fd6496c8c29217235246c48d290e920d248cc8ad51a9a0da46ac8d49160a42f09941518300a353186c3d380090002485c87785ef0c8e240c3f7885b04060c8c198832f20d6417c30487110a1a1d6a8c2c41f24bd41b68af906d230a46a292dc70304da0c228c2c1ed249e49548c290ed0c1a099493151838902)) (q (ReplayFast.packedGroup 6 0x210642088a111c11fb683f90e50fda431c994d0d306b218940358425257714a422a88c3123620f40bc813925a11fb6315826f03da091483f90e50a524aec576907f0c5609bc0f6824506a61fb295dc7730a6d1fb60358425034a049408d90371fb640042948139007205e441d883d127a246c3f688c3257616fc22a4821a1e202044108f88a62710ac2255253a5de1152410d0d321ca494c2d985e726864ca424290df0be643cc98990c700da43ec37c866d21d218a487a90f906b6149c410907f26962bfc0c78ad8a69701b4093811d1fb6400405882b924f64b9e07392b3118143ee3c790fb21f21bd497353138c564c4a994d0d30ce218ac31490c721f20d6c9945343a6864d02929d25326814bb63ca878f21f643dc87c87010bfe4b9e314866ca4a7494c7ed90d321ca1094035934325ce431c31283592652121486f8529007a115497688bea653434c09880ad153e2bbc5698047071e0e445628adf062e0f941a352e7a1ca4d0c035842503da18ac973824521be0d4c994534380d6434c98ec425049209bc86381e50c4a0d6498e822ea4a7434c8728425008a494c1249343218e049c056848521be4d2c83f81a1206e01042828437263722cc49e806d26354d2e036842506b24ca29a4d28d20014d0e9a090e524a618ac12481ed048a0d4c97390df084a01ac994c529248a4b42929d0d324a64ca49a0c1a320fd4ca6863862500da434c212835926164c7643688a1118e4c162948454a4a707b4137862b048a494c83f837121f24c743c79304a63b1e3c5eb530581522a8a973c62b04de1214991525380d618ac13781ed048a0d4c0228425024a02b40d28485206e437c29492458082141409c843702f222c4229c93b10710206878808108a516e62dc85b3123b0d6411748218b6e16d42d9852d257e0d74164c8c526521d9a074d2f725de0252042c5070e61020607480850102092448e810321a6094486393491fb6439431581ed048a0d4c83482c505921e1492988bf118a22f449e88eb127622cc49a88d9104243e4293876490431e147508e9f0f3a0da41b8932f21ee4bd483f841f25b20c2c29490df0cc6195c2aa842b230503a686980e921c902560f2809481d3247497890f901d24b9c86340e9923a4c1497890f900c21e1408181ed0c56091483492fb06a60acc9299001118a22f446088eb127624c444a880b11b2208403083990122103400180e90376149c92281dea60b439413690c700be247497890f9260a21b445088c726654b9e02f835b261621b445088c726852476973891d26394c9e09c8178923b4b9c04092c721ea18ac0f6824904860acc03f90e5264e494c30e934121e51af648e86bca6334c6433953058c46079498252e7a5ce43929a4c10525f64002981c42325da203297dc2cb20d14b9e98192fb006e4b9c96253478bae1764016534380c249f2981c061260643e48799343218e4d1483f92db21e601849a19339218d4d162128361257e4c2c977d2ef11894bee98190f900c24bec97b5343a60643e4310806100fe18ac834826d258e0acc92990f52683231433c88eb123a1af4368933d8cda19cc300848aa60f017c0485303a1ca4c0c863805f260e434c02f933ca67f16742ba533d8122001499e92db20fd4cf602f83590a5205e429cc83d123614e299dc05f267349f497dd2fb11794c0e87281ed0c520184136824506a60dc483f9303012200142948179107a246c4619252a607018498153378c3a49ea99ac93d11664b62999c06125ed4cc613686f90cd94cbe1b4836f07990e4e191840d07254c16117835b21a5114e878845326094c8602e9320a65b188498b532b893a4b1247dc93d11f6171a994c8eb12694c9e2fe8249262524ae0f68244917324ac45c53258d021792991c6010ce14c8601b92d9263f48cc046531da18e0944869445388a6434a98bc061084a14a498b8454a63722fc93e53198e0243ea05cc04d025602e415080d6a62f22f4461893b1236202c41e808d000a05e2229d0e500c210941248251218e07b43158243258e0b2c15990f52002187422988bd118224ec498880b1042039c001808ca30714048c1528183ca017c04ac6232501024e049800101294c562118037086d4c4e33686f521f5460e281850721be460c81b5311908a2142987c28b079948ce91988b28ed34c3c87d47658ed216ec3b2530f8f4243dc3858764a61b00dc96c5305a60a43c2985c1e50c4a08ba92dc1e506b2496c049477f884a0794312822f08aa0d4c290877ea6132314977822ca60b439498290c700c2024c983c8131142231c93e5305a1ca01840499303902622844639253a5ee43e431581ed08a241fc1b89252a5ef1094310852708a94bc63cf90fa88a310942948450a58f0b34834512380b24bdc7c4807300ea01c4872907f218e448c800846725e20794212852908aa2314475886b121208b4323864505721e1436892c6a5ef4bdc980c25d21a54bde23f92f69217242c43652b790ca4ada963d2c721e94bfe30c83590f2e4adc90b92e4a5ef4bdc872861700b24bf696b8090a5f724ec97cc80b01214bde8728033206e185c212805921a61e5c94f8901127622f422a8529033e41fa97ac2a905420f32979d22d117d4bc612990d2a5df23ac43552ed927a22cc21a52c783ca08bc963822d06a643e415992eb8c5a) (q (ReplayFast.packedGroup 6 0x1b493e4e2f835238ba3e4c7ad0f91401612c900485ab18ac16a41498356052238dc7af0e35090e0f68242848307b4120421b83d6086a10cc1eb043108560f58214842f07ac10b423f83da08fa340c7b10d011f1e3d687c68f8b1eb43e247c38f5a1f0a190c1f1064113fe21684fe842707ac10941cd835207323e5c7ad0f9547b61f191eca47f01ec91f52a980f24bea903c58f240d485e30c907ea3ef0f041dd8374889f185c21292e3089d43960bf802ca0ff11cc99548118fca1d0c3f140819022068c040422f8c32079490b822e867f0cfc1e64081a0fe020403590e4a1f301d40f6826b0596090a87bc26b0159437e08e8100a1a71b4c32050c780d2079499392a9255922ce23988b2a06f167425a491d808222ca45ec30923ea0c2a44fc40723ed212e42583ad11ea227a436c8a110d920f6129891c810320440d28080886b00f421a46bd8c5a1de2122c67f095d020681b808121ca185c8698245218e094c99692aa889710341cd4245a1ca0204869879708ce40dc30b8425102207b403a932d20fe04e429486bd08aa43e445e88c30c6224ec48d88d9107a155499385010a0e14141a990f721be0914304842b009602ac225532d83462042955d07f0a524aaa995c0411ffe4854459530184a61e3404a9217a42e191a91fc1ed06e248fa35ec4250d794b3e96e86449f131fac45f481181023e249808810908321040bc50f38b4212ba408cf89010211fc40848b3884617b49674811a1a63e2404087971166148487284250c2e018422a8811118a22f486f88eb1276242440592e501224cac8795329a406103a982c4252609204601b88111ffd4c968058575028a13fa990c2ad06154c660a08574a5b7163c3f151238bb61de2287c5130a1d22ce7c490d321ca0184459907f26324b6a459cf8921ca01840408635091e22cc29490c72246320c1659320886f108c21b52c583ca08ba48ec1e50c322472891c2b30102185c2128f8900c2115445e893b1016024c0488103000a4b1496191230376037c9a45321859a12ca98ec3ed07994c260f2933705724c22974c105011d448e04092e922454c6640988a1118e020498bc61724f54bc62f58791253d4bb60198090a5cf03dc01652dba5b6024296fc61725bd4a4e9498812a59b01a495551838b16146a87ac277200143c620083768103020486950018dda19ba040d0e5259a4b9c7c48075218e18940f28071200201cc83f8059084a43c41ac80810c4e18a487a90f9057214b48c14081a59a4b9c7c48075218e01cc83f835921ca18940f2807120020164212808108b243c422d852921be180413b866f0dda43d415c9182a5cf43942348080a5a30ccc3c49252921f24f448752cda1ca020422c90f108d2116c7c490df009609dc95dc1310159460e8c18230a4b717dc2848730a4a709441ad886501294916073881d927620728c1c86d1142231c22b4897929a225c1d641758cbe1792040c08102ea43c287dc1391fb7141402081569d430fac1a74e9f8b3616c25e2c70f0ef124d6973933682eb43940ba8075218e1894869807320fe0d642128059257522ce29488b2924f1c2c16448399026228446392d482eb3e24872805902ea01ec863819f21a6094481b876980664ce20bacf8921a6439402c8013003e00747508e9f20fe20e45e281750206069c24585290c0222cc8638079124e40043c281051fb602e406b82a9055a10ec0b390fb21f24ccc1ae88c511d624d43b450fb8c560084011879d265e0d241208717059a4c92459c4251165249e3158079267a1bb425946bd8a5a0d749664175a1ca2f1483f8f8921a601640108013003a43ec863862b0a521af43c292d5117a230c49d891b1016236441e808d0aae001496285a302ea05e409581bb06a6035c0ef82dd04811af68728f8921f6431c315933d0da24914294862b084a4cc437690f321ea187433c931708aa0d4c462824111d60acc35e48dd87da0d1a41cd07f1f12434c872842500b22f1441c852911ba431c459c25111652376872907f0a52016403c900126324bc487c853726660d744618d05123608e441e8c8301be05ea41cd07f00b2008c87d90c70c5649143388785107243dc3ce90f906ba4cb241cc529084a460c2aa88db11ba236449e891b1276249c461880f10721154049808d0b6616ec0028731070205e2922c6010bfe437c99090f6a1f70944312925a978b41fc869842500b20924294826d218e22ce31292530fdb0d64985451f884622ca040c0811f1243c428f81a321ca2f1424290df0156434c83f806b0a521fb487d8785269543ee86990e5178a02ac83f87ed0a5201ac24290df084a43ec96847ed86a60d643f650fba68649142f385f321f643ca5e2d34121a6040c0358bc5015a0064025804721be40dc97687852652431c294862b048a0d4c9a152ed82062f140568047206e012c86f801900d61094294931d218e0d649769342a63b18ac122867106a6179c9224bc580d64c72410c77306f1147e0408f8921e2147c41047eda18e07b45e2451f83461fb228ec51d0aca147a459c5050082155446d88df127a23ac4598935086e16d43b340e980da03a23f6d0e520fe1fb429490d3090a437c0358785269a431c1ac934aa69b1fb4872907f0a52121486f86510cd201ac3c281ed048a0d4c9a5d2d1268704e428281790aaa) (ReplayFast.packedGroup 6 0x41ca9c6c433273a22c28f4c17d0492047403880ad009244048b9883d84b2092c8df92a9227505f60be8277237e20f48c991e908ba46b28f4c83d271a464a41ec17d04ee46fc9cb826b227620f422c91ad26b24e5241ec04b02fa09c48808277237e49c47fa803b0bde45cc135913b273641cc99581a1238a42f41988069040647a441e539b82fa45cc13b91bf04e244049cb900524ae240c9ca939988ce46b29a1c83510bd05f608e8071034a41cc0be91bf1332464c0209343009244042fd9173065e080c42f883521f64e6a9a1c11d00e202b422c938c9333012c24280ac82fb45cc0d19397034a41cc3cb907f232601c408e804b015a46b4212845924e23fd401c90bd0a6e04e4982806b0a524d0c45f88c3133244ec3f58351059602bc0be538da71a46fc954913b235a4d0e31281a3034a45cc85e934320e54e5e308861921f244ea9c6d1ad0c2e4e62938d397237649c49cf938d04d609c489d910108f217bc30c864512024e4e9ab91aca71b4e7c9cb91bb24e202dc022811d00e202b422c93a7220217bc9c99193085646b430b8645120240849ab9305227642f40f682cb271a08fa9c9d3a7220201c4022811d015a11649cf9397237649c49c993a32276184487c53a780e2011408e80ad08b24e7c9cb91bb054a085c2e4843d21f2464c9c9913aa73f02dc022811d273e44049d2c2a501ad4e5e022811d00e24e5c12484cb01594e7e12c9172a72f04740388045273e4e5c05653a3808617bc32293a1920648b4836539f8956470c3098459090646b48c99399a7324e7681093052737068c85e53998bda240494f879722e54e5e135913b04e244048b991ad08ce4d5c9a08859217a40140d09072a4e31b5c8e1932f227649c41299172a4e301c436b91c305a64cbc89d91ad08c649f446289090c32045494686d1272a0744938539584e245cc88087970bde191a9c9c619272a4e4c97853959206240491691e7115e41cc0d0917326c642f29c9c6d10dae470c8e4842124e14e4630c825504592c1e02f825525d92bfe57f8b070a7a2be29c7c4a126eb158c257528b8c2e118c93d937511810b5e16b928aa10f14a4843538d805a0644080417d847e04041a981bb02f94bee97d9016a7174da4832530580d64c129c4c7350bc9147e3c7851ea70f1c2c96c8767119622da9c2c42103bd4e0e43d882ca7030c5c1a3537f8c62090a9bec31f0be94dee14585e4a6f315bc25853778c2e17b4970507d8b420732325c64b20f94dd646484c4a42b485432053738f2e19029b8c6270bfa1b943364ffb8c4a109403281e5027201043f580db1ff54dbe2949326886701042828432a6db17fc9b5c6290f3a19b29b4d23511854d9697b852726c94d9e42291cca6cb230c91a8556a6c701a441e53619136210a863c3610a56431a35ec7150d794d7e9ac8648a6bb05b43f4535b82da1faa967d27b0dae4b3a9acc90126af408493e521da43a10c29aac587093d4d4e9799016a6a317b43cb822ea69f05740a4534d8bd61e4c3235017807a405a9a5c5f7086d4d262d0840903994cc699880e6a68b010496c50878a4e421a9a1c52925994d061ac92eea67b1ba4335533784de01d405653338c521e745e25331a5661fc2997c26b00ea4ac2325c5290a5643b2324c64b0b66192287bc07521ed4cb630284a4a65714548f54b4f963a2d3c1c48b6ca64b35ac0b98d0a929b1e344a6530b834a146a984ce9b1d3a15d2980c351002141ee83d836121b14bfe2fe86e50cdd4bee90a92f18bda1912977d27d25c74bbc95552d38f521c3c3d352d1a57a49f2961c56b09614afe1a98782a57b231c95ac86d04594ac6166928b8c5e090a929c5630961484e41a8010a3f31e5c83f477f80da1dfa8e7c57d0fdd448e8ff9324a1eb18c49454ffb80d64b0a4a6c6192569250e02f92b0927b11ac95e493b87be473a21ac423086924e630c9300926718b489149318c3a4c22491c05f24a5248612992fe923b119c978491b8c4e43d247fc05f25a116e603485b891fb17f499848f588564b4a479c06d268923ae21292be8fdb01b43f648e98de20b4205dc1e30175239e3d68ffa810704dc04148e58b1624823ddc7ab0f7507fe0f181fe840b078c10241fd83c607f2101c1e3040510c621184308867108c2194439884610e2118c1e5046111562128454845b079411648e38f5647e246fc7ab24251ede3d587b688af109422b47b98f561ee2457c4731239215e4578856909b22bc4264829915e20a244cc8f5113101be47a806e914323d44794809914220223fdc8a10ff5206e450881a9027228440947f791d61fda468c8eb11bd231647588c4907f23ac41f486f924621ba412c92310491fce49c87f2911324e44444875928621d2415c9431055226e4a6889a8277253409d488b929a222a465c91b1265124e4988492850324c414048c99262234240bc93d102d21ce49d88728fd324ec3f445c791fe171a44ec8fd0b8d158647485609137238c2b0489991ce158243ac8e50ac1124e465849290e7232424943ad91360eb2416c89d075920ae44c83ac850321cc140480990ea0a0209dc82b02751fce416813a80df202403740118fe600423f8c7f100211fa63f480108fef1fdc00847fb8ff60042956c067266d4aae036930aa53711a4999528983d64a6a2fac7af251108062fa8200a4fb)))) (q (q (ReplayFast.packedGroup 6 0x2034405925723ce503c1599416a7eb05f47e7805b27f6024408293f51fe9505e228913b02fa3f3c128902700b608b4a0ac6252359504e379861ea72705f47e7847b22e6114489d817d1f9e09448398033204e016c084808b2726202aa08d27d2359503e184830704e60a3c80d9100a81b46b498d906ca81714048e1c60d2385502637591baa80f216c10153e78e260c828e4d3e527fa47229f2c17d1f9e016c22c93e4a73b183402b939ca7b3014c305834504314ebe0be80931f9d4d6e452841288a3187c813817d1f9e11449ad86ed27cd4d6e30f82cd0c5e0924121807b002605f47e793e7235a109485e824902fa3f3c02d93db22e6095c88093d91fea00c40588105011a20344059021103a49ec96a80e50b7e4d6a228c61f0c5e409c9d791bf258e09b4376807b235a42f49ed9407101640848d6817d1f9e409c02d8450a7b705f47e7845908be4f6c33753afa04e05f47e793af280e11ac8d6540782fa3f3c02d92451fea501c88080350121501e0be8fcf04ca0a9402782170c1a4b248c953af82fa3f3c813805b235a202c810817d1f9e11ac98b52e985964eba922c03100b64ba230fd4050c3e4912a02c17d1f9e500603091aca75b047c945c421061149169d6928b1fea49140be8fcf280200260048092a8034eb40be8fcf25163fd401892450121470e02b93128c3f202c81093ad2386187c8df861327cb49ec8d653ad82fa3f3c30f847f237d4a2e30f91bf02fa3f3c23f928aa6874d0c10142b985724e42945d1ad2386187c8df8613248a05f47e7806127ca040c8d893ad23761b5c94553e5a8020144027804d2326440483991c30c3e46fc0be8fcf00c2184c9f2861f237e17b49228861279a45caa00c17d1f9e01848e192452802409c95688c71026024425993ad82fa3f3c01b93aca80305f47e79401006a44041529294a59f184c96754018c3e46fc0be8fcf00c2470c3099400a80717ec9da5401a48a4bf29ffc0552655045e08b9294a7f30cc49fc53fd8bfe1e8433553fb82fa022c7e753f98bf2080a9fbc32f17654fce4098090a7d717ec836461fa7d605f47e7861f1fea00c49f99245238646b430e92fca7e31c0c240866ea7db058c1a553d7862e0dda9d7c1230609187e0be8fcf27e2187c017803527ae440230fd3f3248a05f47e793ed2276187c40593f50121187e8e1861f27e640848d693af24f54fb69f99245238605f47e792a9204e4fd49f68090a7eb4ebc8d65129a2520e5a9f9c17d1f9e017c02d913b2552409a9a1d34302ad4fc6136913b02fa3f3c02f8273220200d492291ad275e4ce29f7d357101542ce85981fca7db202c81092ad23594f761598942a7b718048c95303a6060242922c17d1f9e4f6c9f592451fea013c9ee53e3825e1c0c1855245a7c646fc0178013248a4f8689d817d27c23f3a9f2c8c524f549160be8fcf255241a481382b300b602c4082808d248a202a9f1c17d27ca3f3a9edd1c327b63fd49f193eb82fa3f3c23491aca7c74f8c8d653e9851e032a9f1c17d1f9e4f7c81393e327cf46fc9f2c25d22e54f8e0be8fcf255244ec9f0c25122e54f7e018810527a94f6e0be8fcf27b64f76880825722e54ebe0be8fcf08ca117c9d753d580b64f529edd17327b309240be8fcf04ba46fc9ebc2a527794f5695693d3a35202329e8c7e9102a032a9e7d35722754f36020832f04054f2e034835925894f263058218a78f010c22e820324924a7a9e2c317080e0dda9e1c0d309454f060b191e2a77f060c0a453a384ea012403a93a2a77b180c10b53bba4ae240c32253b989e64cfa9dbc0430bf64ed419788bb0ffa080a9dac505086d4ece1979005276344a41cd53afa3764eb624c9192a74f14a42308454a67b189c99e53a38c56180c9cec92b0486086444f8216a6a7183410c417da6a644ec03a826b02fa4e8c09a93a9272905f69a9913b265e470c135807502fa409c8d68067255a230495993a71fea02c49d691bb020e039c159823f06a6068c9ce90bca75b4d4c89d807504d604d49d49193034a41cc9d38ff5007205f4813932f238646b495688bf245a14144598437237e179c315848727571c0c33753a98096120c05653a782fa409c9a9913b265e470c8d692ad117e48b41358075034a41cc0228127015a4e8c2438483237e22bc8c953a3a6a644ec0be932f09654e7e3068216a73b05f4813935322764cbc8e191ad255a230c1a881a520e604e4033852902f14c0609c930102f14e6e1528216a6a7068c85e91ad034a41cc9a9817d204e019431293050a52230c1a8932706b245ca9cbd3050a52449e89388c29f1304e40588039084a3e249825353a6a64e648df5353a6a64e568c9845b23594e3602084230272484c87d5353a4e246ec3818277026a11640be902700ca07940d290730c02266424c866f00e63fd430891ad217a02c401c8425027214a43fd88c708ad49c623091aca3d310848e4483d8de247220bed39500e204740be8249107a464c4cc91bf009602b48d6939708b2068c85e806b0a524c144618351264e0d4c8b9825322760b2c11f483da2e647a422c817d049204740388f531e9e20f48808049271a46fc938939704a63fd489d90f90596172411f8217043246b418b82a3053e0f341b68401217a0c2403584d524f64d4c8dd538da3d21164954913b235a18949c69395834a) (q (ReplayFast.packedGroup 6 0x50261ef80c7036d50162ca8b64a80310143f2447188e211bc7e653fba31e3ed423e9190a7eb03bc25952b9a5720d1a9f2c60b04354f86351849ea7b718c4120414989f605229e7c3e9245d4ebe03c823ea7330c9444b539591120cda9c9c607042d464e0a591928bb717542ed48858c0e085242ac85511094e461d58336a69709f414d49458e562512995c4dd0d9203c425a531d8f9e4be63a287c6847308e494846a18fee171a34ac6a10d2a179296cc71d23d94b5e1ee872b0f6d4a4e1038319068d49c61038346a43f0c5c1a551e98c0a4c4a8f2d1f10f7147260b1851a928b0f744a287b6a38b13dc0a451bf87c6160c8ddc6830f7146b61038348a35313cc29951938e3a0d2a8b9c21f06c944ee0c68536a2031a9491750bda0161d6a4a2c945067141ce2798516a04f15fc39187b69feb1c8c8f64fcf8c1608527c0c60304293df641288529ea73d4c7c0806d00d63df27c0cf531f2a01a47c04f5380ba017c030908a9ea3017c2348625012246a422a482d8a0a010490f84368dd7180c30fc049042d0eb69fc833122510c5602193f9244a4b620d7c07723c905f61d686eb035e187c0be8fcf1ea63d3c2568315005e00d401b80332202464c83986030a1e4c4a18ac61f035e46b40be8fcf095646ec2328314875b116418a86eb075a05f47e7803504e6440240bc62504591fce3ad8755062e4c7218ac6eb035e4aa489d9405062a05f47e7933923591bae0be8fcf280246b48df861702fa3f3c23587f3005e00dc8c9803320e600c47fa927b02fa3f3c8df846b0c2e231448486eb220218348df831522e64d348e28345054a086a3f9c17d1f9e46fc235861725ae0c540be80911f9d1bae0be8fcf237e46b4235861700c200d43754009801202422dcc8810581148e441882c875b16e40be8fcf075a440401a861f035e0b5c89d805f062a4be429191ac8dd70c5497e45238a4616e60be8fcf235a11ac8df861f0c4e05f47e7846528124f6a1d6c61f02fa3f3c1d68459235a11ac23291bf2376189c30185138dd619ba1d6d1ad02fa3f3c1d690730066187c0d782d72276017c18a93388a1307140ce44518a124d2a1d6c61f075a05f47e781af05ae44ec02f831508a204f4291880b0a260242291c61f035e0b5c9e74513806e00c48c98ff5016e49d21d6c1af00ee46b40be8fcf075a46fc23584518c3e06bc16b913b217a0c549a09172875b187c0d782d7227646b403b90bd00260c543018219064645cc3f6835910d21afc1cb87850dda43a218ac1af0c3e09249f082d780f20b5a0d7c315035d0ade30c87971ffd06be0be8fcf204e06bc1d682b7232600dc228913b00b6024440591e7033e45cc85e85b928190eb69ca82b7856e0c5622893e0856f0adc7fa902702fa3f3c24c91bb021249c49d7880b20420adc7fa8451227612648dd927128210ade0d7805508a244ec813817d1f9e0adc8df82550c320c5499591c50bd611fc3c892452526191a18ac451227605f47e782b7237e1864813825508b2491440591e700b64b148b98451227606bc1ac819f21790ade813817d1f9e041401884512276016c8d6862508d20adc9e993e4856f06bc0be8fcf235a11a4228913b0c4a1094300861f0c4e409c08280b1006202fc02a814b03ca016c7a893130a261294375866f04924914406880b102e1fac8f39021019608b4955930508aa0f7c15a82b7062a148c3f983ac835f114489d9415035d07f60198475276906be813817d1f9e016c228913b20e600cc8b9825103fa040c045880d245a06bc8c98137237611c4219483d809e085a0d7d07308a244ec0be8fcf0066409c8b9825103fa016c081808b101606bc8df883d2202203492b861f0dda4fe48e286272042472241ec6010c3e1bb4313817d1f9e00cc02d81030116202c810827327ca19ba0d7c451227645cc0be8fcf204e016c839803304a207f4081808b101e1afc4069257200a440441e919300ae183409b91bb035e1e5c1cd83232732086a0d7c1fd0256409c839917308a244ec0be8fcf04a207f402d80330206022c40591e7258a0d5411682b7056a3d447fa81af2167225c9c9483d83fa20f409b91ba907b45cc0be8fcf20e600cc228913b04a2409c02d81fd0206022c406922d202e04ac7fa41fda3d241cc0be8fcf22e6114489d82510066409c02d93910b6642cc8dd810901162034405925723ce08b4159883d060e0a3c9cc81fd220120f641e861ea73305f47e790730066114489d917304a2409c02d81090116203440b828f054a3fd405880caa1674e442db85b320e605f47e7917308a244ec128803303ca409c02d8f51282642cc0488943101a202c15982b5056e495c8f38309060e4b14147835503fa440415282071fea02c408287eb035e053444b8ac32727228c20a41fd865e07f2859d07328264e442f3817d1f9e45cc228913b04a200cc813861f08b24e648df862727ea19bc406880b04e6495c8f39101282e0cbc15990b2a72341cc0be8fcf22e6114489d82510066409c02d93fb237e4e4423f8090a723114489d93fb237e18649c991bb20e6504c0be8fcf22e60944813805b0c3e1acc7a8880d10160dec92b91e7121240149c892c522020acc15a82b706aa0c1c1528ff5035e20b440091ad08d61b7c32253fba72646ec839941302fa3f3c8b9845122760944019902727ea) (ReplayFast.packedGroup 6 0xb546f18f210c2e08d478385ed08b23ba43cb877f1cba41fc416824904a6149c2948ec91e9e254e91f8e828eff02ac9ec42d5846a01fc31a848d025108d608c8f3512aa046479a81290906378c2408f3d0efe046479a81290906378c0188f2100c2120479e861708b24bf2096c7971dd104a60948235025a38e403882d48d3f17e419a9342825b08d4094812d1d0601cc16acde308d23c82096c12d1e0e046479a895305aa378c018895485ab046479a813512a60b5411a812d1e0e046479a80870932378c70880390d3d0b5616a8f2102d23b242b783bd078615cc2998ee906e614a41ac8ad492a704a44a98de31e42109416a8ec903ca04b4783805902323cd424c8e11016206947748e5d0a520d649804955893238424a9c2d502d204a406c807f00f90b5611a812d1e0e04a408c8f3500ea3c846f1846b1e7a1804315826d27e108d608c8f35026e04a44d68f21084a01ec74180791c7225546f182d5025a3c1c02c81191e6a06a424c8e110062041492280b11526254c54f880d046a1fac0b58ad2935b25546f182d5025a3c1c09481191e6a3b244d68e3900ee12647908e831c2200c463549ad9d9225546f182d5025a3c1c08c8f351e42189424c8e11006204148d8495585aa06a4094805902323cd42b7857300e201d403981331c723b247908e830a661894294930516d22bb446380df25690b560968f070252016408c8f3505aa378c038807500e638e47648f211d0612640d281e50c4a38447c48e5c85ab1dfc16a8f3c8eff097477442d5849204b478381191e6a18049f8862b28ee3b22096c12d0252046479a856f0ae604dc16a8de300e201d40398e391d923c8474185330c4a14a49828aed117e3fec34fc1a51cb90b56774869f1d92046479a877f04ba095c79e8ea70e060b523bfc1290d3e3b2401b812d00b202444059021025201ec7418f210ade15cc29493050a66185c5e8826d1e791a7e01b812d025201647748251286a2034405837b245a479c81089091e424c3404a82b71e963d3c79e86290e1e1e743bf41fd8c061c0c139866e825b116c7904129825204b42b484a6825b1a7c0948e1103fa3cf41e381ab076a06b42159275056204b40168f2108ce255406389ac963b031c4d2412d835a06ac93a8ea7009601546f18e5d088e3c840fe8f3d04b604a4708803b03c61a7c212861708d601840968e39016204149228aeb101a053c3f5412d835a06a408082b3059649ec95e8ec88253046479a812d1e4207f479e81191e6a126478385ed035a2c7493280d7051e0a94753804327d622ec3fe901b0492096c0948de2a4cb2c7408c8f3509323c1c2f6802f008a013c8368de31d4e22ec030825b27e52c7608c8f3508ba1264783469f823204dc79a41fd82323cd434f81fd1bc609dc09441fd82323cd434f84991e0e06a401b81fd28da3b2402f92651e42117c312927d163a46c4463810310da08b415980df251a38e2932c24d1d4e013c152942a83fb1a7c12481191e6a12647838037035204bc1398ea71dd2500c4308b1903fa0bb493241fd82323cd424c8f070bf606b40fe80d6a80717ec0d6901b279a0a3c72e804d01ad1a7e79081191e6a38440d681a928da3b24036862528ea49f445f88c7026e48b44368813280608b415981011c7249146f18277015a1a7c06f8b1ca8070924a3b8de3015a26640d2802f00923c1c72e94031d4d51de1288ee8a8eb046479a84691bc609dc09a899908b63c1aa36c56f25524b1c25b412982524e9602280ac823315bc25c8119096107f602681fd1cb90466a368e1102324e9475384b928e601c46f180791d92093479084b928da384408c947300e2378c9d28ea7006a01dc6358e82a8e715bc0d681a902020b4c25754718ad206b406b8051093d4e9625c856f096251b4708804f035a04649d2546f80f251a69589468811f0934047546d897215a405f84a4a1bf06b40d4807121bd51ae2f482550c8951a62b784aea8cf160c1f187b89c6721ec4544e0b9c66382c08281071bb5382e6de81091c1538ce6df8df9021638caa32c1a903bd518e20681dea8c3119c6eb5213a426055aa2fd4471bbd517633f83bd078617f49b892610eda0ddaa2dc5fd0cdd31ae2948f5096a32d4406f8c6aa8b315bc2b48573034a068c28c8e4f0a6639dc76c8edd0a0a515e2948a40a77717bc9dd5455835606b4215804b0059514e0c781a6a8a30ed41e18f812856014c1a5544f88d211d477d544d806a00c46ff541b80a6506aa25c95d0a7a256aa24c79f1be5511e6eb845d1ba55116406808a801300c4004544380c21152a20c67f24c150fe30b8ffea87b111c28c543b8c2a1e2c323543982061312a1bc06104ae0242a1ac25101214d1e0d581ad268d4f4e9e9929aa8670d6c5d754318a4e3d42a17d0af20d950b6a1680570096371aa16cdd300923a5aa15c1ab035a085c0f585cf005950a61fc841291cf16341f688e6a84f149c89392f6a84b058c0d354238a92152c577469f814a028c54f46938d261a7c2f25421885a14ca446c3f506c6104c44688a683331ec42ba419383260664016541f8876127aa0ec4f30a31506e1a293e48d3b10ac24f46918d3a1a442f254198e7a1d3c2f254178b263522a0ac6a3094d504e2be9408a82315f4a07d409105348ac2d2429d905223da14cc29d07420a62a06c4cf0969))) (q (ReplayFast.packedGroup 6 0x48a43dc4215899612c20b7c04f048d016e08c89ad00b608540b78a02842b016c124812900a62bb42fe82a7042a04a4569804f0df2188c2e986b10e8a407c26586728c4704a4569804f0df2516c265901e80b7016c1248e151c2217f437c862b0cda188c3ce8d5d02520a9c009945080b738441248e151e4a05bc4598e0d140a15a42b785731c7611643118e35289a016a70ac62b25620b34011807b28ba090202dc05b1c2a3d6408293d29c6b22cc22c8a050ade15a42b9812900a62b4c00992c71c763c947ac8e611e163bb402d850512a938461248a051c213836706812f093a122a708c56f0d6612da706c2d500a2126c2454d5d9d52095c77646238c4605bc6ae8dc300f651b26aec2490c4618ac502856f1aba09046f1c2cd096d35760b7824902d217f437c86230c5619b41de83c328920dda311c16f0c46069c0b782491ab9188e0b782490c4635765018d0380a604a2311c16f0492188c5018ad380ae04a2311c16f1b821be42fe82491ba62b4c5768a030252004c9b58dcf1b9606ac1de83c303520dd46f7819d06b6188c290851e996b1ef46f94aed82de09241da83c314060d2c1538f8095a705bc22d8dd6935b26b408c4a05a8de01e45024a9380f21dfa502c1230efd26b60b78a9312a726b44a98a04935b373c4d68dde952705bc4f4824903e604a41538053009e004c017805725622bb437e92e9152650b46df8dc11bce377c4578473116240849568dd695272a4c5698cb51c1a3c0c23a810527aa3c7265ac05b08fe09747278e071db222bc082931e95db27a4124801328d127a64f48ddf1b96094c6e74ad39dda09747a04a939c6a09747154a039526371c6e5824b1b9d0b560d682d4917322e492d49e993d2280a549ca9304ae09447474a939d6e09347494a059dca096c749495384ba254a501cee504aa3ada4f4c25d04a23b124d6c25904ba371a4a9cddf04ae3a8a459c6f90c56516a3bfc1ad03520b2c08042d5855a035a123c607055e085a0b7c1a3034a091c0b782490efe26b424282d500ea51b216ac56f0ae614cc12483bd07860dcc4a988b306b2092c16a8529013a27a216ac56f0ad215cc16a930893d306ac0d68a03140a00b2459c5730ad214640d581ad1c963afc4598eba935b09240b785fd0ade04c405680711237246c25b4953849239cc12582d51cdd1dfe4a9877f02624cda3bfceb702621dfa4a9ce4f1cee06ac2b785690ae606b424285191db214cc76e88b38a0a14a45208a3f013a00b23bfce7700d20794727856f0ae602b40388e2b0a663b7429486250efe125c24e8ee11c0e11847c4477f9c9e15a42b985191db2141422d8d5c82df092402586f902621dfc0b78e771c9e3b6475b80690a0a0294a2d86731dba18a43c2845b284e3bca3bfc6f90bfa18ac052866e82df15cc2b4804b0a3201141da83c300920d1c03f856f077a0dcc0b78e6f1c8e3a3ca16850506b20294681845b261105be2b985690a3206a40f1824b1ce6392c75d8e03065e141465a8ac7168605bc060938c848f1dfc024824711663b94751824b1d8922ce459825904a63a3a459ce93049e3ada123c04502620124025802f048e254c73b8e4f265e3bb4309804b1db200bc4598473116240849828edc92a7012403f82591cde391ca1685ed0f2e11cc41685291d35091e1da83c3068e39fc72c8ee51d46383409c832f1e0617ec72c85690ae614647ed8505048e2b1c43080c704091dfe12481ab076a15a41e18573035a1dfc72c8ee505aa0d1c751824b065e3b140f6807528aa00b478185190a0a27a23bfc249035606b416a877f04b2093c75b81ed00ea5154a2c802c8eff06ac2b785690ae606b47378e471d26094c74781ed00ea515401685191d2e5084282945726110b560248128846b04c4185412d8d4e035a094c2a72725046608c8f3502520b54753877f1bc6121c79e812d04b23ba2096c12902323cd43bf8de31e42121c79e82351e0e0b5475385fb08b2254c9168903025a4a7a4a9c12902323cd43bf8de31e42121c79e82351e0e0b5475385fb008611640d58437276a140472e804702ce0c8c7748797278d1dfe79082351e0e0b547538043025211642b785730efe14cc4a994371dd1254e094807f046a12347908f0708b22034405922d20424c3494d8f4b26663d3a3bfc77f05aa3a9c12b8ee88eff3c8403082351e0e0b5475385fb008604a422c819f1cba4ed491992ec85ab0b540278569046a129a16ac2351e0e04a422c81191e6a0b5479e84871bc63c8401b80610efe254c9ec824904d226b4048495382323cd409482d51e7a121c6f18f2100c2116472e8953049209a497689ada7de3b224a9c12908b20b5479e81191e6a3c842438de300c21dfc72e82351e0e14144a985730ad2146430183b51dd225547a786290e1e19b43aa86ff245d25563c7942692a71e143ce942702f91dfe16a8f3d0252046479a8f21090e378c22c82351e0e3d2c98688b120424a6c7a788bb102622dc91a850300c200dc7748795286a02442aa8ec9049214a44a942d583d608d47838129035615bc2b48573035a0b546f18f210efe3d2c28b850312aa02740d0802d1d065084a2b495582520b546f1877f1e961e4411a8f071e42185c2f681eb08b206ac1da83c3035a397402093b520fe22c41249021260a3a0c039802d0b9e0d2c10c477f8252) (q (ReplayFast.packedGroup 6 0x29bc18b8ffb1d921ec4452889f11f7218c65348bd87ae29cc537874b0e921ce47be8d8f1292252c8e8880510c6105465383f307f20fd45c68d1d03520c5c38f87b1113e3a5c62a471f8bca3fec11d83748cef0f041584225a362354422c87a90cd2194432e8bf30cee08941d883af076a0edc45e46779aa20fcc1fb83f907ea46b465342258f461d843c283d714e629c45368a6f082a228c452888b108a3b24186831b062e179468e8783070a0d9429082250aae19dc8c9917522fa236c6c785f10e3e23ea8d8cd5107ae1d247be894b100a218c20a8ca707e60fe41fa91ad971a34740d48187062e29cc5378ebf06ee3fec3d888bca32713cc28d90d3829647ca7bec71d0e963df43db506d83e60a627fdc76d0ee217927c4c6c10d8a1792363ca7314de1b0c3634f7d8afe363a363c4d50e0d1b0e36186c70bc93d6602b80d69dd3163c77449ad88ba26b23bfc03f0efd191623f86448247099c09142af88c60aba7a7c61928d53d2e02f9434926b11a4a1b406780ce24d27a0c463259d3cf623792fa85ab11cc16a4f3588ba4dda31bc6130c6d3c962c79414856f094c15b4f2187d646b2583c47f160d3c7630093f09e3301ac9d342b980be0ae2404c1e7101121c60f388708503079c1404493884e124a439c42710e53aa62cd8ea89b8f166c6e34ddf87da377a6e7c3e31b9d372e2c38dca8c4718b431148b384da22ca40bc06d102d3c2e2bf92d69e0f11d498648fd8c5623f2475c06b11d53c0e3c592789d2716847494efb80ae4e7a375c2750dd53bb602b92889dd31eb424b924f245d3b869c882949d930f8c2c18845128206d48c991ec9d8b0fb40b1875106953afe11992909d771db43b886929d53133425a4ea78b0e36f274dc3d3081d3a5e2c094089d27102c07f81cc9d071d2c28d4e7fa65a128273bc19b2691371e2c38dc69ce70e1420b4e5d83863df40884e15816200e49094def8ac615ac6f5c74b2391379e0c3840906e5377e3a287c49bb70f5c8134dcf8b0606da6e5c4cd0949371e26685b09b8306dc6dfc84d12961ee26dec4d90b6135762be85a4996b1abc3e44c37900e070a5dcc6a7140b133c2524129809209c409449ad806e17b430b8091127a2034405922d204210dc2a09442920b00d42f7893c8eff141c19a81568c8b17b49868791242918de2f490d2899318c449544518b1649b21dec58b27710b561299350824701d4318939c8233046409186fb1be50abe03692ce824728146ef805b055e18446eb812300b2518416a92e1140a377c08c82af0ba617242f785eb1b8e37ac1538cb485ab28146ef811928c20abc2e985c90c220b542f586371bd6132465a42d5940a377c09194611bae0abc02d83bd05aa376c2288de70c5a1e2c6f743bd80b2184445f927a85ab28146ef8e7f0231048e15785d30b92175c2ea856f02460b5493084b685ab375c0918dbf00ce373c2b78dcb26f212dc1578a051bbe016c08c862d1bde0254433922d092e517c73941239b9e375c1578a051bbe016c16a86450246376c36b8de70c5e18b41de4645855e4d1c6eb8611140a377c02d81ad035204043bf82b31b9601b41168d5d10ce511c22e925700aa50b48028dc085ab0abc9a3802f0c2228146ef805b0c8a374ca2f82d5120648b44d646459b9e0abc9a38a0500b606ac1da83c3035a10bc93a8055285a37041a3832f177209e408f877e85ab377c6e9945f25e10abe1578a0528be0abc08c8a051bbe125c73b42af940a377c70a8de70c26016c08c81ab035a3a4c6ed86d709920b546f585eb0c8a240c482925711920abc6e9842b186e371c2288e97005a26dc24e8dbd018e131261bca051bbe016c0d581ad24ea114602c92cf1bad0abe5028ddf00b61b5c30985eb0c8a24144648903245a046474192fb1b8e36f42289439055d13265028ddf00b604641538e5d2776371a16acdf30232379c5028ddf1bb61b5c309805b0f7a3a6c3248903120a495c4648e5d0992374c80f907f1b8204ac16a44c98232376c502849d1b7a123c61b80c7084213242d187e29d4710ec2484e9b940a377c3cb8dce88a300bc02984509d27046470a8de7140a377c73f8e929d2f00bc02a8203066a3702749ca051bbe184c02d81191206373c3cb8fff092e374a741c043266939fe9168e73892e39ca228c4511b8139de23c8dda9ce7374c24d89ad007a36f272eca051bbe016c08c828f055a0a9c6de8dc7007602ea723c359045d38566eb8df3140a377c02d81190c460acc1668dcb08ce391a6e1c7430f8d281608c8dd7140a116c2308dd3092e376a502c1191c2a189c6eb8a051b9601b402d8e5d1ab90ef66f78dcb0c4a01b40d583bd078606a46e78375012a21ac46284570a4214b46e18e6180ee067270ac56f096e12bc0918a051b96375c08c805b035a06a470a810100ee125c6e18dd31b9e116c9a04e158ade12bc6eb8a051b9601b408c805b0566357424b845b1ba5281608c856f04da281470a84b685ab046402682d49c1b010c7064e5d8566188c6f94e599cb23c642368efa9cb3116c2308efe9c2317ec70842af835a0abc06b4e4780da3572708c0431c2124c60368930996b32d43584e3b80864faa71cc0430bf6406a71ac02324fd3846836922520351b9637286ce9c1b48b49f54d5d8c4a4b42576c5fb279926b62f6906c8c4719fc37386ce848f) (ReplayFast.packedGroup 6 0xe1ca4c8417114a21146d98c5507da1a8c74b858f1b1e1d443e5549b97e2087c6525499844a0e1c20b88a5108a0f546d986a5240e163c2678751094a363c05f94978b0206daa4acba901be2c82a49c19d034d52468e48daca90320240ef52d78cd21ea2739c5a10d924b5a12fc565094d089612f81031ce6089418b8233279b379c0ef4225844a0f5c68e93cd24b551b60f9834ca79b0fd4a1a4e73844a097c1eb8e7324b62114452841507f250b45c653bb87f250d29a8c8a5082939ce5f98d1d24b6480c73952d781fe50328ddc1f126a120260c48e92844b097c4048dad02061ecc19182251aea12fc14183eb0b0650dc68e82db17e618f404483d71ce60e1445288a925ae25048dd50d38ac61292404c6d104be0acc40483f907ea2e34a168d1c9943519444f425fa1a6097c9e693bb19414f3643188a5108a097c92d539f928221148f991ed02961c749cf425f994e218c4528941108a0fac1eb93cd0b063b248f98dcf0f720f040a580bf0d06520412f50d3a1a6329ca368862a1a7329c9e690d2a91f1ec414383cca91b0fac108874906914f361fb93cc86bf476443f835f112d52262ce940ca1a731b486983d7082a51b6452884524b5200e4018110a5b3037c5c650e587ae50aa0c2c18521c920261eb880884bf218c454886f114a25043d983230206089412f50d398da1b441eb90d3101310542c183eb051e2294a3688451282373c8f687b9016617c440450d387ae218c452884521a6218c454886f114a2504a4482f104bf4b641a681f304bd521e2d09486a91701c4056425f9a3a35d45f98385043e022412f54898f660c8c0818224a90f4f1c25a54858d1209f414b4b87970e3282a41d43523e5520610382b0a8ff06941a6547d87d60f341a3820f250551ee3a486570f5151e61088749069951de9198b30a8eb48cc6025471a46630729e3c0fb278d51be20791db0381245e05f9276901319f440489170d1951b645288a30f563b241868896a8d70ffc0e152e781fa4b9aa34c1ab063247d2a30c34728bf1c740a5945d8b060f8ca2a81b481f312ac24440f381f203caa2dc20f02be0d32a2cd13321720d648b4545781be0ffc45e5455a41a47b2a1cc87b1091346668c943917dd34661c883851a31507621d941ca79b0c5c1eb93cca8a33b24428544d80f6090aa24c58323ad511e3aa834aa8730e1c5e05437a85a077aa1ad203082950b60c38e92a857476c20a541f914a105aa0ac34d1df61472a01c6810bc94fce05593f182d2069a9f5c3f707f22cea9eac18903bd4f4e8d691ec970f037c5c353cd882a22941f58ec8a78f03d401653bba39230129dad2d90f494e9e18b8ec8a73f47bc1a643c787820ecc1e3931e81e703cc016539d891e125c246471b86361c6a45cc8b926894e6e18d939386920d2c9c8c053042d4e361fa8414a6f71ee47becf7d12954dde14180ff1d260b6c91f82d8a6d747c47395351863200b29a4c3eb23ea482418d85e486bf0aec1af81bc9b7f0f842c18dbf24654d0e1e6827b0535200e40188aaa66b02fc4228dcea65b15a4a3884a4a63f48249bd83cc809f013c9de4c6d87ee31b2986c07912554c06901841698db0fd46364ca39946037c5c452fd8cee0d3a97dc3cd24120a1c2f252f18e2a1792970c075047d4b5e412886f0226098c963c0bf03e60ac293cc74b2451484e2c5941ea363132c25151ad8e3a48a28c9c3f5104d3aee05f8dce917b165c0e147ef8996224a363c4cb094908966a88db319de0f5c11286c71b624b1c4a090270b16363a363cdb3044a15dc6a883d70d8e1a0c3dc894b100a1fbc45e8eba8fdf1b1c6d98d510fc646c46d646c79b6608942b485671aa20f5c3f786c724f13df640284148d8f3544363866307ae46b4178841517e6228c452888b1efa1e9468e8761070a464a3f7cd511b6636b490985770ad2159c1eb91ad082a229442289410f6e162c3f78d8ea59f10241e65289850e1a028d6c3f707ea329c44f8d1c844b36cc6a882251b624a248d692c7914a4b3a8d6c6831aa20f5c8d652899aa236c41eb9289258e4b3a968c04f27354b3e1eb841710c610541c88387194e0fe45f98d1d04662e3418b8de6a58f22944a090271b1e4af6270941ea56b05cc958c59703814a266d892890e3a1c8c93d8d8ea51336b46a891c923da31544a58805082e218c1c88ca724ff0b6c5f9527b887649960b1851c844b36cc6a883d7044a499434188bd0b061ee44a588051d773aec5f9886305ce329a75dc66314e629bc7398d1d1d761e92932cd5107ae4994178927998aa3df468e83f5082a229442292328d871db436152659aa22fcc36386630f4a1d847be8d1d07ea39cc1c288a3114a222c422919324b73154919c5832811464e1f58ec9061a0d9410f82e1194d3df636386630f4a0f5c5398a6f062e1db42c18f7d18aa031ca0491d710922114653887b114a10541d3829503e60d2491983b31ff61b0c3404f7d862e0f5c1f58ec906922294108841523260fe40d48b8c8d8f198c1eb87490e723df44a5880510c6105465383f307f20fd43638b8d1a3a1e6c927c317030e0dda919c43d0c1d48a621d851c844b36cc6a887e31b5a08948d8c8bd2362484e62a91c991c6160c9069408a363354434183d70f521e8c2fe866917e6016c8c98d1d1ce622948d6c9410b061ee28c9c3eb14e6))))) (q (q (q (ReplayFast.packedGroup 6 0x539aa98d28d00264a52a97d1f123d954b62c5849eaa571684a06552383a2548aa94c3fb1a39548ea91951f194e1d441f2951d2a022e3406f827d07be031c6d68d8f0b023a5c49d8843109221fc43d82c10daa0a6a3c0c7811a3943c618b90f0aa4f18c43bd55258e3a5152a91c71d2a3e36cca2ad45524655486a1c8294aa3f154c62a54d5909a5352a8ec3ff1719546e26a94c0aa33031c6295517818e3152a8ac4cf096a1b142f286930c12127aa89c5710ace1462a88c84910f60a62a3bc0df171651dc59883e32a1f2124063827d10f60a52a86d27d22c15426a8481dea92f0f54a4b550b8e1622e211ec0bd0d9a00b411e82d8a43707cc90d5509833e51f2a83c5a123fd54160c582388aa7154ca73462f8c5e1b3a2a9c4210aa552d6a4786ce8aa752d42a955038c5619b2a80c7d5293953e631494f90ef5132629b8075099153fe0a594fb87c647ca2a9d4df0aa63542a7bc7050de212d238dc4f90ed61ce438d54038d2a500a140c2810fe153ce0d185368aa7106c2a994e6a9df03fc16c54ed85c21f8a2a9c2dd0aa553ae18b83729b830f8c2c18dc0a9d351546e754d592961eeaa3ed3c720f94d1e2b184b6a0d31bfc37484b2a0131d541a44ca382d253ca5c3d4d51f39254e2ce84ae8aa753a4a7382f50aa607b4804831717e653ec210906906ee18c4121802300f201d418b83eb12a62e1c33682110bfe0d225c3c953062e0faca75879d291e0d2415289e9a68e38fa4a9c31707d6254ca4794eb28fa27a41e68b8719460a7c31d8fcd22de095c87f54eb862e53aa4a9c953054a27a49a3cdf3020a3872834d4e7084253a42a9900917e60c5c03d90690486068c9a354959df23d2412c8eb4a68f0fac0cf8347041e0a7c9a383cd28fb3be47a4945184ba37da999c63100f2090a804d4e90aa6090497093af0c564ccc5f9900925b3329c96c89e8a667154ca7494ec93d33db4812825d201d154ea73855328a227a4210831706e60dd41f5818b0302063c0d1819f06960d1c387820f0ef2175c9a3947d26663be24f4c31706ea52341b983eb0346067c1a583470f3a07ac4f4948f14e63feaa28c553062e0dcc0b494fb29d236cc1f58ba9292a2c841ff94510379424e10f91188aa754042a990092126347290dc14b068d424e8498ca6a28f18a43bd5093a9fe44641c48db0a09b01c405680150201402621094e69c5313fc2ba4553a9f6539c21095011c5214848048ca707d63474a7f90931dae446476a835d228e154c0d294f729e1154e76a8ed70f0a0fac191904d29de04e4152829f1fc60f3401c833d228a141c0ab921b0aa5402671481a3031a067ca3c900929fe329a804c3eb02063b5c76a8f9d29e24824152829f054e3f8c1e6810502160c6c19e900922661e8c08084ab0ede00a4a014e299c52329c68e94ff2126446476a835d228e540ca7893330676069aa81ced51dae0fac0d294ef053e0f3418d833d0f0618a43d44e298346540a713ce291c4e0f32a81c3eb194e53fc7ce8ed729e23b54152829f1fc60f3408283191cc24022a80d4e917e553fe10f8d1ca6670faca7e83cd053e0d24a78933304a609447e654fd9bee094476b54fb83a2539aa7cc5cd0cd953de14f94f586760f32a79c14b034d53c688c8f9d04ae433aa77d119219e0d3412c879d227153b611f93af00f641f2a75d48d1ff51b8e31a86e2a73f0f8c9cf54e985da539ea6f8d50a8fb0fac1e6947d02be4a0aa72c07526fd538e03a892aa0db41b47d454e188b2191aa6fc40d0449537628191528dc71a0c37151f5881647d2a6dc77303360ddaa6cd2c30a65535e9ed823f00f614daa6acf8f049e3f32a69c58b23c5526ea4d8d1aa9a30f5c3db54cf84ca0b62a66c19f1d25532e9018410a9931d2ca0a54c79df60d32a62c74b2987058c1a654998c5a1e0a33bc3eb0cee0d1a9c6c07f034d41b69709118844b0894a4c94c318aa0f4c1f68745018e41b4452938d1a3a0c5c1a58349295e07cc424887b052a0e9c20a538d8e8a315483688a507a64e32836c0c707a60fb442288790b1e52bc83654c3844a52eca4c54c18cc6123aa5fc3d507ee1604a5ed435036952ee3a29206a973163c3e354b78e9208341a654ad894e1b1c8e154a58d9a4b9c259428b85161a02a50c1c30b2212ba650d00f275e44623c0d1d901be0d7c2af81c2844b0894a528103295a0c5ca5084071b660fb47628781194231546c783d5018e3a5ca328849079a21ec13d829b294f1a0c3e447818f021f92a50d4ad062e526476294a1294d52d61f68cb4a967165c8ef43658ec20d92a56d4ad044a1e04a5087e51b66239c68e8c551b1e0fd41ea840f24063a5aa58c20b069952be0a58163036a06c42c080c7187d52b668e83871b6141b63e5834d0d0641b2a55c751245152863c0822507d636cc3f28cb48d6b09fc35a82c08f0308943c094a0a94b1eb46d95499844a36ca3c0d499062e08943c08db107aa52946508db31d8a31546c78e97108a229420a841707f20e445c68bf3295308cc6f34ca182063282a52c225062e52946d98ec5294f329c62a8d8f0b02475aa52c22507aa0c5c08183eb1b663b146538d8f07ee160420a88a5108a06d40a59207068e1cf43a7820703be06a40c38de708120f341bb8631050e38d412154a382be0d1aa50cdb3293f0fb4a4ec6a30f9152666d88d1d044a) (q (ReplayFast.packedGroup 6 0x1eac18483010df62f0465b8cfb07ba31b420988a3114a21144a091f31b9e3c2c8f6832d017e343c44b956504f60cda5e0c10306121c041808225243253a41ee830f17820fec6a8841311462294445894122e61d849da87e099d3108412043378562111c222821884832fcc674810303be090419b92d99ce60c2a19bc22519d2486412083370206077c112917d19de4b1e07f8e93201e068c0cf8fa920ba041419a8fe7054a436a674c241044a0b746748ced1a36314ca8c838103ea3f9c3af90daa40318a43c14ce984820b7417494909773031ca8892328a47089460891c919d109066d982250a4648640818241196e33ec1ee8c6d081e2294422947123e6373c0aa80bf1a1e162c5dc83088483148c0818301044a148c90c810306122f0410f8523044a48641209118a1270cd48204241a432090411f862b0b92004c10c90db20da345e12d916e983b089466283d7081e2294650906d108a04146e74bc18f5608946318c77061e0f74636840f1146229444b884504f647cc6e786a702aa02fc1588c8f2aca222602b93528a47148c68e4733908a25048f9833323d9148e0e892c7194e087c836911900fe09049d792d8866f1c7429195411782148c38e8225066e32dc60e8d1b28e20f740fa80c71092211c399887b11121a247708d1705d2486219bc2250a463f3c5e0871d212648649b58ced18a6353c18781f507b20fd42079201066d4dae11292190e3a53a41ee830f272a30ac9b591eca1271c74174909307024f9ca878c52a7cf1c7417493e6aa1f07d486d53e7a1260f741c0830f18aa4e560fa93952465424e1128ced19d2304406386890e652f062919093044a2edc5ce8ba917e22f04187827d07c248cc1fd87ab1095424e9f39092a8eb07d4a8750938a46089468e952f29d236cc187871d21260f74602947503ea4e569ca8846a7cf3474963c225070233ba291c71d044a040c29181df258e4f9c5db8bc917e22f041ee837f07ea52829f3c2252432102c14181a91df20f349f381431d25526e2ff8756a58f148c38e822502060c24a4d8bb717922fc45e083dd18da0dfc20787ab061e228c4528897108a221c13d8dcf066e1a9c963549b844a148ca97871d2935535605f84a2a937089490c949b044a486467783dd29aa54a4ab754d598ee31b4a6a549ba9364462ab7d093294233eaa97d3db048218ac2ea85c90f4e1d5aa6ad4a118ed528e1eb94a1aa5e103a90cd219196e0e2c67d521987020e14662452385ba07442914e27a4320ce2291ce2717e609ec6d98d1d194e547410f8b8d0f56037ca7482bb07ba0c3c2914e2788365284a6a82b117e61a0c02d822502063474713823f194e087ca5180df29d20e0475c9003079a040401293e6a9d308946774e279a3a089400f93e7079a53a4713821f00e24ebca7854e998c60e0477c54e78e8e1792a6ac0bf0e3a53a46d94e279a3a089400f93e71c4e4b8412092d98c564b62a50c22502060a949e48049002a005c009823f02024f9c5f982251a3a5284713c21f2946037c71354a3968e0e0488c54a198c60e0477c89e907994e4e05f87338b060f8ca6a8dce8e5f10b421585168b6b1ccc2da872ea6870f4c14b4225844a539a3c0c3ed27261f2a112c78105c608922a9c0290036035a105c20b294508963c08403044a0fb43d6855329420c5c7628c5517e6545c6c783df1d2e212443d956f0d06016c9a1556f844a0fb421087c8a9431084a50556d87da1d442c687caa943154c0e8822507da1e04473956f0b1e1f2435487c70e7a2e3462a8a6f14e634745f98d8f07fa022474b8d751086552426591d92ada5282ab8c25129e155be11288e70aa61e041f68c5514de29cc6c795171d2e163c3e4869710921f1ca0c88250d9a044c08684b92adb0364259556b834a558aab4c04521ed559e1f687450fa252e2ab2c58b094d558eaa68049068d55869018e9aaabf01ec16c555d8d9250327aac6891ea9556e1298f9caab30fd420755578c0617fc1a642258aa608946d9878105d2154ca48d49118a9555677d84a2a9b31674a6c555389e6554621d9238aa9f0a2405e554d868e448c10b554b8c0e1ac2112c103044a30ac6a7878103be47247398d4aa61f1ec498755498d961b342f25547878a0ef20cbc4f30b1610ec28b4191832e064401655458c561e92aa1c6a10f7155065ce945517e154fe38786750ea954f627d8574aa730f4c20a5523843a0dcaa6dc40929b520f6891883d068d548637884aea2470d1c305834a838f071c8915515899e12d43609514a59f0c5c96753938692181c9c9551f8b1e1a8c3e547818f020fb4a918ca72a3e0f7c063827d2a72548418683172a52225c2ad9409109221ec9a5953b8d06537e2c787ca853750e414d54b182be52c23c0d4df0f011a863418229899e49da113c229044e1a82a9cc3df108621dc0d8946da8da0a52a90c3df06920d2c0f9814b2a4154de063953584fa0a52a90d521036151b60a5946caa671294a84c49f295f014494a4781aa46154c3c08d4f18ee30ac3d583e12466031c13e8843109221ec14a81f3069a057c0ac94af06920ebc50a8a1702065422a57c30d062e225c1fd8cfaa4b7198c3d4478187ca329c0e895230aa65474a8f83df04fa496c18b8780a4b7031c1ef855306920d2c0f99521295d1e066d9925b171a1e044215523aa46) (ReplayFast.packedGroup 6 0x389c19b5491819e0ac2a3bc02700420402a31c3ab061a548c15d527f830e0de2120c7271b1905ee0bd927f04810ed6422894107694e5618f8374a447158c25a4ea386fe507a65ac6691d4505ee0bd8bf286cb0f5420a417b82f6040ca31824105da35420bdcbf303a209041b2922307de32d417887e482ef05ec0038176a4db167c936522386ca07446538225292233bc6d88d512a8236cc1ea939486cb0d9465346a18e86481a332d1f323da052c3504365a44651dc0e88241044a34746778a6d1aa229c41ea830f06fe103c45188a5111621144a095751b661eac2c18dcf23e6225c06080c5029a09fcabc87e323da1ee43328364aaf30f54a3b840f114a21148f9894123da1c7419a87a904e6436aabbc845066d483619b920d1e150d962f8871d0e42089c1b287a4a447074412082252446329c6778d51292255d61ea83ef0d5e1fd46c7841524060cdaab9c811240d54ce1f78cb4aa3b061c83e48ad8e6622b2a3ac7331149488e0e88241044a0bc43f18db3194e33bc6a883dd10c6229442289410e6647cc8f6814b066a061c86d8271034d370e2c68dc29c4f0554713450d83521eb42d0858f0aea47fc90386af09ee143491180d5019e0644a3e488d871a104a2dcc6a30f85090662a951d0206077c1128cef2a6655cc2dc80c707be20dc20a88a5108a06c40a5840b0352168474980ff02d2090241bc3f51a3909061ef82410f5a1054452884528ea3a5c2c7827b075647fc41b88fb111920de2dc824105b21b343658a6f1b1e20dc28e851b088a13d42f2488d87be08744468d1caae754746a8556f8156069aaa3c291112d3c9621585531e494e0e2c79382864f031c19355419aa20e346d855378b2e3672a99d51d0206077ca1685b8a9db1c74a7647718ee2208aa97c70f0ef554762dc82e317e54e3634193ce8b7316e462a538987d21f1a9c1c6a90e821f0a411c58f0f921f1c34b86a927110c9e9c683268b7308946778ca704fa031c9c1951d28ea208c4288b8d01be515c2dc810f1b3a1acc25c8952aa53199c7515383a7063152a8cc58f0d462812a88c58f0d4654caa87c7430f8516e613e94750b7153b634187c2a8eb031c42294750ab65022a74c045009a069a193c0c707be50240d8855b064d4e0e1128cef03a2329c06383d904fa5244a7494090ab651d49c154e9a92221149c1c8a5082a3542193c32f064e4e0c14a538d87b24e32a48c3f71aa151dea948ca6a8eb0f7c4228879105606c4194c329052951c68ed92b4848309046d946a18e3a478a120c6a104824ed6081946284833544a4882fb04811a866d981d10482524411286a119dd23ee1bf8d1c8e670f8c39946a191f60f8c2c18845128248cc6e783370f7230fc05f86a0a7330c7475f48fb914a0b9c47d8d50a71b210c424889710f60c961d5832505290d8e10e8362a43305340a887fa8483040c12082c303bd09061208bf10b062e74a048845114a212443d8843018e1eac1128bb707b607445e4942d17520fdc13e840f27320a52161c2c317e533a6301821897730c7c39b85f48a6b02fc44942c3858636ca291c1c1029605a49c642c38a6a0b0c16e852318aa07d45dc86891b5930761e195468a6b0ba416142ab855633ba161c1d10a6a36ca15fc2c3074e0afa29ac24119d21084a748c1d194e14d45c6858324320cdc77b8ef91b62363c90283bd127e36748ec9456a43321344a588df1b6114d62c183dd276a47cc6e78337017e2e34a8e85351b1e21442c5894107ba1ee43db86830e3a0cd436384a70f461ea486d860d0ee219ba60ec24129d2329c90c8c1ca7cf1dcc0c78536a76b5474421884d23b2252c7858b8d0a6b037c29a5219aa3a2e341f180df243247cc19b833323da24fc8ec8535a8ae070c29a81bca433037c421884d23b2252ca2b81c3037a3c2c29acd9d0b2205a46c787730a6933a611282f5243233b46528c5307b607d4674887710fa47648e894090ab207445c5947728d5486617a9218a58f1a0c2515219a9d20f8c6538c5528ea48ca8b9c71d0f4533a60fa9536996f063c2ce8534983b53a4155c38f1b6109065f98db30482089467483f124320aac1e78c1d196e33ec17082a3082e2294422894123e647b419a87e321b5307612082ab19d2089490c83f105c253a43f1822507e20a8c08181df079e436c60e91f3066a47b44a588052ab2354260ec84d12964b1c8f643b589e6162c8f991fb23d90aae12083b7076a0f3c1d783b1044a040c674921907e230746768ca51a36353c1fd840f114a211418492f505560cdc1148d8c983b09041128ce907e2486408183b7076a0f3c1d783b1183a0c2404192f505560a8c38094e922e633ec636840f114a21144a091f3066e47b42518d0f066a10ec04090d508f2341a9cac40f23e248128b9c22524320c3c3f08ca707f6354420788a3114a222c4a091730ec24ed2650c67d05013076120822519d20fc490c83cf054630746508cfb18da103c452884512824dae8f990db26a70cd48f6506d8e8e1ea2650c24119d20ebc11283f1076e0ed41d892f524323f9c650821f194d3286650810520d930761129219198a32dc6318c6d043e3072674c41f048309045f9433787b616040aa81b4848333a408181df066e0904a7692d8928b160c0aa8944a56b0ff495a4bc18e4a515219bcdb3044a33a490c81030482))) (q (ReplayFast.packedGroup 6 0x440e8ba9103049644f25fdd10304ae45d25f5c6010bfa1974954932f2ad24d1c2534aa18f3e371c3cf879d0cba180c32b85fd0c02197c5fd96210f0a10349d88689154215ecb1180bf2bca162c28e8517029613cca9684b917d6164c2d283e3245606e2b11c4a70b165792550c13f173a0bcc55056218f3a197432b86010cbe2f54b108beca44b489421c56218a92150c5f0907317d14ec68e3917522064654198804327624fe2b0fc5032329587693585b497f7197c3ce85fd0f3e58645fd50738b1641cab0dd0ef08b6438ab0cc3e90f89585e3eb87c6ac2b16148f152fd87d6081c97e56138fb6496ab08d4fb26220702b07c31727d947961eb868923ca54e2b06c7452bc1582e3519296aa030fa4a8055898fa2562294bc7cd252d1d36354874d0f9558261ed81b4a957058ca55537788164dda4d6c0611359241612d8904926b00d449a4d8787aa361a38bc3ef0e2d55a60939568a51f1e6c947554f81ee553a145c6cb05154e1e3c39386848f15ec12355f987aa57e2b03c3f707ea31bab02d3ff068d580e1f087b6ac030f7c0db551b8de2546aafdcd350a863522a64c1632991576e2ca8b26aa37546c08f951b0df6137491195fa9b0f0f7caed4a2f945e35b429e8d64945f150c2a48d86945b57f4517853d145957fe1078346abfb150c2a48a40abf704ac50255f9a65206da9dfc159277d575e30095d6abef16542c98b84abeb165454d55f381be51aaaf8c59d0a6557be2b584b6803b007400980d6a47b48f42d2551baa36168c9c255ed9a7e14f46a355eb87f254e2af4d23f0a610a361468680abcf579c5e7853d17a1579e2a4854317b957965ed854917cd183e3a482110c1d500e2f282872805546ea8d85a129ed578e1ea87f8abc30fb43e555df87aa4d9e20a93671149577669a85491a815476204951cabb30ee41d78348aa371bc4a8d55a18ada12baa8dd51b0fb6568430d551baa36168caec5375a6ea1462aedc3e3185d057600b831902ba5532ad0d5a12a35576637d84212ada1f8230fc4f70c3d17d618d85f4a59f06a496755d58afa24eaa8dd5d52a35573e26784aeaa37573c17a95cf07d6546c2d187e10d4a133c2c7951f2b6612943a795d780a24c4aae7d5cf2bab1f6c38290f30c35574e8e184a2a77f13ec9df55d187ee54e2ae7c5a32a2210843f055cda3860d32a88c4cf2a21572e0c794eaab9311d418a55c78bfe180c1a455c58c024c4aae1c6672b83135424755bf838656f68ed9538ab77502459b551baa3613544a995b6ab7356e42a2854b16e556e65bc853d170156deadb85450a963622adbcda70a7a3662adac3ed28321f2aad9c58f093d38a618c83c5063638a2ad8c3d5285156be0f581ed04f13516695854f1a894c962a1854526494d3e068802c8c3f0c649a746078c0e187a9dfc319277d56b61ea95ab87f210522fac73f0be956a677d8519068a145a00ac0150026040297dc3eb25f556860b195a0a3a7474c20a523da47a0702ad3c35907595696024948aab4701a472355a1838a069aacfc15f02b24f1aacec6090ea9566e1ea81b6aa1f543c6a2854b1a6d56660ac815f25cd565e0c48532a84715eca684af9a3e2105a575d42315f2153c575500983d607c4804559580ee01c40d35593972a152c5bd4f7d87ae3df4a6850098bc6174480455919bb60f5c413558f8b2a0fe461b558d8b2a477aab8d5711a7a1524698558796562cb42a68b32aaff0fdc4319539166955c62a7854b1a51545e4028416aa1f151429e8d3ca9db0d2c3879447a246511a55ac3d307ae2ad2a73d3112569007e00f801302cd4e6639b94e6a71b034c2689276a6a712d42ba84f52a914bc69019538a52f1634a8751f387f22e320a1c1a9028607327e7c569271a016a770c41b07993ace8748627252d39863938e269c6b04fc0ec8b0a8483182c3ab417b82f60904676417b8e4a05ea6e1d0250f2e403a5a9d47716a617920a1c14307990dae6878e6082870dac0a14d0f804a007c0804cd9a3fe4bc42ba438f87160e3c6a64b539c6a00a408047178d561d043e2414382861c5c19049378b1a145a3b8c18127311d7e1eb837f1e1647c420842c38e964fb209fd58717e61dc45c6813f1aa20fe41619533044a33bc1c58c5503ea1d7a161c13f0557561c49b8bf2827f0b0ca9982c307d2561c5f9822519de31547e781f51d66436c09f82aa8587561c1614771ab0e2fcc0e887712a6624de1128cef1aa20e2c1e88dad1b66105c90688a51152363c422894110de47cc9a991ed02961c749148d750c7a02241314771ab0e040c0e8830a8ebf545c1128cef18aa0f6449b88a510f2221c2c7829929da3b82193c8850ebe3bb4ab2417b8e46336209fd58702f608940fa82c30f5a0fa46e18fcf1d621dc420d90db03a20e045a98d0f2afe031c19381551fba09ec81f83cd009a04fc0b3477182f607d411283e91f9e040c18290db018e1dc27e7cfcf110a1f123b8c3e908021eb47588fdd2412154c3b88823034608ecab88f8e8ee30fa43b8882304760de2ac5c30f1c4d56261f48dc2ab0f09240bd433987a20ce2ac2c8a32a71560e1e88414ab031dac27c8530aaff0ff468e557d84fa0f6441547bb87ba1eeaabdc87910560cac14b5579a3b65562abac3ef0799550625584a4a6a74d4c8f955238c121d6a713c3db1c4d1fce30487f29c4f) (q (ReplayFast.packedGroup 6 0xa8630186012c36555c15042a9827e2c22150c51d19be0e2c7c29152846b010c10241f7a2ca11d47c78fa91fae010c1c585b524d608120a1c30b026e050c622854903b6314a0a1d10318a612ec89e94c5182d04be5508141016a0e5432f86010bfa195c301879f051e050c0fb830b046a0a4c273812f09760a8412b82a9026a049c7f942a99f964f8c7b542a1a2d24f8c7f34235826204dc7e384bb09ce04be0978d8c83ef0c2c871846d08ea020409a8f8e82871804301879d0f3e050c0b8d0e30a06441a0a1c3950cbe180432b86030f3a1e7c648825702860a3c11a4143a2ca140c7eb41418f3e4e0a05ac3950cba1e7c05a8141270634ca0a0c0b50cbe19743cf814127062f620a0c7850f3e1e742f3865d0c0617f430080b502820e2c8be915322ea436c648804303ea10dc45a88b7122224a439685c10d1d05060a0938319a905066ef8d80816b2a841ca865f0c0217f4301865d0bce1e743cf8c351a6a02d40a08bb31a120e146594141816a1e7c32e86030bfa180432f8395154234d40a08bbf06fe454c8ba90db0d1238420a0c0b515421e7c314879d0cba180c2fe86010cbe0e5469a85e70716454c8be917521b6108c390868503c638ec458902111f2050c0a0911882874c349ed900f22c20b349569178828318948b040b595421e7c3ce865d0c06195c2fe86010cbe0e5461a8d350ba2173c05a840919ae2f6c1c5917d22ea3be486d8c910d120cd46b38c3b20ba162c253812f0a2e013415082a9061215ac0a080f3028502d6550879f0f3a197430185fd0c020e5461a8cd70cba0d4c3cf879d0c06180432f83951a6a0f5c3d58bdb1a0e28e451b8b7107160fe42cb841722a645f486d88a3114a07dc19591d91c7620ac0e081c3116202d40b8935c986b30d469a4d09a2a645d486d8689008650ba61ac34d0296531461a83f507ae520a61acdc71a1230d26afc317291934266b3853d1a0f34343b98d6e986b341c6af8317207e52343448c349543195c32e8d7b0f3e1e74301860115423424a3f8d4b9f6a11a48c34d099a121e743018aa1069a1e7c23a85032c4534263018657154253146ca4c91a9ba45f25e5c79f0c023342550c657154233ca56dc84529f52a8632e86571af61e7c3ce86030c022a845e58ada97f7454c19890e2979714745e581a522c92f2e28e8475034a48aa580c6010c06586a56dc65f0cae2fd2550c79f0cae197c1ca938315422b6c5e58be10e562fec5e1837f16012fee3b9853f17d12b6e3cf8657072a2b6c69d85491b8e352a56dc79f0f3a195c300839527062a8456d838b19212c063cf879d22f92b6e56d8d3b0716454a56dc72b229e14fc1c583811a861dcc67e4aa18cae36e21cacaa10f3e1e7432e85fd0c020e546688bfa954334243cf879d0cba180c2fe8aa1072a2fec0ec961915b607745844adb8a92150c57d8b01298a1dcc567838115b534260ee8d089f0b116c8ae90510a063e127d8d12f08b644827c2c33519bd34263cf865d0c06195c2fe8601072a1e745508bfb027e3344b0c85490a86366c6d494c50ee633e41c08d2699a3454c648c45b22c12feeb0c8d80960b3ec41988f9e955b3e1422d8f86872b0764556879f0cae0e545fd854919212ab63cf879d0cba180c32b85fd0c022a841ca8bfb1cba2ab4582947f0e563342556c13315592c163cf879d0cba180c32b860115420e545fd8e5d28fe33440ee8b050a7a35a48be87730702342272ed1650a063f5c883825722f92fee1ca8aa10c02195c32e879f17f6076472e5165a7623ed272ecd7b245602245884bfb872a195c3cf8bfb03b232460ee8b0497f707641ca8aa10cbe195c301865d0f3a1e7ca3f8c9117f6336c16e8af718822abc0fa80c71fb9324632e807f0cae07445fd8d6119222bdc5bb84bd07fe037c2ca8e5ca207161428b90738ad616c27e3c08122ca095c7e3503fac3e471a582c13f16092fee300879d17d7069428e4aaf803a4e92556c12509450e563cf86030bfa2a841ca8bfb1fa22fac8814395955e1e7c30185fd0c521e742f3865d0cae180432f8aa10d12076455682dd081a1e14839903f2bca0e5486d8fa9008638ec12688bb2c4a44621cad6292c4238ec12b93db116e3f5c1a986bf06620e52b14cf8f220e3c1c01b82511176433cb12c81304860164046503f8f3e1e742f3865d0c06195c2fe86010cbe2a8434481d9155a41cc55782dd28fe2facb129621219e441c281903f2c3610c281fc40d0f0a22dc35f96290666069481f56299572087c1ca56218086092cb1091452c4f21842818b190871589686d917d0086140c21c88bb0ffa081419a81a520b92abe3cf86030c022a840ee8aaf2bca41cc5f5845b20ed5886102824b0662451283bd61b225e092c8b04aaf8f3e19743ce85e70c06195c3008aa10f0a2abc83996210a061414883917d20ee095cb11c1a51fad588690e8554a0e72a8430086030f3e438c8a9824b04ae44845f58fb4955f04fc29e813f0b2613046b3813f0af61694477884529fe1472556c68903ba30ec34496230a8615245569621188e162c28e8161094e00740564aad955a41cc5575623827e2ac2097c58b2a5a04bc25344e789ce4d52b10c68901123ed47c78fa91fae42be0218503066242baaf2d22b08ea4ec6871825722a548ae7da845b1f8542be8578438a27b02048de833122d1) (ReplayFast.packedGroup 6 0x18a43378101262610ac00186eb21de07fc125912f00ea0aa20ffc3310bf23fc401d85010f0a4fe442f89290e621c24a62898b17361a4c14991ae820304bc98986290cde000c3ce879f0f0a4cdc4cc912f236a3fc403990b506b2040437590ef0076092c1d641018b1618a43538f1d09490236002879f011a11640028101093a000c3ce879f0f0a09bc14780d3266e266489791b5235e01cc2f88331216a07fc1ac912884df11640928aae824f26344c8837f13150406001879f024e4cdc897824b011b2444877400588b204bc314866f00061e743cf8785011a126423091bd04de00144888080800b12641ca8125266e266403990b928b214a4002408d88b202340804395849644cc03a933705530bac9bf400580d63ce479d83971122223c92b91e708a61fb40bc9133000a4e8c9fc808084df0c8c10c913c820304bc989858b0c5219bc37c84a4811b04bc31493aa800704bc314879f0552000c04681011f524584230817122d10406314847b0b810236001879f04ee3ea4234916080071e7c0018fa9011a068c84f408f86a6479c955408d8f3e0aa40018fa922c204bc3ce917d090a0e5421586290f0a023c337810100ea0232080c785272e189430e911922f207b4a7186c326fd023e137808da23218949cb400385521e7c3148101213e01740018fe70062023c0468009021609242e0cf1d22d1023e3cf8101213e4584294805d1071000e3cf8101213e4584294805d0552170440d900f25aa230446188c725660d44409808d0126000c002824901ce05e404782b306a64f6c88c481b8b821e7c154849922d2040484f91610a521e748be812f0f0a206c1ca84e711b2238481088130d1e3c6404991190c3a092416b9178903717043cf82a90202427c8b0852900ba19a404792a92231023e34788c71026023c48890da8b831e7c154849922d20144080909f22c214a43ce917d025e1e140818109201e4aa488c849d0d1e45d445f88c30be2495c91a8555072a19a4488929521b60a3c01a824d20350e5628085072626015482e41018f3e45843ce879f22fa040428385c082031e7c1ca911902024d5c492439584da48fa080c2a90f3a1e7c8be812f0c521e149f78101118e49f2080c06110360404807839522d2042445a8fe7011e436c51bc273009d023e01a808e92230a9477d48b5821200c492280b10492093486d93e91df50e5624c8f1d1fce0924922410180ee206c21581c5072a092412690db1e3a047c0f58efb00ae2b4c8b4828f054a08648ba8fe7064617c408580310e62032c38480af0bca0a2c080439580c20e522e0c19f20b9139e2948554872b067c976905c85531e7c8a9879d22fa22d47d48f071176204c01b82a90b8245a41ca909f00ba024404682490212042c8078fe72552446412690db009f0a9402743958f3e454c3ce917d116a3ea478388b120420aa48b084e704da0e522e0c79f22a61e748be88b51f523c1c45d8813006e0aa409786290e061704337824904da4c1c88c45c18f3e454c3ce917d116a3ea478388b7246a0aa464887850cd245842aa8fa91e0e22c481085c0916b0aa43cf879d1922454c8be8785116905c62438170916b09dc2fb88b522c214a484f923f2232543439688be916b15542fb921c8e5b48b4218468f8c4a49ba2e0c529213e139e91f8395a4fa4462154c79f22a604bc314845908ea11b47d4916902e309dc9d5412f8f3e180405a8cd1028204bc05a83950cbe180432b86030bce1e74314879f0f0a586c1548205026a0c2418582b3051e05c422d80431c72589c8da4171a30e466419881ff10b2217c8f386bf102e0e5c0b89120855311b42309186840b463c22d91a082e30d4ca714141825e02d455086010bfa180c2f3879d0f3e1e140a08171040a3f5c7c78fa90543010c28183312c3a4fe2102c79f0c02352c05a41f7a4d6080a0a0c1411fa211d48ca4141828205c6234814388ea461a0a0c6891f1e3f5c7da85031c72010c912412f816a1804301879f2bca05040978aa10cbe1804301865d0bce1e743cf81430d1205c48cc90e317f6092c89092a92ad24cbc91f90151fda465c8538063007608148c388590a521874810845682e304bc55081430d12050405a879d0f3e116c2f38b01215e46d20a1c0b50c0217f43cf919508b646ba0a0cbcb016904be0a080b515420e5430085fd0f3e04bc0b8814303ee170425f82a115cd07de7d48089026e2b9a0a1c12f028202d41ca86030f3e07dc0a142a18976139c6a74171828204bc0b841f78a92150c69f8d47298a1dcc664838119fd05c61ca80b50c021e743cf817117d634fa0b8c5490287371c6a7412f825e050405a8aa1072a197c30085fd0cae180c2f3879d0f3e1e140a18171054207dc15485c1097e4d549e18b088b83452c23a8fa285530e2c1c282a92206397466f8d5f1a2107de2a481f6854304c415042a999da357c68d42a182e2050405a8aa10c02180c3ce82a1034a555c28e8cdf0716147457d84bf0102459c19a905285431e7c32b85fd0c0202d40a081710a924d5415441718f3e1e7432e86030c0202d40a082a11cba04d4648817107160e1412585c1008e4cdc7d845c1816a555c65d87730a7e3392150c79f0f3a180c30080b5025e179c3c281f70f3e1e7432e80b5028204d430086032c360a84023933720ee3ec422d824b22a5)))) (q (q (ReplayFast.packedGroup 6 0x3bd43c592df25c9022e76f82731dce09c46e882491359017602e8eb91cf209c46e882731dce022c02f8edf25be3b7c1388dd104e63b9c045861904921ebc3d6891d1de2025410382a704823bac3c292e4812b3b7ca0d8e51006631aa045c46b1dbd01761398271049208bc46d805d1d8e017c940886b06f6022c78280370b6a0242045c24904e63b1c940886b06f61d84310808b1dda0c8c3c78922811709cc763805f04920a947078031011604140858e371e6612ac319405d845e236c124809500ba086c23e8ecb0bd21b4c229447d80ba086c359878d0c2a236c3b0824900be4a0443591e706f6240445c847d10ca3c2223ec2730c66188202ec78d0c2a236c12486d105e20174324864308fa11dc2f488eb11223c043828f169123224477648eb9d863af424b8eca80bb1e3448089071212479c35f837b250239d402e835d072e21941918eed1d79025611788db049202544758ecd0de23b5a475c8eb00be11fc4a648918646248a04ac8eb0436114c2f480951d95114e3c686150c8624048f3845325022242229c6150f1a190c229805f1271114e484837b1202114c73a835d0a564b2a475c78d0c2a1b4410d80951d9639d42f488910c8e240481088eb1d8122462358ec084371ec43d68890812b017c04a91e7120221ac1bd878d0c2a248c191847f1272024400492e50bce00bc10d82a7054a384a46dc27304e209246f08dcd1b8a376423388f291831ec43d686d10da63794448c2a72a95219623b92c8845f09cc1e283bf06e609c412488650c4221747a987af11b622446f08dcd1be237541ac877b0bda1e14117489191b6230444848db8f5e3a047458e7d1cf617143c1877b0a421e1422a92dd287d23061ac88c10fda4d8c78f48c18f5e21a4435835106f64b2c0488521006e1e0c78848918f5e3b1c7608ed31d7a1dec2f680370f0a24f2432c2711ea609cc124861110ca3b1c6e68e751d8211ac46088911015230623580090122381401982a51c9a506c767934d116b2404448d0212609219630882711ea609cc12488650c5a3d1c6f88e8b1e5611ac9b1886b23ce0dec480800901224d3470d80331ebe0a94a0d8e6690cb18441388f5304e60f141df8373049218cc43283591b8a3a0473e846b116a1df496f8890916b15b42b8853290cb15b42b885330492184496291e7120209cc3be8865116922e62f486d30c8522d6308827104923c7c45a934d1e621e6c79448b588fe3762432c77d0492184496291e7120209cc138886511233714740846b269a3a343cd8e8890cb14a468a445f9e2e117c6fb485d90ba37542348efc90bb116c23a8dd89073119c76f481b88e611e478048179df21e347b248038f161e5c77a477f88ce11cc77e470d83463a02384c1a11ca91b0e76f806d1d7118863d887af03d610ac30685e48863140c21845c58c2e186476045c19e46125c78d45b59e3e3c1422f8de08a1f17b42f58f0e89530fa4b0b426780ea012413380ac892b140c2fb87308743149c310876686d718643234357866622e21aac3f7082a0e84160422d8982037c116429387f216543fc426f87c21a24123422d8b2a15ec61b40b58ce602d4314866e83ff0fb42c4931c82e322940a1c8451282473c8f6413b870e5562046c731250a236a006c08d02863f0a002c79f000a003409d82771a9504ee3cf800508ea116c13b8fc2801b00343cf82a904ee0012042cf3b08c23cc201dc0550096069a006c00504ee1e7c3ce8003000a126412481ff001a0a4c018803b0b82219a01dc00d0f3e126414980310f0a1e740978003000a092413681ff007604ec1a983ad095100ee018803b00be07fc22c931323860154137836b066217e49fc885f10c224a41bd808b020604140b882b3045a16ec042417188d205c481181c5002904ee006879f09320a4c3c2879d00060014124826d007612540ff86290a02143c0a5803100be079422c81fd04de0cc42fc93f9075a216442f835506ae0d6435f8929073616d439887ab07ae17143868415114604ec3f480b3112d143e28080310f3e1e740ff80050492000c3c291e306d60ccc36185b30b761cc449687fd0a1d1b0e018805f04924f2c11682b308d242d4361808b020a048481146c38062092440685c1a4ae143e9fc84a984e609ba1b5c46920dd0a4e2348ff0807711a4897400d8f3e1e740ff8785025e000c002826d0932092422c86291ed63e747e181fd04de0cc42fc803b072a080c1aa835710b2217442f91e7103220d435f8929102e0e6c6fa800d056a0f54859400d892e3f441498df31bee12e47b6800d1ef6015498984a90a1d003601d85070efe16d400688631006032a090c121038a0daa1cac865255507fe7eb8469236900163cf800503fe012c3148f1d05530aa4234847b23410aa67e584611f8509be7c7846921dd0816a78825104963e3a0ffc79f03fe040608091a108da461a0ffc12f0c5211649d54171a36a44bcad390b4800b04bc31484590cde1e7c00281710e0607fc7da846d1f9507fe23d8475231d05c63cf8629000a05c40ff847b0c521e7c78e91a083ff1e7c7e14171811a11842348f1d1f95023622d84691f69001609786290f3e0014046817102031184102408d800a04bc314879f230e11b40b88204800b04bc31484590cde4c4c002808d020207fc353938c83ff1e7c3ce91b5025e) (q (ReplayFast.packedGroup 6 0x145c287880f0a621e4402781330f4a0d1499788650a12231448486370cf116d62b685710a623bd42da8eda90cb013c3d2856d0ae214c43c885670a2e0d149978509042619e67ad8f0d0b6b149c2da42138a1e01240998031076e0f1431b86d3255a19e4481890f10ca06841a58213051e1a32432c3bf078a0ddc71182cb25c1203e30b8133006218c491f880f260a4cbc87c8e87255a388a407c0310ae215b491f85330f22185c09988c512121904407889106d6140c43248918f22185c36993970a064cbc786480f806248fc40786d3265e3a1a432c5291b11203e1a28e848de71bcc317478da0421ec43d789950bca18c493e8ebc8f134c6c9a2476997b22f3c3958bb28def0dd4128901c8d1f3af476d806d127118be3d882cd0c5d1926775825d1bc9190e21087e28b6b140c6c245098ae2159c28b856d0a623d34784850902f9144e01887af0f5a4f64a8987548a13140c3c385271b0911ae3138512809f05bc0188567068a013c25341338266116423591c310b905be0188567094205bc24f446b8a1211ac018805302c633a2296c52d1bb211ec78d450988d6116401885090ce6013c23e452d88d211846ee447d8062159c23e8efb09421bdc2534509826600c4255888910b912ae2b385711d0511f62b386a70e061292235c46b026637842348f1e88d704cc1bec47f08ce3762118d1a51bba11ac78d4133806201240998ce9111208c43bf8f1e846300c40998889009233a422d877f1e0904ce09980710ada12c409980710ada008c3d887af03d608c41be8f1f0c0611f42f2437d826601cc73e80751d8201c47188097064600c42b683bf078a171441c81cd04a60d641b98a9d1636037c7fe8ba5096e18e43648bc28463119c099809700e201cc03a805909563b1c740837d05663b9c3128359046221a41a881a526de396a1bece811d8e38dc1df856d039a1ec41e285710a121bcc367862d06fa3d1c29d8ee70a5a0d6c5a88ad48a1315b425b44ab826601c422c856d0c06246a23ec627096d04ce018804908b202b409984590062012405685670ae210cc77d888923860bdc6f5867308a63c6c2338f3288a711e42308f1e886710cc236845b1e3510ce77e84611e010e4e018856715a60d5e48884a485731bbc798422f8e160d5a10dc52720c900c6132803083671ebc31883710f0504f63d786310ef1024e3c88f0e811721340d9405d90160dec81089090d1e192429087850ef900c602e808b012608bc1398ec704361e1409e8f470866015c01883930572396a018c2491e8e4a04435837b0ace0bc415382ed054a383c0188453238612943d287a70b5e2042229c4591e9510ce09e8f05006e09247a3928110d60dec02f847501210e4ea0d87a4857323fc4918f4506464f9209ecf1f08d20e4c78286210c5a3d0c15c81eb0f6210ac78f876f1ff6017c1248433126238dc03b813d0a11112e02f84338ed2396a1c9c271085e00dc2da844b1e96203491684331e7e17cc1c94433854e506c2198e5a889709c421785b51e8a17dc1c9c03700be092498142b980be09c412487af0b92183478280371e3e16d431282b9258a0d4c3c185211ea10ae601b9254843709cc04982b90c423b1c13882491e3e16d410d82af8f5e1de43bd852106a60aba15cc22f012609cc7638249043618b478f8f4305721df41a9846925dd0ae629084691ea224c401780311c6e383c15281168437024c1398ec7045e022c124856d077e0f141ba8f4706b64a0443486bf04363d24120c7052a41086e12487af0f5a086c79f82b90f123d247a287df0726090215cc7ad1a3e348c3448c1f1e920bb43ef42b78fba07743ef42afa5c61a3a117c09304e209cc6f04093811609c4049822f1b9a37546ec82b708ba01b496f422f81260924157822f00c23cd4235861708960ae4324444b88d6018496f422f812608bc77e436b9e120d1637e821a85734b94368821b1e1108be04582af049211dc2f680371d820dac484837b045d0abe3cb808a8127022c3cb808b01260ae41a282af08d60924229847d006212ac2f485eb1e9a112c7a544ab806224f21a2c2af0a2a0d1223ec47d0bd217ac70b849d1e9911f6124808b01260ae4157845308d64d641b5445380c2188422980311c0a0a94a0d8ecf0bd62474480902125363b4c3168ecd1e8212647614453895624f415385eb28363b3a157c46b00c209241578e4d0f2e00cc97684ab08970dec10d89090da21922157c46b00c21884124844b267211ac01984531cae12740748e5f1cce17a431682af1cc5112e23e849908a50d1623580610c421844306863504e209243d787ad23861d543ae848f09c21e141918207068a126424b84e308a612ac0488943101e0acc35f844b060d12ae76585e9127911f6235933a88a700c40198dfc8573024c138808b1b9a09c4310824908ce1e5c0748df10c5a37a4460935e812709c46ec80931e46086c37d8f30812717a4124808b08a618843088ec108fa3cac3168f270956240448491e706f60ae4718847f0012024c7048103054a02dc7ac44ab88fe3d3a23ec78d12164a02229c6210da2086c7608f2300be17a43698f270c5a3cac23f8938845f11fc7a5408b9dbe022c1398ee68117022c76d862104e2374475c805f049211ac04a92df1e9e3bac10d86fb1df1025630886d104363bac3698eef0c5a) (ReplayFast.packedGroup 6 0x12641a2836b08fa017a019c03300bb001c306805708762462027c76f0a6100ce02e804f0066133410b8031000e222409991c30e962f5c1a2945080bb013c0198031000e222402b81330ada0efc2b383c50ae2120c09a95a504ce02b48e18deb00e62f5c8d483730d1e07346b58d0b02e62d3a027c4cd0062001c4448057026615b42b38571009e120c09a80ad238637ac03991a9068a35ac79885291d19013e01880070c4204cc02e8dd91e3e1204027405d8066133401880071112085c9ec862102661ebc1db87ad078a01748e194470902138404a8ec70c62190c3d34095812a378202ec0330062001c444821727b2188419181330a021d2c02e84811cb637842848f470c623b1c04ac2510895017601984cd000e1884018813317ae0d147a4862b29f900ce01880070c4204cc02e8dd100663b9c314862b0902013c77a86c323861404a13405d8062001c310861100ae04cc2418135015a470c76f80730a024e5c73c40339dbe00c410b93d9000e39446e880330c1a10ac09987b10f5e018402e8ef52536231c462881312122c1c04884971d72192493086371ddd01760308031042e4f640038e510c4204cc3188eb9160e095404a805c86d73be43cb8f48868b1eb438287dc842f001c10b80570c1a246215cd3051cf1085e018800711120edc1e293ec842715b42b885311b9a37c46ec835b0a4e34120b7c3e3104e519a047c70b25ee4a1c398405f895619ca02ec80b011e017201bc393000f001c0b7803700be3c7c01886031bb2121c235813504263c9a02fc03702de001c78f8007099604cc01881fd009f3b7c1df83c50c5218ac79586f71d8100de0038efd042e05bc01b804f000e04cc6ec8f270de63b042e28edf00be1e5c490907f0e1239f202fc253057100de10b816f000e3c9c01b805e85731bcc760405f800e3c9c03f8635026600c476f825d091a0ae45ea4037806e013c2f4800702661ec436886f31d82171402f8edf12723cac31693dd0d9d086e3c887971de1085e0b7804f0bd2001c09980311dfa3b7c3cb8637120648b44578e5527b210c4794421380921acc018856d291612da049c1a51ca9013e00383451e45001e003816e807b1b3c16984b0800f04cc0188007007a185c04993d904261e140278fff20fe240481093051c8a085c733923f24fa393210bc6170435013e049860b0f5e00c49ec803d0c2e001c09987b10ada15c40f58e531db6013c2998e7b00d614a498293411336230c75e85e506a218c4993835d1e21013e049860b00624f640f58133009e001c72981a3091a375403092ed101640843c6929b1e21024e01e8617000e013c09980310f5e159c3d6857103d6145c287836b01263c3c3238901120e408435f93051cf6085c2838e53034212346ea87692536510c1918f110a423b6c3c683970b924afa10bcf0f0ae2159c28b813300620edc1e28bcf091a068472982171db50dae01e8007135a185c099836b0a0614147788ded1cca1e5c0d08fff116a3a221b5c03d0a1e15c42b385170c2e001c027813300622f3c246836b0342139c77891f91cc9139e48e872d12050dae30b856d0ae214cc5ee85291cf21e5c9258f34807b001c0278133006215b42b385711e0a00f428b8f450a062f3c246836b034214cc740852917b90dae7738f45076e0f1472d821786960ccc5da403d809e3c14003813300624f6410995131cb614145e785b50919001e02781330062001c01e8f051bc2018410b836b27b2396c28281a7284e3b9c7a38251247e3b1a1b5c217009e00f478280071bc200dc09980311e8a140c78388b1116e22ec810923510264a6c2738f471d0248fc7638f4b1dcd085e027803d0f0a084c7a287951dcd00f600387af0ada15c401e87850f221e2c1098ded1ebe095487a8ece8427182c289403d8c2e001c0998031007a375412a8ebd0de60d147868f090c6e2404810929b260a3c4491f8e7a807b00f430b80071ba20d1412a86491d72084c77886450da21b4c3178eee842700c42b38212807b185c0278007026600c42b3825d04a61e5c6e68345007a084e30592d1094d00f66ea848d0ace15c428b8ded0a064e5c6b18dc5247e1e92003c04f026600c402482130c164f6428982170f0a16d41b585ed000e39441298e4d068a4cbc1528e5f1cc637f431b803d27410dae0188133009e084c9ec860b0a2616d430b87851db60dac1298ebd265e3c3431b890120424c1473d923f04363c42003c1330062013c024821327b2182c28993c9064616d445788b1204222dc41a8fdb000e4c5a2dac7851e0a396c28281a31d0214a49cb85b310591426293925d12a9084e027813304263c147a2870d1dce1e542fb8529105a069472d42138a1204cc30b85b5260a3a240188ef104a61e5c767923f068a4cbc7a682131ead16d609988c512123bc412987971d9e0d149978f4d0c6e3d5a284c5090b6a1aec0998617260a231448485710ada05a429987910f5e0efc1e283730f0618b440782531dde18dc1a28eea901f3af428193968d7714240d1868f9cea094c73c45b58a12143c09985b50a061a3c78845b58a12013c2b685710a621e442b385170f4a16d46c282530a4e3b4a284c7910a1e185c2b885670a2e04cc4078509260a230c46586bb0a063c4438583a106ba3b6a35dc133272d19e629386bb284d14262b685710ace))) (q (ReplayFast.packedGroup 6 0x55e495a42938afa0a4a134c4ab04d215f421988ef11e22114400872f1482257419b84c113d61d146ef86e30f511cbe29e88ef108a23b48ec897b12b6504ca2b89b105ba2722149c3d505251cb63968963097a28c2396c4c10976255a386c0d90972563a34ec69d2a663c92384c387082d1bfe0068a0c8def1b3c25946e78812493a36dc42d0c5d1b4e1f786a50f891aee1f791008d3b13a42d5c58f0b551a3e18b863c8c9316343ea86a5279d19163ea88e68c7b1d141f6834a8c731f9409f463787ba209c785462f8b3e565a2d4c317095310041b94433945a10ac2d284b9091628b421584b9086612a2255c59513090d160b491ca825b1d2c93240298036285c00683450b1e287a00dc1db095616a4275801b085600a42c3849f025a12822d5c42b27c109d613a8218895712ac269859b0b5616c42c485b48c430f548ef45ab8956134c215848b0b56175c2e785b50f9e143a2dac023151512ae2d5800d0bae173c3358dc70f9e12aa2d5c42b0b52134c24445a9801a28ea255c023146912064be80df13a111be4c280df13bd0e4e187894482671664299400d872604cc2da800d085610b40d29238826710b409995f0842f008c50f41fd8b1216642d84133834600362158133072a11bc22c85d70b9e085c335800d000a4ff425581fc842f10ac0998217072a1bfc006439588d211fc23a91808267085c09984810dfe0e52240c42b00190e5621585a90543116c2338fae84d31d0c1344133885604cc2eb8459072a116c23985ab1f7109a6215842d126d04ce237813303fb12042da41338b9e175c22c839508b611cc7dc866b1f7e10ac21681330a2e158c00285308267173c2eb8459072a116c2398fb90cd619bc28193e71f42280409981fd142504ce124878508b611cc7dc842b06fe00147e0870b06b604cc7ca8269155907f61ca845b0b9e175c22c84731f7219ac337850308de29147d08a470f0a07444bd85950492140c22d84731f7211b410b84590bae10ac0fe82ed155a26c413782a08b6b57f452c853f148916ae9fe800c895710b4953439588b2173c2eb842b1f56119c7d7866f042e09b40fe8f93155a10ac7cf84590b9e175c7d584671f5e19bc124866b0f0a003400293fd1f662c141ca446f8856217410b84ab08b611a46e9846e8b533eac2d3c4731f7112ae10b842b10ba12ac6eb846e8957085c215885d289e11be216846e886f16541fe923c8867198c2444023886e008c1c9c393085610cc2558e590b5e116c7964433872610ac21985af08b63cc2255c42b085a12ac080846f8b56169c2ba4393885610b41c984b9020216b42d484331cb215d2011c42b08de008c2da84370c4211b410b847904ee4602310c217085645fc2398277233516d621b82170856118422d846704ee462210bc217085618821cac35b0729008e237842b086e16d400d802308b2040405681a3034a046c2eb85cf0c6e11b4239845b0c5e466a31bc42b020211642eb85cf0c6e45fc85184670a52462433887a1000a147429b95fd14b118de22c85d70b9e10ac2308479230218be834866e8b6b11bc21b842b0b6a18863108fab08c23eb2310c46d08b63eda2dac46f086e085e23a821689cf0c5c1f5927088df139c2378a568a27079c0f4882a89cf10dc2a484e6845b0ffc11644e7a41a1344273443794760d142378437148a483423584e6886f10dc51d446f885610b491c945f090111ae215846e868b11ac2898a3b0b0616d42d283ad0b2216542c9862109960d12310c42d12f6565c52045b5947610ac47788451282373ca3380bf0d0646c2235ca3b099611aa240c58b0e5d11ae2408513072628ec215842d231e45fc23584890f3e463429392a714b111ae289842b231e120451d85830b6a11ac2d245b58b2216544c284b101fe10ac24486690cc64eb2240c51307260f8c2c1842b0b6a18343108dcf108a2134477894b0b4a519c2c885950b261a0ca968637204e25ec31784808c6f25fc52f862f89620714a1046218a2610ac306918f07c6160c05f862109464e3c34186b30dce461453a4621817e144c3068a3b0856463c3d985cf0bc2224c251938f0eaa1a0c35986e72316519c3918947148e20048a587930db518362658a3a872718342d785ab07251836215918f1e023bfc25545b5947610ac2da846f89ae11ba2daca690b061ecc2e785e1085625842738225241a237c3ab8a45129214748e894fe886f137c21b4513889628ea287c0ab0cd910de2c38436889712e4215844b091602a421b858709ce48341a28a4489cf258411289ee895716a42d691fe88d711ac47744a9895612a452e44ab8a7a291c254c4c10152512a240ca410a8a292a225c44b09022a142a58a56890312e421584890916120426080a912dd12063318a7c88fb063c905446f8152122a235c8451282373ca3380bf258d112e25c8344886f10ac34e84a10d0610c605f8dc0875b140c282945c872710ac7898f170b4e47fa1a2c42b085a162c28b952d09421c743419392842f10ac23d846922fd07de80b846f242904ce2fc804303ee1252033c0b1020a019a04ac7512c1d017e1f086890af61ee202ec793075900de01b8bef1b5618f46b94037806e2fb431c8bd2806f18ec31f8d708067010c21b40318b1212a2003c0370062001c444860d0f5e1eb410b93d9099a00cc3c2875500ba) (q (ReplayFast.packedGroup 6 0x140c7288edb00aa571222bc7ad04ae1da4af38f5f08ae3ca22e7c007078a0edc1a486730f0a15b42b387ad0ae23ab4757847b0a624c240308527284e333c3958d6c8aa7001c3d6855308be02022a9c7010aa61804337862b0a5a2f6c12b824d1d7114b63d6845f0a59154e2a987ad04ae16d622f8ee28aa71c0433987a1000e0f141db83490f5a154c22f8f372b923c022a9c5710ace145c3d68ef10ed23b6c23a8dd089571e84a4d4495800e125474a8ead0666392224ad19d06620cd472844819b02335c9068d6688a748345b3423186ba3b4a0bac65302e9080e0038eaf065e399a01ec02f08a608c4773802f08a6080c76380071d4a378412b82790b6a3d1c3d6845f0f6215b4ad086f10c5a00f2101c0071d4a378401a8ee704ae1eb478f806104620244406880b245a495c81093f91e8a120478285fb262a080c28083230eb21e6c97b8f46890300340f680071d4a3b9c3d887af076e1eb41e293ff0c120d1c72d85e50eae1d7419786310f0a14042848f4684631eb422f823088a7001c7528ee7005e0edc1e284651e6606940d183471cb60cbc740856d0ae2114c78f85330a52333a232c7ad08bf1c142d7864288af01842349364875b001c2f785eb1d5908c61188f331bc2119478f404380864e1a1b8c70b0bf21e1c24a8cdd125a195c3fe8cdb0d1208d2135c7850eb100be1b88f4904d60dac0178df7000e3ad44828f3086e309ac1b58ef9000e3ad40178df7076e0f141b883ad1ec20d243d1833119a611a479843ad801a0dc47b2802f1bee3be40038eb504ae00d43d887af0bfe0eb42f2862b1e6250c476b43ad86e23d940178df71df209ac1b580071d6a07b476b835b124627f419784751cda4ffc78b4371801a09ac77c80071d6a1ec43d783b7078a18a4042812f0f3a00142f28f6106920cc44f2436b9df21e141b580850f1e3d92135cf31001a09ac0f687b10f5e0dc47a4862b0bca09b41d6437184d6001c75a802f1bee1ebc2b683bf078a15c41b88377120a1e1487a4371800e3ad40178df704d60dc440b890484d70d4c77c80071d6a00bc6fb82571dae3cc4955826b10d50eb677c80071d6a00bc6fb8257076e0f142ff86012b8e3d8422f8331176509ae1bd8934810b1ebc8a34047975e2ec41c38bba805f120401782771e92119c798402f808e3b5c2558ef9005e01640398f311d1a18943f6886b118a14a422b402f8956021409a8ef9000e3ad41db87ad078a00bc05640478956021409a8ef9000e3ad41db87ad078a01d413590f7005f4ea401780471e2e39b41a385fb15da0cbc4308bbd16320eb421c44ab810a04d477c800709563ad2240c085026a3be40038eb5090212ae124949504963b5cab4807511664ea42554481810a04d477c80071d6a0edc1e284811dae09ac87b80471cda0d1c9fb4481810a3be410e84811e9209dc38185b5016a3d92240c5d71df1021677c8007010a154ca4a8f4909023d9430a85ce8903003479d87b10f5e175c76b81ed2ad24cbc31885e51c3e12047ae86050c261b5c79e8f168baf001c75a85ef0c321e5c32389031202495c8f3900526c639b40d08e8c8b9f001c75a85ef0f2e191c4819257200a06947364553801a021477c80071d6a1ec43d783b70ace1eb41e2857104ee154c76b824b132616d47b286290bca17fcae386011ec2145c3b442af8c520aba2dac3bf078a1d841ba901c8aa755a445984808957159c25344818ace1292237c3f908d70f542be91d2889713043fc442d8f5a1f547e783cc88570f041d98346828319cc31481410cdd0a660fa8298842f0034066934e80531c3c9ca402389ae124200dc391082d00360118985003629cc2158a570af2085c00d8a73005200342ce89530e1a12da215c029004626141fc801b14e612ac215402380462a2c22581a90f5a1634a83442b80520f542be800d085610b49b387f9029612e49ba444b83a61b6c10bca7314ce14f452b4029805211ac22586fe8053112c10b87ad0036077c0d480292a0d085e10b844b83b225bc0e8855305ba006c539846f095616d400685dd0bae173c2f08b5308962744260857d004627642d287d12b1223bc9a389c9108a09a419b89f88897175c2ee85e10b9e2d4c2da85530c76120425c844a890316d400d8a730c7625f41ff84ab0902070c8ec88ed1ab918ee00d8a730956261400d8a7307fe037c0e191d911da13046ae446f950a1cbc3c285b50bba175c2e785e10f1619b40e88b530842268c396863b08de40923c5c2ed0aa51cbe16e85528e5b175c2ee85e10b9e2d4c2da84811b8516d6a8085b48ddf2e1c126825b2271154e00d8a730aa612e40ec81d112de15f44e189850b2a503a371c25d04b23e3a34ec7db0cc61e9a2a9c1d9001a10ac2a9938e8b57001c74c85031d59003600685b50b561bbc34e460d87aa143e1fb8414889710ac92984b10942127c2cd80d30d5e29cc53b844b0e5911c623893fa84d30fb497c400d84d20034306426984d20034215850f147509a600d8a73001a1acc2ee85d708561b3c37184ab04d2261453e8a3b144e12241fc863506ca228c45491d91002070c36e80d90d06494c24f426983b2003451d842b04d2122a371c5a101fe12c2134c42d034657c4749802314fa006c5398a8b0fa209a2287c50f0915120624089628a1f175c2e7842b0a1e1222219c37f07a2) (ReplayFast.packedGroup 6 0x3a410087a5049215b410182d70de612c2101c2490ada12dc16593328403003412480070f620f243d783b70ada182493084b7095e125c24c82b10e0a4ba2074c0e91afd06ce9bf8377047d05d6006809301d2011c0f6803d0c6a001c3d887af0ada159c2b881f702ea4c2430b81b304020c8c10186310bca23d42f38495253e24048109305288639c40d08dc8840715c4003856d0ace4c240d987af0f5a14c46b587a50c121d74280938b0aa9080602381750ae2001c2b68567261206cc01e81f7012603a431a83b7078a08043b085311ad6333cb0287a48403003402381750ae2001c2b68567261206cc01e81f701d207b43d887af1d5e18c42f285e7089d06ce00385210a4e14a475781b31ce105d604980e9000e0edc1e2817527fe0d1c66b800d007a17bc02381f701d21ebc3d881ed012605d430485e527fe18c410082030a4e113a101cedf065e3952100c2031de905d601e85ef008e07dc07481750426125430b929f12022424810837b260a08040cf8e7884030cc449a8e89034237b20bac007078a0edc1a480e919ad024e0748047007a00bc0ba85ef03ee024c76d8efd04b2185c94f89031202242492b902106f6401498289351ca639ec0d08dd4812707dc2f787ad01263b7c30b820104b637449978eef0436190436b85b48437185c4818901245a408445793051ca2068473c42018c2e17bc4d6929f20fe37444808e510342408415c41f78f5e15b42b8878521ea200a049c5ef0f5e15b42b8879704b20c5404981f7135a3ca4706820083ef17bc6ec929f1c1a240a049c25903ee024a100c90328763cac3cd90f481274edc04941f784b24edc3cb85ef253e240c91681a52ad210d46fe4175800e15b42b385711d2a3a6498487970c2e119404081f702ea37220fbc25d135905d62f680072ad24cbc7008eab0dae07da074c03d0efe00f4023883901d21c7410d800708fe119c23c8e9d1bb23c6c12c84971e461bcc79386131172240c92b82012ad23822074c83908ce11e40ba80e90b821dfa0bac467001a1ec43d7877f1e523c9c304926081d31e5c23380070c261dfc7948e9d27fe096472a88b924924012023c03d008e0df401e8635000e011c13c8174808f00bc2b380e90df61c1402382f105fa08c4252826b808a4a52118c02f01d215b4a7b404781d200bc382803d0282001c1db856d077e0f14135881b084204c4025948b034606941b981cd068e20e40ef87d904621254023426b807a05d65ed8141800e05d40a08e9482eb001c12c82531d2103a601e802f01d2068c0ba42318f5e159c3d685710eae1d64304851882eb05d40a0826b1d7239d43cb8231034a3932118c7ad200a0cbc9d9885f081a1afc3ef83970f3608c2135c3c502ea050400387af076e1eb430c826d1cf206941a38e5104d618243ab879b218e3bd2135ce51000e0f141db83470ace1eb42b88edb0a3209ac83f426d84da0abc0d28e44855f1e5c3d69005065e4ecc42f840d0d7e1f7c1cb879b06b63a2a136c7970bde1eb41ac806926c6391c433886908f2495c35f9005073210343f1826d27fe133472b426d8f5a117c40d4175800e0edc1e28e951d221e5c1298175068e4ffc0d08e991ce217b423995a282eb001c7488e9502ea068c73841758c32094c00387af0f5a0d6403482d51d324ffc3048e490eae4b343cd852b1d5d03a601e80070ada159c2b883ad01d23a54748879704a609b424a81a11ce201a40ba8e4684db001c74a8e9104a61e5c1368e7106b24ada136c0071d5a0f141db83490ada159c2b881a10a3639242838ccd02eb119c98440e983460efc1e28373007a05041d68635005e1ebc2b685670f5a15c429984210fbe1e143d287830b9203a40ba877e81d31714323890123ce408413680e91dbe4d8c73e426d81d23b020a0c259049e3ae2074d30524fa39d201ec02f007a1c0407482770ce61e840a081a50929084e79483311dbd050601e802f0e0203a413b86730f42159c2b881410c0205d6025930b262505061e2803d005e1c0407482770ce61e7c3d08141000e0edc1a485670ae2145c67083c5077e0dd400383b7069216ac0ba85031de23b3c1098f5e82eb0f141df83751db63af41098f10828309dc2b3862b2ad222cc3378601094d03a601e802f0e02001c1db85670f5a0f142b880e91ba237240ba867302821e846f883491bda0cc4136862b116619bc6f286010a2e3754281837119bd09b66f880071b9237441df83c51b9a0dd4109c24b286505d66e88701000e1ebc1db83bf0f5a0f1413681751bda12ac9fe83470c524ffc1ba885d042505d60068dcd000e37246e887b10f5e0edc1df83c50e3a1e54198834902ea37c43cf862919a627c42f2860110b905d6006876106b60dd44f08175197103a601e802f08ae09b4124852d01d2001c2348e9c81d3001c7488e950ada159c2b8930901d20abc757452d807a00bc22b826d049214b42a980350b9e3b7c75c86c32671173e01a85cf1e523b049fc885b1e95173e01a8061126a2034405925720424fe497b8ecf1ebe0abe3cf82ae8aa700f401787010f5a1e8415b452d8a5a00ba22bc7010ce605043d085530b9e11ec33987850ae215b42988007078a0edc1a4845704ae2ecc5e883311ebe149c79444578ae215b429884571dea3b7c030942688af001c1e283b70692140422b8ef10a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ca808305080a51dc1f487c90d063f3c2c787c70232382cad78497099617642e88019005607ac33587852b121d143ce8167121e04147128e2d1c4238ac23a93b6921f07b40f58e071c063864406892292170dd492848f58afa475a216c375020607bc0f8842107d2106c2f282fb085a267a401c80313c60e144f048dd83e207ac46e48f387ee276a1bacdc70fae288c0e987d30206177c2ec8375118b1b3ca3b8ea886eb074c40b85af118a17642f189812b5a0f5445188a523b221141ba877b140e23d495a8a630a6e05a40d181c1037a15640db8107020a3e8a1bac5d903da178c0f8840711e6063c3bc837491e707b40f8929091b70ef452948c583fe1e32202c1a90f5a1012460c6af056122e625c84b4905b0754535467d83da0f9c210841b1dae3b5490442b583e207ac1f5834683c327d40f081d5056a22e453542b5905a152c52941e18ba2178c3ae88c1150e07844fa428187aa0fe4113c17108290786015801902ce0782111c1ed03e2379a0f0d20d03da07c4111899703c21ccc1bf885113fe1ff46f38a3f12f2150c8e593f3145507869068223132e0f540f681f105020784a14955912f2379c4ff41e1a41a253c3d583d503da07840f888a3114a21144a091cd1b9e508ca338151029a1ca4390832d056a073c6f3895913fe504c06083f5135e225c33e82db044e271a111c38b0502088c98091cc84470e2c906894f0f560f540f681e103e207ac0a8814d118a435c19684171146229442289411b9e519c15a81cf1bce25644ff941301820fd444b867d04450ad68ec894f03c225e41fc859511b6070c44b8069056a02c41488ca0918b0e2c19a8af928450a060f681eb2182424c88a4223843e088c14048c183aa29ac4f688b9a41a290a457c71d1171219e7308845074a4d6a416ca7f13e2483452441d591e622bc0ea8a8710ce0fe441648678b0617442f1875707aa10547be88a510ce211446048af950e07b40ea88f3115e0ebcae581d3118a07ac31dc58307aa105431d8f7c920f16048ea490587aa50aa435c3eb10d5240e57c88e2920307c40f58ea08c771c74452863b069907560ea88f38f1a2a1c0e988171046160c53c91e510d60fac4e04891a46627021a7ca87140e27044b583f52ac248ca0eac34f0bc617643bc8a871502075454081ed03e207ac1c68375112227d20eac58303de07ac0ea89c1120221144a08dcf28ce237c05f868311e627d2480c3d5114a50a441641d58b060f542e2896b12022294a1481d5130124062c181eb108a2504a7d91ed11be052c38e834d13e90d3e1ea81f103d62a1c5318a07150223d41fa87092942228c452871d0e4a476442289f5256a53ec4c0814b069e0fac4e0923303aa25aa47fc0bf1b9523d65038387150123ce1f582b091d70f5c8c987b691b71654a374891875e2242462c3f907ea25da460d4fb1173052cb0a48b78af63df245ac02f077922ce422941291630f8434484bb048d22be0f881eb11230d1c0b1900890d707c40f594610691219e4338a7f13e61c9c527486790ce279c39189f090d30e0486d48678e4a1cac5244405880a0fa4904486582aa262a430d0490a06410a409c59b102520861bf84168f1b07743c68a871042074c4c08a2307f20f7442ec41510b7229442ac8451282154a41cc941108a0f74399936a905b074c4c048278fb23a9a411c7d91b8d20863c689f303ba074c4f1897507aa160c1fc88211b9e02fc6e586830cc920869dd8974895307b40f884a89037166c6de481787f22602409c7d91b79203e00c80272a66035a325d0870c9520366fd832f1bfd202e511837f140d200e1c0838b13f51ff60c788208f77211445295ac8f271d0c8f1478d8f9e371a3c5cef924111dfe0f681eb0efe0cbc73783591d1d1dfe72583591c851da6197912920091d864ba80df13891d663f2922e8e5f1e7c336472d875e0dca38fc0c7130d1c3e06389ba8e1b0dfcac547038ea24f0237fc23324e50a76088829d0b49023e2f8808e8de70a847d546db8b3a085236bc3f9285657ca361c4d109491afe3d683bc8d2b17fc9184693aaf61eea348c5952be50a6e063829b282519961eb937a8c8f16842584643908a2504332463b82962b6a30ad1d9239518162c485ef89a63a7a2f6c845128253ec8fd87b68bcf215415f45e5827e257a2f0d47326f11776052809d0059130e96192a688c7118c26191e1262d003605b804d0019175e77d86070945173e1a68efb2ac9171698094088833189c97f40338bf61414019410d821a10640db45c189463bb404045b587ae56aa2d5d4fb1c2a373a2aac843127e154e6e79467017e1a0c6e541af8302062c10b400d801a06ba296c00d25f51466006940289570034ada4465801a46ea22bc00d2b3d113e0069598886b00349a943c7801a4e620c8c00d032106160068184876f003441143ad801a55221ccc00d2a2908f6006823c872f0034a43437d801a3e221b8c00d28f90c5600692e685ab00349e342b9801a5292079c00d01e50abe006934884eb003498f426d801a0f1a12dc00d288108c600686948437003438f4213801a3fea0c9c00d0325080e006923a8403003434841f7801a1a4a0bac00d2831045e006928281d300342f2402d801a00b2049c6f92641011e0248274807b013408b402f807a011c0fb81750126011c01e8635005e) (q (ReplayFast.packedGroup 6 0x7ae0f681eb140507560f581ed03aa0786102911921b609347d441d7a44609a20eac1310031049e125913881af45bc88c824f21b5009e013802b82560062013c12701ae00ac00c84dd03da07ac098802700421b0c3769222824f006426e802b0de2488c37d812b0d85035e00c82fd134100ae08f8018804f07b40f586fb0df200863778b87219e095487f401983ae00641748a2303ae00643648027102e25ac01083d705c2105445288451121009e0f681ef081653ba010c02b150d00660158a8712d607c40ea85a303be049c53c81e10056075c2ef85d103da006401081eb004e108420d841f05ba088c25a86b101ae1c7c10286c7015907c60e88127144507860eb82e31445049e0ea840d0b46075c01581f103be049c18594a903d607844fa83cf0c750786206880b069d049e01581d50b4610340ef81d703d60b6c3f1942d10d627d40938839283d075601581d508421f8c0ea8421005607844168a1c83c3108401581e1084200ac3ef886b0f19075601585e503ba075c25482db0ada159c15a82d103d63ac42ef85d90ba2178c15781d50f1a1d5c4fa8a1d14361c9488342d183ae177c2ec82d1059e3aa22b3c1d705b600ac0ee8566856b17940ee81d709520b6c0f681f103d619f488c82050346069494882b5024d19f60eb84a905b6092c126824f0bb217448b78fa90cda069415a878c8adb00ac0f6880f1dae159c1258ef88acf07544c844a9805607740f0c1d5135628644a891c91439075e0eb81e105da12a433e89db1342087c503422388423bdc3c541e18952281c01581e1061212a40eb85670fc651942f28a23150e23cc0f8857b1efa1c7479088f307ae15ec4ed896b14f227d4225880b0ebe164c77c82228acf00ac49844a98952159c0f681f1279912a60eb84210836107c17684a903da068c0f5819f056a15b49048a030eb6262a2b6c1ed03d615c40178ef91cda5544102886514a5159e0e985df0bb223140f0c1d705ea00ac51189db150e218c45288451282373ca7d91ed28ce02fc0a5871d0d06240411481e0896b159c2b4920883af25ac49a841f083610840158019004e075c25a920901ae2c7470e44b5934a275c2ef85d103da3b5c4078ef90496262417d86b11eaa273a0ebc1d70bc617442ef85d916a624d4210841b083e24dc0f680df12721e2c904856d005e3b5c40784cb049612d44b882fb0d9d24e64b98019004e035c0638e1c926f38fc7209208926b075c01581df1263075451141d78032009c49a89391262075c18389511356285406b858709ca36fc34184a483af06a400c80270842106c20f81d72412035c4af8937136924c649a8931127306a40158019004e259c50e89bf0842106c20f920901ae24de0638e1e9263168c4988935126e006401380d70ba207441808307135651546df871d0d06133c11484a32626284496b8723143524de0e88950926b25ac4ed89350afa475c4e0493580560754416895f139651244da4931a70a108418386f10e0a43ca3c5c4210836107c3c5492d898209ba494d1d90d211c7e4c3871f0d123fda492c57b0cc900ae015896a86eb102c1ba404f89e6167402743b7a8aa2dba1b6c7d107d20eda1b3c36d06ce0f32491c13900c61fa2490c06301624cc248ec31d0291246e2fc8035126a0cc412b94068d3f04e434f437780e2047413b8998863f1db418f8376922313d4934490f825e41b2002c7a3000a1ea2301c6270c0609cc800490b81b205a4a6c48dd8ee632da46dc58b2579200e0d491f4854311a415041279006049a460c0072929048e00381228f2716343c9474d880249ca04ac3ed012917ee2c7874c846b17ec11a426d877609b2023c603008d22e634d9288901f001c75a480d87b255ea1afc3fb06bd0e961d29462847b176411e421b880e086a3bfc52126491436204850c8a330df428c4761878638a21cfc2cb1bc50c961cf83248573176415c43c987c25212136c3c904d9008e21d80a900451c3e2689379077910b625e84c117a9101627995f086eb1eb4aba433986fe0c3c19c422391b6298a0e5c3d507f216541498415020e4772082c3d502aa4d9a015c37502061eb401583ef020a4824a3284212a65041620d802b07de07bc0f588c11216072420585df0bb20fcc0e584050d9e10b445c802b07de0dd408180bf0e1e163c35782230fea0c24ad7807f0156044c41288a906ca0412387c37502061f94407440580560fbc08181ef03d61a9415894f7101d09e61e8844a8057040c00c802701ae00aa111c7c90f961e843f2402b8056288c202822304f20f3e1fa8a0684f300ac1ba95190f5a040ca32870f24120f3c2168405082a2294422876106161dfc13c81a31d2509e62608415115220040f681ef03d609e431a86e10d6653ba3bfd413136d1d8601581032a320c1a387c02b2a3210142058103060d10b61ba8a6e880b00ac485410594221524505402b8f5a0fa420d842124123f3c01582e30e3e3872015c103080a106c21087ad07d248247e7858f0f8e540421685d103da0064182802b034a068c13b80ab11ba12a4082870f0f0a5624989901f09722034487877f134e1d84aea490f9d6e393c77292171db1203606389a88eb739a4758832f1ded1c3e46e810328ee15bc2b985d10bc61d6c91c8ee90e1e370c0838f38820b040ca3b81eb1c0e37e440687608057) (ReplayFast.packedGroup 6 0x149c385835b00cd014e090804301061e8423b86290c5618443c2851d026a014c036811d20b6149c38584ab25ed0476314824b023a140c8199063008e1bac1ad82a3243e11c208ec24b00da18a408e804712aa40f209ac13500a721848258053208504d603681350a06068482d8f7125ee4bcc78341a180da09444aa8f78826b3dcc128904e8243010c04187a108ee19443c28507034204841258251026a0ccc117851d199a0d342108d29040a0e14238411d869a1944329862b0c4e1bac024829f0546047490f834b08e20ee410f82d9190108be02187a10ca2194c31385c9095a18a428c8f8c8243020c0d0806d0f0a141c314822f284e0482164d2070fc504863c285c90c4e18a432986510f42020c0218611272e12b423b909d22ee16e47d38a3700ae222477d8ad323863f9415191830b164f7c90f84a509ee13cc8068223024108be0368507284e1e248a841a18a0e020c314862b0f0a068488b822f00a64422117c62b0c52445c2938507224e189c31591130c22510c9568f9106ee400a0d0c0830f0a141c02184770ca6193431381350666068415984a883431e8432886530c5218ac31381a1081a0e1423891f7040a0d341178ccd18c21474203837705b108163288653040a0a8c90f88890a3a3332102c6530c9a174c2e485d51f02143418141a1834214742108d288343081477d91c3051e0682102c34d084232fa0d0c1a1069a28dc22f41a198c232fc16e8c0c82fb0d6c036852725ee230c4658764826b141c199850880cf0b2497b40538bee19e2021c0830f4211dc32886290c5617243088785084206940be8053045e010c88a8f910a4e12d2021c36106ba3e0c7cc83310a4e1c2c2fc80430ece3e4c4978055250a107439840538c4e18ac314865108ee1e8404181a502fa04d4210802f0ca619342e48a3700a64e44102833b06820a7c0d0847106120acc1d083611f363b447f083cd00ce0b3c80343a185663adc7ef83cd059e400c0338f9086c30e140cf85370a4e34aa09ad113228244fc09a8f9700c225542808503238644720bec1a501061e8423b86110f0a0d84125825102fa0d6c238820500da113c7c542058842194c32685d30b921754029939106760684102830882fb11dc1b08251049619440d28421005e194c32686290c4e17247c68fd31a06014c9c881a102fa0cec18486d51006497c7e443618ca206942108083005e1e8423b86530c9a18a431385c90c221e141d08a3700a64e4419d8341053e0d8477991771f4e3f941e681a106120acc167806720190d86041806d0f0a4bdc29388c311961d9404187850c2218a4329865108ee1e840d283a100a601b41b0819f02c6509c84d91c30a0642521d0c06d0b724bdc29388c3119615b486b870b0742067c2b345b99f4e093486c456d849a3e9438587628acf41ec1268fa706c23dfa25ac70b253612ae46188cb0ec51076280850326263e4a1aec06104ae509c86585010a06430c02a9312845f3e6c86691171236450a09ad1131f2e095c864405380a633a2041c083045e067c1ae4083895611dc09a822f0ca200bc3298627096a09441268edd21a2340c029915919d24ef436a833b06820a7c8aa83cd083a068404185af1006077a255c62b08ee04d41178651005e194c31486271f7a375c7d08f951f82092c1ad8f8708e2340c0298fbb19d24ef436a889f01063eda117c1350f4211dc32886530c5218ac3c284ab22163e54895912d208a095c11790c52236146651b91c308bf3bec56992070b16117c25244ab88ee04d43138651095610843d086530c9a12a428c8fa1049a434451b85671df62b4c9038dcb0fc5159e8ae90510a0e14746b345198f4218a431586270f0a092c1288fbf1f823dd47c3835b045e11c47d591f70302101c02b822305b1143618b8204896b456c1288fbc895704d40d341a18ca6193431382df095104d63d084770ca2194c32686290c56189c2e48785026a06942558047034212b61bb804b2626162caf7851a823b0474a4544ab869a107e375829f07d60d2c1dc841f023a569220fc2d902624a2a0d0c1a1049643b48759035045e43720d0d15d22be4144868841f229104d63c286270c5618a432987a1221644ac896835d034201cc822822f22360ddc4cc813509650d76314862b225a442c845837906ba11c2254c083275a12ca23bc6510ca62f6a238c6511a19115e2cd84cd095d113e293892725ed10d62609410883f0cd4a85436d8aca129200cc01906d9003600c800c879f00642ee41af803206ba10bc019042d0f1e00c8518875b00642554399803233621cbc01908ad0df600c844e86e3006421a434f80320f1a0c8c0190321061600c8184862b006428642d580320eb2168c01907310ad600c8396855f00641be423180320dc2111c0190629086e00c82d481e700640794213803208c2102c0190435080e00c8212832700640c942018032080a0fbc019040107c600c81f682eb00640ba40e9803203a2016c019005907be00c867f0c5a12b466c41378cc64c4a015c58f0b71009e283803f0d3d006600c802b0bbe009c172811f026e176437b41eda7f611c48dc84771f9500ae01589a083d7160c33241d582964d9a015c0190262006409b8019023e07542ef85d9005623a4259402b804e075400c802b084207ac0ed87e30f5a48243e087bf0d85))) (q (ReplayFast.packedGroup 6 0x16340ea926d14c9075619d870b150505e6279862e8277075409d833b0fc22a2400581a9084a05e479883bc86c31c748c1433b83aa28941ea800b0cf20cec52a841d101206244ee83f726ce052c0aa89f7277e15240d38a39014a159a19dc1d5144a0f5433c857d067627741fb841526ce22940a58845036e02fc1b086eb14ca1fe42a184b9112628e21b0c1d5144a0f543c983b515110cee0058e9301fe0cec54487430f5a002c0d48679077a29942a18a39033e48a219dc00b035205e41de86db005d002e005898283ab002c221417994ca1bac33c857d0852109c3d585191132052c20e854312924f4c51c412189960d72007c0bf0e3d002e00586790b2a15f4214842715121eac1f1856111320484426894911de06dc8f687b90b4a02fc8e78683097249dc52a400b8016003c2c683a30cf216540bc8a830a9e28e437788e713ee0f6c2c686790afa108c2148427036a210c422889b114a0ea478a8e6b111a14549c48a2482f3002c47389f707b60e8c33c95890f2628940a583f926cd003e00583a30f5a19e42ca857d001e075454187930f9a052c53d81b502f220a20eac1d507f20e8c005800f0b1a19e42ca870313ee0e34a37859d0bb907562a98a830746002c00786790b2a153c2c687ad0cf215f45128a390faa29ec0bc85a511de211437781b482f319e426084b512d9003e2c683db0e0627da005c00b03aa05e41ea800e83ab002c1fc800e82f306ec09d800b001e10340ef86790b2a05e442191d9038205a40ea41798cf215f40da814b027606ec005800f081a077c37b80a927e205e20eac00f026219e40ea81a682f3002c00786792396476445195aa801f154c36a400b8746148433c85950afa10a421385d10ac2048442b884d11de169425c86f708b20cec51281d912da002c1ce844f1216070a005c6790b2a15f409088ef0b4a13042128423230e109c2148561109a215c007800b0b7a16dc0db8361020e042c1fe81bf20463f0c0bc8377107e46ac8b0890926e50cee0dd8679027610348e591cd03be05a419d46f78cf228e42a48a548dab19e436a8a828ba3109479743a3874610762e8867887471bdc54186790b2a15f421484272b120e8c2b0812110ae213447785a5144a299420e83d507f247342a1816906c2052c51c82cf12d90e8e33c8a650a860e8c1d487432b1219e45128a3903aa48a238fc4b911251c2e2a286788def19e42a28a648ddf052ca0e46ed8e96065a375c6790b26299236ac54b14a907de38d8ddf0e8a07dc3b787a28d8f1dbc3b580e88d6302fc34fc6830d850ad63d681a92706133ca8c858f0d4615d424f84f909f6014415782b48cfb02fca8c45198852109c28c4679827629c21c1c30f07063982308c6ab0f9517e62c585088bef132c4a945e581461dc404d802c8bc7138c44945df8996484a006c4f30db6554400688928bbb05a48d445d990a24ad22e8ca650a7a29522dcc683124915b6ac08489087a0aba2b3c21b0db5154e3e88a248a3f03c438742a3a4d213dc10d413b82760a8a28cd4fb0b064d82221c1d1130504ee09d8443147114364a0884529f622bc8f644438b36110c09d8587005e1434284854d14a91436221854714c914269dc84f3035a06ac282818d23511416100943d0059140e3a8920689cb00bc25ac11f0e1d12b627285870d461f4ca8c95b30f8612ae02891ea895316244094477805e15d222fc7cf2a65110e0e98a83088656b44c14443914a25044228dc70f9e154c5444431a40a0e3457c43a1862e536a09dc13b03a6260a1aed2130d0610c444940f9abe2254ca6c84f909f61ba407c82af0886086a09dc35d0276162451287d70bdd04ee1fc835d0b121eb4269859b0bde117c2388a6507aa56b409d91df114622942b992c30ab247644228457037a0e840b4853688e3165c310445f81b2166c10a444f8852109c2b088570381107e1eb9428883b07041fc8a2486bb0d7454443a1ab3602fcaa08e7f03dd04ee1fc92a70a6605a40d1818f037a123c50491d90f3e228c09d8a8287031c8c7be43618852109c2b08857109a070c08381b686bb0a8c1adc85b2b590cee0a582cf8152069a151c1dd144909361f29262845f0c5c891820327ad081631580e8839b03cc0e641a1844a2c220bec61f046105ee8b78fcd04a244e209acd8f1b6648346774121884e10a443a411d899a491a047c3e3048d020e34b80e880cf05ec6758d8b0e5636ba030c59516f9014e2d28595172e011e2a58b7c8087133425840338086020c3d084770ca218a431586270b9218443c2805300ce011c88a917b00da149c97b88bf118648b4465806121ae00cc2b684ad229d018603694270a0214148e1914e808f014c02187a108ee1944329864d0c5218ac31380612286092c12891051faa107c023406188ee1e84021805300ce020c32886290c561e14293817d00c20d348658257065e3e64a798cce80c3149c03386510c561e1403083810a12140428291c3223d0186329862b0c2211c428f911f1112018477d40678c5218ac82c904920ea092c128835b20763ddc23880470dd60186151921e80a7010c04187a108ee194432986290c56189c2e486110f0a048402984ad00c2410482d8f7100da0934818888915a6470c19190570a02023a030c061209609447bc406180ce3dbc0308257205e502c4aa406780da) (q (ReplayFast.packedGroup 6 0x22e62d188b382f2077a0c1c183031a183c08b9490915f2b449068b169123152457e488d8b46077c446859d0a6613e429b88911166205c10488af0c5a17da459c59d096e39dc90548af91220b24a99889f8902153c2a48d989123223416485a303be16742999581101654cc4048209102e1b6c44f84b68413159435680d50412097caa08890913f4a643ae80050901227610d8806841320241048e2e912322e422480e884130ebc1dd82b104120c22164c5a3111a0b243f24539835654f2164c5370f360b220bbc17700d614e2446c5a327a91d06689843716f918461f787410c210e4e1bf839290d7335c0aa8d66900f201c067802c90d30e1c47548678b2a30da116cba7163e2f941168be090cb0a9404044af89aa12ba3f5c7eb16f1218663d854b18e5199e33380ab091d217642e8cc71aae1cac69e485da54233243918cc090b7183caf84857962a152c57e483f95d22c5c58a8ddb15f920e654a854b152d1ab6356869b01d1201e403802c84bb09740bd482d800e53d240bc21b101f13ecaf8480d8ca21974074480b8ede14da0e6c40b0399201e08b80bc90070c741b94765abde57c232bc18f2789183e0c687648427084c1e386570c1d1fee6ca85491af51fde5ac854b16c11fc6279858b1bd51fae395872316911d960c1802c8e77152c69f40f989aa03e2386c5b72a6608f22e8c1d1008516de210804288d71a5c10142b9871a219c74b4043960611ac6a485d1047a0ae43b1859b170a313c1ea91d50ab2477c06c804285731d8c266859b0b121eb490386af1b96127c05f80d50c121c3439d851103560f5420a88a5108a16dc14582b901d116de5c285b70ab2566a386c76307aa10544528d89108a525a2e8c1d308d711ac6ce45c7a0160b42235c1df08d635242e38b031ce6327c47a8c4e88d7171c11e8d4905c21744351858f140a02fc23545c78b8e3672194c87907a20fdc13e83292af9171e6d1823d160613042e3870d189e13042be81cb127647545c280d92a3a1d92386c3ef0fd6163ca9986af240e1f943fa960d0e3a362467381cb0e1a2e14a168d148fd70fbc2e895330d5e481c3f287f50e8a339c1e88415114a211419b8d888b8f08f458194170afa50442d28c2911de0fbc42295330d5e481c3f287f50e8a34dc19b8cc283f707e40fd85c6873f0e7c16c47e981b254723ebc35100211f5638a814509fd1aae355869901d11efe260857d0ed51bbe318878288870f6c0db423d9b5208f40ee84428bbb182495c40b58f46001405a87a88acf1a0c12f4443847a35241eb81d30ec6217211ec23d081a159a11ecd9d03be35242218b03047a0b842ee942d0ec908f66a4844316061f8c11e8c4f2392368a11ec2830f7e102c1eb80ff285a3a4c3b2819f02fe249445b84150d061c7445286ef051621148c1851d1b9e13d42238445017e08f407447bf96060f5ca168765116e105438e88a90f461ea440093770c6a1acc6d184c10dc1110e6ce85670886077c58187bf0ba217723dfc5d10f7e0f5c20a88a5108a373c05f89250d0608a46c4920d19cd1efe1eb8415114a21146e780bf124a1a0c45b87bf04521bba3dfc9250d060f5c20a88a526ce052c45b871d07d621146e780bf28f2516c764831906362814157821b099e488a221c5671606110c2ee83f71932472460145dd8af6475462744438ace17742218ce70862369a2eec5670fc617744528845128253eca11814b0e3a141c6c492290f6b00146b74443993e0f5c43183f7114a22dc49293670e3a1a0c0a584428eab1ab43aa45678ace35241748d9d16060b740e887b50af657dc2d288ef108a48cc62745c78e16171a3dac4c11b451e4e73981de8acf159c6a487b503a2367458182f50f262ce464d8c030b2a152c6468dbf28221a0c2a784b92426320a3c9c57b2bee1e4c25c84bd0f7e152c3ea869110a222cc62747d596e60d745b447bf97021efc62547c1899e3aec93b47b59b3a2c0c0e887b48f7f1e2434847b585ea57dc3da8c0328aa504438e84bd2c26320a3dac57b0f6a12f43c947b587c615ec3da869110a221144a094130f6e30cc38e96128f6b2da459795252c251e4e2d2941111da24a4597478d897a5042117c3eb03520c5c0c384092a3a523c1cb822e8acf2c0c6a481d10acd1e2eaf98789a622504a12ec25d2ab51dae2ca88070d21159e6ce856717091d9e21e849e8ecb0fd468a476387f22e12005c00b12451d7e00589208b57002c2d5475b801648623abc00b0fe1004600580108e67002c3fd473180161fa238fc00b1139171e00585c68e23002c47c470b80161fda37bc00b0fd51bbe6d387231b111bae6e591e924811b566e59241002a47a233cc9410f5620343da45dd90c6327a2e8c3f7193d16f647788f70e66545a237c4b906b9072e0e5846e8b6f327c36b8d488acf36a464f822d1b45154e0fa88688a33238c8f88e9a8a2b2114acd80bf089f163c90386af0aea1c4412f84a50a22182448c801709fd110e4228dcf017e4bf418444298ea2239410d8646884f55cca99442587ee1fe2211c6a50b4206a4903858f099e56cc8058609055e43ca20ec8a50b690ed642d886286ef018c070884506ed0ea6451893f08260e8e3ca942286ef002c1f1858329f606dc09c803927a10cee2c5821703ab111c250413b817e1fba005c33b0daa002c0d4813b0f5a) (ReplayFast.packedGroup 6 0x5412e8079265e12da03cc0d50882005412e859d005e17e40e882f5001219cc0e2953308ca12e403c80d7054e049a03cc57d00a623bc4a08b2717f21dac1bd401581aa071401781d105ea002422083e70cea005412a93af00f22a4c99981168ceb074417a825529ae063c17a83e708360da212ac67304a919360c695f0845b08b429b4117822e14da1b3c3670cd9179e3718fcc8a5b19fc31386e481bb037406d870a84a308ec128439b8e4e2dea1b4c59d0a6e14cc3b283690c6215cca5a437b97563fd45d343678c5214da1a7c48f0916180487442ed8dd2167425742878b9a19d212ec1d1209909463bb8378845b13e43bd41978b3a17e20cac1951239002606a82dd038a54cc00441838d8e0d3c3d1412f8f4e0d9c3d440358e260cf43ae4009801213cc06a82ed05ea0974953803526da065a01ac76f025e19ba014c62712a500262be864d04ba167406a82ed038a14b432895810052132c36d86ad001202440f0848b006a22243b9874c81231214038928d094500d636d80d90bee1acc2ce95810ca21ab4265865d01d20a1c3d8864d01aa0bd417681c507ce078424582a5111252b420d85650ad20f3441686c12be20cf40018169006a02447bd85071fad0246128913302163f8a01ac7410982179a004c52d0db6036406a81c505da193412e865100520bd4116829d099601fc24586db1a1e00542ce95810ca21ab432e80e9050e116417a82ed0f0a0f9c20686c126da000c01a82a5111252b4191841b0ad20e6c416889506f600247ec85071ff100d603f852103063d4c0d3816706460e6c447889520420dec96a8091006a43ba360c6db002a4a9c29b80770aca52b40c14029a9ae51343b9840121e200a2296c64d04ba035417a82ed038a02d42ff879d0a5a19bc95386270c561594af78077209a078415394ac8d77132c356921284bb097406a82ed038a1e9c3b994d70f52193417a83e70d7623040bd80d700920a7c9e4833d0db6437c77046bb89961b6c24780d900fe0a7212ec1c50f4e1dbc3d4859d04ba0d3c33bc7b10bf1097606a82ed038a1e9c3b994d70ede4b4c32682f50d5a0974826812701ae14b2093c29f054a470c024825f017a216a06bc0d7024e094c12c90ce84bb0bd417682558a5a05ee0bd825d1f52095488c4127824e43fa326c1d101a9179e5c98d2119561a4410f85e6853b15f4aed829d09822fd22eac1d12709050e0a188508a5b10b42be8b270ed62eb2232c59d0961110617680d486cf182c363419983321b3a03bd28d00ee14da109c6c70f4d0846406848e838b108406a40298ee61e8c3d385ff0eba1754014944d063d045e0ca811706cd03e623f84731f59035645c80f901aa0b2207cc64d038a084410980f8838b035457485a301aa08240e281de841313046aa41c5835203e438d82110cee132c36d85f71e7603d407d81c50882072494c862d2be214b410484648cef0354aee464d8b465202164cd410a963562108c211059118be2c6870289131224025848e88930fac8fe43c78b3a0abcae7424182c6554a109d47b0e36084c3b783c684271e8c3d387490c9a0f1a108c59d0481052658a854f15e503562d181df101205242d180f91166077c06a82110c5e2baa108c0f90b46077c0a486c1277e06243b7871b0cee084c108874908925764118414981aa1b042d180f91166077c0a486bb15d64bac2fb46bb8b4603e435d81de8d83168c0ef81890a6d19de40583c68337224457940d58b4622cc2d180d503bd05de1fa8b5681ab035417080f902ee066c0a4ce77072e05220cdc3d52c0e10520a4c3eb062e10240cd81492bfe08c20bbc8a5108a47340a5857d2b3602fc33b80d501f21a9c26784a30c5e05da33bc0d501f20e84b0380f907aa1a9c2b684cf286a15f4acd91cd017e052c2518177a38619da06ac8090d8203e406a960707aa10542d187e52a661b4c0bb40d581aa39da369c8a5108a47344a0854b0a0e508c6dd41778b461f946ca84c11b32153c6b384cb02ed1b0607c86bb8742581c1ea8415114a21148e6814b0afa566c05f80f90e36062440586ad23de19da06ac0f501f60fac9df8397005a083c06a945b068e19dc18d86af0ea918be26a880903120bc431794d912a614dc99984f90392572c90543ad8b1e0eb2352cb790a9e2d9a319c44701aa128a29dcd41066e332a284ccf9066e366a1bac7cd2a650aa6141837482030aa402581008883071429b40f98b46077c0bc80f8847f2b942a78ade81f3186c44684cf0d4e16740d480f90bee1b0436281890c5e14dc2b285710ece0e6207cc0f9111a108c44f417788b206ec29091a1031218bc85c853712a613e40bb8353241503e6446859d01f2162c2b6802f0a11064e352929681f3168c0ef80f9111a064c457888d01f2064c2b684cf0d4e0b8446588e90a9212020c9c2e10b3a1aec38b86d30aca1cd41e382af0ede1934319853b00f60bc40cd823e81f3186c07c888d035222d426a86630326110424440f98b4603e40ef48eb95862b849068ae68adb133c2ce86630ada17da07cc88d0f9a22bc44687cd01f2232e4658d4081f3062407c87cd0902133c35382e10a9223a624084bd0afa338464b8d9b07ee577c7be8333066a57e404080bf2ba5232e665920d1ab522be4578afc832713542ce80f9032603d425848c58b3a00bc2fc488d911a)))) (q (q (ReplayFast.packedGroup 6 0x36cc1c582eb00460bdc9518055114a250442291f30c6e088461f8261a37e1f02110c38b23e61eac175802305ee4a8c02a88a910de229443c88a310fe13a4368810303ea0ec413e95350cf202fc34186870d16170411085132afa0c4c26388c90e3d088611082bd0c2609821afc017002606720d9c2ff06bd03e60d980f90d2906ce236847908f63eba050cfc508ce3eda04cc0a1013200b2072c1b306e5019603285a901c9008e011843381a61abc2c786c28047008c62a423989d2546415793f5042d045e05e802c8047073c08b80230d4655b46c785812a0235442c7960d1b6247cc11c8d1d070e19f4afc4239822e008c351956d1b1e1604a808d510b1e58346d883170a8236749df818f2a3202fc10b959b047221146538137914a574208bc023022e034635187cd0b1e1f0c39a960b270613a4a8c849f055e034409b8706822f315467781d900460bac6d88117194d0ec61758ca6871f0ec4396415b863a056c8e2411787b2008c6a8838d022e0e3c45244118a9a34b21c7c67d06510de618b95c70cda540c314874c804707640118d5086bf108471a40238046315210ec3ed2c1a1d620fcd3430d620a5202ac411194d008e01181cf1719008e02a80230b22134407884b080470fe40fc9539114647640e181c1114a2114011805505660f540818a6d0c5e363c2c081b5036e081609c81530ebd07e6011805519de1eb40fc8204804701541fc858f2a6e008ca9c88a323b207040b48d9d256a34742038317278a0b94a75878104761d145e241f987f21b3c1728bf2804701540118d9d19de10cc68e402380460fe4a9c88a323b207040b48cef05ca2fcc6ce84d10b1e07d409584a508d62214325402387f210343f295391146229445488a723b2211443787ff03820b941c78cef05ca101c19b8d8f004605a42c78d9d1b622fcc37981f50e3a09843e3821d07620dca02ac1f907f2163c1ea87ad09a2167429c826501b203b4077802d042e12942508683085e111c02a837900ae33bc1f69539114647640e18ca70abe09f41af93811a390de61fc83790ab215746538d8f04fa0cdc0aa8849108e211443d88d5114a4d0c2858331081d0de61fc81c310a2211419b820484cb167426884b0840b065c6c741f987f236743818d1d0dca0f546ce83f90b1e07e41f68095062e08143a2868f2c1a0d240a5868303e654e4452884510f206d49a1858104fa323a102cdb10a82363a0fcc3d51b3a165c1fc8cef03f20994a9c8ca709a21d0c1fc858f114622948ec81c102d20ca405f84a51cfe11ac34b837926fa08143d24329908a58040d8855b065111ae2c784a51cfe11aa132c3f91b1e4bc419b41f99b6236741fc85972a72228c8ec81c102da018c0b48cef081a1f9406c838d194e0384268875503f2092418141f994da040c5f980a706f23ea4132874103f2436a3aac93309650e3e206838e804718d401180368dff56f40e0438f871e1bfc67543ad8d520eb23a4c27d2ba238cc9a1429f82b20a7a367c3d50d9d0e3e1c7838d17dd1b2e26b80a90d950ce60aa83388e831bdca22473382b2057c01643398e4e0ce238bc8fb19dd1c4e42792b48e1b160c8f2420b841600b2385d4cb066d1c0ea3895ea8dff0e445db46f38a561e62097c12f02ad07a60f381e9112d1b962cb95be8da7083c01645ed87c617b2367c33707164ca22b1c56326551b2e1a789528d8316bc8b14695a31211d47e2467f872a1bca2d5c1390b5519de392838d294519d6451887f2539190e34182988117022c46b444185121102305cc232ba231ba2fcc3c107660d2a2d4c6f7103d0d8e1b182d8890f1b2c406447d81921d7a220c40724c5049e078812688371ccc45d4401909650221f3d47b055d0dee06c816906d3135ca6c4341868220b214fc3eb252507de3e681f6849b1004126429d8f5e24420e2c797038905de1fc817685370024386425d8f3a1a5212ac4070dfd087e1f1864284330fe4a37417187c605c20e2c2590ed1066e1ef829a80bb096402e40158966005431684c283330fdc1fc8b3c83070fdc560417587da05d43e3412f906a0042093c4d70965045e1e9841081ab167435f90bc81230f6c95240359b0e06da004c0d505ba035417a80350882167400494d7031e46a2004c1c5006a15f40488009080a049c0d1817a812307142ce803509e6013c953890f0cee060a004c00908822a9a01ac441006a03541f394d70802063ca6b8369266614da01ac1c5006a002422080d50afa2a9c575812702f6035c0d180a52be214dc048929925d616a410c4035838a54cc08b8009088203540e28aa70afa0f9c20d812f034657c42b28573012200d42968487090a127a097c59d2b02002422080d503a257d455393e70afa0f9c0bd81e10c6a2034153829f054a1a04359812f0972129436085650f3a57c40b48ac115fa2a6c56e8b1707fe087cb088507228904beafa85a511e220043708b10824f16742208eb3012257c4298818f29f1024606a81d1001257bc4a980d909722a6c04883ff1581045e004819a806b1ea406b812f0c1600d4a47409190ce2a6a03cc4bb10cd00569bc859d0966494c96181988013035416e8441002a17dc36d82d701b2132c06a82f5038a00240e8834f00fe027494687ef00f2176c14e80d7054e52b42b295f108fa4a9a03cd371012100562ce844101aa) (q (ReplayFast.packedGroup 6 0x16a46ad868307da1d14a6f437782fa0e5c14d83770d9f14f46a0439795d230c41ef827d2826031c424887b052a07cca628d4115d214f402181f71ab6515438e834d2bb20e5c71746c5899e1b0e2e095ce8b9f250442283e31b9e53ec3dc80bf02961a0c2e746b589c20d72358c3bd005e0036265800d08091a7e26785c112a505f60e7817c8c970fb4325468b87d614122e0c6c5053a0abc0f884452a59145662191e51b211096271835c8743163c357821c86270f4ca9a4285850a02f2160c02f0e1d019615e82c103ca01920bec3a118ce0e8456083a1062605f434f85a103521094260868b195505f61d085150d0e15f46048cb123aa1714a2a83f32c0e0e4438e8723030e2eb4a58817d192d14561898caf074314541d08ad08a2b1ac418983a10a2a1a1c0d487ad07ee10342be91d70b82184c2c98043077a152c60745158352168456687ad0afa0f548eb850f182a229400485148d630e8456883a106261ac414d854507ee33d44318925106205c434184b9097a33749098cd28d630e842be91d718311a56a558aee87431a541d083130d3f108c2d180090b421eb40d4858f0d5e54cc227956d28021d8497a4695874206a42d0868b0a311a4e2a7854b1acd1a2e2c783ed293a5464a8f951b04d6171a325c75111ce547c3f243a186260e8458b83f70c960a6c00485a3116e1c742a2854315fe49ec577464b962e0f5c20683f7082a22dc452871d12821a2c2a280430c9620fa345c40d07ae10544528941108a2494341857d1566566c8f280bf161a08a441f46878a8a0a6a1d0c31307420a6c004868707ee15ec43188a5108a20c425c89250d06566c05f92772b6d1a1e34385450a7a365a343c5450b260fdc2be83d50c261fe42a18db509721a9c9098d7c87430c4c1d0857b0d0e08f42a291d718b91a1e1fb83a1116e1c742bd83d5082a2294422864b0cfa0e049198c468cfb366474b8c5c8c97058ca694429a826316a1d0c3f707aa1054452834b908a0e82189c313069610a4a5d8ad088530d2c18984292976319a214c29b0b260fdc30994bb06ea33ca1a5c31306962b04568874507da0fdc1ea95df082a052c452834d10f207cc55b827d2a764d0a1a5c42906260d2c32546798b265042325c4c1084b15f460491d52baa1fa4b03434b87ee0d2c2be91d518310d2e3a283ed07ee103430995df0b26052c021834d06964efc0c483b9084910a621483130c962b2c3e6840d0b420ad4b0580430a7a2b1a325cb11081a1f340fb88e70762010a214c3130852319c1888caa88530c4c21485c18afa0f548eb850f18262294422867d2b3516a613e819a88530fdc206857d07aa577c8eb814b0c7a0c642d480430b2614f43fc84b9062210a462045a98c7a0c641dc8745069a0624212c1a7009208c2189c3130b52192c14d85930b822b3c55c857b07ae10942a1853d09722b141ae8ac68b831704633464b862616a43258aa9159e2ae402f91f12ba1192e18985a90c9631948e48bfc8c970fdc325857b23ca3062325c40d254a143c45288452826305a2d4c5a9053600241f5822f0c9517062c985c08c2715f4309464b8b261b4420685a30fc6581c282857d0c960f5c22583b08c972c5c309c3d50895170626083d50afa10922d4c6d10a33103418343a198be504c58b43138626319c1d0822f098f0a6cb038cb107ae15ec2c987f9124a150c29e84b90d06322c9098c96874332ac5608cb1074208f46048dbf0a8614f43418c8b11b6325a1d0c57b0742581c8ea8c0886270c4c14d84c70a322b422aec76d177114661fb8cf91062249425c84bd0d0614f4670921319ad14163a582c32c1e1ea43d1831b2401131e26383130afa0a6c58b83b107ae0a6c2c983f70ff213c62a184b906ba2bca263c31305360fac14784c709e236e2263c3eb051e131c278c863114a21142bd83f70b260f5c29e8f7d124a17c445588a30f56577c764959b061a0314060889704fe1a34486891310e620d444c84f102ad131e35385430a7a360446d8d9a86ef133c2d081a902c653143a5858b11ca146c00382a325850c4e1898ad106260ddc58843b18a7a2bf21bbcb1707ee2494341857d156a10544528845081a133cacd863b017e08a42518afd238614f42b6804286270c4c20692a50a1e2294422941318310c4e18983d50a1e22944228db924663162189c3d50a1e22944228313047a14f42be91d7239a150c623814b24f230ea189c3d50a1e229442283f70fe215f48eb959b18be02fc492863b099e15b434195d286231f34134c58f04d1087e2c5821e8577160c3d5958502de551cafc41fb8b1614120d9c1af02b6085a02ac1b300aa35420dec3ff04fa1a241ee87ab0b06238c6e080c306ee24fc4a388511102225c43d81bd253a0aec35a831306220f2403486b703f50e2e2c59277242212821bbc3dd0f562504349432b87f2218c45188a523b2070c1bb81c084430fe4386405599de008c6d981cf23e608841c583d105be0154452863701a625041958d8e844308848f9838a844308846d691f307a2105445289411e162114268851928ce373c61f8683122d0e2e1e883728657162c34f9466844333bc0e78d5105d60bf417b8023254647cc1108b9d17e20cac1b9d47508290cae5d4827d00462fc43d5863700aa2f7c45188a50b16225c43c894103f20cac8f642218046) (ReplayFast.packedGroup 6 0x35241ea95df082a052c45191d9239605a409881a680af47641a281a6807305f41028039044e355402b87f10c1a36e40b88d94862702fc1894227807208140be83a30eaa165430f80570fe215f403286cb07ee15241ea82271b011b2e365876f89760a4a3aad3bf0fe2186c1078b7d0a922dc2376cb35018e2a6202bc5a300ae077a272c57b0af22dea250ca9b23ae2cda1d1c0390eb204bc9df95dd041f13441074057a77e13443a2858f04ca03bc0768733042e00b41a68057094104be37684e4820324fc4a491d923a2070465194fa80cb13043b54039840a01942ca83ff0202352401c8d9f14b615f41ea812f07463682097cd9f0a96153c6c194ab1ad100e6102875900ca04046a483ff0b2a040c09783d5082a228c45291d9108a21e40e191cb01c2038c2be95df2b3604e401c873502ae20bc41987311032078c53083c901951cd62a581711b4904be102875900ca04046a483ff0b2a040c2be83d50526577c20a84bb114622948ec884510f2070c8e5959b01c2038c0b48139007204bc280858d02ae20bc41987311032079c0f181f9019504be0a5812f0a960b3c6b5412f947a04ba387c35d072d12d6a558396820308140328759020212d4387873504830904462473587aa0ffc1bd8db5044e36421bdc5950a96153c6c98d61075247640e1837b23951c3e1ff859502060f5414984150976228c8ec81c3239603640b48369005e1c7c38786ca8e3f152c0b88d7c8d973594514867584420caa30fc3ff0db617dc06c86b303860d5642991d91106228c1aa44b5898e0f2e35883cb0969131e2689571277e083e05486db091603bc076871e820301943ac820f0f5a08141ff85950b46163c2ce826509a20e8406c80ef01da1f9429c81c3042e00b48ec84a1114610fcae881011875083e3ac85a30b1e1344325821d2ae217dc054852d091d01960be8b8502fa08143ac820f16ca2e4c032841f8d620dde1e5819680cb15f41fb83d5082a2294422959b1282228c43f95df2b263df42838b790a9e040c03282ef0d962dbc6ed8b6680cb0fdc0328b7b23ca2cb2032c03907ee376c0a78b3516de09f406185f70d660192107c17d040a1d64107843307ee18bc9df858f09a2099406c80ef01da085c01684a112a610fc35995870cea5742107c17d16c908166338005841e05f4002837705ea08141bb8b3d195607642ca857b05362b0426085a511da1cd48ec92b518dd0f9e0ec829a825b531409682fb1df50dde604820506ee2cf42ca81d915825044a2a84bd0e3a584c6454377840a2cf40ec87b30b2a0dda102d5671961025e267871b07ce40da002c20f02fa081400283eb18fe066420f809718de0c5c1618c96812f083c102817d000a31fc0cc8755098e107c04b87f1192d131e20f83eb0f66131c18b82c303962af204bc3f90b2a43948e581c3256a05a406c8c8d0c3e058c3a588e5012e069a002c2050af6083c0be85a30eaa31fc1fc876f298a04b43a58efb000a0bf430d40058f661f8c96b800517fe4794642476f8eaa081463f8281192d1d560be8b3c8e83531409682fd1df508161078205297632c238fc43f005908163ac820f02fa081409694c51df6029ca128169167a31fc1fc8740840b05f41078b3d0eb21d5464a857d020631f41fc89d50b2a1c7c45188a523b22114aef91cb03860814acd475598fe1db464f874507da537c35486970ea91db629e8c968eab0fe4363853702d21d0648291ca8d0f00cc3d2420f995e083c0ec868702fa1d5459e87b30e821db42a2854f047a09045ff476d967a1d043d985450a9e08f4279876d04822aea3b6c16306c251523a0c7410a9630023a0c5950a962af4a0884bd0e811d762d581c2841f05f41078b3d0eba31ec3aa81cb157e13a41408c9306ba00bc6438543032e326a3aec17d0eaa2cf43ae83f907ae0ea42a591d9239605a42a78c970eb2058c1678c8a8ebb153c3ae420f8eaa15ec0be8b3d0b2a083c4e98c7b07f20f5c87291cb0386107c2d5841d908a107220fc3d7044d083e0be8755167a16542bd820f139a31e41fc83d707470ea42a591d92396070c2d58845109a22944a583a3083d16ae03185ab0369083e0be87550c362cf42ca857b0a8a153c2a5876d07d61dbc1fc90e50382070c0b480d90eee058c30f877b2702069c1078097812e201a3bdc77b084a320a3bdc4f302c609048c18c690e3a21a23bbcc8d06d232023b7c861024231c23b6c57b0eba0fe48f28c0317fe0904600475d90c21d741208c708eab1db465685450a9e152c3aa8c9c8edb1db46578545193d1db6657862f0a96325a3b4cca90a8a32623aecc7b0a8a31d23acc17d0c351d56644824119291d360c787770a6d1d0664b812119151cd647783e5274d1cb601c875e8e3f31f4af58c0686ef2b046048cab125a32c20bec37702fa1c660e88c7e857f08ac15f470783a2332a381c54519e11bce38c832086ef07441bb817d19951b962bd84c1011e169434188ef266a097a35dc4c12ba9159e6e79467017e159a333c29d0d750dde0e78376872f35142a285431a610dde0be837703a20e5c6ac8687060d0e5e5748d590d0e35646189413109220940638545008606241808397022601fc2a594251a810e5e25c84bd0cce34d21bbc1d102fa0ddc5748d55098215f41cb8c310012505c2d288ef273e52ec6ad4397a392))) (q (ReplayFast.packedGroup 6 0x168c0e38e3d03be075c0f68fcf00f606340bd87ad125618ac9268257067a52e20f6c5a3038e4e120ebc7ad062e0de42108fcf03ad06760e3819d02c6067cadb837d03da12e4a6c41edabb62a9ca088ba2833b071c2be81590b4e069c0ce81ed0c5e07ec0b4822d17ea1304553422d886e2f1a0fdcb1f0a962c8a0f6c30b0842239cadb419d834e168c71e80952702063c77d81df06f2175a0acc5a3038e38f412685a70fba05640ce816302be067c0f082cb2b6d067612685a30b4e1f740ac81a7038e38f403d82c702f705ec189867280f70d7caa681e1063201ec0ce415989ca100c2d181c71c7a169c12681ed02b2058c0af819f2b6e088c165807d0b3a05640af82230e660a2416c86cd042d07b60e381a703da0574a0a822d059a063416381fb05b20e7c21541fb89e603dc0fd42cd86be0674aa683c10b5107b6aed857d0b461f7416681ed0b4a23bc42283430a962f9a0f6c4b9091619cc0f642cd9df617741a641ed897207b4248842d153d0b1e16682c6859714dca9f95270b9a4e6a12bc2570bce3ea212bc2571a2e436a12bc2570dc643fa163c59d059657bcaf4424d8b46071c71e831709ca169c126819f0b964f1494885712be204f2126c4070b461f7418b921f2702069c41e8007031e0934a76944724e64abc9268f6313d23bdc3c78afe849b001c1168569049a0b1c1cf45698ae615a4ad445d7891a579a2e5c3172a0a110439945a9ab2a557a1a1c343173d11060d684408b4f0ba4272c5a303be071e0e781c68687504c55141c7a85a071a19fc343067d12be2d1951b0fc50e7eaf793472b51075e926817a838f071c0e885a303ae533473987e325b252dc1cf82d50e724b4c1a692d70c05075e0eb8809299a1df41cf84af069a083416a85f52b6d12be404822d2b6d0e7e2d080ff096d075e0e892d8838f071c3a2840b03ae52c407f8e930b4253340c2863d296e0a2418d82d5073d075e0e3874507da074407f830b095e1f3436481d6838f39cc0e344af8e0a1bf43e241c783a2168c3f2880911ce0fb43d681c687cf56ec54d43c7898212ec57843ad8b2a24b456e40eb82ee54e2066c28901d6033405e43a381e21b6a1cac5c90b960eb21a4c4cb091d0c4e36d82d30bed0a8633f83950542169a04cc0992739071e2c787c7038e3a4a0f0c17b277a0782157c6550cc203a2116c7530e7e0b520e3c1a9038d085e116853283ab162c07780ed042e075401641f196ee017c596403983e2037c01c9501062507c601c83e702fa081401c80df03e20abc189c1d904790abeab382af03b22c0c2db831311ce360a157c57d00ca0764581424187be09f41ff87ab11c624fc4a38949112e21ec8e8830d0792486c0da41f187ca0764581823d0b6e0a6c59794a70b51037e01c81d9048208140f8803906ee0abc2ce800907fe165442b860d2be6037c257885110a61acc4228883253a19f42a58c46848300e40ec824085a3152c2a48d7684c316ac0e04241840a07c41688241001216541d182610afa0d221d1c57d07462c442ca95f3025e36e21d1c3ff0b2a01942a48b17025e070c06c86db15e50b4601c81f1040a559c317857d0012165416882610693019457e42d180120b4458883138b2a57cc428854b108a504c62b42d180ca215a130caf70f1631020f8c039040a05f40f881d904c20abe3ed947b0e360f1a130d567001208e65cc8b931536472459b41f183b207c400483e504721eac1bb8839068a5154a0980c704fa0f8438e8843109221ec14a81f306920c3418b889707f62d5a11cd5011731089e5c7854b16ed07c60048b9315362cdc260857d2392504c5cc88450c5e025e4778052809f0f542ca83f72ba25614452817123b221143ae91ca807300e41028227009e025c6a4804309d207c42c58def1bd615cc36141f183e20bdc2ca83ff09d208e4a8d810128461c7492d87b484730f5c05384150c7622940b881f30bae21e41898c3c83e30c446d44143908a2504130412f87c6050a04bc04f0072010c27480972b6e36a41ae8da70a9e35ba04bc04309d20fb4a4f951f0e9e1cf4a8c951b055e0454259404f807208e41028227025e013c2b683a3012e30ec2a48c46812f0ffc2ca95d1114647640e180d929121bc404b412f807208e42b695dd009f133c2ce871b025e1a7c027800903e108e61138039040a08e4168837707460ffc2ca84e50386036436d860d8d2636642a48d7e89cb0f541ff885123b221144a088a32ba213941d49423239e310a272cc450a96316a11cc0390b3a08e416442d1899e16743d683ed293e1a8c2c795192b66547ca8d853900a21cf41688071094302dc01642299aae153c6994227807208140be822709422d6c1888b8307ae15ec1fb88630cca3df44528683108a566c05f8229239e2dca250c17d040a00e411387f1094107c60f8932c894300e40be8205044e2d94267856d07460c44abf84e5114a21144a08b99239a566ca339423029602fc341871d2b9a128a113c22716b60fdc2d195b90afa0f5420a88a5108a2504acd80bf0c96550c5c14227844e0dde2ce823986ee1a7a113c23907ee089c27293bf0746564c1a28f7d23ae20e410795df0a0e1a921d1c2f705350d16599854b165908e61138b630fee0484462422796ca15f49df83ed2a3e1cf43a782390012128201cc039008608140be8b8507fe) (q (ReplayFast.packedGroup 6 0x33fa107cc2d0a8a30a2106c7e511cd08268ec88a321ca316c3848c2083f70ff468041f7985a153caa98c2482cb165447688ef23b225048e581c107fa33f467f88e3183502662d181c70066039ca6481df298a08340b1874b0bf205941f2840305860c6c18c8098833b05a4ab7877e82f70d84b01417586ee00ca0abc54518b503ae2d2854518ae1304559405382ba014a073c0e7038e168c0ae81de81cf00cc0e385a300f656240ef407b80661d440b1807b02ca3b14a6185f907720c6c18c820d01310336690843515b9026616a8223299d025e5948b6315222d7ca02892c80a7355402f8d5a808f0c5c75f4033808e014c019809703ee026204bc033012e0266623853d189d025e02380530066311c62c85490199014e0198c470a963172019c033013215f402383ed00a61d143e687c50df21ea2029c1c700a656e404b817723aa0bac41c4097880e05ec175807a80a70ba45b24033838e02642be804707be014c0ab809702ee039c075803316ee14f45bf403387da1d14a6f8697072a09a40ab817723aa577c0a5863d0bf20ee418d80e900661e94a4c86ef05b203c454d40eb841203345b540e78a922ddc03084bb0ff1025e0298099008e071cab38b6480a7071c04c857d008e168c04b840d2b72089c2c787e5043a1a5c0ba874d02ee03ac8ea88ab1072228402984bb16fa152c11640978132071c5c981c70afa2d940ec83e715362114260809681330264023831101ce02640e582eb10ad039e04c82e91a82011c04c82e90a7a0b240fb8d48813302640e380e682af0fb43d685cb0d1d039e1fc840d0b4654e4aef88a3029647648e58169034e04c40ef40c9839615f41fc85952a72577c45188a523b221148e581c32c02018c09c80c90186055c073881d105d05c62a58db68133011c04c819d02e2559c69d41718b2a10d40b8956715c106766ca8595086a2bf40ec95710746543a0b8c1d91a81026602381710a7a152404c81fb033a07646a18d2f04131c6c3a283ed072a537c34b86c7101a1e920fdc5952822559c1044099808e05c42a4853d0b2a10d404c81fa819b1c6c3a283ed04d20e54a6f869701d21b1c343409983b21d141f68d491a6a0334a6f93bf0e361a5c406809883f71d141f68b03277e1c6cab38adf29be1a5c108419daace2b8a0b8c54b1b6e165421a817103b206720b8c54b16290406203817a808f040402381ec824f02a4a604047824e04040238281188d011e0808171008e040455b417183b230c2093cc5f0203040402381c7024e2a645bd853d0a922e0c5b793bf041d049e08081c716fa071c02381010a9614f42a48a9b03b209340b8812716e105c65ad81710ec654e2093c0a90e36049c26b81fb09150936adc822d87462db2080c10105d6169a0f8c54b1b750676263950e82031654023857d0566067408081f11a7e29341fc95eb11462294aef91d9108a472c0e19601027211f20f8c595056614f42a481f107f257ac45188a52bbe4764422814b02a6053c8e581c32c0205a43af81a712ca02a451941f19a8e34cc1d18ae6820307c40808d9504423502080c5950a7a0404078822d044209bc25c823388ca3522116c171025e14f411695eb1a8508b60788d55239605a41b487fa833b011c2be81f103b2067457d853d0a922c0c578871b277e132c2fb822d090e123a0cec1d915fa04062ca853d0a922c0c9df819d1622238c34483ad1b820ff405f81012a9e0f3c57941f182ba215c0f8823307f209346cb95390a7a152439a83a30e3d09362a58d9a84671cec6ab41f182ba08cc0f8950e846705741ef93bf05920fe4110837b0a2a083c168415d83b20b8c0ae41f1844207c46c8853d1b3d07c62a585451b05011e02381cb020607c412682e3059107c6023857d03e208ca11fc53d188d08ce1198c5f0b2a316426085a511de21144a094fb23da141c623423383960ba461841fb891e180416a41f1808e07c417485952822130408181fb047a14f46ca41fb808e07c417485952822130438d93bf1b721654a0884c1097236fc341828b0ff62034116848e83e31654a0884bd0396040c367823d041215b469a4047838e2cdc0e38b990afa5024426894b0206011c0fd82e9038e47246df81f10d0614f42a4828b047a2dac38d93bf042308b4265821083f7040c272419d8ee6195a023c1c72b72564c1a291c9008e2e3c26786c912a505ee11995ca80f701ec0ae824d02c655b43a886070699057603d824d02c605ec0ae819d047a07ec1f28c1d2ac507eeaa9823e833b09340ae857d02f6071c2a1854516262a5c5728aef033a2b641ae8173097210da0aec24d02c601ec162815d09ca0f940ce94152ac61c741e281fb0a8a515421494e71a450576162824d02c601ec0e3861b07ca0574a0a871d059615142a7823d045a0eda165d45517290b16126816300f60b1427283e5033a5054ab1871d07860b1c358823c858f151462d8c1f0e2647b2162c24d02f601ec0e38b2916660f942a2854f02ba08f41168b2a849b01ecadb93bf0c1a08b62ce80a5044608520cec3e5033a01ea0fdc197047907b60e38b3683c325048f6871d0b9d075e1a588ee833b0c5cab5417b881a13920afc71d282905660b9821880f7071c2d18e3d02b21eb40ce807b02be077c20181ed1f9e07841628341067e095c47e87c480f7069c2d3819d02b2) (ReplayFast.packedGroup 6 0x31fc5748c311ab6340413e8383061e0fec6ac88970abe10d40328d548133202429e85d080a7073c029840d02fa0cdc422853d0086167c4528821241a05541ea860b1cee036404c850f181232c435d82b91956019465740998306577a029c1cf081a14f4029407b866e2b4474b8c1880cb1f3415a40539012010a027c435153500ce04c80650646013c019803902fa014c3a0809680a70c8c019803902fa0194029807b0a86013c2d187e3012e1d2ca6492d716e101ee1918033007214f4029807b00ca013c0be800516fa5314ab681f30d061d245b24099864600cc0be861b00a7076402940978a7a2df2029c32300660194027817d00a6025c0968238812f0c8c01980390a7a01940be8b7c80f70264032c57d00ca025c0538323006600e429e8543000a01ec1ff85931b0e039c08b91ed0e3a027c6a0927b1a69039e19180330072150c03d800507fe164c07395d12bbe228c0a591d9038205a40d380a91b01039e19180330072150c03d804f0a4257b4699874b299202a425792d6814f0c8c01980970eb1027eae8920303f5025e0328323009e00cc01c8005013e14f40ec83e5062e0b0c04b409f80ca013c19180330072001429e809f025a076404bc09715f9027e1918033007214f41f2806500f6013c002809f298a0b0c0f9830d03b209f41ff80a70f560f84415889710a221dc95a945707922b5a053c097162d027e1f28d9b012e09040ec8af680cb013c1918033007205f42d18065013e08fca6482fd03bd027e032807b0646013c01980390b461f8c11f874b2992150c96b8c3a80cb0c8c019804f00720194096823e80cb0c8c019800503b22adc0328c5880f7039c1ef8323006600e4002804f00a609f403d874507fe164c04f94c5299255b405381f30d0605a40e0885110f20a5a04fc3df04fa0ffc36795d12bbe22940a58879069a163c04f40e7864600cc01c8543047e52ac61d407b864600cc3ac8053aace013e080804f00f60c8c019803902fa00142be80e700a62e5409281d916c20fdc0ab409986460262080c07b0ea2013c1918163006600e40be85450a86147421d8b6c81cf0c8c0278099806605f459b404f8afa0c8c01980390a8615140ae80e7000a0ffc03d81630a42040404c87ab07c2013c0af40998132150c2a28d7d02be0b3c0d787ee8133150c2a283ff0a42057c04c87ab07c2013e0b295d1114607a40274165884a0e5a04ccd570132348a080c323006600e42a1854501ce00141ff807b02c614042c9810102c905760ec80e700f60c8c01980390a8a15f42a183e5000a0ffc0b185010b260574b07871d02be059662d83e3022e47b20aec5450afa150c0ae815f87fe14042c9809707be2c4c57781170f72238c34188db161905762a28543058e04068d68c3881cf0c8c019800500f600e404a80e70a8a150c080815d2ba2228c8ec92b52956342a0aec5210969040619180330072150c2a2807b295630e2073c1d9064601ec04a8751006600141ff81630072164c2a28543282a06740e0885123b22114476857d00f6191419180330072164c07594130d2903360668c22813f07cc0fc4099a56a476cae840978f12515a03dc323006600e429095b680a70c8c0198545007100ce019805304225322029c03301ce014c0e3857d020201ec172809f012e2e545c0859303c223bc2a185a508de2db204bc03301ce01ec04f8053038e057203dc097020201ec2be803300a6071c04c815d16aa2e545c083f502af47940ab8b8e82bb15145c24099812e04042be807b00a600cc0e3809916aa2e541fa91e506ee2e3a04cc03309e6040403d857d01ce014c0e3809916ae1c244528b990ac617b204cc10100f6103401985a30fce0dac0cb409780a607b203dc053038e01ec0ec8b6480f7025c0298033038e01ec11e8099024b04940abc5450a862e5435a8b6c824b164c2a28a97086a2e3a04cc09700f608f402981c70a8a2cca04bc175006618bc02981c702ba025a029c0330132014c17294c8820302640ec80330b46192a04fc101013d029e0539424822f24fc4a491d923a208a2029c09905d600cc1918211024a014c08b809502ae140415980c882af15f41ea83f90b2a0c8c0b18501282a1c740ab87b702be07dc49f415782ae313208bc053064600cc28082b30192014c1918033013205941ea83f90422040c2ca8501056615f408b82092396070c0af83f90b2a089c2d583a913710596019809903b2168c1064053824a00cc04c81d90b2a059404a857d02e600cc04c81d902ca025461888ef1282014a0b2c125006602640ec8595041e15f40b5816502e716940b984b90e1d05ae04c81d9006612d4092c211064600cc04c8103056618bc04f817b02d604920fdc57b07f21654ac281f7844e18520afc163109a252c0af942282d71404064412587aa0fe42be82092396045c2ca83f90a0216d408dc8a3114a211411341178b2a0fe410481c3239615f461089bd17420e140b595f90e5a577a04fd3bf02c60c5ca82818f0cae0944a0a81a70eea1d4c092809f023609b408b417b806602640ec862f0afa13cc0b1850103ee08741f0817b127e25248e8832303b215f42ca91d903f608a60e08227a3b21eac0e181e90b550876aa9822884230b9404c41739a8e15146ab416591da23bc0b291d9128205cc02f8cfd256a350a0b9cd4702e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4401a809f2a0215245798b710b2a10d43fd40e18b2a10d2068d50100210326abb88ee813f0764008407988a62dba02fcb4b03ea2c9200acb9300be2e62008c0350c3601e400a801101b203c40778595013e0ddc06481250386214407081431a8d027e01988cb01a20b2203cc0151aaa027c00a801101b200d407680ef0b2a01e407f8c2f1556130408b40ff8d7603fa03cc0ef006a004400a809f01da15f406c80f10202049403c8d3481df00d400a8b6481db00cc07680ef181630bc9068c2681df036435d80ef01e223aa077c59501de04bc69f8a0f037a31ca097c337241a210c63e91d928d503be2ca8cc119920814097946a81db2cfc5ac920d16c5027e00a8d55002a30c400880d90d76027c00a8ae901931eb40cb80ef01da1344080820103aa13dc0648396813f005461880150022036435d8ae9006a004400a80d901e200cca028b65024a070c04f8850824b0ffc63f411784de30c2080c4d101da03bc0ea8201087613dc91c4015806a168c0ef83d500220364ac68014818706040ad4015802200d459b80f10afa00d401981992a722294422959b017e2d3408685e3005e065c0ac4011806a168c0ef8117002a13a4008814f0186057401783770202057c092854f1b4d057e2a185451afd04061bb960b02be150c6d48101189d057e61d81011b0105761bb8c8b0a86327a0accb8502af150c5b8414f85d6005600a81178022045c1e58d4901c3356c21280e0824f15146ac41178f5a0264082c1972bf503862a18d3481931d0c8c140158022005404c80c90582368a064c54309a235ec061c0a90876122a00ac1050186004406480e1022e138c00a8c4e822f1dbc61d40c98022030c2be95eb114a2114acd80bf1146476443c83f92bbe0a4c25d84b904420f5401980c9112600bc08b8125832e35ba08bc8932396151495a852b04fa162c66b8d7f1a1a36040fc874308d60cbc19a917a820b0acc0618011019204141e58c4f09a203242a18090820b0acc06487ad0a3e313c070c543013230ea064c3d50afa162c1fc85950a02040c06495eb2bbe228c4528151029a476442288792396070cacd875f03ce078c0fc40c3802200d41328b85006a150c04c8b70802300446a080110a7a1344119409f908a14ea008c117024a00440ab8033181e15242a584dd181a049c60a401181c204141ea83f90b2a040c1758c972ba2228c45282932bbe476419491cb038602fc06180e3029a05443688a510eb60044a8c88d306a2366c262809f0a864c9a04fc3d5061e027a070c03319c21b441fc8595020615240ac95d104fa228c14995df098a476443f814f02a6233c46691cb0386499c03180e10dee07942e185bf0d720af20acc2eb040904b61bf8158824b045c092812d02af0414623412d822e04940828d95022e0fe401995eb11460a4caef91d90976052c8e58169059e21aa082c3f9020904960198ce107f200cc29e85492bbe21ac36d8ce6822f00d408b8b7d006a0cdc29e8549108a2294ac187630db62dc208bc033168614f42a48b450db62d02086c1992bbe05545be407d82ce06ac98c405384be48e201ac035039e014c0d486b10ba100d603e8053006a12e40d4812c8123317c1ae8c3a806b07442be85930b4a23dc4028117006600d460c83db00fa30c462e801b0a1e2e8c1738c08806b15f42c9810d0b4a23bc4a0884511da045c029858b00fa1b44019960b012200d40608c5f0f56519c3db85ed0be213b444d867b0d1a21cc486411783a201f40868125022e12f425c80530a8a055cb0586a311b635fa0abc05302ae356c1ae8d3482af504c424887b018e15f41ec805323aa17141d3829503360cbc198868328ba236c6c0412d8b421b0a092c679021b073c0868ab6822f39cc0be410d83a2073c2be807d00a6043425c854315e60d7446d86a3162d043657485930b4a23dc40295d11ce62b02080d5d102862292066c4f10b4901f60e8807d0b26073c06681cf285a0c1a07fcae70d1209bc4588dc1097214d456f407d8b26073c0e8807d016a03fc2a28d53086a30b207fc57d0b260fd48ea86130a8a315a05ac545162901f603e81cf03a2014c1a980330b4602d4183407d8352073c2d08053053a0d4c2c9803302fa3a4c0bf832100fa2b443818435183101f674981a3081606a42d0829d03a201f41f8930f01fe10ec265880d092103fe74980ff081606a42d0829d005e0f3414481850202029a073d0b70a52467a03ec1a90b420a743d6874324d2029c151810d20fa0ebc1dd85fb0fea191c073849b0a3a02f40d282012bde096c03e410d8f5a16840d48743014e0a8c0cf81850a3a039c1d980bd093212c2073c7f5092e191a05ac1a90b420a740e8840b01fe3a4ca66817f0642039c3f183f1016a04063a382d5096d02d6914851d092a1ea405a84450ca609d2073d4cd1d2603fc2d0858b03521eb43a180a70a3a0614222954f09320dc2053c161088e147204fc37f05750266054843b09c6122a029c053013207446a040998afa014c04f8099188e475c64b409f80a602642be8c4723aa0fd4a168d128133014c0e78afc80a7073c0298579006601ec424882510f614f438383db0132027c2e881d11cee31fc5748c3101b209f406386bb021e043414a8d55097a01fc0fa8d352b862f3204fc03300f614f4383920d07b6210c2e8859f03a2) (q (ReplayFast.packedGroup 6 0x2bca04fc3b10071007600e80ff0b2a32ac04f829b086a302204fc01d01fe32ac0648c97013e32c41028cab098215ec2ca85a507ba23bc4a087b70e3a2114a7d814b2452150c645409f8afa007407f8cab0192325c04f95890a8a32ba064c205098216542bc80c90b49007607f810119e615f43488851108a1dac25e8d7b003a01866ca80610a7a0a6a080c7bf01ff03fc58b80df0a7a2bf42a1812115e503fe06f80110d5e14f457e86a10bbe052204fc2050b2a027c13c8c7e81df0fac22085cb062e4e04a8286d281d715ec26085bd0b4902f61d980bc80df164c1ee857b0f560fdc431844b1146229445586651efa20c442287290e42577c0db81e902a2053419680c10216041c415827f0d1a243443987110e62226c226822b0a4a01ba06fc29b0021035e2c785a12a22171a054c2030f4d027613e840080af076400882df00ae00440548433013902a600880d300ae178c0178104813b350407588ca80af004416f80d7013a02a41fc8056813b03fc008843301ae0fe41ea8595001a040c080809d0f5603bc04e85950afa081406f920d0b4a12ec640409d87f21dbcaef8d65145e055404e8cd4820303fc00882f70ff503fe00882f70866034c06b83f90afa1fbc9c6868307960a4c07f84bb0cca360207fc3f90afa19946bc85431b4103be19588630a262292076c205192e483465840df91de21148e6820501be055464a40df91de21148e688ed23b2472c4a083f907aa16542be80e123da141c11340d7839e2d940e7801105be035c08680de81af004416f81cf01ae06645cc85b92719037e06f8097007103ae29e803881c30f6c47788ad11ed015e1ea84152bbe228c0a5805681bf073c5a640d788660042068c4fb10b5005e26785c08027004c00b40198b42006204fc3f90249027629080de812306a4154407b840a318a006c28f001900e6191803880f3051c3794065819e0a12002c3230009017e2bf8380802f005c19d404f8b3a019200cc1a9054500563d6844e8023004400a8019001a30ec2658090806b0d7421d84b90b4a23bc422894100f1004600c800d0f5a065c6278035002200643d681972bee5404ac48015013e15f4006803301d623bc4228c191876007609d8442802b150c22c802f003200340cb8c4e801b027c0278019003a0044006950109c20d741bb823d0a8a36ea006c019013e00542be804f003a16540088033001a1fbc2ef80bf0d065804421884923b221ec02f84350d221da46db854519c60b8c14c8be880bf02d4581404f8032007400a8595002215f402796130e3a017cb018949114211bc2d2405f8022013c00c9589002a017ca09884323b21a441748cb080f3159c2f6404f8032005400e80112b12027c0908595022e2c5a00ec01d002a0044027941310864764348807905d2322a03cc595086a35ea027c09f15e6007600a809f009e007400a809f002201e417d8011003a1ecc04f8015003200cc03c87db0a8608f42ca878d064e4f9c5688aa70aa62b7203cc59511621e34588401d802a16543c6809f162e034400e405f813e00640089589162d007600e8015013e013e2a785950f1a2c5200ec0150b2a1e3400c80112b1200542be8595013e2c3c1e381d70b49005600a801105f6005404f804f00f201ec01a857d003a017c46f894923a2504c54d405f80f200d45cc401d80f200d45cb80350022006400a809f009e00cc193801d0fb6584c331869d0e3a47b44a491d128262a3406b82570c6202741748242803b1bb45ca8b2500be1f6c3318fdd0d3a035c00e82e926fd01ee00c803500661ad45a5404f806a2dc404f8015009e01e600895010029013e00c854306ee08f200ac035172600d404f8015009e03fcafa4015813e00d45b88b9300f6005403c941311622a6200ac84d1296005203dc011006a00645b895890a9e2e5a03cc55907cd006600c8c47003201ec03c920d18bd01ee06880618022076400c80610b2a2adc2bc803318b201ec260882880f300cc60c4061806a2cdc00cc0610032004401980e102025404a09884d129633846cc92051b35018600c809f002200d4019812f115e01842ca80ef2826504442184bd23b21a446cd94550e3a584c1748c8080c315f45a18b7b01da504ca2a88450e3a23bcb0980610b4a12f403c412f80225404080c01901c200d407680ef8b2a10d46ca40ed96ee018421a40e18032027c57e401981c203bc07680191e1625248e894128033006407081f081db00cc2a58cf681c303b40708019013e14f42b6823c81c3006407080ef020216549068117886a36e2080c595006610d467940ef8066027c00c88ae81c300cc01a809f003203845a680ed006a48340808b9081c32a649068a8e80330044a80801902e203bc07080ef006a03b400c86bb01b21b6cadc40ef813e215c00cc0ed013e00440778117025e03840a780190af25024421853d23b21a4464c414f81c2004417183e90fa200642bc80c72812212429e887b17d2190c3e440198fa20fa400c93830f921a5c3288212825f045c04f80ed006600440778579025e5024421853d23b2338c34880190bee1b34102412f822e165404f80ed086a03ba08bc09f01da03bc01a8b9301da040621a80ff8b221aec06c821481df00cc01a8a9b15a214f458185950af203242d284b906260c140558669091d03b62a480330902) (ReplayFast.packedGroup 6 0x363a0afc005189105760028b4682b700145ae4159800a2e220abc0051a9d05460028d4c829f0014608414d800a2b220a4c0051989051e0028cec827b0014558413b800a314a097c005166104b60028c2a824f001461f4125800a314208dc0051339045e0028ba8821b00145ce410b800a2c82082c005179104060028bf081ff00145f940f3800a31da076c005171503ae0028d5081c700146d640e1800a36ca06fc005161503360028c54819700146ba40c99d0214a478f40c1a8da06e205ac00503b6353a059c5890f9e16c2054c7af0f6203a2001c00322e6534204fc20324fd025e0028db31a3a33bc1c98d8e81230014653408f8b060f5c3d595b12bf2528c0b788a3114a1c84394868510fe07a442294fb029a054419688970166032c40a873110e21c4407186b7057d0156002805480f3050c9a8406f800a36c2032c00519dd01861fc858307aa56c408d821880b310ec90987bd0a2d015e02b8b430e462d2a02bc7250735014e0298f0322d61e3c8e040538e3a1e1c781879522d900e60028d4d082234e201ac0051822314c31b8c3e806700146a68cc50e4e34e200cc01917ca1c945da40198e461c9c5de40178fd62e5200ac57f23c900462cd8574801b00140d04009800a0892003c5970dad0016002800d00660b8400680390b2600cc02b8009000a0b742d180190f6615ec3f1800707ae00d400883f508961514030868b1b6d004600c85a3001a00cc00282dd0f661f8c00380350af60a0c02b80090022102c00b80390b260fac69084c10b4a23dc40282db082e2f1c1c88d250a0a005201ac00d0066015c00480390a7a151457e868b1629001e00c857b001a00cc002828300ae004420580390b260b741f58ae91aaa130404785a50d0623bc22488451b9e02fc158800728d203cc03281851d25006601c859300ae15f400c83d500a60fd401a800d0066001416e85a30741014e0068033000a0a0c02b80090022102c00b82dd0b460e846934035962e112c6dc4019801a00cc00282dd0b460e846ad401787d608bc96781870dce04f4a754011801a015c019800505ba186a006c057001a00141708010801b005c01c8593001a00145688cf31996072c3098b4d07ea50b465e400d80ae004400282dd001a006401c85430b2600140088053006a34d407582e11af500d62c5857d0072164c01a4053801a006401c853d0b2600440028d4101d60b84030400d803215f401c85430b2600344578af30b1600d200cc57d0072150c29e8593002201bc0068d9b1b022c5c21d80ff1b7213042d288ef11ee211440284432c1202fc0a5922900a61d1c39b869b101a00642d187e301520162037c017000a004417080390a8a164c0068d591b6e2c540758dba801b003400bc00505ba0042006c0570072005c2a2853d001a14f42a28593002e15f4002801100de0b8404f809100f2025c2c68743299a146a04bc593076200546a08d9507ea09e2037c57d1a4a356458a83f504f20b846db400d8afa0014037801105c21a841d8800d1a81005e06f80170a7a025c0028011285a027e3508b7c812f151400b8005285a2e5a00bc005002200e429e80970396005c57e4097800a005c6a0406f9ab2072c58a40599ab62084693401985ba001200bc2e10031005629e8d12801b0fe42c983d104f204b46904005801a005400285a10352005c008400d807200343b6403980ae037a00ac00d19560034002857d0b4205f40d4801100ae0a6c0048ac10b2613042d288ef108a110c05f8015196203ac38c400f893e177c223800e8033168c2134017899e1a9c00b85df0c6654ac007c02f0031003600281d100ae004414d800d000a05f4007803907ee01bc02b80110536164c2bd87b3064622bc07080cc8073003c02b8011053614f40048d4100721a9c2ef95fa807300140be805700220a6c29e8d410b162884574859307ba15ec3d58d550982169412388ef0d0a21142f68dcf29f613b437284f7018a03040a68875088e227424980590ead003e002817d0022015c14d859300720fdc1e8809f0a1e22944228543012e36042be95e3001e110a04bc40d000a168c04b409f87a20fdc14d859300120c8c2be83b10a1e09e4452884500c256dc1ba85088073001401c81d1002200142d18d5b012f54cc9038423102100e601c805700221b3c14d403983a2001602b809700220a6c01c8005153603245be809f05ea2d9204fc199116e20c4aef871d097a052c9148b70812f004414d8039000a2e641ba809680730014076803900220bd405a403981da004414d809f00720014348854310a200440a18d8101ff1a9c2ef40ed80720014008829b0d4e177c2a18af2816b072c63f409f802200e4002829b0c92064c05a81cb024d00e601c80ed013e0014064869110a221140e594131a820bd462340c98a7a037a04fc039013e22ba01cc0050b460076a8081de800b00145c980df0b2600e400e84c1000a03245a680330a062e642be85a511de25048f6871d24f6055a064c0050b2600e400e84c10afa16944778845128258240a580c9173247b438e922902ad0326002803900221a8404bc545172d00e606f8005012d007654d8005803a001401c80c901fe1a444288845128214f42a180331b2a35ec0b18503087655442b38db881ff2c44064c01d000a1efc04f8163007215142a18b1524f2))) (q (ReplayFast.packedGroup 6 0x9d487042a18a52149c85f429b88b219020bec45902f905ee22c817a8533116422a403388ea00ca14bc473006502260448032810f021c01942958a9a00ca149c4bf00650a2e23d8032850b151c01942838a7e00ca140c469006509fe233803284f71184019427988ba00ca13ac45b006509be23f803284d711e401941918c7e00ca007c58b001d03462048190804b00940684115822a09aa05ac0b515cd09b629787d483ab18040ea417982f257820ffc1ff048d09a62c185ec84cb02a41cc426188da00ca12fc303043a0c2211ec5b700864f3c11e425b827e037a018d1b3216214dc2958043006208f212bc6290e5d093627e82d481f303e42488032848f008c08b417982f2162408b42418042037a050c48f014200ca11fc2a1006503be0108116818321e442280c0819703fc0fa8064806700cc11f8d348067032c0ed80ef1916032c01983b51b0100ce57980ef19160904065803316e20f54ad686d7114a156442288792b3623fc3418af301de322c3578c3b07a6031c9a54215882a228c3d581e90b0610c4452884523b20854a59421984422c42077c24d1b021eb412081971ace091c579821907f2241c077424d84320fe407780cb0b06475412d42198196074c5b840ef98760934065824116e203bc66b825707de56b4a9986af114a16bc42283371ace18cc10c425799ae0fe412080cb1b02120433b850d1afe229441088dd1a1903be1268b7107f2032c1208283005e4efc0778d0d04ae36040ff862f1afe359c1c385812a661abc1ca95f90b5e112498994d484b7076c579425786b6032a128c205023908662c3849f083e0862126c1d30195091e0ed80ca8483032c0e9823f1a6a35bc0658b710b2e0f548ef80d9023908fe0ee80ca8473159483942339ed214ac7b3415580ca05540b042318f661b44254801c845f008c0c081b9043a0bf4079818501c6073c110818283fb07f40ec85d483fb07f417a813e83fb076406f41c98b1e132c02c40678fa607f200bc067002e21741fc8d99066e21144529582802f005c033c1dd00cd005e03381c903a6005a0e4ccf519ba15fc42e83d700ce0fe420a8665114a1a0c42288ff036d035e1eb83e1025900ae1ed83d50291007607081c901c600740d481030846168406b9511281a1bc4015422d81220654066401d8392040c071801d01c108ae4228ea2801b00340a3422989c202aca94420183a203b20e4c0e10046037a0cac3d1032906460c88803005906560638328831300cc0ef4175801208a200cc01902ea2fda0bcc589004505d63d9801917c61cac5dd40118b0e00420b8c3f510420dfc18795f91146156c44b414d8066010a027c0eb07ee024201cc7ab01c100d603d833702cd00ce0e9814d006606940e8804f006a08940a6803301ea06242cf91a902ea06541e78038829b0894032814d1c5e0fcc11281d1009e073c08d8809035201bc11686770d7e03820a6ce2f077e54740e8804f044a167c0d4845102e900ce0c48033034d00d6404809107ee0f5411281d1009e073c08d81790312167c20988a5108a00d40a6833702e100d61fb83d50826229442281bd2352133c01a80bf2bf2373c2bb8581093e1a8c0b2403587ee0f5420988a5006a54640f84035aa32133c25186a7006900ce0e480fb01ea07440278225040200cc1158174806707440278225039e046c07a80fb040203644048189045603cc0a4803302d6389c19b884310fe0e92116c3d50122019438581608457052c07a80fb0402202404894bf02c108960e7811682e310140b84175829205d40b5838302a105e60278189007657c429b84f9102e5474905876481af108c06b404f839e20240e8804f02f20c22041c6a9010505e60d48189044a07440e9804f038e1afc3d681cf1012167c0bc858f267e14e4115822d0146069c026825f0d5e0c1a116c189044a07440e9804f038e06a435f8809039e00243d6859f0b1e14e403e81a701362274183422b807608641d7823082f302ac3348348809f4f9c0bc804e845305240b5920d02ad013e0e9822500120744027809701d5089e0e780de844b073c0e980de83db0f540f640a1814211ec23c84611f710286050847f08d2466a10ec1db004108668f491eb29bd000e00187a8842b165c130421389be02ca09ec13b004604f2108c7d30c0906e6048842105d206e2107c27b07560d8a106c3e929bd082648f9466840b13342c395091b95015e02b801683f715bc2b981ad0c1e14ca0fcc421027d07de17a80ea83e70d3405f955483e321141ea80c724660ca40a341ed87ee52f20f3cbc10259046e075811700de0e3403241178012037a069c17507120542010c1cf023e04c417982df05ee0bbc06984d10046040c14784b124a612cc2c890d31cfe1f8c2ed852d054e096c01081050216046c080832b022d078608683910249075e20e94fa83ab12140259312800b00149f541cb800a1c5a011c0050045071e00282aa80cf00140334135800a04d20e1c00508c506f60028638806f001401b41b9800a38d209fc005027d06be00291f28343001441b419d800a34620cdc00518d9064e00289b2830b00146024183800a2cea0c0c005194905fe0028dae82fb00142a8417b800a155a0bac00519f505ce0028d1c82e3001457a416f800a2dd20b5c0051a71059e0028c8e82cb00146c64161800a) (q (ReplayFast.packedGroup 6 0x1a8414e84f7014e0334041821b039a031c20594cd02d205c428e820f088a0b52047c2ed00f5022632c86f50dd20a34132407b806e133401dc18f00f653a401b818f00f600ec920407b806e063c044823900f644ec3b9895329b2008408f407b80f6022427d802d006e1bac05b811c8113063caf8407b831e101201bc00501be00dc0c44023851609ec1308faa803300643e9807b0045015e2839226802f005c02b407fa2ae07548a440238fc2008c0ef407d8ce60264907406187f21bfa001c3d5000601841b98ad080c30f5406f81d31536018455b83eb274e2294ad5406181be074c54d822110462c42001c58307ae037c20994a300c2229438e872b12822b449d381d300060fac54d87d904322ada030c0df15fa16142c183d70826528c452871d128214341348b030ad601f414781d31536000c2cb87d900c2023c588407d81be2adc48188271621013e55b80df15ba0e1c1fa87ad0e12229444388a310fe013c568862f277e2bf42c095f9017e490414a85f70db610fc35980d904464a74560404f8672065c57e403985aa254a007c1d1039e003c08d80df037a01f4075806f022e105c03288a5115210c443780e10d4600e404188db05ce03fc06580888073073c075807d001e01bc08b806508620c54070400f83a200e403f8231001e07da01cd42d039e045c01580df00fe08c401c8091009e031c0664091a85a073c06f811700fe08c409d8157030207c409b404f9b9e2114452884910f6160c027806501d60244066840f064a027203fd42d00fa15740e780df038e096c408858d00fe03ac08b802b009e10544528083845a019203fc61107de1f2c34c86ab013e080caa2407d81e6025c204807b01c6073c06f818703a2045c0de942d2a3a03d407d80d904b6049c03f85a10fc61eb418f81a701a2043c05f808300fa129a068c187034e168425c829301a2488403ec03b00f9034607d80f5285a090c93f80d10f3e122203fc07f02220a4c05583cf063a0392093c04f00562094454841501d503ce0e8807b039e4b6c12d409780f6073c12d942d03a2037ca8e81bd0b92174c04f8237275901ee113810303a200d606f86d1003a1ecc0ba86d1006a00743d98117012d00d60ef807b006a03cc0a6403583be045c06f802b286e01ec032811b009e103c4528845006a0cdc0ca81430846049a03dd437022e037c11881430b0204f40a4807b23ae003c0a7414382ca05ac0b3858323ae003c093413da86e013c08b802b066e2114452841501be08c40ba41358ab21604af98b7c8043008404c933c82670f441ee81568263490c14d40cb81960332097c58709490266098865b025e133404c413184ee1804097866101d904be09785af0bfa18049aa812f8bfa17fc32d865f0fba08343f2403380663eb4140917e806700cc13a8fb681df1e7c050400583b60012076c0ed231e0a2c7da40ed84c200cc7e540218dd219ca007c021044a073c06f81c7099e1a9ca8e800f0269008612080ef004206bc0e380e107aa10540eb88a502860552010c1af07aa03b40ae920d00422df406f8079038d04962188124825b052c2734037806e07e2082c0a10b5e04141408fc304de46aa044c0890322098a095c4cd12a614dc3118dc681cf1444ace40a581ce14ac29390a8804b029401283ce823f01c4050410d8446004412684568217042c80882972031042e13a827f202504167e6827f1f8504060808fef04ea3faa080c27f052e3fa2079c1510a8205aa078c1e702a1026609f809881af21b447040d3908205ea061c6d9038502d630b87910169030611c8132817b1e5c30b80b582f64da414c409989a2037a018c2a1006101562758066806f0bfc01b81dd01bd00de0ee800c802754c436a400d801a004c0dc805507ba00dc17a80cc80ab0bec07f82f5002607d40664037818e54d4a1c923280270bfc08b8064801b540417f800d05ea540409d83d905f604040fa81b9018e54d443e91d110ee4764b0085592be60802002c00500460382002c21d006e038c17f80d709d20bac17e801300aa026407981cf030a15fc0c1800503ae199420a814b114a211405a82912b35026601b80e305fe087404c814b01d6035c1fb9482813300dc07182ff01d6087402a80130afe00dc07182fd09d20bfc06b809904fa0bac02780b58cca10547be8683114a1c740f980c0813308740664037806e07640754037806e004c2bf821d07ee47940664037802615fc10e81b9006e073c097868902b606bc3324037843a0f8c009857f00aa00dc1fc95ab0cca47947be88a50d06061438e884505ca075cacd814b017e1344a6384a2806f06e407540138046087400982fd05f2038c0e7816f0046038400982f901d6004c17e80e3039e0b94002821d05f208bc38681cf0206064c096813d025e19d42cb83cb02bd004e0b08131054e004c01b82ff00461f82009c2a7006e13a417f8055043a058c04c80d3062e030c0d380130256047c0c5954d017a00b204cd1691f5204ac2f1828a806f087402a82a90372097c04c802301c6073c08287e7020619cc01b916f01a60c5ca82810b016a04b43448209097206cc078838b0965042e1c881e102fe08840ac4105821a040408282210215034e0ce80d302090aa615981d904bd05be0b58165024e08840b742a780aa0874a64816081a7067406942a3a1ce) (ReplayFast.packedGroup 6 0x203c02a83cf004e57c427c85730ae214dc20281a500da442c8288123099253941b790d127ce0a243f9834d22ba1e44283833519b901b60d1808500aa120c012880f079e009caf885730aca14dc036863101f610f4132932f051901b62419089221a444403580c280ab009c04281a3011210140ea807b0992442c13f910e804f068c042840503aa009c04d805504f609fc09b916e80ab026c013862500da07940d1800501120214af88565080a07544078537034a03ac2908483079e0a6401288bf00aa028c84c40558a4218940368299118648d40bd848303aa02d43c2806d087a0024067805522e2030c8db405580aa48c2051c0af03aa415409c86f7007e129405b90d48137009c312806d0346001404480852be2159420281d5101e0694075852100d2120c1e78299004a230c4638351246a21b40bd87850f2a1e5c04d83590fda4c9c12583572071026e24195f10aca10140ea85372176182404d4069810a0014044804b00c9009e04280050112012c0138065a9160472013c027010a068c044840503aa203c0d2852109060f3c0128069215642b43cb861904a617a4032817a80d302bc24181e52be2159420281d50a4201a41ac80a320ce04e4993883b0dee00fc25290e7016f033c77d40a38f2e4d8c06b817a804f068c0028089010a57c42b2880f0a6e1014025842f034a03ac2909051212e01fc30c802709060f3c01280c122aa45642f486d9011e4574304879b0137129491880cf00ab0154185408f8a0e1e44098817c804f470c8f590d122ba093c013406782724b0414c403b80ce09ac01d406780ce09ec130918080cf019c8c4408581be0212045c08b04ea0a5c833408ba0c209fc82f408981be026c05181a3004a57c4407836d005a02dc08e4085804a045a041c27f229101f68c3827f2321019e13a919a807709fc14b917e8073020caab808300764efc20f802501f6019c01c8629010a54bc03e94f9042e05e4044403981ca001401280fb0a6213e4261803900ee03fa044c0ab031a0224245406780ce020c01d841f0116023c314825d0ce209cc1a6408f81f614c40a386e912a5022e03393bf004a03ec32782170152068c0c6848b011214c42b9814709f2039c37480e90bf21a02044c0fb0a5e09741a6812b24e9020e01d80fb033e14dc31482168077107c01280fb01ca00ec0c7874d062e57c4060853709da15942b9800501060694245842f0c020994252808f06ce1f7c75f81790e3a02fc0a580b90d021acc36d80d90112022c6a08c9706aa04d40f6408b8b02022c285408995362ba41ea87bb0361020e3a6818f277e03ecaab94532ade0f3c044866c8027033435486af0f5a0274072800502ae15cc27c92c3024a07bc16a852d0a6e020c00940cd81f602740668079029e0ada095c09d005306b42ba400d80520032012c079029e03ec0ab84f902b217dc36d824502aa068c01280f7025505660ab84f9020601e403d81250042482ca7980a082af027400280fb0c9a055c01785e10ae9055e326809d00f2001407d85f7254e57c412285e10c5a063c143826482ab123c157834e80f3039407d80b302ae2e6407d80b302ae03ac6ad83d5029e36e40aa80e52b5a107c4528d9b108a1604284815b00f1055e0ab815501d61a0c0ac8dbf28ce30c44a491d101d6107c29d815b8e361ab440581a3024a189c050415987f207aa0abc15501f602cc0a780e501d61a0c5c98b650b0601bc33283f302ee06640c787fd063e08ec356415581f602cc07280eb000a1a0c0a8cb1707c6519c4a5880515d256ac54d414f81f61bec082412f800a0c2a004c12f00110306060800880ab0154004403180620022009c013001104360868008825704ac004414d842200220a4c2510011051e11c800880cf019c0044143a48e0022008c011001104fe1028008827b117c004413b84260022059c0b3001104de36080088267206c0044127895a0022092c4570011047608e8008823f204c004411b8aaa002208bd355001104467548008820b3a9c00441039b8e002207fcdcb001103ee2cc800881eb166c00440f38b0a0022078c7d9001103ae0ee800881cb074c00440e389b60022070c4d90011037e266800881a31f3c00440cd8b620022065c5af0011029e2d68008813f1624004409d8b0e002204cc009099a161c3548766812f0024266859b09620b4c22b409190aa0022041c1a3091d01e6004806f2b560fe445291d510aa317a037cb3723922e62032d24329c100de2698008806b123411f402b8bde002200ed2410011003e0828008801b19cc04c866a8013002400280de801300ac0068009006e052401a802b0da2007400782f101e100de0078103006a046c01586d1003a105c452884505e201ba007c0eb24a2019401586d1001e0074170819b006d01be9198125029d0196081802b0f260c0201ac0eb006a06bc00781a0806b00ac11880e1005608c40328133006a03aa032c0eb001200ac1188147006f0f5c0158035820601e401a402b80ca01bc032813f0fba00ac0fe8103006e107c2db82850996177c0e487ef0f7a4b0c01e9228806f04fc08180370b6e15040b04065805604fc3e881fd01c603848e480cc805703ac09f840d0fc604fc9da85a1048e1034015800f0342105445288451146222c3f281a90f5a163c2ba817300ca072c19b81611022)))) (q (q (ReplayFast.packedGroup 6 0x15454d8061008a2a9c06f809d00820fac3b082071e4201a438e814b28ba2c5c0598541162901860028b030b2e25a40388ab707a654e403094b3114a05b4422806d292e0acc23e4073808e2b42038c00501d62ba2001c00500062c5a036c007000a1462035c00501ca00942db811d01b252cc54d406981ea1d841a34067821a047202cc0f300b100e6075803880cb00dc65a404b800e012a02fc0df094900860d5802080bb001c12f405b813e035202ac00500aa0fe45744055800a2a6a024c6af0bbd01060028afd115e150409e8b14807717940d34023824a037c07a84b1013a028401195d7094a0b4c2964035824a037c07a84b1013a028401186270c0200d40748245094900d602884a08057027401540218f5e13f40084009806a00240d2805b011600ec07580e300860a0c01082750a5242940d18034804300d407080e323020104151832f0092217c41a90fb03460082024c32f15da08d4124828f025d01068c08041006a099c0948271009244948d1812f2b4a4aec0f285f3054a042c039810101620154010405b80760a5c065807c80971084097404580b6049408e810301be0274124805d094a39fc00e804501421064313843f0152043429640458206001406f809d0492016c02e84a5004a16dc00e8e7f01d6001c08e804500e226640d1804b00be043412f405f8282032202ec0df023a017400c8023055a045202ec0df01ca001408e805d014201c404b928c80bb001408e94af00a20394003812501ea180431382570cde02a43338011021a176c687807709fd016e08e80df013a09240d5805b0d06129400c80510446001c075825e808b092408e82d70249008e2458022804f56b45c94017818e3172003c067004e001c022801701d605346ad4045802e03ac26a804506ba014e2a08d40804f001c0758d58800f005c0a6806507f20114013801709aa1b441ea80071b760d740294007808a019402f8045004e001ca5980d900b9017e1fc805f04290196072801709aa0f540328b27172e2e641c88417114a2504813835d16f90196022802701ca0bc41738b99167a512459b405d81ea0172029c3d5082a228c8ec92b102da52cc2cb805309de08546cc405daaba32c2029c3d5082a22944a08845100a228c3d585831efa48cc6e7946703d215842f880c501ba19ec48a868c808b0194019c0eb006300140214027800a009c03380170452017458a402781d62ba40138017013a039426a8a9b154e0fe408f8b1506ba0e44ac88afc804f2c5c0a6801781c2005a010d0ab052e428200bc017013a281437d8102802f00840028017028601c40344017800a0194013803b013a127411e80e50042011403391eb2626470c2e685c90ef2068c0d28031069a014c0938016804f009c002849d0065009e033802104ee009c991811680d351cc07a86c480430284033810300420492033c0f10205019603280670002107c03480512b8a003a034c0e1004a027450240678002038403280ed014e038409980010e0203e2032c0fb00ca0bb408240658002570202ec54115f9015e075809d023e001402b800101ca010c03280f5023a02cc06c8b931b7201746aa406581ca001414980f5023a02cc06c806395362c5c574805d87f222f48ec811a80af068c00080050086029402b862d0249015e0028043014a0274002804b01ea047409280b300e251cca45802f01ca15d438a878300ae1ab4908405780e202742528149019e1794946405580c604e420d8438807f571402880fe8033027406f849e801300640044033805e008c0728045013a047424f8071251a17f4a39810c8047008c01940278c4e049200cc01904ea453200cc279010500268ab8297229100060448085034610140348483101e0f3c01280090002015401395f109f215cc2b881d50a6e06942908019099253941b7835327ce0a243f9834d007e439c81a90eb0f2e015a01fc03f20ce469c197806c807f1e5c0e2825920d60cc45dd4019a24a41148628797200a49640bd40099df6033c0044001810a0014044804b00ca14840d281a3010a022420281d5004e0154000803f003257c427c880f0a6e03ac24183cf004a0304057805d2262423c03385b30b76187489a920b251e1e1489b817b0666141c0464067827201ac0338f19117e230c91a817b02fa0e1c1c4898f02a61bda02ec7970c2e05ec46c88d12042242414c806b211a424436c85e9053500fe815904700d602f413f40198002015401381a301120214af884f90aca10140ea880f034a03ac290807b0ffa0e3c24183cf004a0304057805d2702548c3e5803f0fbe411c817904904b2006202ecefb019e129201fc38f06a64e04a91803f0c2e07140339078800301540d1800501120214af884f90ae615c429b840503aa203c02581a50a42048c03a84c929ca0dbc05693a9005a0d4c9f38289004a02bc3f9834d00fe1e5c30b817b11b2408414c800100d601740e28081210a420c36c85eb011d0176814805d205901fe290803f20e240e43ca833119ed00fe01f908121fa01ac09c879501a500fe197803f217601b63ca850719b900fe0358139007d019e035806680ab068c0448085101e01541e780af004e57c42b9840503aa14dc21781a50a4201b403f910f20aa426409184c9027201ac86a8353007f4c9c0f1803f0fad01b60d18089010a) (q (ReplayFast.packedGroup 5 0x1a0c0128029006252cc95880d90082013c0b481110d661b7431a8035002a046407c8011093a1af411940358d5e009a005c3d50025000e00983d5003e01ac01180132b5622a44008825013a00a402f80bf0086036408886b30dc2037c025806900a2229442288a323b201141fc8003051e06dc0d885590ab607040f4800b10b202ec4324029ab5622a440080df081a1a0c01286df00621acca5980d90221000e0118013003e56ac45288a9104a211445183f90012000c8ec806b036e06c402585590a45008e0048b96802f1eb401340098026103406f810300121e7c3d0801700f214dc0cf94d3004619a4189805c804700fc00c40178026007c06f810300121e7c00b840d0062029400980df020600243d081a3033e00a4011810300121e840d1819f230613dc27a80352b2a0472014c40d0cba194491480a90051005e2068016805300a421f8125023a565402c801100ce051402a84fe805319a400e80630031005e0358669002d002606f8029001e000402b80088053037c2478013081a02ac00bc09700b9003607a80288007005c0014007800e0032036c06f000501ae149800280d3021c0014005800a04fa032c0050b6d018e002809280c33a5c0014059800a51ca02ac0070bb5014606d8002809f041c001404b8226000a021c10f000501060848002805f001c0028306804f001c3ef401f8026007c06f80f5016600bc0038091114a009a017c0071b7100b60038b92803f001c6db401381d6004c0038d54802703ac6ac80f50026037c059401396ca356c00191c9003e000402280df0206107c00980ff003201446ac8c31179a232c067829f005a03bc89d401f800a000c8e480430b2e011408d91d92be648da00ac0ab0095000e00f8005002a177c001841f16060a1458a401f8206005402080d1003e0014081804101a21a0c038840d005e06a40a8402f81ea0014038840d005e040c02080d101be005404e83bd08ee2c0c96180d901ca018a020c007000a01c420681030fbe1abc55b83d301be01aa01ec10301be1fbc2ef843b009201643de851d007a4b0a00fc01f000a011400a81211549000e00a802f032e001408180d100e2103458180e500aa2a6c58b80030122176456e401f8156019200ac0e5000e001457e804100e210345888055003e2adc00a8b1700c22c54a9c804f114a01b40c78845008a0cdc0398aa680c303d4002807103fe04ec568807b066e08ac56e401f808201843d6813d240e1abc07a8001013a037c00c80ff0a72014425580cf0db60d240168039003e5652030c00500e22c5c0228091154e229443182db1581010607a800515fa01c42068b0301ca) (ReplayFast.packedGroup 3 0x540178103002600143de8697069200f408e8037004a00cc2cb804501b203f407b800b055e0084111843f296200740268017007605a40df885123b2211445195ad0a75005e0dd9492800b001408e4013801203ac01381028023040c0758003013a004400986af240e006402f84ab083e0a1403240138012009a008c009004e00243578019087e012404c920701be047406c8011000207ec1a4803900b50046032847100a6000a005c621179900263c2800381ca008c009809d0012000c00595ab114a211400885df00be02fca4b8d988023008c009801f001656ac454880111464764001840d0012040c00b80df07f2))) (q (ReplayFast.packedGroup 2 0x2c9c20b8771071a2d3418b8255008e54140048b7d04da001c426894b1bb62e6404f87ad07da00341054009800200b40b1809509ce01b2003c0010b0201840da812d166d001600480eb0002000c142802b004e00f42a08b7c8003001400180eb00020a1401840018012037c0038001001d001600880eb0206) (q (ReplayFast.packedGroup 1 0x2c5be8007292d002e000821f0c5e2e62004c001000600145c288a5108a0cdc20f8b7c800f02fc06f802501fd000e1b280030002006c1ce81770332) (ReplayFast.packedGroup 0 0xe5000603ac0008b648007000400188a5108a00145c28009169a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39484 : (runProg 6 (evenMask 217) (s39484,get4 s39484 0) p39484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h80 h88 h92 h99 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z7087,(R u1 Z3 1)⟩,⟨Z906,Z4488,Z906,Z906⟩,⟨(R u93 Z1580 93),Z5424,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6048,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z147,Z3538,Z7314,Z147⟩,⟨Z1065,(R (R Z4726 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1856,Z5544,Z1856,Z1856⟩,⟨(R Z2731 u101 101),Z6272,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z347,Z3793,Z7559,Z347⟩,⟨(R u88 Z1248 88),Z4892,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2136,(R (R Z5662 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u88 Z2884 88),Z6540,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4250 u63 63) u127 127),(R Z7735 u99 99),(R u76 Z541 76)⟩,⟨Z1415,Z5300,Z1415,Z1415⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5788 u63 63) u127 127),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3050 u127 127),(R Z6770 u99 99),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7143 u99 99),(R u65 Z26 65)⟩,⟨Z943,(R (R Z4549 u63 63) u127 127),Z943,Z943⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5452,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2589 49),Z6102,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z3613,(R Z7353 u99 99),Z180⟩,⟨(R u88 Z1124 88),Z4794,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5577,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2773,Z6372,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z388 80),Z3829,(R Z7596 u64 64),(R u80 Z388 80)⟩,⟨Z1304,Z5203,Z1304,Z1304⟩,⟨Z2189,(R (R Z5704 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2953,(R Z6582 u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4310 u63 63) u127 127),(R (R Z7775 u64 64) u99 99),(R u76 Z593 76)⟩,⟨(R u29 Z1470 29),Z5325,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5858,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3089,(R (R Z6830 u92 92) u99 99),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R Z7216 u92 92),(R u1 Z44 1)⟩,⟨Z984,Z4652,Z984,Z984⟩,⟨Z1753,Z5490,Z1753,Z1753⟩,⟨Z2649,(R Z6168 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u14 Z249 14),Z3645,(R Z7490 u92 92),(R u14 Z249 14)⟩,⟨(R Z1172 u24 24),(R (R Z4825 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2050,Z5601,Z2050,Z2050⟩,⟨(R u103 Z2816 103),(R Z6416 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7628,(R u65 Z441 65)⟩,⟨Z1350,Z5237,Z1350,Z1350⟩,⟨(R u44 Z2245 44),(R (R Z5737 u63 63) u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2983,Z6658,Z2983,Z2983⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4366 u63 63) u127 127),Z7840,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5358,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2499 49),Z5962,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3200,(R Z6854 u99 99),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7251,(R u1 Z92 1)⟩,⟨(R Z1011 u24 24),Z4685,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 Z1823 44),Z5511,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2670,Z6218,Z2670,Z2670⟩⟩,⟨⟨Z314,Z3732,Z7525,Z314⟩,⟨(R u88 Z1231 88),Z4852,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u102 Z2068 102),(R (R Z5637 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6502 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4032,(R (R (R Z7704 u64 64) u92 92) u99 99),(R u76 Z500 76)⟩,⟨Z1380,Z5265,Z1380,Z1380⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5770,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2999,(R Z6708 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z830,Z4422,Z830,Z830⟩,⟨(R u29 Z1509 29),Z5399,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3313 u127 127),Z6969,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3347,(R Z7106 u64 64),(R u1 Z10 1)⟩,⟨Z921,(R (R Z4511 u63 63) u127 127),Z921,Z921⟩,⟨(R u93 Z1591 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),(R Z6068 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z160,Z3566,(R Z7321 u92 92),Z160⟩,⟨(R u93 Z1082 93),(R (R Z4731 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5549,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2749,Z6284,Z2749,Z2749⟩⟩,⟨⟨Z360,Z3799,(R Z7578 u92 92),Z360⟩,⟨(R u88 Z1252 88),Z4896,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2156,Z5668,Z2156,Z2156⟩,⟨Z2893,Z6552,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z545 76),Z4258,Z7742,(R u76 Z545 76)⟩,⟨Z1422,Z5304,Z1422,Z1422⟩,⟨(R u109 Z2358 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3056,Z6798,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,Z7174,(R u65 Z30 65)⟩,⟨Z954,Z4561,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6120,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3617,(R Z7362 u99 99),(R u76 Z185 76)⟩,⟨(R u88 Z1135 88),Z4800,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2012 103),Z5581,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u102 Z2777 102),Z6386,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z392,Z3847,(R Z7601 u99 99),Z392⟩,⟨Z1315,Z5211,Z1315,Z1315⟩,⟨(R u44 Z2198 44),Z5710,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2964,(R Z6592 u99 99),Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,(R Z7785 u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),Z5335,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2471 80),(R (R Z5862 u63 63) u127 127),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z6838 u64 64) u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,Z7224,(R u65 Z64 65)⟩,⟨Z989,Z4662,Z989,Z989⟩,⟨(R u102 Z1757 102),Z5494,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2653,Z6180,Z2653,Z2653⟩⟩,⟨⟨(R u14 Z264 14),Z3661,Z7497,(R u14 Z264 14)⟩,⟨(R u88 Z1179 88),Z4833,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2056 u38 38),Z5606,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u103 Z2823 103),Z6430,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z455,Z3878,(R (R Z7688 u92 92) u99 99),Z455⟩,⟨(R Z1355 u92 92),Z5244,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2253 44),(R (R Z5742 u63 63) u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2987,(R Z6672 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z758 80),Z4396,(R Z7848 u64 64),(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),Z5368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z5976,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3208,Z6861,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R Z7261 u99 99),(R u1 Z102 1)⟩,⟨Z1019,Z4700,Z1019,Z1019⟩,⟨(R u44 Z1827 44),Z5522,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2674,(R Z6230 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R Z326 u39 39),Z3741,(R Z7535 u99 99),(R Z326 u39 39)⟩,⟨(R u88 Z1236 88),(R (R Z4858 u63 63) u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u102 Z2072 102),Z5643,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2871,(R Z6514 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z512,(R (R Z4045 u63 63) u127 127),(R (R Z7711 u64 64) u92 92),Z512⟩,⟨Z1401,Z5271,Z1401,Z1401⟩,⟨(R u109 Z2317 109),Z5775,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3024 u63 63),Z6729,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4444,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z5404,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z6016,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R Z6992 u99 99),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7128 u99 99),(R u1 Z18 1)⟩,⟨Z927,Z4526,Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z5438,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨(R Z165 u12 12),Z3582,Z7327,(R Z165 u12 12)⟩,⟨Z1105,Z4773,Z1105,Z1105⟩,⟨(R Z1870 u108 108),Z5568,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2762,Z6352,Z2762,Z2762⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3813,(R Z7583 u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1260 29),(R (R Z4900 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2179,Z5691,Z2179,Z2179⟩,⟨(R u113 Z2927 113),Z6564,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4270,(R Z7758 u64 64),Z550⟩,⟨Z1431,Z5308,Z1431,Z1431⟩,⟨Z2382,Z5847,Z2382,Z2382⟩,⟨(R u44 Z3066 44),(R Z6807 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R Z7204 u92 92),(R u1 Z36 1)⟩,⟨Z962,Z4576,Z962,Z962⟩,⟨(R Z1733 u38 38),(R (R Z5463 u63 63) u127 127),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2616 113),(R Z6136 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R Z7367 u99 99),(R u1 Z195 1)⟩,⟨Z1146,Z4808,Z1146,Z1146⟩,⟨(R u103 (R (R Z2025 u99 99) u101 101) 103),(R (R Z5586 u63 63) u127 127),(R u103 (R (R Z2025 u99 99) u101 101) 103),(R u103 (R (R Z2025 u99 99) u101 101) 103)⟩,⟨Z2782,(R Z6398 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3854,Z7606,(R u88 (R u80 Z396 80) 88)⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨(R (R Z2236 u99 99) u108 108),Z5714,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z2970,(R (R Z6600 u64 64) u99 99),Z2970,Z2970⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4344,(R Z7792 u99 99),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1485 93),Z5341,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u108 108),(R (R Z5867 u63 63) u127 127),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6845,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R (R Z7239 u92 92) u99 99),(R u65 Z68 65)⟩,⟨Z997,(R (R Z4669 u63 63) u127 127),Z997,Z997⟩,⟨(R Z1787 u39 39),Z5500,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2662,(R Z6192 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u102 Z286 102),Z3691,(R (R Z7513 u92 92) u99 99),(R u102 Z286 102)⟩,⟨(R u88 Z1183 88),(R (R Z4837 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5613,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2840,Z6442,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z476 14),Z4006,(R Z7695 u92 92),(R u14 Z476 14)⟩,⟨(R Z1359 u92 92),Z5252,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5746 u63 63) u127 127),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2991,Z6683,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4408,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1501 29),Z5376,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R Z5988 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3303,(R Z6877 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,Z7280,(R u65 Z115 65)⟩,⟨(R u88 Z1027 88),(R (R Z4707 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨Z2678,Z6240,Z2678,Z2678⟩⟩,⟨⟨(R u103 Z336 103),Z3761,Z7540,(R u103 Z336 103)⟩,⟨(R u88 Z1240 88),Z4866,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2096 45),Z5647,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u88 Z2875 88),(R Z6524 u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z530,Z4190,(R Z7724 u92 92),Z530⟩,⟨Z1406,(R (R Z5276 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z5779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3034,(R Z6753 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4458,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u78 78),Z5410,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2527 49),Z6024,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3321,(R (R Z7008 u64 64) u99 99),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R Z7139 u99 99),(R u65 Z22 65)⟩,⟨Z933,Z4538,Z933,Z933⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5442 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z6094,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3591,(R Z7347 u92 92),Z174⟩,⟨(R Z1118 u24 24),Z4782,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 Z1963 102),Z5573,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2769,Z6364,Z2769,Z2769⟩⟩,⟨⟨(R u88 Z382 88),Z3818,(R (R Z7587 u64 64) u92 92),(R u88 Z382 88)⟩,⟨(R u93 Z1286 93),Z5193,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z5699,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2939 113),(R Z6570 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,Z4289,(R Z7767 u64 64),Z556⟩,⟨(R Z1438 u12 12),(R (R Z5312 u63 63) u127 127),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2409 109),(R (R Z5851 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3074 u64 64),Z6815,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,Z7209,(R u1 Z40 1)⟩,⟨Z979,(R (R Z4587 u63 63) u127 127),Z979,Z979⟩,⟨(R Z1737 u38 38),Z5470,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z6150,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R Z7376 u64 64),(R u65 Z226 65)⟩,⟨Z1167,Z4813,Z1167,Z1167⟩,⟨Z2030,Z5595,Z2030,Z2030⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6408 u92 92),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R Z7622 u64 64),(R u1 Z408 1)⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨(R (R Z2240 u99 99) u108 108),Z5733,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2976,(R Z6626 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4357,(R Z7807 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1489 93),Z5348,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),(R (R Z5871 u63 63) u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3182 u64 64),(R Z6850 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7245 u92 92),Z88⟩,⟨Z1004,Z4676,Z1004,Z1004⟩,⟨Z1818,(R (R Z5505 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2666,Z6210,Z2666,Z2666⟩⟩,⟨⟨Z300,Z3725,(R Z7520 u92 92),Z300⟩,⟨Z1200,Z4846,Z1200,Z1200⟩,⟨(R u103 Z2064 103),Z5633,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2852,(R Z6494 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z488 76),Z4022,(R (R Z7700 u92 92) u99 99),(R u76 Z488 76)⟩,⟨Z1368,Z5261,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z5751 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2995,Z6694,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4416,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1505 29),Z5380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R Z5996 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3307,(R Z6916 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,Z7307,(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),(R (R Z4718 u63 63) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z1835 44),Z5538,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R Z6252 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3765,Z7544,Z343⟩,⟨(R u88 Z1244 88),Z4886,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 Z2121 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2879 88),(R (R Z6532 u64 64) u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z536 u12 12),Z4226,(R (R Z7729 u64 64) u92 92),(R Z536 u12 12)⟩,⟨(R Z1410 u92 92),Z5295,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2330 45),Z5784,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u127 127),Z6762,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z900,(R (R Z4468 u63 63) u127 127),Z900,Z900⟩,⟨(R u29 Z1556 29),(R (R Z5416 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z6030,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,(R Z7035 u64 64),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R Z7096 u92 92),(R u1 Z4 1)⟩,⟨Z907,Z4490,Z907,Z907⟩,⟨(R u93 Z1581 93),Z5425,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6050,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z148,Z3540,Z7315,Z148⟩,⟨(R u93 Z1070 93),(R (R Z4727 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5545,Z1857,Z1857⟩,⟨Z2734,Z6274,Z2734,Z2734⟩⟩,⟨⟨Z353,Z3794,(R Z7560 u64 64),Z353⟩,⟨(R u88 Z1249 88),(R (R Z4893 u63 63) u127 127),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u44 Z2150 44),Z5665,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u88 Z2885 88),Z6546,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4251 u63 63) u127 127),(R Z7737 u99 99),(R u76 Z542 76)⟩,⟨Z1417,Z5301,Z1417,Z1417⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5839,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3051 u127 127),Z6793,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3393,(R (R Z7144 u64 64) u99 99),(R u65 Z27 65)⟩,⟨Z944,(R (R Z4550 u63 63) u127 127),Z944,Z944⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5453 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6108,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3614,Z7354,(R u76 Z181 76)⟩,⟨(R u88 Z1132 88),Z4796,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5578,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u102 Z2774 102),Z6378,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u88 Z389 88),Z3830,(R Z7597 u99 99),(R u88 Z389 88)⟩,⟨Z1307,Z5205,Z1307,Z1307⟩,⟨(R u44 Z2191 44),Z5705,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2958,(R Z6584 u99 99),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4312 u63 63) u127 127),(R Z7782 u99 99),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1472 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R (R Z5859 u63 63) u127 127),Z2435,Z2435⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6831 u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,Z7217,(R u1 Z45 1)⟩,⟨Z985,Z4654,Z985,Z985⟩,⟨Z1754,Z5491,Z1754,Z1754⟩,⟨Z2650,Z6170,Z2650,Z2650⟩⟩,⟨⟨(R u14 Z255 14),Z3647,Z7491,(R u14 Z255 14)⟩,⟨(R Z1173 u24 24),Z4827,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5602,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2817,Z6420,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7630,(R u65 Z446 65)⟩,⟨Z1352,Z5240,Z1352,Z1352⟩,⟨(R u44 Z2247 44),Z5739,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2984,Z6660,Z2984,Z2984⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4368 u63 63) u127 127),Z7844,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),Z5359,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2501 49),Z5966,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3205,(R (R Z6855 u64 64) u99 99),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7255,(R u1 Z99 1)⟩,⟨(R Z1015 u24 24),(R (R Z4690 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨Z2671,Z6220,Z2671,Z2671⟩⟩,⟨⟨Z317,Z3733,(R Z7530 u64 64),Z317⟩,⟨(R u88 Z1232 88),Z4855,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u102 Z2069 102),Z5639,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6504 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4036,(R Z7706 u92 92),(R u76 Z501 76)⟩,⟨Z1381,Z5266,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z5771,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3020 u63 63),(R Z6710 u64 64),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5400,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2519 113),Z6010,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3314 u127 127),(R Z6970 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R (R Z7119 u92 92) u99 99),(R u1 Z11 1)⟩,⟨Z923,Z4514,Z923,Z923⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z6070,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3572,(R Z7323 u99 99),(R Z162 u12 12)⟩,⟨(R u93 Z1083 93),(R (R Z4732 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5550 u63 63) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2752,Z6288,Z2752,Z2752⟩⟩,⟨⟨Z366,Z3800,(R (R Z7579 u92 92) u99 99),Z366⟩,⟨(R u88 Z1253 88),(R (R Z4897 u63 63) u127 127),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2161,Z5669,Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z546 76),Z4262,Z7745,(R u76 Z546 76)⟩,⟨Z1424,Z5305,Z1424,Z1424⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5844,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u44 Z3060 44),Z6803,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3401,Z7175,(R u65 Z31 65)⟩,⟨Z955,Z4562,Z955,Z955⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6126 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3618,(R Z7364 u99 99),(R u76 Z187 76)⟩,⟨(R u88 Z1136 88),Z4802,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z2013 103),(R (R Z5583 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2778,Z6388,Z2778,Z2778⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3848,(R Z7602 u99 99),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨(R u44 Z2199 44),Z5711,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2965,(R Z6596 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R (R Z7786 u64 64) u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5338,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2476 80),Z5863,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6839 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z7225,(R u65 Z65 65)⟩,⟨Z991,Z4664,Z991,Z991⟩,⟨Z1762,Z5496,Z1762,Z1762⟩,⟨Z2654,Z6182,Z2654,Z2654⟩⟩,⟨⟨(R Z270 u38 38),Z3665,Z7498,(R Z270 u38 38)⟩,⟨(R u88 Z1180 88),Z4834,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5607 u63 63) u127 127),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u103 Z2829 103),Z6432,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,Z3879,(R Z7689 u92 92),Z459⟩,⟨(R Z1356 u92 92),Z5245,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2254 44),Z5743,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2988,Z6678,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z760 80),Z4402,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1498 93),Z5369,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z5978,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R Z6862 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R Z7262 u99 99),(R u1 Z103 1)⟩,⟨(R u88 Z1021 88),Z4702,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨Z2675,(R Z6231 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z329,Z3756,(R Z7536 u99 99),Z329⟩,⟨(R u88 Z1237 88),Z4861,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2073,Z5644,Z2073,Z2073⟩,⟨Z2872,(R Z6516 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z524,(R (R Z4046 u63 63) u127 127),(R Z7720 u92 92),Z524⟩,⟨Z1402,Z5273,Z1402,Z1402⟩,⟨(R u109 Z2318 109),Z5776,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,(R Z6730 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4448,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z6018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z6995,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7131,(R u65 Z19 65)⟩,⟨Z930,Z4528,Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),Z5439,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3585,(R Z7331 u64 64),(R Z166 u12 12)⟩,⟨Z1114,Z4774,Z1114,Z1114⟩,⟨(R (R Z1894 u38 38) u39 39),Z5569,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2763 102),(R Z6358 u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3814,(R Z7584 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),Z4901,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,(R (R Z5692 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R Z6566 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4274,Z7761,Z551⟩,⟨(R Z1434 u12 12),(R (R Z5309 u63 63) u127 127),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2383 45),Z5848,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3067,Z6808,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,Z7205,(R u1 Z37 1)⟩,⟨Z967,Z4581,Z967,Z967⟩,⟨(R Z1734 u38 38),Z5467,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2626 u99 99),Z6138,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7368 u99 99),(R u1 Z200 1)⟩,⟨Z1148,Z4810,Z1148,Z1148⟩,⟨(R u103 (R (R Z2026 u99 99) u101 101) 103),Z5588,(R u103 (R (R Z2026 u99 99) u101 101) 103),(R u103 (R (R Z2026 u99 99) u101 101) 103)⟩,⟨Z2787,(R Z6399 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z397 80),Z3855,(R Z7611 u64 64),(R u80 Z397 80)⟩,⟨Z1323,Z5219,Z1323,Z1323⟩,⟨(R (R Z2237 u99 99) u108 108),Z5715,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z2972,Z6608,Z2972,Z2972⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4349,(R Z7794 u99 99),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1486 93),Z5342,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z5868 u63 63) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,Z6846,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R Z7240 u92 92),(R u65 Z69 65)⟩,⟨Z998,(R (R Z4670 u63 63) u127 127),Z998,Z998⟩,⟨(R Z1788 u39 39),Z5501,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2663,Z6196,Z2663,Z2663⟩⟩,⟨⟨(R u102 Z289 102),Z3696,(R Z7514 u92 92),(R u102 Z289 102)⟩,⟨(R u88 Z1184 88),Z4839,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2061 103),Z5614,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2841,Z6444,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z477 14),Z4009,(R (R Z7696 u64 64) u92 92),(R u14 Z477 14)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5747,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2992,Z6684,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4409,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1502 29),Z5377,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z5990,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3304,Z6879,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z7285,(R u65 Z116 65)⟩,⟨(R u88 Z1028 88),(R (R Z4708 u63 63) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u44 Z1832 44),Z5535,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2679,Z6242,Z2679,Z2679⟩⟩,⟨⟨Z340,Z3762,Z7541,Z340⟩,⟨(R u88 Z1241 88),(R (R Z4867 u63 63) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 Z2110 109),(R (R Z5649 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2876 88),(R Z6526 u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z531,Z4194,(R Z7725 u92 92),Z531⟩,⟨(R Z1407 u92 92),Z5292,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),Z5780,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3035,Z6754,Z3035,Z3035⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨Z1553,(R (R Z5411 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z6026 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,(R Z7015 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7140 u99 99),(R u65 Z23 65)⟩,⟨Z934,Z4542,Z934,Z934⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5443,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2586 49),Z6096,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3593,(R Z7350 u92 92),(R u76 Z175 76)⟩,⟨(R Z1119 u24 24),(R (R Z4783 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1966 102),Z5574,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2770 102),(R Z6366 u99 99),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u80 Z384 80),Z3823,(R Z7588 u99 99),(R u80 Z384 80)⟩,⟨(R u93 Z1287 93),Z5196,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z5700,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2942,(R Z6572 u99 99),Z2942,Z2942⟩⟩,⟨⟨Z557,Z4292,(R Z7770 u99 99),Z557⟩,⟨(R Z1439 u12 12),Z5314,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5852 u63 63) u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3079,Z6816,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,Z7212,(R u1 Z41 1)⟩,⟨Z980,(R (R Z4588 u63 63) u127 127),Z980,Z980⟩,⟨(R u102 Z1749 102),(R (R Z5472 u63 63) u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2646,Z6154,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7385,(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),Z4816,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2047,Z5596,Z2047,Z2047⟩,⟨(R Z2809 u63 63),Z6410,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z429 u13 13),Z3866,Z7625,(R Z429 u13 13)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R Z2241 u99 99),Z5734,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2978,(R Z6628 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z724,Z4358,Z7810,Z724⟩,⟨(R u93 Z1490 93),Z5349,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),(R (R Z5872 u63 63) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3183,(R Z6851 u99 99),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R Z7246 u92 92),(R u1 Z89 1)⟩,⟨Z1005,Z4677,Z1005,Z1005⟩,⟨(R u44 Z1820 44),Z5506,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2667,Z6212,Z2667,Z2667⟩⟩,⟨⟨Z302,Z3726,(R (R Z7521 u64 64) u92 92),Z302⟩,⟨(R u88 Z1228 88),Z4847,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2065 103),Z5634,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2861 u64 64),(R Z6496 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4024,(R (R Z7701 u92 92) u99 99),(R u76 Z489 76)⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨(R u45 Z2300 45),(R (R Z5752 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,Z6696,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4418 u63 63) u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5381 u63 63) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2515 113),Z5998,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3308,Z6951,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R Z7309 u92 92),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z4719 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u44 Z1836 44),Z5539,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2687 49),Z6256,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3767,(R Z7545 u64 64),(R u103 Z344 103)⟩,⟨(R u88 Z1245 88),Z4887,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2881 88),(R Z6534 u99 99),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z537 u12 12),Z4228,(R Z7730 u92 92),(R Z537 u12 12)⟩,⟨(R Z1411 u92 92),Z5296,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u127 127),(R Z6763 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z901,Z4470,Z901,Z901⟩,⟨(R u29 Z1564 29),(R (R Z5417 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6034,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,(R Z7044 u99 99),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R Z7098 u99 99),(R u1 Z5 1)⟩,⟨Z908,Z4492,Z908,Z908⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z6052,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z153,Z3542,Z7317,Z153⟩,⟨(R u93 Z1076 93),(R (R Z4728 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5547,Z1860,Z1860⟩,⟨Z2736,Z6276,Z2736,Z2736⟩⟩,⟨⟨Z354,Z3795,Z7564,Z354⟩,⟨(R u88 Z1250 88),Z4894,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u44 Z2151 44),Z5666,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u88 Z2886 88),Z6548,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4252 u63 63) u127 127),(R Z7739 u99 99),(R u76 Z543 76)⟩,⟨Z1418,(R (R Z5302 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u109 Z2356 109),Z5840,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,Z6796,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7162 u64 64),(R u65 Z28 65)⟩,⟨Z945,(R (R Z4551 u63 63) u127 127),Z945,Z945⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6114,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3615,Z7356,(R u76 Z182 76)⟩,⟨(R u88 Z1133 88),Z4797,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5579,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2775,Z6380,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z390 80),Z3842,(R Z7599 u99 99),(R u80 Z390 80)⟩,⟨Z1309,Z5206,Z1309,Z1309⟩,⟨(R u44 Z2193 44),(R (R Z5706 u63 63) u127 127),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2959,(R Z6586 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4314,(R Z7783 u99 99),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1473 29),Z5328,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5860,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6836 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R Z7218 u99 99),(R u65 Z62 65)⟩,⟨Z986,Z4656,Z986,Z986⟩,⟨(R u102 Z1755 102),Z5492,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2651,Z6172,Z2651,Z2651⟩⟩,⟨⟨(R u14 Z258 14),Z3649,(R Z7492 u99 99),(R u14 Z258 14)⟩,⟨(R u88 Z1175 88),Z4828,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5603,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z6426,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7631 u64 64),(R u65 Z447 65)⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨(R u44 Z2248 44),Z5740,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2985,Z6664,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z755 80),Z4370,Z7846,(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),Z5360,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),Z5968,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3206,Z6857,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R Z7257 u99 99),(R u1 Z100 1)⟩,⟨(R u88 Z1016 88),(R (R Z4691 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1825,Z5519,Z1825,Z1825⟩,⟨Z2672,Z6224,Z2672,Z2672⟩⟩,⟨⟨(R Z322 u39 39),Z3735,(R Z7531 u99 99),(R Z322 u39 39)⟩,⟨(R u88 Z1233 88),Z4856,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u102 Z2070 102),Z5641,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2867,(R Z6510 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z505,Z4041,(R Z7707 u92 92),Z505⟩,⟨Z1382,(R (R Z5267 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z5772,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3022 u63 63),(R Z6712 u64 64),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4430,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5401,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z6012,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u127 127),(R Z6990 u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7126 u92 92),(R u1 Z12 1)⟩,⟨Z924,Z4516,Z924,Z924⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3575,Z7324,(R Z163 u12 12)⟩,⟨(R u93 Z1088 93),Z4768,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5566,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2757 u38 38),(R Z6292 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3810,(R Z7580 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1254,Z4898,Z1254,Z1254⟩,⟨Z2170,(R (R Z5671 u63 63) u127 127),Z2170,Z2170⟩,⟨(R u49 Z2901 49),Z6556,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z547 76),Z4266,Z7746,(R u76 Z547 76)⟩,⟨Z1426,(R (R Z5306 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2361 109),Z5845,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3061,Z6804,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3405,Z7185,(R u65 Z34 65)⟩,⟨Z959,Z4564,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5461,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6130,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z190,Z3619,(R Z7365 u99 99),Z190⟩,⟨(R u88 Z1137 88),Z4806,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2023 103),Z5584,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u102 Z2779 102),Z6392,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u80 Z394 80),Z3849,(R Z7603 u99 99),(R u80 Z394 80)⟩,⟨Z1317,Z5215,Z1317,Z1317⟩,⟨Z2209,Z5712,Z2209,Z2209⟩,⟨Z2967,(R (R Z6598 u64 64) u99 99),Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4330,(R Z7789 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5339 u63 63) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2477 80),(R (R Z5865 u63 63) u127 127),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6840,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R Z7226 u64 64),(R u65 Z66 65)⟩,⟨Z992,Z4665,Z992,Z992⟩,⟨Z1785,Z5497,Z1785,Z1785⟩,⟨Z2659,Z6184,Z2659,Z2659⟩⟩,⟨⟨(R u102 Z277 102),Z3689,Z7499,(R u102 Z277 102)⟩,⟨(R u88 Z1181 88),Z4835,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5610,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2832 103),Z6436,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u14 Z465 14),Z3881,(R Z7691 u92 92),(R u14 Z465 14)⟩,⟨(R Z1357 u92 92),(R (R Z5246 u63 63) u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2256 44),Z5744,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2989,Z6680,Z2989,Z2989⟩⟩,⟨⟨Z776,Z4405,Z776,Z776⟩,⟨(R u93 Z1499 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),Z5980,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3301,(R Z6873 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R Z7263 u99 99),(R u1 Z104 1)⟩,⟨(R u88 Z1022 88),(R (R Z4705 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 Z1829 44),Z5527,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2676,(R Z6232 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R u103 Z330 103),Z3758,(R Z7537 u99 99),(R u103 Z330 103)⟩,⟨(R u88 Z1238 88),Z4862,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R u88 Z2873 88),(R Z6518 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z525,(R (R Z4047 u63 63) u127 127),(R Z7721 u92 92),Z525⟩,⟨Z1403,Z5274,Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z5777,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,(R Z6747 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5408,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),Z6020,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,(R Z7000 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R Z7136 u64 64),(R u65 Z20 65)⟩,⟨Z931,Z4534,Z931,Z931⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5440,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),Z6086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3586,(R Z7343 u92 92),(R Z167 u12 12)⟩,⟨(R Z1116 u24 24),Z4777,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1961 102),Z5570,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2764,(R Z6360 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z380,Z3816,(R Z7585 u92 92),Z380⟩,⟨(R u29 Z1266 29),(R (R Z4902 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,(R (R Z5697 u63 63) u127 127),Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z6567 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,Z4276,(R Z7762 u64 64),Z554⟩,⟨(R Z1436 u12 12),Z5310,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2386 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u44 Z3068 44),(R Z6809 u99 99),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R Z7206 u99 99),(R u1 Z38 1)⟩,⟨Z970,Z4584,Z970,Z970⟩,⟨(R Z1735 u38 38),Z5468,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2628,Z6146,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R (R Z7369 u64 64) u99 99),(R u1 Z206 1)⟩,⟨Z1160,Z4811,Z1160,Z1160⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5591,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2791,(R Z6400 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u88 Z398 88),Z3856,Z7619,(R u88 Z398 88)⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R (R Z5716 u63 63) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2973,Z6610,Z2973,Z2973⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4350,(R (R Z7795 u64 64) u99 99),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1487 93),Z5345,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z5869,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3180 u64 64),(R Z6847 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z7242 u92 92),(R u65 Z70 65)⟩,⟨Z999,(R (R Z4671 u63 63) u127 127),Z999,Z999⟩,⟨Z1789,(R (R Z5502 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2664,(R Z6200 u99 99),Z2664,Z2664⟩⟩,⟨⟨(R u102 Z292 102),Z3710,(R Z7516 u92 92),(R u102 Z292 102)⟩,⟨Z1186,Z4843,Z1186,Z1186⟩,⟨(R u103 Z2062 103),Z5615,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2843,(R Z6446 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z478 14),Z4010,(R (R Z7697 u92 92) u99 99),(R u14 Z478 14)⟩,⟨Z1362,Z5255,Z1362,Z1362⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5749 u63 63) u127 127),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2993,(R Z6688 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z812 80),Z4413,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5378,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2512 113),Z5992,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3305,Z6881,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,Z7290,(R u65 Z117 65)⟩,⟨Z1031,Z4712,Z1031,Z1031⟩,⟨(R u44 Z1833 44),Z5536,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2680,Z6244,Z2680,Z2680⟩⟩,⟨⟨(R u103 Z341 103),Z3763,Z7542,(R u103 Z341 103)⟩,⟨(R u88 Z1242 88),Z4884,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2115 109),Z5650,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2877,(R Z6528 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z534 u12 12),Z4202,(R (R Z7726 u64 64) u92 92),(R Z534 u12 12)⟩,⟨(R Z1408 u92 92),Z5293,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z5782 u63 63) u127 127),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3041,(R Z6755 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z894,(R (R Z4466 u63 63) u127 127),Z894,Z894⟩,⟨(R u29 Z1554 29),(R (R Z5414 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),(R Z6027 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,Z7029,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R Z7141 u99 99),(R u65 Z24 65)⟩,⟨Z936,Z4546,Z936,Z936⟩,⟨(R u88 Z1641 88),Z5449,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2587 49),(R Z6098 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3594,(R Z7351 u92 92),(R u76 Z176 76)⟩,⟨(R Z1121 u24 24),Z4787,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 Z1969 102),Z5575,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2771,(R Z6368 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u88 Z385 88),Z3824,Z7593,(R u88 Z385 88)⟩,⟨(R u93 Z1292 93),Z5198,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R (R Z5701 u63 63) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,(R Z6578 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z564,Z4293,(R Z7772 u99 99),Z564⟩,⟨(R u29 Z1468 29),Z5322,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5856 u63 63) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3080,(R Z6817 u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7213,(R u1 Z42 1)⟩,⟨Z981,Z4649,Z981,Z981⟩,⟨(R u102 Z1750 102),Z5488,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2647,Z6156,Z2647,Z2647⟩⟩,⟨⟨(R Z244 u101 101),Z3642,Z7390,(R Z244 u101 101)⟩,⟨(R Z1170 u24 24),Z4819,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2048,(R (R Z5597 u63 63) u127 127),Z2048,Z2048⟩,⟨(R Z2810 u39 39),Z6412,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7626 u64 64),(R u65 Z434 65)⟩,⟨Z1342,(R (R Z5234 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u44 Z2243 44),Z5735,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2979,Z6654,Z2979,Z2979⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4361,(R Z7816 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5350,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2497 49),Z5954,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3195,(R Z6852 u99 99),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R (R Z7247 u64 64) u92 92),(R u1 Z90 1)⟩,⟨Z1009,Z4680,Z1009,Z1009⟩,⟨Z1821,(R (R Z5507 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2668,Z6214,Z2668,Z2668⟩⟩,⟨⟨Z305,Z3729,(R Z7522 u99 99),Z305⟩,⟨(R u88 Z1229 88),(R (R Z4848 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2066 103),Z5635,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6498 u92 92) u99 99),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z495,Z4028,(R (R Z7702 u92 92) u99 99),Z495⟩,⟨Z1370,Z5263,Z1370,Z1370⟩,⟨(R u45 Z2302 45),Z5768,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,(R Z6700 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4419 u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1507 29),Z5397,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z6000,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3311 u127 127),(R Z6958 u64 64),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3533,(R Z7311 u99 99),(R Z139 u99 99)⟩,⟨(R u29 Z1044 29),(R (R Z4720 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5540,Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z6260 u99 99),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3769,Z7554,(R u103 Z345 103)⟩,⟨(R u88 Z1246 88),(R (R Z4888 u63 63) u127 127),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 Z2128 109),Z5659,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2882 88),(R Z6536 u99 99),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z538,Z4240,(R (R Z7731 u64 64) u92 92),Z538⟩,⟨Z1412,(R (R Z5297 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5786,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3048 u127 127),Z6766,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z904,Z4474,Z904,Z904⟩,⟨(R u29 Z1565 29),Z5418,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z6036,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,(R Z7059 u99 99),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7105,(R u1 Z9 1)⟩,⟨Z920,(R (R Z4510 u63 63) u127 127),Z920,Z920⟩,⟨(R u93 Z1590 93),Z5429,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),(R Z6058 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z154,Z3564,Z7318,Z154⟩,⟨(R u93 Z1077 93),(R (R Z4730 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z5548,Z1863,Z1863⟩,⟨Z2743,Z6280,Z2743,Z2743⟩⟩,⟨⟨Z357,Z3797,(R Z7565 u64 64),Z357⟩,⟨(R u88 Z1251 88),Z4895,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u44 Z2152 44),Z5667,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2887,Z6550,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z544 76),Z4254,(R (R Z7740 u64 64) u99 99),(R u76 Z544 76)⟩,⟨Z1420,Z5303,Z1420,Z1420⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5841,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u44 Z3055 44),(R Z6797 u99 99),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z7165,(R u65 Z29 65)⟩,⟨Z953,(R (R Z4552 u63 63) u127 127),Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6118,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3616,(R Z7361 u64 64),(R u76 Z184 76)⟩,⟨(R u88 Z1134 88),(R (R Z4798 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z5580 u63 63) u127 127),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2776 102),Z6382,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u88 Z391 88),Z3843,(R Z7600 u99 99),(R u88 Z391 88)⟩,⟨Z1310,(R (R Z5207 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u44 Z2197 44),(R (R Z5707 u63 63) u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2962,(R Z6588 u99 99),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4318,(R Z7784 u99 99),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1474 29),Z5333,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2470 80),(R (R Z5861 u63 63) u127 127),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6837 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z7221,(R u65 Z63 65)⟩,⟨Z988,Z4660,Z988,Z988⟩,⟨(R u102 Z1756 102),(R (R Z5493 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2652,Z6178,Z2652,Z2652⟩⟩,⟨⟨(R u14 Z261 14),Z3651,Z7493,(R u14 Z261 14)⟩,⟨(R u88 Z1177 88),Z4831,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5605,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2820,Z6428,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R Z7632 u64 64),(R u65 Z452 65)⟩,⟨(R Z1354 u92 92),Z5242,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2250 44),Z5741,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2986,Z6668,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z757 80),Z4394,(R Z7847 u64 64),(R u80 Z757 80)⟩,⟨(R u93 Z1496 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z5974,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3207,Z6858,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R Z7259 u99 99),(R u1 Z101 1)⟩,⟨Z1018,(R (R Z4692 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u44 Z1826 44),(R (R Z5520 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2673,Z6228,Z2673,Z2673⟩⟩,⟨⟨(R Z323 u39 39),Z3739,(R Z7533 u99 99),(R Z323 u39 39)⟩,⟨(R u88 Z1234 88),Z4857,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u102 Z2071 102),(R (R Z5642 u63 63) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2868,(R Z6512 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R Z510 u78 78),Z4042,(R Z7709 u92 92),(R Z510 u78 78)⟩,⟨Z1400,Z5270,Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R (R Z5773 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z6715,Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4442,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6014,Z2522,Z2522⟩,⟨Z3316,(R (R Z6991 u64 64) u92 92),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R (R Z7127 u64 64) u92 92),(R u1 Z16 1)⟩,⟨Z926,Z4525,Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z5436,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2574,Z6080,Z2574,Z2574⟩⟩,⟨⟨Z164,Z3581,Z7326,Z164⟩,⟨Z1095,Z4771,Z1095,Z1095⟩,⟨(R (R Z1869 u99 99) u108 108),Z5567,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2759 u38 38),Z6350,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3811,(R Z7582 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z4899,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,Z5688,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6560,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4269,(R Z7747 u64 64),(R u76 Z548 76)⟩,⟨Z1428,Z5307,Z1428,Z1428⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z5846 u63 63) u127 127),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u44 Z3062 44),(R Z6805 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨Z35,Z3412,Z7202,Z35⟩,⟨Z960,Z4568,Z960,Z960⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z6134 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3620,(R Z7366 u99 99),Z194⟩,⟨Z1140,Z4807,Z1140,Z1140⟩,⟨(R u103 (R (R Z2024 u99 99) u101 101) 103),(R (R Z5585 u63 63) u127 127),(R u103 (R (R Z2024 u99 99) u101 101) 103),(R u103 (R (R Z2024 u99 99) u101 101) 103)⟩,⟨(R u102 Z2780 102),Z6396,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u88 Z395 88),Z3852,(R (R Z7604 u64 64) u99 99),(R u88 Z395 88)⟩,⟨Z1321,Z5216,Z1321,Z1321⟩,⟨Z2231,Z5713,Z2231,Z2231⟩,⟨Z2969,(R (R Z6599 u64 64) u99 99),Z2969,Z2969⟩⟩,⟨⟨(R u14 Z688 14),Z4342,(R (R Z7790 u64 64) u99 99),(R u14 Z688 14)⟩,⟨(R u93 Z1484 93),Z5340,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),Z5866,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6842,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R Z7238 u92 92),(R u65 Z67 65)⟩,⟨Z993,Z4666,Z993,Z993⟩,⟨(R Z1786 u39 39),(R (R Z5498 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2660,(R Z6190 u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u102 Z283 102),Z3690,(R Z7500 u64 64),(R u102 Z283 102)⟩,⟨(R u88 Z1182 88),Z4836,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5611,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R Z2835 u127 127),Z6440,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u14 Z466 14),Z3947,(R Z7694 u92 92),(R u14 Z466 14)⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨(R u44 Z2259 44),Z5745,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2990,Z6682,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4406,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1500,Z5375,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R Z5986 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3302,Z6876,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z113,Z3512,(R (R Z7264 u64 64) u99 99),Z113⟩,⟨Z1025,(R (R Z4706 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1830,(R (R Z5531 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2677,Z6238,Z2677,Z2677⟩⟩,⟨⟨(R u103 Z333 103),Z3759,(R (R Z7538 u64 64) u99 99),(R u103 Z333 103)⟩,⟨(R u88 Z1239 88),Z4865,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u45 Z2084 45),(R (R Z5646 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2874,(R Z6520 u92 92),Z2874,Z2874⟩⟩,⟨⟨Z529,(R (R Z4048 u63 63) u127 127),(R (R Z7722 u64 64) u92 92),Z529⟩,⟨Z1404,Z5275,Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3033,Z6751,Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5409,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z6022,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,(R Z7003 u99 99),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z7137 u99 99),(R u65 Z21 65)⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z6092,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3589,(R (R Z7344 u92 92) u99 99),(R u76 Z172 76)⟩,⟨(R Z1117 u24 24),Z4781,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1962 102),(R (R Z5571 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2768 102),Z6362,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u80 Z381 80),Z3817,(R Z7586 u92 92),(R u80 Z381 80)⟩,⟨(R u93 Z1281 93),(R (R Z4903 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z5698,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6568 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,Z4286,(R Z7765 u64 64),Z555⟩,⟨(R Z1437 u12 12),(R (R Z5311 u63 63) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2395 45),Z5850,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u44 Z3072 44),Z6814,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,Z7207,(R u1 Z39 1)⟩,⟨Z971,(R (R Z4585 u63 63) u127 127),Z971,Z971⟩,⟨Z1736,Z5469,Z1736,Z1736⟩,⟨Z2639,Z6148,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z7375,(R u65 Z221 65)⟩,⟨Z1165,(R (R Z4812 u63 63) u127 127),Z1165,Z1165⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),Z5593,(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨Z2794,(R Z6406 u92 92),Z2794,Z2794⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3860,Z7620,(R u88 (R u80 Z399 80) 88)⟩,⟨Z1329,(R (R Z5221 u63 63) u127 127),Z1329,Z1329⟩,⟨(R (R Z2239 u99 99) u108 108),Z5732,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2975,Z6620,Z2975,Z2975⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4354,Z7805,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1488 93),Z5347,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R (R Z5870 u63 63) u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3181 u64 64),(R Z6848 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R Z7243 u92 92),(R u65 Z71 65)⟩,⟨Z1003,(R (R Z4672 u63 63) u127 127),Z1003,Z1003⟩,⟨(R Z1791 u39 39),Z5503,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2665,Z6204,Z2665,Z2665⟩⟩,⟨⟨(R Z294 u78 78),Z3715,(R Z7519 u92 92),(R Z294 u78 78)⟩,⟨Z1193,Z4845,Z1193,Z1193⟩,⟨(R u103 Z2063 103),(R (R Z5616 u63 63) u127 127),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2846,(R Z6448 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z483 u12 12),Z4012,(R (R Z7699 u92 92) u99 99),(R Z483 u12 12)⟩,⟨Z1365,(R (R Z5257 u63 63) u127 127),Z1365,Z1365⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5750,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2994,Z6692,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z813 80),Z4414,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),Z5379,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R Z5994 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3306,(R Z6882 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R Z7291 u64 64),(R u65 Z125 65)⟩,⟨(R u88 Z1034 88),Z4716,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨Z2681,(R Z6250 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u103 Z342 103),Z3764,Z7543,(R u103 Z342 103)⟩,⟨(R u88 Z1243 88),Z4885,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z2116 109),(R (R Z5651 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,(R (R Z6530 u64 64) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R Z535 u12 12),Z4206,(R Z7728 u92 92),(R Z535 u12 12)⟩,⟨(R Z1409 u92 92),Z5294,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2329,Z5783,Z2329,Z2329⟩,⟨Z3045,Z6761,Z3045,Z3045⟩⟩,⟨⟨Z897,(R (R Z4467 u63 63) u127 127),Z897,Z897⟩,⟨(R u29 Z1555 29),Z5415,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z6028 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,(R Z7030 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7142 u99 99),(R u65 Z25 65)⟩,⟨Z941,Z4548,Z941,Z941⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5451,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2588 49),(R Z6100 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3595,(R (R Z7352 u64 64) u92 92),(R u76 Z178 76)⟩,⟨(R u88 Z1122 88),Z4789,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z5576 u63 63) u127 127),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u102 Z2772 102),Z6370,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3827,Z7594,(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1293 93),Z5201,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),Z5702,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2952,(R Z6580 u99 99),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4294,(R Z7774 u99 99),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1469 29),Z5324,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),Z5857,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3083,(R Z6829 u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R Z7214 u64 64),(R u1 Z43 1)⟩,⟨Z983,Z4650,Z983,Z983⟩,⟨(R u102 Z1751 102),Z5489,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2648,(R Z6166 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3644,Z7395,Z247⟩,⟨(R Z1171 u24 24),Z4823,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2049,Z5598,Z2049,Z2049⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6414 u99 99),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7627,(R u65 Z440 65)⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨(R u44 Z2244 44),Z5736,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2982,Z6656,Z2982,Z2982⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4362,Z7835,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1492 93),Z5353,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2498 49),Z5958,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3199,(R Z6853 u99 99),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R Z7248 u99 99),(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),Z4684,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,(R (R Z5508 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2669,Z6216,Z2669,Z2669⟩⟩,⟨⟨Z308,Z3730,Z7523,Z308⟩,⟨(R u88 Z1230 88),Z4849,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u102 Z2067 102),Z5636,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6500 u92 92) u99 99),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4030,(R (R Z7703 u92 92) u99 99),(R u76 Z499 76)⟩,⟨Z1374,Z5264,Z1374,Z1374⟩,⟨(R u45 Z2304 45),Z5769,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2998,Z6704,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4420 u63 63) u127 127),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5398,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2517 113),Z6006,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3312 u127 127),(R Z6960 u92 92),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z7312,Z141⟩,⟨(R u29 Z1057 29),Z4722,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1838 44),(R (R Z5541 u63 63) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),Z6270,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3773,(R Z7556 u64 64),(R u103 Z346 103)⟩,⟨(R u88 Z1247 88),Z4891,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2133,Z5661,Z2133,Z2133⟩,⟨Z2883,Z6538,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z539 76),Z4244,(R Z7733 u99 99),(R u76 Z539 76)⟩,⟨Z1414,Z5299,Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R (R Z5787 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,(R Z6768 u92 92),Z3049,Z3049⟩⟩,⟨⟨Z905,Z4486,Z905,Z905⟩,⟨(R u29 Z1567 29),Z5421,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6046,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,(R Z7086 u99 99),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39484 ok39484)
