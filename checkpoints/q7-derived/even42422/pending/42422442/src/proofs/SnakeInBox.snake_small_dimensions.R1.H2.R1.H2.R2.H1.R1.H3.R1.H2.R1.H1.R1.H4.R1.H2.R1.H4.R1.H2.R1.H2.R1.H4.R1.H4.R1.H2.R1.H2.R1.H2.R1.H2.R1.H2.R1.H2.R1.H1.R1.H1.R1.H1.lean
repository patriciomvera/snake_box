import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963859940924637212) (lf 57349) (lf 57349)) (node (lf 1288081174635470870) (lf 8265042151815214858270) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575599) (lf 127556503011396) (lf 12953575599) (lf 12953575599)) (lf 15503777959)) (node (node (lf 110511187370119) (lf 16107044931) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 7084360467899201519662) (lf 101716168335525) (lf 101716168335525)) (lf 5973286921) (lf 7584194665)) (node (node (lf 96216999387275) (lf 117657408552976) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717969971) (lf 7896125303430559924288) (lf 7717969971) (lf 7717969971)) (lf 14564352197) (lf 3178773)) (node (node (lf 87421443301523) (lf 7379508363183486566428) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558569) (lf 101164465455116) (lf 35737953558569) (lf 35737953558569)) (lf 6510321741) (lf 3539291))) (node (node (node (lf 1089541) (lf 783720904101576748) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 8855220874082240544808) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575609) (lf 127554355527716) (lf 12953575609) (lf 12953575609)) (lf 1080992019110461608)) (node (node (lf 7379454317793767399558) (lf 8855139796094808195088) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3154485291) (lf 109962840309806) (lf 3154485291) (lf 3154485291)) (lf 1044953874296242312) (lf 2023543)) (node (node (lf 1140973577) (lf 6641602569237720039448) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 131954818023496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1098999269451923604) (lf 3440927)) (node (node (lf 7895918115861830975622) (lf 8265060165114212745244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 1212436) (lf 101717107974297) (lf 101717107974297)) (lf 15101305049) (lf 3260781))) (node (node (node (lf 11074183301) (lf 963865988708352046) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 109962437656616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 127556503011396) (lf 112713432342661) (lf 112713432342661)) (lf 110016382146554406048989228)) (node (node (lf 42334217805837) (lf 7379454313390888255504) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 8855301945472603127860) (lf 130303739125901) (lf 130303739125901)) (lf 1062970472097464516) (lf 7047159865)) (node (node (lf 945853788350218387) (lf 7896107267041817853976) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002839869819446395028) (lf 107761266884616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 972895731106496662) (lf 3424565)) (node (node (lf 10330428896601853558792) (lf 92369580261406) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 8707745990788493377558) (lf 516139) (lf 516139)) (lf 1990819) (lf 684626312694005776))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 100067101294636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430036103) (lf 8560262135479863541828) (lf 14430036103) (lf 14430036103)) (lf 132507192090799)) (node (node (lf 112711552835717) (lf 7527082309176361648144) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594852366) (lf 8855337975369133785142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5167980561) (lf 3227907)) (node (node (lf 10268876933) (lf 6641584557038233780252) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 118756383326216) (lf 100617327796375) (lf 100617327796375)) (lf 14564384921) (lf 3178821)) (node (node (lf 7969822186296669536392) (lf 7896017198347805163550) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094009373) (lf 1605700) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 900809545872900120)))) (node (node (node (node (lf 1204357) (lf 774708756708950046) (lf 1204357) (lf 1204357)) (node (lf 10671538318) (lf 8265060166213724373022) (lf 10671538318) (lf 10671538318)) (node (lf 12819292319) (lf 129755660517446) (lf 12819292319) (lf 12819292319)) (lf 7047258153)) (node (node (lf 110510650499205) (lf 7379382255796850196496) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 7084369475098456277038) (lf 128104447402121) (lf 128104447402121)) (lf 110514274869385) (lf 16175177961)) (node (node (lf 9731956871) (lf 7379400274593406222360) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 8855401031261475225664) (lf 12282388627) (lf 12282388627)) (lf 14161584277) (lf 3375385)) (node (node (lf 100615985504407) (lf 7527091322972686172188) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 134149814779916) (lf 3825655833) (lf 3825655833)) (lf 15101305037) (lf 3440993))) (node (node (node (lf 2483134469) (lf 864785697394393132) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8855247895680004816936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 101166210285606) (lf 581699) (lf 581699)) (lf 7449976939)) (node (node (lf 11476770955) (lf 6420178585559972954128) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (lf 1925323) (lf 16577880279)) (node (node (lf 79724123619464) (lf 95667712540696) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 131955086458956) (lf 134702591025331) (lf 134702591025331)) (lf 65426915254295) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 117658213859356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 127553281785876) (lf 106115288703145) (lf 106115288703145)) (lf 1892581) (lf 3309935))) (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 117659019165736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 129755660517446) (lf 15369609413) (lf 15369609413)) (lf 132507057823949)) (node (node (lf 95117487743115) (lf 6641602564839673528336) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 109963242962996) (lf 846771849111306380) (lf 846771849111306380)) (lf 1062970472097415308) (lf 1693418338057388088)) (node (node (lf 29139004465157) (lf 8855355973274968883224) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 129751499767816) (lf 31339772698647) (lf 31339772698647)) (lf 1777753) (lf 3506487)) (node (node (lf 84122774184073) (lf 8855211861385427648542) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 101166076067876) (lf 1548467) (lf 1548467)) (lf 7315693637) (lf 1008895936393117712))) (node (node (node (lf 22541129293829) (lf 13422362691) (lf 22541129293829) (lf 22541129293829)) (node (lf 1384489) (lf 7527172396562072010796) (lf 1384489) (lf 1384489)) (lf 57729259987013) (lf 1974511)) (node (node (lf 7527046280383705464964) (lf 7527091316375616405520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 8855355989767643299894) (lf 131403384971407) (lf 131403384971407)) (lf 7584096329) (lf 3514795)) (node (node (lf 12147990677) (lf 92369446043676) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 7969822176946659196936) (lf 135802505322663) (lf 135802505322663)) (lf 15101272217) (lf 3211591)) (node (node (lf 1279055281468375052) (lf 7379517371482252951582) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685058221) (lf 1933420) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 963853888912908312)))) (node (node (node (node (lf 1204359) (lf 918823944785068062) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 8855401012569777553438) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 129757942218856) (lf 1564831) (lf 1564831)) (lf 108807456308923179341512744)) (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 7527136368864564609070) (lf 128105521160329) (lf 128105521160329)) (lf 128107668906181) (lf 16577880275)) (node (node (lf 10671480971) (lf 86871619387416) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 7896125307828606435400) (lf 1482805) (lf 1482805)) (lf 14564237461) (lf 3375389)) (node (node (lf 118209782161559) (lf 7896071240443822080028) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 7969876222341210996748) (lf 31339638497305) (lf 31339638497305)) (lf 14832738461) (lf 3195235))) (node (node (node (lf 4630814725) (lf 1080958476085461027) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 7379562412976084877352) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 129753513033766) (lf 1630403) (lf 1630403)) (lf 16040943787)) (node (node (lf 909820592747806859) (lf 7379409277394614468624) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8633859947400709554314) (lf 7379517383576880857140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5167947789) (lf 16577650871)) (node (node (lf 9731948680) (lf 8264952076524132401176) (lf 9731948680) (lf 9731948680)) (node (lf 101716973625493) (lf 76974940848136) (lf 101716973625493) (lf 101716973625493)) (lf 119311441748167) (lf 3457321)) (node (node (lf 48929945346069) (lf 6420223629252828135454) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992488) (lf 8560181044298291658772) (lf 864792845495992488) (lf 864792845495992488)) (lf 1925351) (lf 3424633))) (node (node (node (lf 4765048839) (lf 864791194952532022) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 7084333445201925619756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 129757942218856) (lf 1630279) (lf 1630279)) (lf 1080994218402152652)) (node (node (lf 86321394720901) (lf 7527046280379342618640) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 117659824472116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16040648847) (lf 16510730430)) (node (node (lf 10268876947) (lf 123155503644696) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 7969732104954111623176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973401673) (lf 3350935)) (node (node (lf 119309428007063) (lf 7895990176750040891422) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 1359910) (lf 1466539) (lf 1466539)) (lf 15906709733) (lf 734173610880778264))) (node (node (node (lf 40134926082057) (lf 13691805772) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 7896125292435443646508) (lf 31338833174537) (lf 31338833174537)) (lf 4899528713) (lf 16040943791)) (node (node (lf 1171471) (lf 8855301925681393827856) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 117659958689846) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1513271053890715720) (lf 3211529)) (node (node (lf 30238650343447) (lf 8855211860285916020764) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 8560172030501967134728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778333) (lf 3211601)) (node (node (lf 103364630315148) (lf 100066161770526) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564735) (lf 107764488110136) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 756694358065217564)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 7527046293573482151976) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 7969741127546529169444) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789388457)) (node (node (lf 6198790635083801870468) (lf 7084252365015470014480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 105564793733166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044953874296258756) (lf 2007157)) (node (node (lf 11745353871) (lf 7895963151853741735960) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412501) (lf 8855401035659521736776) (lf 64324987412501) (lf 64324987412501)) (lf 1098999269854691524) (lf 3490077)) (node (node (lf 118208171532423) (lf 8265042150715703230492) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 101164599672846) (lf 4362543129) (lf 4362543129)) (lf 1843297) (lf 3211625))) (node (node (node (lf 13221568645) (lf 810743601377476654) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 7527172394363048755240) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953832472922519257092) (lf 127555697705016) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 62129722466349)) (node (node (lf 42333143965709) (lf 6420223621556246741008) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856059428) (lf 100067638165556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 130305886871693) (lf 7986815065)) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 90169080578056) (lf 134702322458773) (lf 134702322458773)) (lf 135804250415255) (lf 3359023)) (node (node (lf 31337759285257) (lf 7379454321087469649950) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845361676440) (lf 118757322850326) (lf 864792845361676440) (lf 864792845361676440)) (lf 1990891) (lf 3219847))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 7527082324569524437036) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503794375) (lf 8707746009480191049784) (lf 15503794375) (lf 15503794375)) (lf 1080994217999302828)) (node (node (lf 112710479126669) (lf 7527055287578597376016) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810471) (lf 7527136373262611120182) (lf 61026049810471) (lf 61026049810471)) (lf 15973531790) (lf 16107962560)) (node (node (lf 86321931657349) (lf 7526983236581629083676) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 7969741112153366380552) (lf 105015777091751) (lf 105015777091751)) (lf 6510288921) (lf 3473729)) (node (node (lf 119309428007049) (lf 6715425577628246376478) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 129753513033766) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 819744752580083736))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 8855401020266358947884) (lf 57728185999397) (lf 57728185999397)) (lf 4899512329) (lf 1958063)) (node (node (lf 25840603750411) (lf 109960827043856) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7896107289032050409536) (lf 1466419) (lf 1466419)) (lf 1990867) (lf 3162383)) (node (node (lf 47830836371475) (lf 8855220867485170778140) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 8707836055084459556872) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 3408215)) (node (node (lf 990895282651824268) (lf 8265006123018195828766) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 134152767569976) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 819744752848519196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992365084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081174635470862) (lf 8855337962174994251806) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575583) (lf 129755526299716) (lf 12953575583) (lf 12953575583)) (lf 9076870068535266164902)) (node (node (lf 110512261111943) (lf 16107724912) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 7379508373079091216430) (lf 92919941079177) (lf 92919941079177)) (lf 7047028745) (lf 132507192107241)) (node (node (lf 9731956875) (lf 123154966773776) (lf 9731956875) (lf 9731956875)) (node (lf 12282405043) (lf 8855355995265201438784) (lf 12282405043) (lf 12282405043)) (lf 16443449555) (lf 3277077)) (node (node (lf 100615582834835) (lf 7527082315773431414812) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 107761535320076) (lf 35737953558553) (lf 35737953558553)) (lf 6510321693) (lf 3318163))) (node (node (node (lf 872488965) (lf 810742494416699427) (lf 872488965) (lf 872488965)) (node (lf 24741763391493) (lf 95668786282536) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953559225) (lf 129753378816036) (lf 12953559225) (lf 12953559225)) (lf 1049465172316979368)) (node (node (lf 7379454317793767399556) (lf 85771570872336) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154468875) (lf 8855355985369596788782) (lf 3154468875) (lf 3154468875)) (lf 1679563) (lf 7986896951)) (node (node (lf 1140957193) (lf 94568200896536) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 8855401037858544992332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098999269854576788) (lf 3490079)) (node (node (lf 7896026205551489900690) (lf 8855355975473992138780) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719529) (lf 101165002326036) (lf 106115288719529) (lf 106115288719529)) (lf 15101296856) (lf 3211631))) (node (node (node (lf 13221666949) (lf 963865983540813870) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 8855355982071061905448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369576645) (lf 129755526299716) (lf 15369576645) (lf 15369576645)) (lf 132507057873101)) (node (node (lf 81000834017446539126980612) (lf 7527028265980833103888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 105565196386356) (lf 130304812884133) (lf 130304812884133)) (lf 990904631520952460) (lf 1693418338862825560)) (node (node (lf 1220629) (lf 8855337958876459368472) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 108860778528776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108004270019068054) (lf 3359031)) (node (node (lf 10330573028832560988180) (lf 6641602572536254922782) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 8707754997987748134934) (lf 417835) (lf 417835)) (lf 8929278100447367282850) (lf 734173610343907344))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 7527136367765052981292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8707836088069808390212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194343)) (node (node (lf 112711552966797) (lf 8855247882485865283600) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328850567594819598) (lf 109963377180726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7584096333) (lf 3260675)) (node (node (lf 12147957909) (lf 7527028272577902870556) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 127552476479496) (lf 135801968418983) (lf 135801968418983)) (lf 123709622509721) (lf 3195205)) (node (node (lf 972878684850667656) (lf 8855247890182446678046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559221) (lf 1622086) (lf 12953559221) (lf 12953559221)) (lf 15369543845) (lf 900803493190197272)))) (node (node (node (node (lf 1335429) (lf 810737553727979550) (lf 1335429) (lf 1335429)) (node (lf 12751986838) (lf 8855355976573503766558) (lf 12751986838) (lf 12751986838)) (node (lf 1564855) (lf 127557845188696) (lf 1564855) (lf 1564855)) (lf 7584161865)) (node (node (lf 92919001325701) (lf 7526956208386795044880) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 8264961095818015064110) (lf 101716168319113) (lf 101716168319113)) (lf 128107668906183) (lf 132507124990184)) (node (node (lf 96217938927759) (lf 8855139800492854706200) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308953267) (lf 117660629778496) (lf 16308953267) (lf 16308953267)) (lf 16443482329) (lf 3424537)) (node (node (lf 118208171548823) (lf 8264961085922410414108) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 101164465455116) (lf 35737953542185) (lf 35737953542185)) (lf 15101304989) (lf 3490145))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 98967321215016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 614467) (lf 107763280150566) (lf 614467) (lf 614467)) (lf 16040960235)) (node (node (lf 13624254603) (lf 6641539514444890226704) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (lf 1663115) (lf 16577880247)) (node (node (lf 79724123619464) (lf 6715425574329711493144) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (lf 103366625961301253300994070) (lf 3260709)) (node (node (lf 1253401) (lf 123155772080156) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 129752305074196) (lf 106115288703129) (lf 106115288703129)) (lf 1925349) (lf 3482023))) (node (node (node (lf 4764803079) (lf 864790095440904244) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 8855446054063609479208) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 130855172161606) (lf 13758931077) (lf 13758931077)) (lf 132507057823917)) (node (node (lf 112709673787531) (lf 6715389541134645952528) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 8855355988668131672116) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16040681671) (lf 2023663)) (node (node (lf 10182836929063844724740) (lf 112160387203096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 6125057697579801018376) (lf 30239992635415) (lf 30239992635415)) (lf 53332287348809) (lf 3522871)) (node (node (lf 101715094462613) (lf 94568603549726) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 118758262374436) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 963882476215304259) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 7896107278036934131756) (lf 31338833174565) (lf 31338833174565)) (lf 40136939708425) (lf 16175194287)) (node (node (lf 7527046286980976582794) (lf 100065222246416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (lf 6510157841) (lf 3547567)) (node (node (lf 12147925125) (lf 6641602571436743295004) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 8560117987306438590472) (lf 135801968320663) (lf 135801968320663)) (lf 14564270233) (lf 3293511)) (node (node (lf 1279072875734867988) (lf 7527091324072197799966) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12685058205) (lf 1949806) (lf 12685058205) (lf 12685058205)) (lf 7449927751) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 963859941058854942) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 117658348077086) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 134155988795496) (lf 1581121) (lf 1581121)) (lf 132506789404873)) (node (node (lf 110511187435657) (lf 5829873768000938803216) (lf 110511187435657) (lf 110511187435657)) (node (lf 828755251310133384) (lf 7896071250339426730030) (lf 828755251310133384) (lf 828755251310133384)) (lf 119310502109321) (lf 16577880243)) (node (node (lf 11745222795) (lf 6641584554839210524696) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 8855355999663247949896) (lf 31339638579237) (lf 31339638579237)) (lf 16443482309) (lf 3391773)) (node (node (lf 100615985488019) (lf 8855301932278463594524) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 8707836057283482812428) (lf 3825639465) (lf 3825639465)) (lf 6510338135) (lf 3228003))) (node (node (node (lf 9463472261) (lf 11543085091) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 7527136365566029725736) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 8560118003799113007142) (lf 1663171) (lf 1663171)) (lf 1071986469458493610)) (node (node (lf 1155085) (lf 7526983229984559317008) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 7527091336166825705524) (lf 1417261) (lf 1417261)) (lf 7315496973) (lf 1112522164304265398)) (node (node (lf 9731932296) (lf 98966247473176) (lf 9731932296) (lf 9731932296)) (node (lf 134702591025317) (lf 81372987424776) (lf 134702591025317) (lf 134702591025317)) (lf 119311441748119) (lf 3375405)) (node (node (lf 31337759301641) (lf 6641584558137745408030) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 1228822) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990887) (lf 3449251))) (node (node (node (lf 9597689991) (lf 963870386754863158) (lf 9597689991) (lf 9597689991)) (node (lf 100617059377319) (lf 95669054717996) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 130857453863016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1080994218402152620)) (node (node (lf 95117487743109) (lf 8855211853688846254096) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 123157382692916) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15973564614) (lf 1974497)) (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 8560027915313891016712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5973401625) (lf 3375425)) (node (node (lf 101715094446217) (lf 8264925058224903012382) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222563498) (lf 101166210285606) (lf 104466222563498) (lf 104466222563498)) (lf 16443580645) (lf 756694357796782104))) (node (node (node (lf 79790579942186610048679940) (lf 14362632278) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 8265060173910305767468) (lf 57728185999399) (lf 57728185999399)) (lf 57729259986953) (lf 1958119)) (node (node (lf 17043571204107) (lf 105562780467216) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664260750) (lf 123157516910646) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1513271052548505616) (lf 3326217)) (node (node (lf 47830836387863) (lf 94568469331996) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 8707745983091911983112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761939) (lf 3244369)) (node (node (lf 120956816359564) (lf 7379562407478526738462) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362592311) (lf 108863999754296) (lf 4362592311) (lf 4362592311)) (lf 16577798375) (lf 774708756574732316)))) (node (node (node (node (lf 1597579) (lf 774711505823563816) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 94569274638376) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 8560036937906308562980) (lf 175926223028284) (lf 175926223028284)) (lf 128108474212521)) (node (node (lf 7379382255801213173892) (lf 7379400270195359711248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962468488) (lf 7527172397661583638574) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 972888033719779464) (lf 16443662517)) (node (node (lf 6420178585566483398790) (lf 8264898033328603856920) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 117661166649416) (lf 31339638464533) (lf 31339638464533)) (lf 990910679371776148) (lf 3522845)) (node (node (lf 118209782210711) (lf 8855337961075482624028) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825541145) (lf 134149948997646) (lf 3825541145) (lf 3825541145)) (lf 6510338137) (lf 3309929))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 7896107275837910876200) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 129754720993336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 59930162339885)) (node (node (lf 42334217707533) (lf 6641584550441164013584) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532865973856059404) (lf 7379562419573154644020) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 130306960629957) (lf 7852597337)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 91268592222216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804116164807) (lf 3408175)) (node (node (lf 48929945329673) (lf 7527028273677414498334) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 127553416003606) (lf 516157) (lf 516157)) (lf 1925315) (lf 3416479))) (node (node (node (lf 10134610055) (lf 963875884313002048) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 8855247897879028072492) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 8560262128882793775160) (lf 13490512007) (lf 13490512007)) (lf 1957999)) (node (node (lf 112711552868493) (lf 95667175669776) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 8265006136212335362102) (lf 61026049777679) (lf 61026049777679)) (lf 130855441318030) (lf 3162371)) (node (node (lf 99516339658901) (lf 7895918118056491204636) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 8560036922513145774088) (lf 101717107859607) (lf 101717107859607)) (lf 5973286937) (lf 3506497)) (node (node (lf 828746454143238280) (lf 7084360459103108497438) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 130853024677926) (lf 4362575901) (lf 4362575901)) (lf 15906676933) (lf 819738699561877528))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 117659287601196) (lf 57727112224777) (lf 57727112224777)) (lf 57730333745221) (lf 1974385)) (node (node (lf 25840603750407) (lf 8265060158517142978576) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 8265042170506912530496) (lf 3691421747) (lf 3691421747)) (lf 1728659) (lf 3244303)) (node (node (lf 30238650327047) (lf 95667980976156) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558581) (lf 78074720927756) (lf 35737953558581) (lf 35737953558581)) (lf 1728715) (lf 3424599)) (node (node (lf 1302559) (lf 8855301933377975222302) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 135252279214136) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 864780749122306076))))) (node (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777367054) (lf 109961766567966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581247) (lf 118760544075846) (lf 1581247) (lf 1581247)) (lf 1908841)) (node (node (lf 84122371432581) (lf 6198790635077291409424) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335497) (lf 8855247898978539700270) (lf 101716168335497) (lf 101716168335497)) (lf 119310502125765) (lf 16175194349)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 112163071557696) (lf 12148170899) (lf 12148170899)) (lf 14564352149) (lf 3162391)) (node (node (lf 118207768879251) (lf 8855247889082935050268) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 118756651761676) (lf 4362543159) (lf 4362543159)) (lf 6241755165) (lf 3375457))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 7084360464600666636328) (lf 55528088969221) (lf 55528088969221)) (node (lf 106115624304824) (lf 8560118002699601379364) (lf 106115624304824) (lf 106115624304824)) (lf 1080992019110232232)) (node (node (lf 1006739467) (lf 6198817656675055681552) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 112161863598126) (lf 7181033515) (lf 7181033515)) (lf 15772262603) (lf 7986798647)) (node (node (lf 1224988445433233416) (lf 7084333434206809341976) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 3522847)) (node (node (lf 7896026202252887867526) (lf 112160655638556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 108861583835156) (lf 106115288719513) (lf 106115288719513)) (lf 843877) (lf 3244399))) (node (node (node (lf 13221798021) (lf 1008901984982138926) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 112161460944936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 130855037943876) (lf 13490495621) (lf 13490495621)) (lf 132507057873069)) (node (node (lf 81000834017453136398098436) (lf 8855193839290336739344) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 7527172400960118521908) (lf 130303739076749) (lf 130303739076749)) (lf 1062970472097464460) (lf 1693418338862825528)) (node (node (lf 29139004465171) (lf 109961363914776) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 118756383326216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108004270018969750) (lf 3408183)) (node (node (lf 10330573028832560988168) (lf 7084324430306089467934) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1414164371881738282) (lf 91270471270436) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7047258181) (lf 819744752043212816))) (node (node (node (lf 13356032135) (lf 963880277192015939) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 8855301941074556616748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1646665) (lf 16175194343)) (node (node (lf 6346382602072256233604) (lf 98965710602256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 7896125297933001785398) (lf 96218744414351) (lf 96218744414351)) (lf 6510190609) (lf 3293443)) (node (node (lf 99516339626117) (lf 8264898035527627112476) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 129751499767816) (lf 135801968418967) (lf 135801968418967)) (lf 119311441666201) (lf 3227973)) (node (node (lf 972878684850651272) (lf 98966650126366) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 1769560) (lf 12953559213) (lf 12953559213)) (lf 7449944167) (lf 918823944382414872)))) (node (node (node (node (lf 1597573) (lf 864780749256523806) (lf 1597573) (lf 1597573)) (node (lf 12751986830) (lf 112160789856286) (lf 12751986830) (lf 12751986830)) (node (lf 12819226783) (lf 130856380121176) (lf 12819226783) (lf 12819226783)) (lf 7584161833)) (node (node (lf 110511187370117) (lf 7895891089861657165840) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 8855256906177794457646) (lf 128105521160357) (lf 128105521160357)) (lf 119310502125705) (lf 16577896691)) (node (node (lf 10671497359) (lf 85772107743256) (lf 10671497359) (lf 10671497359)) (node (lf 16308920467) (lf 123158187999296) (lf 16308920467) (lf 16308920467)) (lf 14832836757) (lf 3490073)) (node (node (lf 100615582834823) (lf 100066027552796) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 7231952416195958210572) (lf 35737953542169) (lf 35737953542169)) (lf 1810637) (lf 3514795))) (node (node (node (lf 2483200005) (lf 963864889196724268) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 8264961092519480180776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 118758396592166) (lf 680003) (lf 680003)) (lf 15906726091)) (node (node (lf 11476787339) (lf 6715326490739862650896) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 131953073193006) (lf 11745452171) (lf 11745452171)) (lf 1679437) (lf 16577781975)) (node (node (lf 79724123619464) (lf 7084360455804573614104) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 131955757547606) (lf 134702322573477) (lf 134702322573477)) (lf 103367511432038939215151126) (lf 3309863)) (node (node (lf 13745439023113) (lf 131951865233436) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 134150351650836) (lf 101716973658265) (lf 101716973658265)) (lf 1990885) (lf 3252619))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (node (lf 30239724216359) (lf 123156577386536) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369543813) (lf 127557845188696) (lf 15369543813) (lf 15369543813)) (lf 132507057627309)) (node (node (lf 95118293049483) (lf 7084324422609508073488) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 112162266251316) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 13624729743) (lf 2023615)) (node (node (lf 86321931657363) (lf 8265105198911463276568) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 90169080578056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510288983) (lf 3359035)) (node (node (lf 101715094462601) (lf 7084333437505344225310) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 127554355527716) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 13691543628) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 8855337969871575646252) (lf 22542605918217) (lf 22542605918217)) (lf 5973286983) (lf 16175194287)) (node (node (lf 7527046286980775231620) (lf 7379562399781945344016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855780147877691534) (lf 8265105215404137693238) (lf 855780147877691534) (lf 855780147877691534)) (lf 7583899665) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 7527046286976412385308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 8707691939896383438856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709622395033) (lf 3342663)) (node (node (lf 1279072875734867980) (lf 8264961087021922041886) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12684992669) (lf 1998964) (lf 12684992669) (lf 12684992669)) (lf 7449927719) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 1008895937332641822) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 123155906297886) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 91270471270436) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789404841)) (node (node (lf 110512261177481) (lf 6198808649475800924176) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962468516) (lf 8265006131814288850990) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 128106595131529) (lf 16309182643)) (node (node (lf 10671480967) (lf 7084306412609045069848) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 112163608428616) (lf 29140480991253) (lf 29140480991253)) (lf 14832672917) (lf 3440925)) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 90169483231246) (lf 3825639449) (lf 3825639449)) (lf 6510338079) (lf 3309923))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 8265006128515753967656) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 8560262118987189125158) (lf 1728707) (lf 1728707)) (lf 1941613)) (node (node (lf 24740957888523) (lf 86871082516496) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 8264961099116549947444) (lf 59926403915789) (lf 59926403915789)) (lf 59928551661581) (lf 7986913385)) (node (node (lf 1543675923) (lf 7084369463003828371480) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 7305577260705321746440) (lf 134702591025301) (lf 134702591025301)) (lf 135804250415303) (lf 3391789)) (node (node (lf 48929945346057) (lf 6715371534432717832222) (lf 48929945346057) (lf 48929945346057)) (node (lf 833265998702641304) (lf 101165136543766) (lf 833265998702641304) (lf 833265998702641304)) (lf 1892547) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1008906383028650038) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 7084360466799689891884) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 130857722298476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080994218401956012)) (node (node (lf 112709673787525) (lf 94567664025616) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (lf 13557612686) (lf 1974465)) (node (node (lf 10537312403) (lf 6641539521041959993372) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 91268592222216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288969) (lf 3408193)) (node (node (lf 119307280490633) (lf 8855220868584682405918) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 118758396592166) (lf 1548349) (lf 1548349)) (lf 15638241477) (lf 774708756306296856))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 8855355984270085161004) (lf 57727112241161) (lf 57727112241161)) (lf 5973286981) (lf 16040911023)) (node (node (lf 17043571204103) (lf 7527172381168909221904) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176664227982) (lf 131953610063926) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1728595) (lf 3178765)) (node (node (lf 47832447000599) (lf 7084333436405832597532) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8707754990291166740488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1558297154291384394) (lf 3293521)) (node (node (lf 120958896808084) (lf 7527136360068471586846) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592303) (lf 118759604551736) (lf 4362592303) (lf 4362592303)) (lf 15638257863) (lf 783715955829489692)))) (node (node (node (node (lf 1335443) (lf 963862690173468712) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 7084333443002902364200) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 101166076067876) (lf 175926223028280) (lf 175926223028280)) (lf 132506789159081)) (node (node (lf 7379454313395251101828) (lf 7526974222785304559632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 8265042160611307880494) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1044945627757707400) (lf 16443547829)) (node (node (lf 1187857) (lf 8855193843688383250456) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 8855446071655795523656) (lf 64325255864357) (lf 64325255864357)) (lf 1098999269854691476) (lf 3359007)) (node (node (lf 118209782145159) (lf 109961632350236) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 129751902421006) (lf 106115288719541) (lf 106115288719541)) (lf 6510321753) (lf 3342697))) (node (node (node (lf 11074117765) (lf 900815593925050414) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 8265042157312772997160) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 130854232637496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13429734148749317144652)) (node (node (lf 24740957888517) (lf 6715371526736136437776) (lf 24740957888517) (lf 24740957888517)) (node (lf 95119232770189) (lf 7527136372163099492404) (lf 95119232770189) (lf 95119232770189)) (lf 130305886822541) (lf 7852597305)) (node (node (lf 12013723795) (lf 8265006119719660945432) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1114120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804116066455) (lf 3506479)) (node (node (lf 48932092846101) (lf 8264898036627138740254) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 129752439291926) (lf 499763) (lf 499763)) (lf 1925283) (lf 3383707))) (node (node (node (lf 11208351879) (lf 963875879145463872) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 98967589650476) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 8707836081472738623544) (lf 118210990497927) (lf 118210990497927)) (lf 1648379043718709350)) (node (node (lf 95118293049477) (lf 6715425569931664982032) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 105565330604086) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 6510190665) (lf 3195139)) (node (node (lf 10537345173) (lf 8855148809891132719132) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669479) (lf 107761266884616) (lf 135802102669479) (lf 135802102669479)) (lf 15101272279) (lf 3522881)) (node (node (lf 972861642219094152) (lf 7379508364282998194206) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 135251071254566) (lf 4094074925) (lf 4094074925)) (lf 15906676901) (lf 864780748853870616))) (node (node (node (lf 110510650499207) (lf 15033983072) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (lf 57729259970569) (lf 7584211053)) (node (node (lf 9961448974183116652550) (lf 8855355968876922372112) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187603) (lf 8855337980866691924032) (lf 3557187603) (lf 3557187603)) (lf 16309215443) (lf 3408145)) (node (node (lf 47832447049751) (lf 6715425576528734748700) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 90169349013516) (lf 31339772813337) (lf 31339772813337)) (lf 14765670602) (lf 3539287)) (node (node (lf 1288063580368977934) (lf 105563719991326) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228243487) (lf 108864805060676) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 900809546141335580))))) (node (node (node (node (node (lf 1138821) (lf 10469531676) (lf 1138821) (lf 1138821)) (node (lf 104464276177038) (lf 7896125284738862252062) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 127556637229126) (lf 12819292335) (lf 12819292335)) (lf 7047274537)) (node (node (lf 92918464454789) (lf 7084234350616960499728) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 98967723868206) (lf 128105521160359) (lf 128105521160359)) (lf 128106595147973) (lf 16175194345)) (node (node (lf 96216999387271) (lf 6641530511643681980440) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 8265105220901695832128) (lf 16308936883) (lf 16308936883)) (lf 16443400389) (lf 3277079)) (node (node (lf 87421443301511) (lf 98966515908636) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655849) (lf 129751768203276) (lf 3825655849) (lf 3825655849)) (lf 1843421) (lf 3408225))) (node (node (node (lf 1409392645) (lf 864785690750451747) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 8264952085320225423400) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 8560262117887677497380) (lf 565315) (lf 565315)) (lf 1080992018976014504)) (node (node (lf 9597722763) (lf 6346391609265000529936) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 8855401021365870575662) (lf 11745468587) (lf 11745468587)) (lf 13758980235) (lf 7986667575)) (node (node (lf 79724190736521) (lf 8264925054926368129048) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 123158993305676) (lf 101716973740181) (lf 101716973740181)) (lf 48934106488855) (lf 3178789)) (node (node (lf 7896026205551489900678) (lf 8855401011470265925660) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107875993) (lf 118757188632596) (lf 101717107875993) (lf 101717107875993)) (lf 106994141370981130044981282) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 11678277678) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 8265105207707556298792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 127556637229126) (lf 125907571875973) (lf 125907571875973)) (lf 130307900154029)) (node (node (lf 86321394720907) (lf 92368640737296) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884109) (lf 8855337974269622157364) (lf 130304812884109) (lf 130304812884109)) (lf 8707854107422429315212) (lf 1693418338862694456)) (node (node (lf 29139004497941) (lf 7896125281440327368728) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 127552476479496) (lf 1499191) (lf 1499191)) (lf 1108003719927611542) (lf 3424567)) (node (node (lf 10330573028832560971784) (lf 7527046288075924013086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 1343524) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 963849490866397200))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 105564659515436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4899528773) (lf 132507192058031)) (node (node (lf 7526974222789667537028) (lf 7084369458605781860368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 8265060179407863906358) (lf 131403384971431) (lf 131403384971431)) (lf 7583932433) (lf 3449251)) (node (node (lf 10537312389) (lf 8855193845887406506012) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 130851011411976) (lf 105015642742935) (lf 105015642742935)) (lf 15101272265) (lf 3162439)) (node (node (lf 1286173) (lf 7084369466302363254814) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 1900648) (lf 12953559197) (lf 12953559197)) (lf 7047274567) (lf 918817891968114712)))) (node (node (node (node (lf 1138823) (lf 900809546275553310) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 8265105202209998159902) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 134154915053656) (lf 1564847) (lf 1564847)) (lf 7047028777)) (node (node (lf 110512261111941) (lf 8855121781696298680336) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 100067235512366) (lf 128104447385737) (lf 128104447385737)) (lf 128106595147913) (lf 16443662547)) (node (node (lf 11745239183) (lf 8264852997332330070040) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 131954281152576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16443449541) (lf 3522841)) (node (node (lf 118207768879239) (lf 7527136358968959959068) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 8707691942095406694412) (lf 4362543157) (lf 4362543157)) (lf 1810589) (lf 3539297))) (node (node (node (lf 4630683653) (lf 963864884029186092) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 100066832859176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 127554489745446) (lf 1614019) (lf 1614019)) (lf 15906726059)) (node (node (lf 13624270987) (lf 7084261372214724771856) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7084369478396991160372) (lf 15772016811) (lf 15772016811)) (lf 7315497029) (lf 16577781943)) (node (node (lf 9731948684) (lf 7896017195049270280216) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447589) (lf 131956428636256) (lf 103916265447589) (lf 103916265447589)) (lf 103367511432038939215052822) (lf 3326247)) (node (node (lf 31337759301653) (lf 6346436652957855711262) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288604825) (lf 8707691946493453205524) (lf 106115288604825) (lf 106115288604825)) (lf 1876131) (lf 3375481))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 131952670539816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 130856380121176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307497500845)) (node (node (lf 112710479093899) (lf 7379472327789397770256) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 8855401024664405458996) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16040681615) (lf 1958079)) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 6789140484234552836104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287348761) (lf 3391803)) (node (node (lf 119307280507017) (lf 7527055295275178770462) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 134151425392676) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 9664225296))) (node (node (node (lf 40134926016521) (lf 13690830915) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (lf 7047028807) (lf 1958123)) (node (node (lf 7527046286980976582788) (lf 7527136352371890192400) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664260774) (lf 8855401025763917086774) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7584096273) (lf 3178761)) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7969876220142187741192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008925627905540248) (lf 3178833)) (node (node (lf 103914386137229) (lf 8855256897381701435422) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044384964764) (lf 2015350) (lf 864795044384964764) (lf 864795044384964764)) (lf 6912794663) (lf 734173611149213724)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 6789149506826970382372) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789388489)) (node (node (lf 110512261243017) (lf 6346382602065745772560) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 8855301942174068244526) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128107668906121) (lf 1108019665060905138)) (node (node (lf 11745222791) (lf 7379454317788934766616) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 8265105225299742343240) (lf 64324987412517) (lf 64324987412517)) (lf 16443482261) (lf 3473693)) (node (node (lf 100615985488007) (lf 7527172387765978988572) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543145) (lf 1163278) (lf 4362543145) (lf 4362543145)) (lf 6376054815) (lf 3178857))) (node (node (node (lf 11074084997) (lf 11543273516) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 105564391079976) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512800755778) (lf 107764488110136) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 59930564993069)) (node (node (lf 24740957921293) (lf 6346436645261274316816) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 8855256909476329340980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 130305886871749) (lf 7986913369)) (node (node (lf 10134659219) (lf 7379517368183718068248) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 8559955857719852957704) (lf 134702859460757) (lf 134702859460757)) (lf 119311441649815) (lf 3457325)) (node (node (lf 48932092846103) (lf 7084306415907579953182) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495894168) (lf 108861718052886) (lf 864792845495894168) (lf 864792845495894168)) (lf 1892515) (lf 3187075))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 7379508371979579588652) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430052551) (lf 134156257230956) (lf 14430052551) (lf 14430052551)) (lf 1067481769849749676)) (node (node (lf 95118293082253) (lf 7084333429808762830864) (lf 95118293082253) (lf 95118293082253)) (node (lf 25841409253391) (lf 7379562420672666271798) (lf 25841409253391) (lf 25841409253391)) (lf 15973564558) (lf 1843393)) (node (node (lf 12147925139) (lf 7084261378811794538524) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669491) (lf 6789149491433807593480) (lf 135802102669491) (lf 135802102669491)) (lf 53332287234073) (lf 3440961)) (node (node (lf 119309428007061) (lf 95668115193886) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 127554489745446) (lf 4362575925) (lf 4362575925)) (lf 15638241445) (lf 810737553325326360))) (node (node (node (lf 79791760605869319544422404) (lf 15033172003) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 112161729380396) (lf 31338833158153) (lf 31338833158153)) (lf 7047028805) (lf 16040911023)) (node (node (lf 25840603766799) (lf 8855337954478412857360) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 7527172407557188288576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761491) (lf 3244301)) (node (node (lf 30238650327059) (lf 7527055294175667142684) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 8560262102494514708488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3359063)) (node (node (lf 120958896808076) (lf 7896071241543333707806) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592287) (lf 127555697705016) (lf 4362592287) (lf 4362592287)) (lf 15638257831) (lf 810737553593761820)))) (node (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 8264925063722461151272) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 118758262374436) (lf 175926223011896) (lf 175926223011896)) (lf 1080992019110461640)) (node (node (lf 7379454317793297612932) (lf 8264843985735028801552) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 8855337970971087274030) (lf 1400875) (lf 1400875)) (lf 1044953874296258696) (lf 134706416615604)) (node (node (lf 1140973581) (lf 92369177608216) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 123158724870216) (lf 64324987297813) (lf 64324987297813)) (lf 1098997070428668052) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 7896125283639350624284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 82473304375316) (lf 101717107974313) (lf 101717107974313)) (lf 1585320401457348696) (lf 3244397))) (node (node (node (lf 13221601413) (lf 918829992434565166) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 8855337967672552390696) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758963909) (lf 108864805060676) (lf 13758963909) (lf 13758963909)) (lf 13429734148749317144620)) (node (node (lf 42333143932933) (lf 7084306408210998558736) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125925) (lf 8265006135112823734324) (lf 130303739125925) (lf 130303739125925)) (lf 130306960629901) (lf 7852466233)) (node (node (lf 14161207443) (lf 105563317338136) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 101164197019656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108004270019068102) (lf 3391797)) (node (node (lf 48932092846089) (lf 8855193846986918133790) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 101165136543766) (lf 516147) (lf 516147)) (lf 1990851) (lf 734170311808974864))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 8855256905078282829868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503909063) (lf 8707755023276515573828) (lf 15503909063) (lf 15503909063)) (lf 16175194347)) (node (node (lf 112710479093893) (lf 7084360451406527102992) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328850567594852390) (lf 8265042165009354391606) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7583932489) (lf 3219847)) (node (node (lf 99516071190661) (lf 86871887822876) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 108860778528776) (lf 135802102669463) (lf 135802102669463)) (lf 14564384969) (lf 3547567)) (node (node (lf 972878684850667668) (lf 7527082316872943042590) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074909) (lf 1507384) (lf 4094074909) (lf 4094074909)) (lf 16443547845) (lf 864774695835664408))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920724715757726105608) (lf 131952938975276) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7047159881) (lf 7584211049)) (node (node (lf 87420906365067) (lf 112159850332176) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691405331) (lf 109964048269376) (lf 3691405331) (lf 3691405331)) (lf 14430134419) (lf 3457297)) (node (node (lf 84023517546404981246148614) (lf 7084360458003596869660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 1146892) (lf 3825655861) (lf 3825655861)) (lf 1810525) (lf 3391835)) (node (node (lf 1288081172555022350) (lf 7527172388865490616350) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575607) (lf 118760409858116) (lf 12953575607) (lf 12953575607)) (lf 16577781927) (lf 918823944650850332))))))
set_option maxRecDepth 524288 in
private def p28240 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be63db86f88f27169c3c9865d0f5a1e926cec1d11b39368e0ea8da1806a027a3a6c7bd0e9a0f12264c58d09911d9e2fa87668b4b16942294cbb83aa00d404d472f880a31e2127c0510e5e093a3a8c2191975148e01a80988a3f147c2bb85228e5f1d443974d958ba61d862f986208e0b12546ca402f805e04d421e817f0ec21edc3824d9f8af614fa67ec42f007e33f26cec53906be068a6cdc4a309ad36661058d489aff17d4218848b1afd364e2db801e99fb12f422747678baa364a377c6ef0ecd1ee621885f3091633f21b4c19103c50d8e1b1836907a51e463dc87910b4d099610c82649b2f17d42438d958baa188a6c9c4870c3d36461ae826499e3072c6784d23821e04c23b6c7130e3d1d8e6918762849f08442f7824e8ea31d443b68d289b1f10441054d8d89ee151a377c7b70dde01da299c5330af91e5e34787969b17158467f468d8d1a177c2e14d89839e015404f43758bfa0164231437386e60f341ba4d878066049c6a34d858ba6188a6c1c405195136060d281a30012043404d46fb8f5a1bea6bfc53708c535f60048005033d1e9e00281a08e0f1e9c3834d7b8522125c0504345846e05ac1a0c34507920d026bcc4570a7d32ee0328cba9aef05742c7851c9aeb2b0c6b9c3d707b229720dcc0330132003c07441a7834e2e8c0dd8bf4834f06e40df8ba68347069c00881a29ae335c46b98bcd04ee2fda6b9c27b04fa2f226b8cb47167e09e459c4d6f842e00f41204d6d87ee16546834d6b87360e5c4964d69894613525cfcb9f174e2fd40d78bb8973f35a45d181b7173d35a60de81b11769196609b816c8cab161c2b385a28b5719642d586548e6f1eac39b4d6789b2134c057811a9acb0a841704d638bc609226b0c58f03e5357e284857c9abb029c0724d5b8d1a1a7a6acc68d0bbe1a7a6abc3c704193556088801e9aa7064c09e83430765099e204840d04cd3546203836c9a9f04dc0d0479d8ea21e726a6c5db196108b61078029056a08b26a5c58f03ed3526053811a9a8f029c0744c9b993615f26a2c1551a71350e10c8d418bfe099a69fc5890b4534f62008ccc9a7715e426947b38b0e168a3a3c7b30e8d34e62c781f49a6f0b2c16982a901cd331e2068cc69a6b029c0734d3384360aa400f4d2180963482698c401084934be08481309a5b13e434b4d2b8026170a694c5ef08a710a42294d27843217ec2e14d2580a603ba691c7b90de11dd63c187749a4310a422980750ece1edc3774d1f854e0bb268ec5c30d2215f2686c5990db10b1e2ec86850ca234341634d1b8922187a68cc5f10c410b1e2ec86850ca20b1c6884d1787ea105a68ac3db08311ec636386e78dce1ec2689c60d049a30ba21dc42708751a3e3db8766897f2f1c5f3826f17a112e602a809a858f0b1c2ec86850ca212e425f83298a0615f2163c6cf0d0a176432986511a2612e425f82c1058e168c2be83d30db21a3c21283290d3d344e2ec86850ca234462c68ce28def109c2e284770875031606286f70e51343e15383d29a1b12dc25d85070af903be15380ad023503ae075800701dd32262048c889a0f341c2cf4d0b8b1a10fc2614d0987f605c41004d07883634163c5878d0eb5340e29686df8ef61c82051c217006e1784199828b048d0286051800501411b7600186df0db91c2e3d9870a9a03103c3684cff89ee150a67ec53508c533ee1b58ce685cb02b4172811a99f317f4346835f0d6533de18583d299eb16342624cf386060dba678c137034933be2178217008a007a676c4f70af933ae2c6857c99d3178c022844e99cf1a343594ce58b12338e25184c299ab08cc00f471d99aa1c72670c2670bf617fc3684cdf8bfe099266ec21904cd336e09e819e99b304dc0cf4c718b1631c266bc3ed18dd33563de878499a7059c0aa801e99a305440b0801e999f16e434f4ccd854e0bca637c58f18dd332e2c6851a99930ebc6564cc782320832662c2190c02099a661c5890985330627b85208def1eb437b4cbf964e1b4c59447038f4e1c0a3cfc7ad0f3d32f63dc87629977180413247778f7a1dda65cc7130f0d1cd63dd87348ef71b9c3bd4cb78b220f9c0fb4cb587ca328a639c59118e51d063a087b30e291e663b187b90f3132ce3068221184132c6315865298270a9c17746bf8be6187a11ac2a70c9e08d416546bb8ba61a7c2d9861e8c4f189c35d86bd17e9189e5fb86bf1815189631285a90c4d1b065fc8c0f0d82304a657c06b167932b61f2842499570ebc2124ca9875631da653c0df03ed329610d821d07a5328e15382ce99430fcc6464c9f8eaa1c4e3dd8712993b08c41f482c8993704fc105473f8f761cfa21ac433086a15f2168c0e104760b4264cc3031929325e1ed899c992b0a9c1f483d2992713d42be4c9187d6056c0fa46ed8dda1ddc2964c8f849a2f42646c2fb06a1322e0b181e499130624105475d81ee2e5a375c6eb0eb9321e0c681e28e731ef439c4c85826e007a641c4f70a3932061fb841b18ff080c63ec75318f71ef438e47238f1a1c8a63cc3a918ef0f8c2124c7587d20b2a639c0e318e30fb40fb471987ea1ba61ed841b016e1d6c0f686e90e311bf638987bb0df931be0ae81f4883f16e42d8820b03160624359441d883e0eec20e4c6d8b060f6c0f54c6b8b2a0fdc1004c69812e0792633c38307e61072632c4a909a5) (q (ReplayFast.packedGroup 6 0x78a767c58b19213b3606c81f29d0b0bec7424ecb8bfe0982764c40508493b1e27f81409d8b10046554ec388c235a2760c3e718dd3afe37386c49d7b017412f4ebb849a0b7a75cc75109b13ade6d3878b06dd3ad60c88370816312ac0584eb382b607c2758c401195138be1508e2e9d5f095412d83b49c671a4c7194ead80c2097a755c5dd04851cf6391873c9d53093416e4d3987ce34e2190c3c306413a9e35086c89d4b094c1774ea387960f1c1e4825305de1b2c1b74ea18a6a118a74fcda709b132de06c8cb69d3b0a8415d4e9b8946130274cc66d021e135a745c6a706a11b962558e8a8b4f1b942d34e978d561abc74ac64b0c8a170a2d2c3ff0b491ebe3d786c89d270e8c2124e9184620c1419d4e7187da035c0f8814d02b201e40488d331ce13a360698e8c9d1f0a9c0878679081e0bca746c0c9003d3a2e08180b09d130c0c19f4e878e861a9c1284e8587f6165c0be86a7040a0d44741c7470e413a062ef844e9cff0984662867309b139f62fd82609cf719ac20782ef00ba0bca739c3ed1ce539e633682ee9cef09b46174e758dd61ed2739c58b1c9539c606b81f1059e0b240ac8e6f8bba091a736c15b067d39ae27b85409cd3117c2e14e67849a0d3a732c163067d398e2c38e618ad2168a728c40d1ca1397e0a381ea9cbb0d0c72dc3d10595396627b85189caf05a40fa4e558b163752729c17506a13946085820c9c9f17dc1304e4d8bc2090a725c0d703ed39261648e4785561942021c0431a3539162ec869f1c8716e43284e4187fe0e7463b4e3f8082090271ec25305d938ee2eb82429c73162c0fb4e378bae38d601b82449b7f123c6df4c8580b63212719c139061d38c601e813285d701741754e2f8e9a1ccc15d443d88ca10f2690c0411a4138b61318c9904c91bce1ff8ca88c630ac41e940758c620ac2011c0230bca048c33f86f300e938ae298857c8f2f17943cb4e238baa388a714c4cd0af9348614685d70662091a21dc5cf087517ae2f5802302463482713c4a50c65389618183709c47121c22746018c02098a710c057013d387e37a80c28973073c25c4d89892e00dc1478d889c3b17841234e1b87d2328a70cc1850281385e2eb82449c2b16346d94e1389f605026e9c5f11ba5384601b82cc9c1f0994131824719320912706c5e3048d382e2f182449c1301540e680989c0f00dc1204e0580b2123c04e4e038072125404e4e018e8a0d426d4c6d908421b423d5c64d0d150bae17587aa9aa7007c0c9811a99f7094c08c81a28def354c37b450d8a1a36a23b8c5ff19f516961d2842481530b0431780a8805700ac25885a48edf167c37187868b4b13cc3b8876f197a1a3c2d24dff86060cea6fec5ff04c537ee1858d2c9bf30abc2e14df78af6135a6fac5b10ca102a605482b09be7060c00f49198a9a24626f8c40304191d3e3a784f29bdf102c1e94ded8eae10726f5c71318d937a619a85189bcf1b2c26c488d8ab21534446479788a619fc3cb4de58d1e34a26f1c6910d65378604f8033025d377e0ab81408def00ac37b46e18dc203f26eec0391bb717542274dd986060cf26ebc5f30c4537561f381f49ba71a1c30f4dd1861205023d6c7ad18391bee2c881f28dc31bec3704dcf8a361d962bd84c28e9f1d3c3b24dcd8bb636ca6dfc0590f05360625380b0887332f421c45a58b4a10ea6a9c7991aa525062a685591281354e2e286108bf317e423146f789621bda68dc5db089d33862bd84d4994f12ac00f4ca1818e007a3dec58b03e51eee25584d48f6f1a1c31247ad984209cc60a47ab8bf6098a3cac41104191e36204820c8f17180423147838bea118a017c1b1005d1e0609b8d528eff12246df46c180b63602163c62b058d1a3610c8ce08c4f189c360442f885e1a323afc5d51a3508ae2c88ca6841f083c1154229841e08a2117c20f045d10de21384368873109c21c425186f63282108c21104a1115621484548e971d7c3a547258ebe1c9238dc75f0e351c3e3af870e8ee71e343c5470d8f1a1c32372c7830dc91dae3c1876a8e631eac39846ff8f561bfa371c7bb0dc50f163dd83c48e871ef43a1474f8f5a1dca36dc7b70db5169e3ca85a68aeb1e042ba46e38efe15d21e2c74f0789000e37180028dc31b8400146db8db6000a372c6e50005372e2dc86529b93162c2d14dc78aba1eca6bdc1d91af50dd6218837484cf08641334d63842e358a116c5cb045934a60288d289b8b100465642e580ba0b92158c21b0561098e10c826284c308641304249842e0922123c217048d090e10b8242848b085c122425f8432097a231c43108c50c3e10e830e8483085c120444f885e113a66fc06119bd369e2fe8da6998b01946624ce9885e33a26e1c4f70a7d33e60c0801e85a714f467c42cd859a0f2c1694dc18af2135a6dfc0390862177c22785130a0e1e926dec66d0d1536ee24684310a6a0dd26dcc62b0ca136de2bc84d499fb176c67e4c99880e32626dac057050a1e726d9c4a30989337e10c836b19bd1e5e3cb86109b6315ec2a34daf84320d742ff82609b5b128c269479d84321e726afcc9f0829145628a8d5e887b109c21e4d4180c208641b58d409b23044c00f479d8bfe3642379c6f30f3a18426d5c6791a0136860e98da09aff018c6bf4da98a0a15f26d3c43100c614f42314da58b1a14723d2c4a30af9) (ReplayFast.packedGroup 6 0x146a3501587d2102c181815b07a60cec15e81f0a027018413150118976342a0b2c15302ca007a807c4a30b221a442694e0f9f02383a806cc7d03f9402e1cc8385127140261e882eea00f327c20d500583123daa7dac58d1f69400e63e841aa0030fdc1cc8f3b1eb13e9e30e8fa69fff1a747d54ffd8c2e1a2a7fdc6171f553fe61cb839912353fde1fa83f713a53fd6785820a9fe70e644934ff19a821a347f7c05d04113fb6346805d041937e620586d0985309341c08c28929b0f441e58df8921f25340be890e9fd70f441e5833c9e43053c00f443388663c827f4c20b19360692576c93915da05cc4f64697860e1a5a7f3c33d067e0104122470d8e1a1d6a666c40f0232333270dc4a90c65383e15383e918260bcc70d82cb0432029c02e82310476383c64a85b51fcb0c1400f4fe387d2325465283070b853e3e2c6843f1f1e14621a5c2dd069607f27f0c5e50ded3f7e2c881f89f571abc7d54fdd8b1a13027edc57b09a53f661778fcd05e53f5e2fe86b28d2334042be85fd0d2214ec3594fd5881e1abc3558df89fa700fc2504df9994a37e41e942f785f20f441a7824b05ed3f161fa8fc49fa3092c1a94fcf80ba1e727e6c05d04c93a5e0fb81f50076351a678cc9f08392f765ec8b9697b719a42058e970da12f6651a8a9515b63af4647479399e20d0a304cbdb17ae2f745ec86290bca182435187929f972dfc08f8b969f93017414b4fc781de352464e4fc587e62a2a7e1c12316fd3f062078ccc8f530c1c1e947758eea1ea27dfc16306853ef62d685a90d6513c63cf8728890f11945f58be917a218a42f6865d0f521dac3ba8d2909e22f8c257848717c13eee1e98ca50556170a79ac4331e690d561f4840f0cd60a9c6098e7b05960d543684fb980a608227dbcb3d17a2015c12f42df87860b7a7dac43f09813ece05682b09f6310fc2b5851e9f5f0c941e94fad88221b420b4c16903f13eae35585c29f5316347c94f718b1e3dc27d3c253012e0a6a713c2ab1c4d3e960598ce29f470d7c1054fa18cd63e82769c56b1da53e8630e868a9f3f165c1014f9d8cd21b427cdc3f704053e661f680e3059d3e5e07b817103f919c63388e269f2b10241e94e8b82de3a2a7c9c43f1d35395e1f58e569f2305f42cb82009f1f15ec2604f8d9c16091401b84a09f17196c16f4f89887e147a7c3c45b09b10b8617087390ea5197e32f86650b853e161f581f49f0708c414e4f8187d208f4333c2a70595198633086670b8539c67b38e708057119c015479788de1e5a03bc04900ed1bde23b86f69b9b128c6e64f25850a3c924b1c04b12c53ad62058eb49deb13dc77a4f7f820e3baa78dc5971e3539b61f58e6c9cbf0f7c72f49418aaa25027bec3e11e3110ee2c48db2806300c421d4e4b87da392a72bc58f1cad1dc629c8770858b17741624e0b808a382a71bc28f1c6d377624a8ddc8f1701943c54d63808a358a7bdc4031e013de6207867504ae304a190c321056d3c662c28f189eef161420c8c9f1e313dd62c183df0ab2167c65c8f0c9ee733a467e82c89ee307d40fb80a719a53dbe0b381f89aa3094c6a84f6d87b210527a5c5851e953dae2068119040d3da6269857d0bfa14ec2314dcd9b9a130a7b3c0d71d653d9612b866718253a7e208810d0da23a7c1044f6382e231aa7b0c5930b06167a7afc3990839340e68182009ebb0f3c1e382ca9eb70fac6374f598b2e05cc1004f5781e2080a7aac10d041938f62038e3c9ea70624204836c9ea30f441e482310595396e1f48e5b06793d3e02e8d42897712ec26b4f4d8b2207da7a5c0b903d912ee6a4805f09a50b1601e82c5049112de25b84bb0af90d56140879c86a70d541df835284cf099c10542c38bba0b0c1224f498b1a128c6764f478ab615642a98b169d4317f4750479780a21e5a695c05b0351005600a8d2a9e8300f47a048b78ba222da7a2c0410a3d3d0e01d812a9e83177416282449e4b07347928e0892c711ac229489592c6225250cc5ed0cfe11dc13786f692c7286405b89629e7f0ad41368a189e7b0f6c2c18d6c9e7731f420c460180ca1802011c4830b8e09ec0114f398e6e1d622f5c4710bd53cde2d7801e9e6b10c426948b78d12188244dc8f5113603044674895912a230c06088b69e670eb41494ccf8bee1882378cccf0ca501ce37880729e6315842314d278c56349a797c23b059101de13881bf00ed3cb62d886568e5b1cb43b584549e5700e401a851a9e53143c1a14f278ed61ea2792c35b1af93c8e2ca8ef69e4310c426d4f1f87ee106278ec489090e0a5a78dc17303fd3c6606081ec9e2f190c32485c29e2b176c2ec85189e271064788c7470ead3c3e2c780af0af93c362c18e5e9e1706540cc801e9e1313dc2af851a855b0ab41794f078812066c1054f05881206241034f0383160822780c18b04153bfe2048197040d3bf62c18ef29df7160c7798cb90b3d3be62bd85429def080c38ec71d0b3d3bd62b08ed29b6336c426d4ef387c202dc0f64ef184a60bc2777c10908c21362776c6570d153bae03d81309dd30f1c1e58edc9dcf0f6474e4ee581b23b7a771c09102650bd633c82f185ea0f3c1784ee181663b7e0ae8d609d670fac7594edd821e3b6e33682f29db3024414e4ed780be118a76ac25306e53ad63588eb495630e3c1c28ab09da7057428d4ed1831e))) (q (q (ReplayFast.packedGroup 6 0x407a393c00d161a0fa420184248d8b015c13246c1801a1cbc58646a5853a0a5402b8d428d1f0e645ef400d8826003231fcd7d1c1118ee3258f808c6f103433586751fb118260b883508b9b05bc10545a787a20cea0b4c58f02d1121e20586b11f3911560308db086ab16446d9430199c21502006ce57001900b60b88bb2801b00b418086d9023a0a9c207866b06aa414c7b282f30c9a192c3228c9d1fc6003469a4301805a01a464c900b17bd0bfe2088fec854b25445558a151f2e2bca14fc305026e0cea114d06515e5083e1e88342805b1b6408e806907d20bfc3a9875518f61ce43898301046200b47fb866904520e7c10783cf05961934152895115563e5c50a420f873e0de45f58231178e09a433d82b306221b44350829f17d218a42e5820f0e521e7c31f429f9fee193475d82a484533fdc5ef900b0816169a016c231178e09a41f482b306221044105820d00b60a7c1cf8fed17a219a47d68beb0bda121c169833517c62e84028802d04521c9c3478de508aa119429286c119ce185414b4487978e2fb43c085cd034a083c29287270d1e14f45f1805108a90a7e208820d01e2082c02d867b17be402c7f9830307ea0f4c19d829f05ba19a41258293052a00d4344848701350c0603482ff1ff20c047fb8bdf076e102c33485a78da21ac42d346078d621b422d3c75318f625445958f5914290c060348301076e1024105835f1f390c060348ff917bd0bfe20e839912a10bde1e68608854b262c1ed8ae6845f08c41664223830235520c4c64d059901a6117806903120c0c1f5840707a6056c1d0833b1cda178443e8fd506de0b9c813418980d208bc1d08303202a29f41ec818881e717741a14069845e01a407986d881eb0abc70d40f382b60fac579887710f6103c33583f3070a10743a987550eae31ec3a187350dce0a9453e83d9198e28546d5904f0d422c9c05d86a501e203d407982f707a60a7c15d82b70c6e18ec10f833b06860eb434c8a4d0d8a088c303826f069e0bfc18085a68d4b07f40b7817d09c22cac58f85650d47115c171cfdb0a810a96335840f10fa21e464a8e0f18260c1c74a85ff1b550a8e1e786d084ff12a4337863280d31b64034822e844b3ce4773417b88ae126a034caab15e60e147e283eb083a1d4c3a1806914fa0f64150896f142a19a40bd8411041a1b441e98111083e0ac20bdc2f9079a3c041058e8b165501a65798385155610743ac87310ea61ce463d887b10ee19ec7e28f510e560eb48328a4d0f42285407b81fd05ba0b8c80c817702f60a9415186a50d4619743d186dd0f2201a4112827e8f430eb43d0472b95562bcc0ad83eb0676087c1189065149a09fc033806f163e1cac50a80f7204207f4595816f20451cae3958bd09ea31d0c63d8aab10fa21e417c83cd060e41bc50a9021165619a436886a10d5a399c74a8f51149941be18283cd1d66083406e8d54a0db401c7a5506b8b2e3202834c0b716fd418e6d58fd90bfe0bba802c237068119d6207867505de17fc7d64ff18d4236aa7f7c60d17cd1e86647872b882239f47f88fac845f08bc36c4609860a40ba117c22f07423fba117c72b045e0eb4829866b06f219ec4d5841d07b62bcc53e87530eaa0fcc05b8f7718f61c4c65f906903d908be395837903563f1430487a10ea61d5438987351f8a08bc57946098e560eb41bc841d0ea61d5438989ab07b63d2c39c8fc50cf6047465f8af310ee21ec5558a4d0c9a418c8328a1501ee406417186a10cb6128c73f84bb09a618246cb84c89fdf1cac18189ab1fde0f6c75a866b1656401450a83f70b2e106c3a9875518f61c4c1018f4b01e2366c5934fef93560f6c1818fef03132aac53e8eb507ea0a84595841b0ea631ec39c9021142a06247a98209049603c416e4fef93560f6c1818aab1d6a0fd4595841b0ea631ec8108a150cd23fba834c5712096285482fd05f0405419e0af833a9d771d0c4d58aab142a0f6c16c896f81ee0d2a3d0c4151eda0f6c4b7472ba08a2bca31ec3db1e9508be39c867b062226ac1ed8f4b155629f415080b7056e07a415d85cb0e9a00b417f814b0e061e84395863d045e18a475d5065949a09345555063882219a452689ab15561b447a586a1164e417c80c50618cb61a847d6505f81e2366a82ec6690975416e01f851aa0b3287c07b89bca0a70a9c3368e7b081e414c6d5505780a6016c0ee505583a2082a829c79d1825414622b84d8a09f19ac807504b8cda412a2bbc5770af6131a81fc163060a40fa826c21f0681412e08c8d9aa09308747f2504784ba304a822c38517bd333633c8ccca0870aac1e9434b98f61ce41a5874c99f3061c67c504180a60272817cd5504193f7e0718fde9fdf0fa41818fad0d5e40bc7f7503f8302384a6aac1151aa940f60b78d8aa0770f34368503982fa165c81bc41518fa080280cc7430e7209341c090188eff1dfc28d50358ac213dc6bb4f69894602cc67a43c39b36128c08a8f6885b30f0c16c834ea0670ff41014d91822e3642818c305192940be118901aa05b15240f1502b8476057c1a050298cd63332813c30307d6056c736833b0bc23f546805025846e007a811c56503c1408607b83fd1f3d3fbe7a981891fde098a73fcebd1cfd407e5cc8ebd17a5407639b8716a037058c19d50199cce0f0c16e4ae793163d2c57350179a92) (ReplayFast.packedGroup 6 0x1764378509783221ac46c55095854e328c849c2cb007a42462eb8246a11f174c31085b30d3d42362eb82cca11741942bd8d0aa113193470a4f139e260942843c5d50a3d3f362fb8fcca10b0fcc20c4f9187f63e42706c71303d501160228e0c9d0705f42cb83511d060802841c00900220262840c2cf059600f470e507f8032002c0734b5596aa2fda833c03d00760cea802c121167918fe1ec82b88c5b0f6415d44db8c5a136a263c00f000a03a2016c23720cd00360168cc7001901a62c684c70af61482006c00d14fa285431f8b0d00d20f644a8907f0db20fdc1cc84150ea631ec7ac9004a0ff18fc586806912a228541fb800d14fa0f640168af3070605c420a875318f61d0c0fe80f11b5619e4350835304960bc231fce410c7d2d5e5ab8037067518fe50a8af320fe0eac1d489510c7e293283fc02d18ef100463b463f823a05c40358bb30c7e2cf2807c679201d41f63368d9aa0f731ec0b781fea0f315cc2965077823241d6251867909ad41ce2eb85d3068141c622b8300941f05d40b88a0e9d733ae417845b18b7216c4359506f8abe13dc832c43f19951ed62ec86528e971d2c3da5059847e0d02829c5ff0d651ad636586b49c1f086c10c82ee864f36441934bd9895233b25c5cc3b183a0ad45c54b578676178412246b585ce0dba33bc2b11ab916ee27b855f0b1a10fc28c45038ba218842d88652832f065c0c9801e84c3098403082ec864f0bc4156825b003d0ac601d803d0681098633b82f2834f1ad45f3402d801a069c08e802d073e0e84181840b1c1e2cf41308aab07d60f4c653800f00ae014c158866f1929098608e905304c100b672b800d005a09865ab8b7e8373163467641538946342a016ce57001a00b45ec8aab0db204740758503172e357400480051a921044251866909a6082c368853d034900b620281a707520eac1f1800d194a41940dc822b0b22033c0fa8153064e0f4c15885bb0b62007c1309027005906e60d383a90756003408e81b920b141960d383a90756003408e905320b3383c59e4075815a01d2707ce0f12a1414e5eb8033001e0392827c20b00aa2f5a5ecc1a700d20eb45ec4225844a407a49cc93901350f0e1e18faca09b128c33484d69ca71a9c729502f89fe15f2813c435205d408e22b8d66a03f0f6420d4f8b84963e2a80ac72120171c2c0e15005890e2caa7fcc0631ad139a626b84d9095239a22f0c33b0bc20cfa7f9c669094612ea7cac3031f29069e72b81a69f6f31ec78d4e0f80d62932347c295053a015c66e41a7834e26aa152c15f2009069e0d3841300d21a3c4a841a7961a069c00683e3155629f45ab83e10542383c1528fb69fdb016c0cf4fb787c21c4439981e91f6e0ada707c3e1067a0cfc10f81431c1d3f6e0ab8d549fab055c19f4fb985420ada707ce0f03d13ede0a1904c9f2f014c04c42a585f20c0c57983f90e99069e0d382a512a21a3c5864f939a9200146ae4f818822082c7a8c66909463eb4736cda709a5140e07880f70f2a2852152c069161900c62578030834f26ac55586d5054a360c7368951165e02dc43e83e105420f8c2018ca51ea21c5c7798f7d03d215fc593814309463d242be8b2b0a0613ec2a9820d034e2e146aa803316893d4639b82bb09da139c31a8b1f1f522c9a792c4a31fb939de1cd81c4854b360c55584050daa285473689ab05420ff407b80b7165e39dc63d8739054a07f416e816f0496274a75dc3031d6939de1f087110e663bcc7a58e9d09da15fc59386351f262c7a736c00d14f9383e80e82b68e5309343944de584f230ba681cfb307a52d6e05784a90c612d5e53e80b713552d2e5ab8b4b04f22d6a393c72717ee407c13a8b3e98431c9c59f8bd304ea2fda4c5c5f113151ec63d88756982b165c6814bdd9a92001469a4bd995b628d454a8bd917ba323c07b825f13f2061c1044b4d969a308473b8b62969b2d3413a827b182936c622b854096ab09bc5e946778cee0994176432d87a20cb4165492787d20c944934b4d969a09bc5aa4caf88b21362545ce951c36170a50fc6791b5617fc7ec49ed89a215124e9c30306d924e602a8fb8924f0afc1e9402d924e00b449c8053172e416407b8c8f13d9249e02a805b143d00b65458927005a274a49cc939123628b401689bc943f287c49c9059172d24e66478caf1271350e105805b0419329e04c8bd7006a07c264acbd1172e0b6c5f54a1f943e32bc4934bd7806602625e2cd55040d2cee14f8055033d2ce630a85c295cf3464310898b8be61b424b7c0ef1a920b3a43bc45709a51e8e019809a8f4317fc02e82628f3f014c04e8791800e046a395c72b04ee09c45e2472b967609ac59c47278e4e09cc1388b468e4f2f5c13e8b3a8a2f170c28b84348d831d0c38842299aaa081c26b8187194d088e1058223041900360068b0d0d820eac1d4839d12a229340358727080208a2393c00d161a1b041d58951073a2bcc3958a1502e20ea4526806b023a1c9c59e8f2517651c9e393867918251cae39382a7001a2c3436083ab075229344a8806b07d204743958b3d192a015c04c83250f0300cc164472b8e4e0a9c08c82ec8e4f003458686c107560ea41ce8a4d12a201ac114c2291f6d1b06360800d1c822c32360c6c10e4e28540068b0d1b8a1caa398c23d1cb51cae5798a4d155608a407b8729870e)) (q (ReplayFast.packedGroup 6 0xd0432b818302be3cda72ec3e91cb90ac62e985d70b5e41cc1588bff0265378e00580ec96b70c0c2058d7116b514ee71485fd0a76378a72dc3b7122e2fd445689b49be71aa43568e949bdf0fa415f823b1fc935c62058ca517b526e613a89b897ff00d4790809e93cf22a45f0847916790ac61588e5b01d922a65f48beb17c62f4431485ed115234a24dac9e7072e0e144da4bd597d22f84257911880572ffc5ea8c05170a01440154c3588161aac85b4b6b852e0e7c346475196d61d42619c3e9045e08c43338bdc984f0f6c1ec897291533c9c32e48939ada22a44598893114e30961fa90fa8f5328e436685350f51306e0ee83489663047c0908b309833016401b809c982f331414b4b6b890e1e2a107c3e90d1217d4107862296b340145cb48b981d63f2c30088d9192a365c25f88b88e3b165438e820091b303ac7e58b7f192a23645f04b5387ee31fa5a7cfab0da12d2e34c87b0865f0cbc7d74a39860637ba49bc1cd02810d2605083b71ae2245c6058bb917aa2d145fa8483069206cc49b427d83ba0cc40f1423f842e0c0c1d08fab06da08fc6f9427b94722302137cb5304fa2d3c137827b169509f65a9827d04e62d2a5a7cb4f04ea305a5a9cb5316b209ac13b8b4a96b330cc1368b6a96a7309460d827116a5230e27584dd11852d466138b5104de09ec5ac4b5196a209d460c4c27984e2ddc1368c34922f15642aa8916a28714e410546f798162ffc37b8b84a283017c36685fd00361aa4231513f8cd2121c20584630d5e1b4289ec11b000e3ff612285e89f873f0c59e45e997a22f8425f8b7f17ce17a437b46498c923ff289dc3e90cd21b3435686a9194a3a5400d9131047a2f7416641a797de069c5f6513980be17f429d84628f2f2f445f58be30f2e2f9a00dc5c31c1e006a89bc5d7041f174c69b82cd059600ec1075135860a44d251cc4e5147114ee29d8e28a26b053c0a05133831615942a05131854e18ec7078a8aa25f118c6b346bd97da2f7c35e8be69ff719a42058e0f0da23cd434580f51ff544b634584990bb6195a895c26b178d20ee07b883aa253160450651278a36147471185df1dd944962aa88ce914b22944568581154a2bac3948a44a24733a4199851ea24316045824fd7899a1a4425d47a98da21ea47eb511f89d62c523d8c7b1083944761f59113994a3f967f283d2989f22b488942db85b6313a88dc05b00a60782799c231045e327434483cf0d1a0a5a456c8ad1e452a261188f32915b3bdc1fe83fb1511229688c84e5115222b439488a4a233273c4f58729137503be86085fd00be03bc4b787a91d293d3606c8f4c8aaf29bc2ab8922a2272b7488989cc91b312c446c511187ea0f641509111203d445e79d8202a22b0ff479149e7936e0e1c4f3511387f23c8c4fe51118e9a1d4a887c3f5203e272a54dc4eb09ca2a6a886c8771fae134a733c3f91ccd28c62aa8a30a217155450251098a9a27da883c0d70265441633480531e6a007a881c5951f353bde2ca83f71ded44061828e12a1ff164c6834a3b87320e1449d45bf8a9a155451d429f84620a7a2dac18b044616fc2da86b285af0ff416b50fd8946036c67a50fb9efa327c80f50f9821a1e5271ec0c10c7238f287bc3fd1eb1010616780411cdd43d60308540a1e7154c0b990151eb143c62c78e4a869b100c7aa42d798f61d0c3a681fd05ae0d32576cd6f1c7e07c2487c90f15d918261fd8608a1df17446584ef58b1e3bd2695c2e506c50c3e1d183a9061d006e860801b0b851e460298791013500460088d2a941f00447f6490f941e243a876cca51aa93c4e2e8829486cb03740ac81f0827b0d9409e479387e63c4a17bc35f1e160bdc6738792a1d700dc04c50e98aca36c2008c0170022046a68ec4351a39006e00a801b0235439e2688498a1cb0a5414980970c3d04f609e90e0a1c70eb411b808b05254386349830e9d070fec74142df849a0e1c16f8e66a1bf3c041e38c6ea1ab16440ac90d4a133060c84c4fdf87da3f7a866c3ed21993dbe2c783ed01ba3dba66dc06119b54376201820aa1b739347558d6f1ac638fc03450d984422f1a86bcb811ade2f2286ac0df03e5434e2c78ceca1a317f468e46098e421d1c30450cf85420f741e24f998c9a3e62304c2fb06fa1822347c5a90bba1a3a191c37d064543360ae8fdea1971cd41e28317057143265938a7d0c722cba788cca50b2208ac2518c9b204d0d3e17d83f3210a3c441a750bb846642ea863c1a1027e15f2835c0f720d543160e7820a9e270dec78950c38cd23eb2860c0190026046a383c40b217a19bc368417f8e0e05fa85fc37d06a11d063a08e5ea17b170c7d586730da142ee07082c88d2b1a5427f830ea1730dec8424f19a1723c6455f50b9871e0dfc56d50b786160dba85ac253080e304a859c30d07a53dae0b78f6aa1630f6c20d4e9387fe3a4a836c3db20d942be1c68d5f1cbd42b6119808b053942ae10b8219052942a601980e69957100c65550a78d6236aa852c1730385428e0a38ba08c0f102c30350a18c3a10fc84ec56b09413c661c28ab49c7b3a7480e8f18862b0c5415b46b584a638f417883d10d6940263a98f6c9dab427471e4d5183fe05bc76a8d510d96402284fc3f7203d42761e88d50a017402c38a509b871e106284cc3091aa10ba627d84f9061d01d617480748de3) (ReplayFast.packedGroup 6 0x8c02d86690bba0b0c122832b0da2180c1e680150d3634b2195c2bf0d9a44ec49383d30ade0cac0ed45c98cd2134c2518c650d163cd42a4849d0ad617a444a83b71149142e3348279069200944848011099a017c13784bb023602b4011868b05861ea40d342798cd20d2400880251cae1b543448278869301745ad4279921219a433d827909a6128c5ee850b0bae385c1f482cf079e1b446eb846511510b4e2c088fe84f319a402f85f5091644bc7a4913f0ac20edc2e440118022045c1a48fe71b561b5401286690e4e1a241698fcf0bfe337c13281df173e121c8758be517be24645f38279178d0b4e2078e0f1b56304c17783d1079618bc60d8f35099a0b4c7df8e369fcf058c0b580989c6f195c2c690d08e4f19a42078e0f0226045c6d58f350d1603d44c587271f9e09947fd8fab17fe41ca393c40f0cd21a2c4c580f51c1e044c08b8f3518260bbc71b83d107963f9c30b827d0e4e006a7f3c62317fe3efe34e83429f1b146c19c85189e7f147c6b8c157003d0d260128011022e03bc0898dab081e19a479a868b1c1e0d2417285ff19be3f641818d7109a631942bd85791e2a3eaa6b8c6691e6a13343a884a1088a1454709801e869319a4008811701de1a2c2078c1305de18bc1a48c1b89a615ec2bc84a31e2a195a1a4c6d5004a004408b80ef0cd21a2c2078c1305de18bc5a88dab1e6a0b4c89f8da70692058c60d4b51894210fc3d0c4430cad0b4e2ee8f8d228103be6d5840f0cd23cd436a86891316383c07a80ef04ca121c7d58ffb06521e0c26940ef8cd203d42078e0f13163cd460982ef07a20f2c07782d309a60ca431185c304fa1c9e34d8fbe865315e42bd869d0baa1462169c6691e6a103c4c58e0f01ea304c07782ef07960f446d5832902c6322c0ee82d306850ca6334840f05de262c13e913f0c460edc34e8fea84fb19a420782ef07960f4460980f51c1e262c79a86171ff6170c1db869b1fcd03be2eb8e171c16170c0b5869b0a3d0046012866912120ca400884a30b1a3fcc2698d0b1b9a36cc3a890410c9a091401140118652009448490c10cd23cd472b867b17ba004402990410132359c08d8b5b08b2058c24480ad0a3e1a7434d8a8b2279004633480ef0da2102c73f83cf078e0f340128e5717ba0ca436a80230d16242486085dd048a1c9c0b18c8b04fa415c891902300211c9e07883b70e4e245c24f84cd0f41245e48b8be48f433cd425084590a2a2a2c34d833e81df1e8433483290d9a009472b8bdd01de008e5e38be717a22fac5bf8023167903be334868b12123cd4078867b0bba0b0c1228d71124e03bc15f87271916127c7b989170bc90ca601286690d122d44194858d1fe636ca5a8c90900a641042478d668653009472b8bdd0d12242433483290da20f1c1e7840b059e39fc70b850a9213001c002811a86531a240128e570daa1e842f98bdd0cd2142c2eb8623065209f40b18c8b00b60d7c4848d66865317cc5ee850b0bae188c23290c10cd219ec19488a90b932f7402f914707d225ba194c329076d142e1668bc717a22fa45bf8b3d09663cfa194cf350bae0cc41998fab0a3e365c632426f8a160ca2114cbe5097e245a012c411041a19a479a8411004a09bc82080a1007208a426990c51fb508a6012822884f7137427588fe84df166433480250b92045408c8b5b1f5a104411484d30946082c1378ce904f614442878539068241542b7427b96a209ea137c20b09a6128c2bc857b18ca3cd42cc8fdb0a7215bc0b18c8903a214847de869b1dda1acc2db8223047609bc13d4fdb8af215ec28d851902d6055c19b90ec96a32d442aa88c29fab139457b48c391f2139458a45e99dda176c345427b918609ea114c66900933eb420882288047012401145c99e6a3eb4208898b0c4616bc34e85d50452134c2bd85790a4205ac7ed42299b4e082a012c669022a04645ad8f351f5a104433d80250b9217a481f8f01191202341148fa38b8216dc35945e981321114875904f0bd117260128669022a04645ad848f0b911d8e0b1851a804b10441058115022219a47d686d5004a1d8c24e849f0a1e110c222856b0abe14447d183b7034a0d041828fd49f473e8c0c98cef06811d8e01286691e6a3eb420884cd0ec615ac64484a1221a11142e082228ec7115c26680250822395c10581150cd23eb436a8763221a3ef41db81a5060e1a6c004815706823f5619f83e904891d8e3348fad0bfa133408a811916b610447d186ab0cd23cd434588950ec6342c78b800b1ab922561f48d708ec703ac6108b3d17ce2f445f58b7f112a012401184b1178e382c5f040258cd2045408c8b5b0d1200942e4c67b0cd2119434488a880ef1a6c7ea40258822082c23281150cd23eb426684571b2e122c012910d0d36147c0b18157034900962088fa317d22cf45f28bd117c22f7c2e48025095e10dc3b180769f770fa47dd514797d22cf45bf8bd117be12cc138889499cf1a6c28e490988ae365c673851e8def156448445e598161bdc2f28c0ca28b1aa42a149b9915a31346168b61090626e288cc3c70da142de00f83cd0281406604a8130a00b15344d44fe5a27e33127d7d0e3151203b25b5cb6b05393cde10c82929e4f03b40994f2187ea40626fcc80f09ba20425adce7f1bfa37e24e9c2170bba37bc32b423f96b60e8411f83e913a6)))) (q (q (q (ReplayFast.packedGroup 6 0x17f481d833e86630c0c158c40b06d909e613e82730a9219a4008810f0692040c084810d01e23cd472b86d50b321a242e4802304f20cc46ee8da30b7e02140e7856103b21e0c15884d31bae188c2bd86d10b6e42da2e4c4a31fba365c26942798a9219a408783490206042408680f11e6a19ec2cc802302660cc42e480d30cba15843c184d30af615e42f6816307d2074413c82cb07a20504699427999d209e232ec3b70bdb22b44da8bde8b93008c2a480ed007e16fc2b0878313cd16fe1db88ad17a90cc63348f350606102c00a836f0562375a13ec2730022040c084810d0cd23cd42b5855f04fa049c0448493091a125c6d684d318ca1a2c2bd85790916225419881a30a2716dc00f84f3860a377a245c50b0cae007c34e81570a4109f672b8011021a1b5413985490cd2043c1a480f1026609f43458f41097e0efc2c18968877f18d405986691e6a0efc44a88ad13810efe24583bf09e63bdc1fe8a1c89e726bc4db91111361122e79189af136e08944d8427d802209cc2328669021e0d2433d8689091622a213dc30308161b443558fab1f76378a139ce570cd2004413984d30946008c13d857b0af2083c632827d021e0d2408680f11e6a1b543458f150cae2254279851302c6021468d851a89e71a2c011820f01e21b54099851319fa1d8a139c27b0022042489f827d0cd2043c1a48103021a03c479a8e570daa1a2c13981271e8213cc2c68f4901aa38a4283c5c908c513ce011851319160de401184f3137109ce008866904fa1a2c13d8109227e043c1a48103021a03c479a8e570daa17a4011850707d217b413985130592058c04283d10436007c19d84fb126d09ce00886690daa395c13d827d021244fc3458f35020617a4283810f06920094195845f17ca16fc5f38bd104e62f7a2f6c133002117a62c68f4919c638a4231844b0b9313ec6c94507821e0d240818109021a03c479a8023066e118c27b81330a0e142c2898085003e2ffc19c4513897e396a285c5af0b7a195a283c5dd1c6913ce5a68a31083a1d4c63d910322150ce61828e18866f16a4796427d84f619a4008810302123cd472b868904fa134c2bd857909460ca410786230b6e262c1e383cf05960cdc09980ed02d6416a19bcddd17fe146a13ec5f51b2e188c2d7869d0a3e05ac6b8427b8cd200440878349020604240868f3504fa134c632857b094609ec24f8093024e0224345912d112a0cc42db8603003e1ab418281570346050213dc669002209f426984a308ca043c1a4811d0cf61a2419b8ddd04f50cde3098669002209f426983290d12128c2bc857b18ca040c0848f351cae126c222813301da0fa419b82cb079e086c69986d102ae10bc28e43378af215ec10b8cef057a2a2c0ab8ce684fb19a4008810f0692040c0848f350cf6116413e8093024e022424784890d160cc47fe85af0d3a3cfa198c6d507d222541db832b05920f44699815706750cae10b832b0d363a5213ec4cd0022040c08486691e6a395c13e84a1087e11141618515054604cc7a080ed07d20b061608343079a444a195c2171bde3a541e686cd1a590b0e334868a8547144c2838e2884fb19ec3348011023a043c1a484650d12365c13dcbeb17d22f445f086290bda12bc32e877509e509e61998520848b1ab46d5420f99d23e32012c33122450046008866909ae13642bd8579004a01647f380431b76123436880a1183203be1e683c703b20cea021c77f0a39009600886d51cae0094077820f008503ce13d88c2808719a426c875109ae15e42bd8d9b0086058c5ac88c7097e33a429083331841010e334868b09b2366c2cc856f090e118422f83b701e633a428780430681083e72b86d500220094077866909b232bc2b5848508b603ce33484d7095612a426c84331b361a2c07982190c0209942078dab05e60c0c7d589d30f3a0f2c0d4c69d067903ce334868b09ae12ac2198d9b05e223641f48895076e30844638fcb20fe039c74a830720cd03be33484d91b3617d424586230ea2175c178820f1171009600886d51cae0094077866909ae12a42bc857b09b210cc6cd868b1e2a195c7e088950c0203cc0d483b71842245a0d4c3e902c6077428d8da705463dca079c4d90d1612ac65784a108ae116c22280e71f9603cc4468be481e715e42bd816303ba14740d4869b003a3a52077c66909ae15e42bd84d91b361a242fa8d970652146c28c862302d60ce419b845b1a6e03bc45c40238b0616044d24015890e0e842b740118022009436a86691e6a00540298fe70046103c6d581131c1e1c9c6dd84d318ca128c4e980f31f9e17fc1328fff068103ce60982ef0cae0f441e58fbe8047014c4848d67091a410200ac6691e6a004472b8599002a103c6d581170226383c122868b00463f3c2ff8265090e1aac78b80f318ca3eac4e9869d0bb60d0424e81630add03ce266826f0d79008e7078113022e3cd460982ef07a20f2c31780f309a6128c4e980eb004503ce266850d04de03cc71b42458cd2103c70781171b563cd436a868913161ee407a84d30af615e41228fcf04ca121c7fd8fab0ade058c8394245881e262c3348e0f1e6a0bbc12286231b0a17542eb85211fd6058c0b58157064e0eda122c56b04f900563348f35002203c436a8e57004a1664484834904f21a2c28584d318ca359c2518bdd0b92) (ReplayFast.packedGroup 6 0x364211fc05306ea44642df401b80a632ec79a856f01361e4427b8039081e36ac6dd86a90d5a134c632801b0af208fa13dc4111f5a431413e40f584f202b40088e570cd2166413d84c50ade0eb40b181db01ea029c0738bdd1f5e0a943b88daa81eb02b42cc8279098a15bc72b8669002209ec0b183ad03b6016c07a83e904623f1c17bc2a7059103d600880ad0b3209e4262856f060a1b5472b866904f6058c1d681db00b60efc79a854901e20bdc2078dab1b22369c27d909909a631947de85790cae113c290868b0d3603d217bc66905ee44fc6b344c58b3219a472b8011015a09e413d8f35098a03ac83f8bdd1866192c1538f791b561aa454544c5890e166433486d51cae0044056827904f6152407884c505ee08c41178fc70d123f22262c4f70cd23cd42078dab1c1e14d429c86a901ea1ab463284f30d16006c6c885db0bd503d634486150c3203d400d42f780460bdc627427b9e6a10447d68119022209f41d68561207e0efc6aa90e3054a0c1417f878b0bfe1a74632827a877f085c79b4305875a17ac28782a484fb450c2b74279815a004472b86d50cd2187479a868b04fa09e4029808f092612342698c651ace15ec2bc84ab081e383c6c89031091509e6334861d0d163cd413c82310c8a192c14b805d1f8e103c7b28fe284f33cd42af856b0a9203c4075850b04f236ac19b83051b3a33ec14d433798ca1e8424e4305899a121428685eb2202364213cc0eb004609e44fe82f7984e2dfc59e8123112509f633480110c3a1a2c72b80ad1e6a09a433d84111f5a046408881150416350413e849321520caa13ecb6b053609f44e942e599d20d020d3c6d5077d00960128296815b19a417b80ad09461634269805f227e069c7eb82a38cd20f0a0d3c669015a128c26982f70b1a131467191390d120a8c0d340ad85ee19a479a80111cae0b941f48231060a08bc1648689112a0f3c15380ad0da20eb435240ad80220b9411883e91cae0bdc334830505920cdc69280ac860b19a479a80a701ce05ac01f851f0d360c145ee840f1eca44c2182cf3508223eb41058fdb1cd902b600882e504620fa416482a701590b963348e5700220bdc07582e5075a058c645911b03be022c28b830505060a241a0868b0d3a195c6328fe51b4e36aa182c6691e6a169c2078dab1c1e36441778da7060a13ec1e584d3067615e410745a784d219a433d8d671b4e1b441e683c706760a3c674832a8a2f10447d68f0119123e8c2da42e59cae03ac334801105ee3cd4134867b066e0b94029809b0f2205ac01c840f0a3e1a7434d851705de0a1414482530bca35f45cf85551289145e20782af129a195c4c5868a85cb19a417b8e57002203ac19b8f3504d202b42078dab0a2e0b9412b85a70d52171c2e445eb82d608dc02345c981d62f9c5bf8b3d0906048c44d45c78d12186470d801a8b4f1e2c4a08c05168a30342f58b848a2f103c1778be512821aa4356894d0c3208e414b40ad8cd20bdc19b80ad00ba3f946b340ad8cd20bdc00883371e6a2f944a0848709ee283c2a18e6b0d9a017c08d80ad0a2e2dac012c0250535145e33486890c32386c8a043379e6a10447d68111022a082c6d384d318ca2f947ed8941032a1aa435683290b5e113400f4329889e002c2e142f78022395c334861d0d160ca417b84a30f56190c6858d5d00662d42194c3ad02c631a217bce57002219a430e868b05ee0ca428b808f1a4a0cda28bc23109420a5c22282e5066f34d464e43298cd2395c008861d0d160bdc79a82690cf603ac28583370652014c04785171b220c1427d81570282169c632912c8b4f103c22b848919f6068c28f82ef073e30d434e894c8a2f359c244832a877f156449f432b97ce2dfc5f58fe117c10ca633480110c3a1a2c5a884a1093e16e4254862f05460ca42078dab05de094c8864329893e017c1948cc5073e189a194c3290d9a069a17bcf3504d210447d68119022204541058d4106560fa41188ca5052e0a5404782f70bfa2f9c5e385c70f2d0cae6a084110a160ca40478f0b1aa616c47de865686532d445b5829b04fb18bc19742298d36170a077c55515f100562aa8b1a802319a4008801509ae12ac2bc857b09b23cd42cc822904fa0ca43458131025e01646dd8f411bc2368c07786d0865317d46cb86231b0a16bc290816302d6055c2b78eef003d09f62468130845319a4008801509ae15e42bd84d91b3609f43a8820f06521a2c195816304510cae021851b19fa04b2194c5f50652188a13ec011002a19a426b84ab095215e42bd84d91b363cd4657845b08ae09f43458f150cae38b41958131012612240218519097e1a6c28b8be5103a154c3e9427d9b7e04c213cc5951e463bdc1fe859f152624947db8784802b004408181090cd23cd413e8015094616347a484d30afa118c2f484fb0b6e09ce06a801e802b004433482790d1609f41398549021e0d240818109021a03c479a8e570daa166401180150cba058c2b083bf024e02140ec8d1b0b4e17221dfc2730cd21b5472b80f100220434087854904f2008c1a481330cd21a2c7a084bf077d172619b846309a631942bd85790cae08fe34e8520802b19a479a84870606102c44a8015227e0dbc2b7850b09a631947d5869d047d169e1f485bf0b92169c16445c9842e37bc19586cd0c0516fe266846304de)) (q (ReplayFast.packedGroup 6 0xcfe0308d4e867b0fdc68a433981ee40ca19bc68709b10cd628e851b0d3a00fc227432d988211ac623432b8b860aac545432996c62d742348b5e85cb0b9429043058af615e428e42c187c207aa152c4b517c10a7e682841c81cf085c073427b8b02291213ac583114508fe2c1899c846f1394275899682d30fac0b442298aaa08a2117c4fb09e508a62ac8888834f01b40e2419f967a2f9c13a8bd080cb0fa411d902b00ca0cea07ac3db03d9039e10d82ca815b15544cb408b8ba6175c19e407f98fa407a032c3e90659010e1f08f76804b307c616826d16c1006e1f59049067e0cf410b8164802316643348e570022006c6cd8433004a135c26c857b0af212ac098809100f60254043913f025e03b47478231198a0194345829519fa010c2b7853709e6007c64a883f09ba20f2021cde900850196344830504f61e0a012c669003613640088025015a01fc04586691cae006c032843309ae058c2bd85790956010c2b081cf0a26118a056c6690036136433480110036009472b80650b32016404d800b02d600e421984d70af615e402185210ade1a7434d8e6880cb366c134867b0c3a025c04784d709b212ac244848d08ae039c7e5888d0bc900ae6a0853e804b19a400d801109b200941d6816303b6322c29b856b1afe1e2c14d40259cae004400d80250cd2135c25485790af613642198d9b00560fa47e0823100ca34dc34480ac80cb08c4002800b02d644fc7f28f33052e00fc30a861904521482015ce570022006c012866909ae12ac2bd84d90866366c075802b081e36ac1788e0f1b4e01943c584f3003e1aa42f5844d1cd100ae334801b09ae12ac25485790af613642198d9b002203d434586570d3a08e42ed802b052e019424540f58b3219a472b801b09b2135c2bd87951b3603ac7e58011004a12ac011843301ea15246bf856f09e6121c29a84610da20f341e383f1033e007c3e187c50f7e05c438e419f82d608dc79485ea81eb004430c86150d1219a472b801b09b2135c2bd85790f2a366c0758fcb095210cc10780f5224e388c5f285191282069c8928335090e28ec5c540f5800a002c89f87830b8635f48a240d587fa1c72012c66909b2116c30e84d7095612a42bc857b0866366c34580251f8203d2012c0eb16a20094242848a804b11142f5401b802219a400d810902063cd401284a309a6067c06a81270bd10356334819f0946134c2c68f35026603547a485070af9067e25184d30b1a3cd404a861d08b21a2c2be84f91e2e085c10c8296804b19a400d8f350206042408780f10022395c36a8599004600942a4819f053e024409380870ade121c27b822f115a134c6328579054a1a2c68d848b07d208c416483cf047d0a960868011010e19a479a81030c2a18646ee82a50a42055c6fc9104854b1a6c40b85c2853f395c008801b004a067c3348f350206042408782c1075a15841df832909a631942bd82a5003e13cc09980ed07d20a7a152c3ad077e08dc152829d0d3a1a6c59c43299fca1e0c14d42c18b321b5472b8011003600940cf85490046043c08680f10ade121c4568a0504fb1374506427b84620fa427b82cb1eba08fe69986d10a7213ca117c4f7099a14dc29a84f30da20f341e3850d04de0d0c10b9024833f19a479a81030212043c04a861d0d1604cc0cf849d066e143c288844507d208c4160419f899a09bc01580ed01eb08c4056c895182d00ae11b8345052e0e7c66240258cd2006c79a81030212043c00882691cae19ec05680250122049c043802b07d208c411782c90d12346c1e7821b0bca1b446f989408057395c00d810d0022043c0848103004a02440438127015a19a479a811d01ea134c632857b0af200ac3458d1b091500ae33484d30af215ec33d82891bba00ac28d894102ae121c0cf8e6a81eb395c00d8011021e04240818025010e049c056866904d219ec07a868b1a360caa07ac01b021e042436a8e570022043408180ad227e03c40128091010e008c334828f05221e0c27b827b0a8613cc3669105194a08fc1ea81431bf2165445680f503d61c4463d820307ee0fec428423f820608fa13dcda722322cea11fc4f3173e44143f084dd0fc9009672b8011015a19a479a827b047e04cc069827d09a615ec2bc83050d16009468d82190a36055c746430584620fa434486190596113c69981570a3509f611883e90cd23cd47f280250d121e0c1658f5d09ee34cc368853d09e509ee3348f35075a058c13d84d318ca15ec2bc820f0a3a146c14e869d0d361854194427b875a0efc0b18fe521c6009400f878304f313ec19c423f9cae00440568669026602cc076816b046e00fc28f86990d3a1a6c11f86890cae00947f28c64847f002c3348f350d16181430a85c3095231943198fe5079e2f9414986d106f21a8401180f5047e3afc38a423f83da0f842ab40f58aaa1bda056c6691e6a025430e84a1093e1a2c2228f27046222546628f1c8037004472b8669015a006c25184d300be03d411f82791d4236aa13cc6690946134c2c684bb19c61404714423f8cd23cd425184d30c3a342c32487ab0d163fcc321840f1b56383c71b40f58cd2128c269805f0b1a3eb41e1826f0a761ee468587ab073e19da00dc279015a004433485991e6a03d40298cbb04f6006c1d68561039e022c11f84d31ace15ec2078e0f09e6) (ReplayFast.packedGroup 6 0x331c404899718f60d14853882c838b173c027881b0fe20e8c414840b073e20941eb83a70faa20841fa84150eae1c2c3fd8f07105a154c105816f024607123fdc821023a2024860875c8fe32f7c2e7c8350ff6173c0598fc3023a16f42d7800b0026026c04c865306f21fc23fdc2170fef2fa415ac2b5178d1fc630e90aa8b9f0de410c8ee10b9e0cc405b8219043a3d4c3f7821702de06444008597203602dc1f187fb07ee01fc10045cf809e3b843f880b7042e1fdc2e780970ffa34140e48191039e20042a88bcb06362e9a682c3790563086410e82b08b9f013c77087f106f20efa027ccfd009d149e1ff83e71949013e08e834717be00be10c8bd1042e2f1c10c84bf04d2002c009826d167a38246bd809d013238147018bb317ca11940e98be317c2013c2938ba10b9e00ba67ec219042e44ac5e847f1903602dc3f84cfb85f642fa176c407054e0bcc1f683d306120c2c17680cd01ba007a67cc66b0da133c622b8d68991b05f41bf86a707f63232661c587087e330c2b3857b0a35334e007800519a52fee2c280b907851ae65fd8bf50d722fda677c3f720060ce2675c67905e5339e0b9854f0e39337e0868208840f1034085820699ab05bc0fe4cd397b604141044cd18cf234f265dc54f0b3d32161f3858b1c7232140fa4caf841a350c5c54ca18d5a1aa42e14c9b8a9e3d82642d0dd185637c2641c595067131f62018f1085db0a9c1768ca313a60b22058c2a7019a044c0584c638cf23f02627c34d13dd1c360e3870d0831311e63d8c6a9883083421a820a987f0fdc61ad015040130ce339866f0b8530b60468081003d30ae053803b0869307e10683c703ed306e6788ef298330ee45ef46fd824a1bf40f644418882037c2614c17830606340654c0f895219bc26b4435886a3212366c4350d99172621a85c8803710d400d4c0d886a3eea195c4350655302e21a9048980710d48894bff886a44725eec43517fd059621a8164832f10d40cb4bdb886a33e25eac43521791c1e21a8706864f10d4193465f886a197a5e2c4351789088e21a8222979310d46c84b9f886a35524a6c43512992e4e21a8faa972310d45ed4b8b886a3dc25c2c4351d29198621a866096ef10d47854b6f886a33425b5c4351e2d2d8e21a8cd296c310d47464b5d886a39c25adc4351a65170e21a85c2803f10d400f4b558072016424484631e92113a5a8cdfd06e2097a5a7cd590a352d165668a5d0c722b5259dc5d116751b162fb82890d892cee34486529673433c3aa4b1d8276326c1e381f495f3128c33c8d01201e366c26986af0d62045c2314a3b8b16036451d87b895af082429e84d895770fdc1ed85831563401c0f64a8b871a17b2525c4f70aba146251dc4a3146314546714a1d886a0b3c16580a719a909ce1e883cb0675032e21a80cb04e5279e21a80d1194124565da8b3f035a2e8a398c4350e62007c063816c9227279c48a838f1225279e1ca839914490a961528b7e93a710d42ee8d268f4f00243d349b9937212cc2578b9093732e4c2588c62936f0e2c20e49b58b060f6c68349b187ee1c724d7c10b1e09265e3a98f1e928337ac3c3493787ae0e3420c492781e23252492cc7b12331e1423e47ad87fe1eb248bc39d19e523f620286d091ef100460948f581ae0b223d6c39d1c4909ae3d68b5504d6379246cc54d1df5230e08782f0915b15642cf488387ce169243ec54d1e4510d621a8f3490e307540fa44358cd210d2123c247059510d6456887d086a21c42718882917312c42578b86886b163421a48ad8b0e10d2454c60b17cd2296049813091370f8471e489587ce1092449c3f7216117b61a28c7d1e3d17a62f684e30bd122362078eda9113341420c481d87ea106a3f2c14703851f8663d83388fa7088460e47d181b205a23e2c59101b207e23e1c0d702d11efe2088f008f73164476647ab85f60dfc3538e828f530c0c1ce83ff06d91e866078bf5063a2f2a395c72b0c911e7631c8b868f2f100468f46b588161ad21e2c213042a0f123c8c4b318051dfe0198fd2865b18ac31782f286530cb4194446d88da302c2378c0488db11fc2368c068eeb1e2c26a47718ee2292c3058a3c8ee318343078b1c885f17f4217476595622b5c1bf8aba886310c486845bf8bbe16fa3b1c9050c7223fa320c3e703e118a633e8629056a19023a8c58d0eca1482398c0351e851c9e1fb83d705f6105416b87528def024409846cd880e2d3a35ec38521090df60b88d0906fa4052352c4a319d519de06c84c88ce3193487e465d80a6026a324cbc917a609b459f4603a00e31b22ffc3e71a9515e62bd85790a3117b62f688f709ba23f22f6c4eb09ca2c4a2f5c58d0a3117a627484ef11e9179631c8a1a8b93100c7fa45c782e20fec38e45bf8b0e157464145b59cbe1db47ac45a786060e84732455787ca169229dc67309a514d61eb909a8a2f18345fb447d8b2615342cf447387be07aa196c32d08fa11cc61f45138482090c00285a904c9142e2c78ed28a0f0e9c7d3446987b611a2157c2af0ce113ce1ef8f0c86430f74190402f884e00ba031c0631d6d1316409854f0fa10f0e1ed83c28977174c39844b596de11dc5bb42db85b630b2245c3e103d911a61f08a668867003c00280ec8787357c0f64279829e09e2138cb5d185609c461b437581ee44521a2c3f71eb1))) (q (q (ReplayFast.packedGroup 6 0x32e464d48f5808a1322444c38f103506c61ed87530eaa31ec3898c6b036207aa1a7c3d7069d0c9e203832688831644220487f87ae2a2a341c68321dd215e2ae8dc29097103c67c484587fe245a420c587149520fe1e7894c907b191c713483b87ba432a394c2690e510d2e1fc834a9073350c7f442df87f20b7a1a7c37b069d0c9e7078326906b103c50f422587ea0892032c15f00c90cae32f832a8f270f5c3c9482d88162f52347c5d10d1d20ae1c48e5285b30fe416c4077860e01da25dc5d1097500b61d6802c9053024c84e482189d613bc51f445989ee157c6d8427b9056292422c89c11052231c13d858312d215c44168a3707ee208448f815d1fbe286c1ec8cef0836288c3a9867918f6417a410ca37138240041ec8820905b20a446384ef0daa293a415cf4904f520a622c89c104f6160c4b485710b32036465b8ee502d228dc48f8a2b07ee0f5c1c69037151605bc0b88a49145e13dc20586b10772151c36c8cf90c020dca22cc58312d2207c13d857f08b2231c3dc8f4d02ce05541e3902688b311642778a4e88b3207c13d857f09d6290421f86691b5a1a9474d845909f22daa412c2a71f3120866398a1a903722242cf418981b6062240ac3c71ea9204e34484212155204610d821d080a0f4a400c3ad1001203e1f688f4878716141e143bf8b6e16bc85583bf012a187a18dc31b0639047e1ed83f70b2a106c08f8c7e9013103c1e945cd8432086c2e6460387b6180a3fac01100191f262c1871889730f7c7a541d783ae168a0e4c4b903910ce61ed841b0ea61d5463d871303da15c42c18815108a0ce43e447d988762182395c3db0b0a07aa38ac43b10f117362078e788a97152c7b0443b9b8e10ea2dac399070a1f6225cc0b7017220aa21dc4b9101a12e421d884d0b5e170434f8805001600743f5816d028e16d42b38f888b6b16dc2d788670da621fc30f860b175112e621d884d100a21b42c284b91cbe1fd225cc80510e610ec42685b5102e12e41e3838f0e221c543a1870b10121fac39581470b9a070a404c84d071e322442b820b07e60bec74545b590da16141fb85b50feb398c3f544b990da0e3c382881707ee12e4021883489730f6c6af886d0b0a0f6c10d821703da02cc164443b88760fa4382881707ee21cc40283db043612e43f5834518f61d4c51c84150706215a25cc705102e21cc2cb83f710020de41d08809206d10ee3698805106a12e440687eb10e60f6c80088170b7a16bc32987f5016610ea3fad0f9001600643fa44b987b621b47be80c121f61c5c1e0873705761b4c25c480d8ad234fa405c175176520260be88569003087410b901a8fff0a7c23e47f78b2a40da15ac7f7170e0ad45bf47fd87b61fee2ca858308320f0c3a980b318f6080c078812c83df154c0f747f98ff21a9c40047f38b6e16bc10c800b0026085c04d861f052d1cae3f5855310e51c162088ca48b9f14e42b744c5883239d4364431d880a0c7218fc4b910690c7618f831d194a0f8c1f387050b9e13143f54705863e0c7465283e707c6173c2db85af0432170410b81d9075e1a7c40f851f0e0a12fa2e7c00b003a074c0b6431d906a109418e86d5042e086413582690a4f16dc2d78620898b21348518804897321fc31c886c863b0c7c18e83e7103e42ac36a86350b6e16bc005801910fe18e4436861f012a125407284c8863f086c10e83d308460c7c10b82190e550c7e21183bf103d0c76652831f042e086425f85bd06390c7e40f84230b7a42ac18ecb3b17d10c6e10d821d07ca0f4a177c5bd0b5e31cc1f6865101cd0ac604883be83df165c0b98c3e83931fcc05d87fe809f0f7c857401b823a002c0098019009e0c7c18d86990392006c3fa41c9909a0c6c34c831f009e047400582170032072417780e501d216440f7855f087e39620f7c11d042e013c18f831b05de149c2e781c90d32025c009801d063a07bc0fd81a105610c7624b90aa83df002c00c80e501d2085c3d08d3f063a07bc652840909890c7600c800b1f1203a2177cb7d063a2e020e4c11d00260c7c10c821d0a4e002c04d8f5306361ff425c81c903220bbc10b86990f4204742d7800b21821fec40580f7101e204c2a588091029202e2d7800b107a21042a588451013147c69f844e8ffb0c7c15847fb97320c745ca45278b9e0c7c1df431b88160c6a262c4c510290c6e027811d0016006418d85270feb03945bf452784320c7c10e836f0b5e002c10d801300322ffc6ad431b8032002c18f8013023a013c5c480e50036149c5fc87f50636101c8608b9b0ff60e3c41d880c8ff7202c07b88388637006400580130036085c5e78bf9043608741e981ef175a0c6c42647f58032002c009801b0a4e085c5e78bf90432086c10e84091ea60f4c0f78bad0636212c1cc87d6863f173c2d785c1073e1a7c5f685cf073e04740058019009e2dfc072884d042e2f1c18f8ba103de102c65245cf903e173c3f7ccfd17bd173e40f811d068e00ba027c2ef009e02dc05d80b30b9e20fc3fd87f48b9f02cc2e782ef009e02dc05d811d0ffa1e545cb80f70fde1fec40847fd97be102c00980190236082c2d7821706be3eb43348cb10fed1fee251859114621bea177c4070432086c33c82ee8fe32be43eac56d1a7d07165a9841c809f173c027881b0fe20e7c1d383a3104a1f5441483d7038a) (ReplayFast.packedGroup 6 0x1abc76b482d8052004c225851a8dbf05f47c886df0a55207e86a84110439205e369888090031b4c40048138fda21d43eb881890032004440409b8072016404d48118caa21a23ebc5970fae1b7c1a248058822149a400c65509be21a23fcc58b07da31c42e181f48fef111478447ef83361fba1dec3bd10551de618183a11d69111e22b854105c60c0427e84ff0d0e439c1168447042d184e30987790a551fce06780df00b2004a3f7c6b119fd1fae2d7851d0bbe3c223eec09303b904ae049812a8fb3024c0f047d7885a10a40b9852a8f9b17f45aa42bd857a0cba3c8c00d12051cc615383c906120b2c651803d00251c562c7801d0a411c1e88f8b268dc70fe475446c19cbe1b0467d4613885610b437140c5887e15ac2c6815d0a1603146e784fb09f2007c06785bd0c261282382c3ed01ae328a367c38507120dfc49646cd80be1e0a359c79115f119860a684348cbf065c10546498946164410b8623963a15f22e6c3e718f905b6009816d019a352a2e4c10b05e1136e31584da8507049c5eb4037850600da005c00b132d170e0058c2a8b83002c66945bd801630b22dbc00b182d16d60058c328b5f002c650452780163102176c00b05d913c60058cae88db002c642443b8016287221ac00b13cd10c600587308197002c065442f801610ba1dfc00b08690ede00586cc8673002c2e4432b80160caa18fc00b1a390c760058bdc82cb002c0b2431b801610c20cbc00b032d0ac60058bda854b002c416429580161c1a116c00b0cbd088e0058bc4843b002c111421b8016409a10cc00b1791085e0058b9e83af002c5c941c980162e42073c00b171503960058b848063002c330402f80162dda014c00b16dd007e0058b6a803b002c5b1401b80162d8200cc00b0b85004e00f800b8036002c0098347005e075c00d82690b6e22dc10b85af0c4611942938687023a2f1c0148be917d612540188be08027002c0738019003609a41db400b8432006c10b826b0b6e09a42d786210d12006410d800b072e0e4c1cd87d7003a1f72005c0190016004c00d82690c92026408e8219042e09ac2db85af0c46125423286210d0e1a2460e8c3b187a00c461b401d98ea0c7200cc01b0fde006c13481d70b6e22dc116801d042e086c63a800b00320a5407285af0c4600a424a84c917d22dfc10e82a50392234214ac217003616dc2d7801d04d2075c3118093045a086c45b8c750016006409980ed02c615ac062422d9eb600720ebc01b0432085c25f401d81ce007443040e788420c6a062cfb50af6419200ec01d0053006c10c8217178e2f441368b3c803b104c00d826907620d1c017801b04d216dc2d78219042e024c31184be8037007487c801d103e0a5407380c5146e00a438283eb0f9a006c1d985b517bd00a640f8295003a00a4073859917121b62062c81f052a039c430402990f21b4c40f8295003a162c2db85af0432085c01490e503ae07d41e390551b9100a600e90f909e2207a00ec5af0b7a086c14a8217103e0ac419c880f003a1b4c329802901b210ea014c81f052a0ac419c801d0b161b4c1df85a30b5e16f410d8217101e194c07385b70432004c0998e390f7a0a4404a83eb0a22371c1d984c908c60d1c18f8c4918a230c4237824e803b086c14a8217103e0ac419c880f0b7a16bc014865316760072014c2b1103e0a545f4821b042e0ce4407802901b211b400e831e80532fa410b8bc7103e0a541588339023a079c5bf821d005208b425980c488db086c10b8339101e16bc00580d9063e18742278be1095e21b210ec21705690076855821b042e0ce440780e70b7a16bc0058013003200741d983eb17fe3d343678eec803b0ce410b8219052e02542db8013043a102c00e83770d6215bc231846d10cd0076009801d090e068219cc3390da613c632a87f288770c7c5f443398672173486082190cd23254423433981ce1b62158c81f052a16dc2d782190b82085c19c88010d3e31bc76f903519ae0f1c21d82b101220e9c14b86b30d0e1b4221dc5cd00160064860904d01d10ce607386d905df162c73040e7863a0bbc18e83e501ce204c18d4295852a0c741f28810852b201443082950016007419c843b02da21345d081470fd510ee008871486731f6436c42958fb221843fc843b103e16dc2d78219042e1fdc14a82b121ca20145e386870d1217345f58be909e20ce23fbc8050e2a0f6c1d683790b5e002c2e0858308321d543ad87130ee631b423e81430d3e21cc27b8561102e147c6d287f7089e05bc04b81dc8ff310ec40f85b70b5e08642e08217171243941d388510f7e1acc5f7885b0ff221544298b8387b6160c2a690fe90b71a9c43948518b6e170442887bf1706216a5c4c5b70b821efc64486b321852e0e3598b818d4e2fba21dcb81087621825c0c3f1063510ee1fa843b0826211c2e686d896a715646834af991722e0a545c0d90b22043460f435581b20d523c8c8b90f21292e6338171201928fe3858dec8adb15b42d1480187d6200251bc3ed0e09288e7da8f50943f15646b646498432085c3244a1b9c163d124cbcb6f19b12536226857886cf0d9c1b083d28e9f04d402686da8dc3013405286e0806312bc018867d0e9d247e2d4844e8c5313e43524333866638722e5c009000a069201bc0371c4113c625985cb045a13c4314491789e6)) (q (ReplayFast.packedGroup 6 0xedc34848599616240442e87d7165a2aa442c89a907b61f5450980f707ea3204449906d0ae21d54592871303d603d40a180b309da330c58d485998e6139c59247d590b22c943ea84ed1635286e1ef81ec8faf1f5c36a8b2b0fae2c2c50d9029142616541fb82a7111a03c41018c7b0ea628dc85889a8946f240441284e51649286e595890116162aa450d8a130b2a28dc4d483db19dd28de4808b2b09ca31cc5924a1b94362c9463989a907b62cac2c187d70c9a2aa41fa841b0eaa1c4c7b481ec94372aa44808a1b170a26a250dc86f10b91f5e3eb8b2a93a316b46e548819c8a420243ac3e519550d2e15080f707ea0dec1a5900890df104410e836587da0d92435c629171121a61d7889490cf1a8450e48658cf220d447b486382b20374320485d8ede1b4c480876f165a13b432a8b1a90b70fdc5254859970a26a43ca8d8f0ff229ec05d82250c72204e3698b2c8f3b03ac2d5879c8d23162425186911b590ede2c486791b9a20f41db474f8282004a311c4110946162431188131a861f343de4427884e1d3a370c4270dc1000e21380028db7109c36d46dd884e1b72427c3f707ea2742421c5010d4920de30586c8905f3954409c4a30a1a34fa3f3cdf709f60862071c4a301c63f7c28a8ce48edf1dbc59547db882213c23b7c7db12021f9c409876e9033038c0a948138cd21394592859110ce366a170c3f505420b847b647ef81be21523f3c7c112021f6c58589a90ede24043f3894f0b061fb655483f5009e004456847e987ea407a3f3c4e520962c923efc58313511f6e59587c112021f7c5098b0b0db20fdc2ca894f0c6e29ec153888d01e2080c63d8753126e1f6c568841907063264578463787ee165480f84e50ea618dc59247e381e241323efc90114262c2c554859519de1f6e1ed83d71352395c568411f823e2aea3e0c7c116551f5e3b789008f8f156477d47c192021b543b746b584a61ad40788d508edf13bc59647318ab2171a392c0e50e611b7e1ff83a3112918263048d088c5b43ec31c80c11efa0f0480e862c8c6f31ec7ab904c8aeb09047268a1a88572bb45e34429854e18da213c42b0f2a15d442d84270a9a1dbc2aa88650fd21b7c42e8549085610a408a81190222210c3928029170a21ac3be80e1211515d621584111e0210ac7a484270a921fbc27b885b0aaa156436f84290fbe1f6c3f187e7070a0fcc6bc845717f61f040868de6884f1b7c431842907b6216c2ba8593084e1b7c2158411143a1a8443a87d70d521ac435688590d7a0fcc3aa84c50e26181458e885b0852138c7be8881106e19a4072868a8edf28dc2154725885610a442d8583108620bc87c87190f8d10ae21588188e37102c3588a1c8dbf10ac42d88130daa13bc44045758852216c2c18724885b1ac43d6442b8852216c2c1876f10b61534214842b085a216c2c185950aea1bac43a86df07b60fdc3eb84188dbf216c38d887509ee1524431855510d2419443784e30dbd1c6e214885b0b2a160c215842d0aea1c6c0a18473109e058c3f647e990b615642a687e88fb315ac3ec4b95816618d46d94b9387b640e25c8c40b0d561b4234bc4fd0d2d2e2e358884a9713112422585b50efa366a5c2c3f520d92dde22b8dac900f02ac009442990b610a44034b6f89ee33c425190650b86342a5b1cef909ad1f3606780df002510a621487cd0a9a21d23e6c7ed0a922d8c77a84450f9a063c0c2801316d713dc2c7857d01563b7a5b1c55510d11f3677a815d206a177c6c58e6b0f9a07723fbc58f033200bc00e87f68fdb15643f64815902a31ba5b0c7b901b2164486a814d10912d560ad82791d6610d40c7807903b928fe2c784f7147d21ee05985fe8853109c214887a95f3157c6bc46138d622be430344298c2610a42c08b1d9e9221ba214c6130852201a3ebc379070a0e3c1cc8859109e3aec3f6442988521dbc40c44298fae109c2088d8f0db210a429c8f9c8faf104c3b787d688531dbc40c8429180a115c0244af98996151a51fc55f0a39184e3098874946f43e43e34a1d8da219a436c49e790961b623b7c42d085616543b747c582861f1243cc38f0839184e4038613084e21e4437858110f521e6213887b0b261c92439c183031a10d23e7c7cf04111b7e36a88808c27184c77286de9093307c3e7c10501fe004a36fc61310e64334760885b0b261f3c431883707b21b7c42c88490d4a13ec43c484990c6109c3148cef109236ac36c86af132f007c70a487990c6037c43c8cef109121e633c82191b3521ce40f881890db100c10e46df885a10a436f46138c261fb2408c1051dfd184e309817310222062433c4a3054611043bec77d0d491c96216842b0edd184e42d88070c261c943ebc81910a2218a392c85b085210b42c987250a551df627d82168e4b1df4387c6eb1ebd184e214842d0b2614ac3be870f0e4a1f5c309857f100e08041f888631baa050c0e1886186f2225242dc42710f5215600e8d6090a71024278485187ce100c278481780b217e2409c819069a1f3a408c16f1b1d0d4e1268352884f109c36b88629003129400c4613885a10a43094427884e20044374427884e152469f44279a7e204c40888170c161b4c32a84110092109a426c98b0c3d01263ca84d10091109e2138429180a2ff4603898b0ebd204e2b4855d1025069e51f81a6908f) (ReplayFast.packedGroup 6 0xbdc32383d3061e002406e8d34858f064422c4283805207920bdc32f0591038687584be813b1ac4422405d8ba24232029c3d102822d6a007c00f084203341f2849100ba0384029830101322424008809c81c3033402e84210922003c1f285990fea3f0c04e8c3280bb1084248800f019a0174070805307ca3dec0468d251a9225bc1648d831cdd0386248805d00a6108406683e50b320a0c04c90eb121200d416682c9080602741e882ab084a0d0c2ec85af058e36a202ec42109220174066800f01e23f0c05382eb01c2067c2af8fc302f62fe449785d50ec10bae22b8f7b0aca242424f817b117a0baa070cfc309de290c510891d18e603842ac89670672160c88a89be80bb3af4783805c89233014007434988ae307a180c3e51ef61fc4342896e85d712442ea8d190d4502762018f7b1e0e0ed4212405d8c020bac02e8d66801f0334210800f0f3e1084007809d019a1b54312819f104102761758348801f03341f2842116b202847e58033013a003c02a80591ad236dc180887121511e7e3cf8f7b014103766a280dc9867352402d8458980b115c2af8c04884303341f284211d911e061198780985b09cc64e49ed8c0e1ac44f64c2b80aa0164735468d80660014119868d059a3c4c5c24b9b8c0e1ac45cd85b4983f13646708c1d8d96151a602c4d909aa1b2c6cf4bed8d1e36e20cdc29b03360a4a5eec29b0526175c6e9442197ba10842af8c04884310845eec6d50199108627b80cd08420e8c1d78c0517da2f7460bc4571bce35e2602cf490bd12ffe1058195042d2fb61f28df1041606545f68bf99be23f0c0538339007e05ea34ac4ff16b61a525f6c08f05162ac401780a705912f765078db097b71a3466290f4859f424c1674bd78c8e3ed2168c64705a12f568598018979f37c40664bad8b5237d2196c401054e0f9465a85dd065a19425c2ce49059911562c0894a84bf331475e8e7d04be3b2c22a492f9a92016c49745dd859e17741644a9b80aa329a34ac69507a52a0e2c08aa489fb13f434a90430031290e27784e5148526e61ef899486470bec0a38322926b0fdc79d8c8285a30fa416848eda05e086245cc0110db11f560b1906e819b0334383c0111a19166e27784e5134514e63348b76887315544ce42e38b0626520cdc5d70c3d03360668d0d0a72157c21c82e30abe13dc6d88b6f08ae44cc0cd83b30d9e24d45ea8ba7000e11140bd849917e242a434488b88873343429c855f05c614e42af84f708ae14fc6d88d0d08ca40a4899819b1a820ecc3678bd317aa13945f98d29004211143b4843917e114e62cd88f30b3614e46868b9f0946193470a870720b9166e686859b090e2f942b0892a8b37166c2aa88f88b3714e468687070b36128c326905d19e9166e686859b0e0f121c33482a71096103c35486ad1fb20cac0728ac48b37033429c8a8307ae166c2728a9b09d62f3a29ccf491a1a03343348487175a1e547d6811502221aa4356832b0e0e1f5429c856100522b141d881e5208242a401c89b9173e23ba3eac7071e922e7c2aa88ec8a7324d429c8d8e8e0f34343348fad0d5a1aa419586a10f2a03c47a4848720522eb456287070faa10743a988c711d63c8446d47078b3213943834ac58c321a2a541c555158a26045c28a828fe315943f842e38cd221dc255857b08ae319426c8d7905c61aa435685af00b6039430b8dbd02352f5622b8447005e1eee08887ba979f33bc4ff4bcb899638aa404c2a710112f261fb85348fab2f243ea88ba97930e2c1c088dc95771874365868a926b0ecc3678bf48c2719a469d4443833a184a066c3ed0b1e3dbc49a90cd0ac23bd40ae90351746110c0fc80cd117a33fc7358d5b08ba2aea49ac5991cae1b64243892b87662f7c367c6cf12691fc622b87f08d9f1b3c4954aaf846231d2495c399071e24aa327c2eb0c9d24d63678935072a2aba5e2c4ef09ca2c0a5d6c6450c9616bc3428fac974f15644454ba397463bd255dc3ed02b609e455d4a3f9e12356451f4ba39d0240d2327c30306ed191e327864700312e7e2758fd4973713f46bc4b978a92206a5c4c3d721712c763c78aed8dd614d245ec18f11792aee0fc80dd819a0372558c3cf1a862d6a525c3871ccd292673e8ecb11f928de4c588b6925f11842a248bd830a004a432c185029a077a42cc56510b121765ad83d290b3004c2de8ed08fe3359c0c782e28faf0b2416685d11c8d1f561bd88bc8f83327c07a479d87320e3c497479387b62ac218ac73507ae0fd41508315219d037606e80128ebb05bc3c942bb817618e415d46938cb22e8a348c4071d4918de440851e876f0a9c432436386c61a4c829434b8302082a170c2e10da60b8442e880d12020d2c4d483b714f62cb405b879d16490d2e42e8ec110ba0b842c58b2d069615b43f88b1b09be2c921a5cb0b165a21741708ecf15a20e3c20e87530e720edc53d83dd0b16240455483f505421f545ef8a13069603dc3ae8af105ba24241d3824b0ada09045248625097d0b863e08b2b16161b6448083b714f60b84663863685c30edc53d890105c218de31b8a1285c32aa41db8a7b10ba32246c7879500222bc40b780f115a20e1417090610f250ede3eb86d70fae1b4c5858b2d10b221743eb8cd713520f6c48084e7164a331c50988930eaa1c4c33c8d9b01e232042b880f50166))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166444a86d88467225406a82330c7522b62ca88ac8467212c356866b1716103c1538fd9046624aa44ac09d12960354663809d141a225436a809d165213bc04e80d505a62e9c2e390a711d1225606a88c508022254087813105ea36d46d548c5813a28342ac809d0046171c06a90a715d510ae53b8acd148a088421548c1956613cc4c448a192b2397c4ef480f8c722c3a398c0bb08862e1a309ccc701a9027606a8cc7013906de03e8130813b02740db87f5013a06dc06a84dd09c622844a141b7813a06dc2728890836f035404e84dd118a251204ec4e5036e027445a41b789ca0274007858101aa138c3188613001e16045c58731036d18c627186d51209184e2ca88d30c2623c20dbc59511ce0fdc0db461387ee184a0dbc8cb0c26239a04ec0d5036e05b404e88c1109619ac35084dd021e0bd40088631049627a41a789dc8e0b043c75c409d813a06dc4fe462b97161b622eec40707da0a9c06b8ca30bba33dc0728031208d06de2c08595115a05b42ca878518f634243c786eb036e427c48e8a60836f02740b68595036d127e1f682a701ae3dbc4078ca30bba39bc328862b216906f60728704836f1e1463d849e83630f6c0de81b11e3e1c440db8c46837b31b41ed81b1037a3c7a450c6790c6121c684f896a8c8b160445646419d3204bc09884ab10e118ee20788a084670a9c31d8aaf0c8a16bc425417b8066027a09cc913072235aa04ec09d02da035420088951cae04e20b6d0a701a904e61da8f7f085901061f382a701ae05ec404880f00820cb432081390466041c0b6492f9c821b7c15380408c63043c828442d87ce17fc6a2843482f7035c0bd409d8c6202741b3c4e3142d0b9e7ba89e4813b18c404e84e31359027631880d5123a02742c085590b8e138c57a409d8b2a160448485590b3e1e1c3898f7d14ba181c216809d07c60b9c1b3491d9d1e0352484c5951ee9233e72f8f7d13852316087866d20a1230626e84e3021e19e48288a028c63035431884011143043c33682ad025e04c4438c03301d918c620082a71db9110e31c89ac8693021c14b404187ce035c40780410c8108a626e84e5119d07de26e84e511f1071e27782d28247048c0e340d58692035443888ff09de2ca206ac349154a08a41a6834901aa115489485710afe08a401183e70bfe375486985591cae35140a18acd086a0df42218aea81ab08a41a68349141a0d244a585590b2a171c06a834915d608a41a4816f0d62181c450863103ed228657589a50f5a3dd4566434989c613941a4887112090d26271834910e22ab21a4c87109c613742c08229069a2c844a98a170ab20ff41a4488f950a13cc4bc44318b0210c2438c6d5045110c649485c7151d07de1f388710b1e35146768dd503ee133c22184308c6308a41f386310b1e351467681f7086a133c77546318452101436882290dbe31e41f3858f21e235148698bd921c218c2438c40510e1221634e816b20b121de31c89ca90e302741ce8e250ce6404a318c4ab0c611f961ca87e490bb22847be88d28feb138c272888e8fe30f6453b47eb941613a44ff479f95d6171c50641af835e25023cbc4a317ad1e062af8b6e8e530fec5c941b18b0606c2325c64b15890c8e1ef8322888715ec221465f87d23a42204c4090cbd0d861b08cda8e4f0f5c4dc456d8b1615b2244c00f05c1026e244809a82f73714153840107ca05ea392c37b0e4d1c0e16a87288d470fdc81b469595ae3eb2346c3db16a5199e1fa83f7139d02be22b8487015d19961fa83f713a9184e1ec8b528bf7160c1ed881a815f19a4309905110ee3194057857b08ae11642af805b00161fac29f43498e3a3c8c0b780f1069113f62c1858112ed127e6848adc89231c0c001443b92ae397c4ed42298b321c6c114435f9efa397c52a425f87b2345a12ec12f0266042404f42298e0e24aa0e5ccc519ba199426c4195984e26e46ba40e19ae6206a06ec2a704b903362af8cfe801f033406e800e805733140158540801f033436a800e810303840cf400f819a08a40ca800f07ca101427b90971e92097c46384250ac213dc06683e5075617a422c8d790102072c3b08d95210d02060cf8081011a073434a90e8845306541148601019a292430386b10bf6404c6c64229832a10ec114855f0c4a02840cf42298876033420283e5084a13dc0ca800f17ca08a422c8d7906be1b2c35683b516ee395c248819f097e30ac8754491916e44dc3b0443b832a003c46288850ab22f942af84e91181097e12f86010c0e17ec8098c1c8843438442e402b998a00aa201c3e51d2506567a480cd07ca3a4c0ca433999d23dcc1654195832a0334187c3e51d91065606683af032a0c3c50784590bd10c3e60285e8832b3c1c066840307ca0654212430b84660bfc3468292832b2f3c066840317fe03341f28bcf0806082c0ca8d43061610ec119878108060bfc2f483d3052e186c721830e865f13dc57c430b819a100c105819515620aac1d482ff0616023c2f4430b8466033420183e5052e262c2f4861b0b5e13f457c4301917a43a217bcb5b05910bb62ec834284af0ebc14d4235854e08d485d825717aa086212ec25b04ba0f4a175c3e51d8a0eda140c79704b60bb212ec30b04ba1c92007c0cd001e037620082a707ca429c6688dab0cf20edc08b86a90d5a23dc6e282810cce) (ReplayFast.packedGroup 6 0xfec3538c1485cf0d3450342ad94ee3bcc47f425b828e0e548054197828e402a07fc8110f1a03fc0738855003a0f240688435032e384a0dec66d064d06de1108b7c81c3164c65d4041808203842c0809d21f20d7c17040e1808216041af809d036e027402082e7093e16042ac839909e619a417084130b32102c5c88a1d00221abc070810f1dba20fc1788df709b20ab412d913f0c2e36f42ec85db0e2903862c0884f037a038224fc1b705c2035c2ac84130b02166424f84f39426171c578449f8cd2102c195c1c91722287434586af00ba0caa1dec49f0b3d0d7e1cc87fe85cf0b9c0208c270b0202741af83bd1352164c3098cc712f50ef61de8c9b093f1c3c3c743bd882616641af8411143a0b8424f8aa90cf21b641de8fbd0b621c1474f86571f41127e6128a7a86bf309c2c0835f093e164c2a7859f0f0a31ec1a2895e893f287c4ad435f882616042cc81af06be326c3c387131172233a21dcc2513950ef6425866b021617241b5820886cf0fcc1de86bc85cf010404e82e708263432173c581087600442c085930a9e167c3c28c7b068a1e3c37582e7199a0d9c4bd83bb130d0d9e2c085930a9e167c3c387131cbe0d9c1fa8a8685cf0b9c4af443b85c226a474787ec88630fa47ca43bb87ea24da1b3c5810b261a321afca13035e26a20b5c3e51f2a05ac155869d0d360a920b5c3e502d60e746ec404189ca0102196c06b1ced08ee15388090cf236ac1b188f68103068c40589f080830104383808080830204020823b1cae0cb42a78593013a0d7c36a85810b3e1e1c38984e310b90d7e1f184051ca21e546c78d4301fe39042e58c031f6601d41dd432d813a0d34480423b8102010411d8e570daa16042a785930b3e1e143bb8c7b06ce05cc78d80f1065a36ac33c8430865b160406a854f0b26167c3c3871312f63df4529408181020cb41af90f911e50d7e1af8081065a34321afc58106be020419688f30cd2164c2a7859f0f0a1ddc44a89fd021e36ac0b9843189b21a84228852e86bf0204196809d16150bd608782f4865b214419686308687138c482432d87ce08ec19686d509c6160450b80d515590cb66988679021e0bc4757842c837b165450940818082027404081bc85eb094c17a41bd8b022c2c2c9854f0b3e1e1c389835f132902062c0809d0daa06dc2a785930b3e1e1c271808082af05ac0ab40818e26127a020c1bd008202043834101881e40c415383e9111a39ec080801b1e5e300a040ce5701010c2e63b83a9076d020604e832d0686333404e832d0daa0d0c17f840507d202041d48231061634dc347865117da0eee2d88fac8103231c20283bb1a8602021ddc3e9131622dc89b862086870eec480432d869a3a3c11d834313e205d404e81a3176508ee04e823a808306f42c0809d00820cb41f684310a9e43c447385c70fb622ba218c7f1065b214c5854041837a13cc21d832d008233341ddc8b50a9e16042e388ea80831b54020432d8876226472886d50b02164c2a7859f0f0e1c4c3c28c7b0862339c2e38f1b077603c419680b303da263221dc09d087513ce04e84f3047643c42ff44f3813a06f411d8899013a08ec36a8343069a10c224fcad509e626b2218c5810a9e164c2cf87870e26138c44743438b02153c06a843084771b540db41bd893e1c1c0de416b846208ea0abc3e91f2a0aa420583032086055c1a1869b0d3a30340eb86631f59055e0b58157032e1f3a11dc3e91f2a0aa42058303208608f411d81d7032e3eb432782088bbb03544fe449f9c8206f62c0809d037a191443088f30bba127a430c92f0502240407885930a9e167c3c28c7b1e36333445a4645837a02743228853087519160de83e5101237141ab8daa88773a3c48041bd837a10ec32290f1072a237a322c40b10c117fe2c08851113910ee0de843b0bfe214a204c0d3019210222ffc379081632b221dc09d087619120dec581013a06f42ff8b0b21e2235c06a8233115d22564fe80d5153117fe2ff858110a2027444a889d916a035446d4895920217fe06b85fe837b02740de843b112a22662c085930a9e167c3c3871311ca13cc4514895837a153c2c085930b3e1e1c1a687130b02265472f8ac290a716042c9854f0b3e1e1c3898ac309e6265221dc901069a2c2a0dec5810c8a214c2c9854f0b3e1e2438587870e2610ec06a81bd1502051c4ba48538b02164c2a7859f0f0e1c4c42984e30daa223e4ae8e5f13c5214e2c085930a9e167c3c3871301aa138c36a888e8c8b214c322859513ee1b542718a1090a71e1c38985811352397c568482b8e8620aa3f8d0f11201184e1fa8b5284c337dc28e4237919a3df444c423387da214a0dec54f214906de2718b2c8363042c130820682db04240db40d587fa339a04ec09d1296184c119809d02da166c1cc80d5001e08da06ac0d51ca20274119816d0362225406a85990db2166c1cc884b0d521ab40de82378fe208da2cdc3f307ee27aa11bc4190ea631ec5758f63141908ce44a809d160906c60d88233013a22b444e80d5073208dc2cd8cc70cda2564828859501e20712456c09d046606c406a81af198e160c00788b3138e1ba41f990a713d506c644a8233001e027406a88ef14c6263c2c18ef30e261e1c66388ad13e906be1ed85830b2a0fdc0d8859f103606bc38e463b87b20f6c4b642338466)) (q (ReplayFast.packedGroup 6 0x1e240b7870b065a289436c8d8f082219347ce8abb1ea105ae4158c7302d51dbe3d788e50f5e24cc40481230f5e16647a4876f0b26153c3e44809827a1ebc404882b90a224b2404c7af02d617343d7813d15851f264c38efb14b909ae1358e07184101d63ca84111f6601d420f8fac8f5f08e42088ca90e0d1e5e3068796847343e411c44b58c1a1b220c9c193019612d2364c6a7070e0d4c3a586c88f2f1a9c1c382d90f5d14b60ba86a70a5908e63838797047222423cbc0110f2e13bc4a947978e0e08e6720823902461b8e3ca8d8f0b961df211ccf49024506a611c81a885bf18a43cb40ef8a9a03ba16cc7430e720e1c16f82d90dc51e063c08458827b43e409e418981b63b8c0c44663959a0104499462f821a413225ac7f11f5a198c34284b50d3637ea254c3f51369064e0c9822e888f0f647dc412b9ad2032c6cd812b0bf104f609e882b150d04f6415813d11c9062e2c18986827b20ac09e848903160fb463784470f1e1bac20e83991265062e2c983f50a9a26d44c3413d9056104c2cc8d75103a1d4c3ad87770ee604f420887bf1b1e2874170816f0d42164c2a6907908f904f6415813d082635d440e875b0ee6166422382e103161b62223c47d0b0224cc4048acc8317027429c8591054504f641584130b3204f436c84131aea20743ad87730316261c27284eb0b061c647b08a5714b214e4170418b8a9215342aa82e10316111c4c08a57047e1c6209ec82b08260fbc2cc86d90822363c3ca8a1d027a0f4c7d9862f09521f2451181228f93241c3e4892090c309d44da8d0707b2225a42ec54d05c1214e27784e51291213e0198d5c908b1dcc23e48378a9a26d2416cf4905c120ae209870690173d2404e4809894613ac64d8ac9130e054c7da8819016618d41128a5c8313036c32688f503110a0e2b0828290030bec1fc90cf1c011fc635786ab132d195e76f815d0cad1fb62c6882c8fb716dc31080ca8e9f02140e9874e8c8f43f431486468f9f128c2c68cf51a9a338a25ac4c919ea11244004481896a11fe23a847f09022dc214ccd6305311ec65a8836c8f3f172c32c47938bea13623c6c09302651cf645e8ef8884f109c70f470f83b602445ab47058cda230a376c43301da00a482d46218612054470942d3a05e032a0e1c14703860b4c0cb41b1812606c2045c39d0606022c3108ccf0be62112216c16d08590b4e16987088c1304cc24f80ca86fb3424304837d0e3e1adc39f83228c7f18fc5ca82b68dcb154441b44c38206042400980cb0896130a18ac713062a07a236ec73d1ac91b1e08790748d7b032c6d941ef873207ba34bc2a10fd23ce431f425f87b2097a206c187010a1032347c02903b9042e153810a8d1b0424009465790e6076a1e7c10f1149061e7aa8cdf079e06040c382b100361b92206ccdf021a06040c3801b02510aae2c2879284ff31ec3708202840f0aac13f41b18ad60792085c207135e10340858181030e06c400d86448ca301e4009464f8e860942322c091025118c61ec86391dce1cd43aa815f871e345a039c6dd00e5053e0a7815f0025184e1d38ed48bff16bc34b45db84620eb461642a985521b922e4c3850e510856248814a8427084c10a874c8a5f006c708813289e70e5c20b425f9d3a3ce412f449f82123baa23dc3f5070110562ae82e087030e0420a431792a21b4c18b43bd87ea0dec17d8b3904bd0d9e200810f19d5041e08386791f0d0d7e1bd872886332f945f3847b17c10afe25085f5093509ce51c82bf04e50c5e4a889531296137c32a894485db2e141e882ec85cf0fb44044197832e397a12dc25b1cbd0b4e2b986ec824705ac020812311fe13bc0088b288247048c72b816a8247010404e82d3164a048c01180e10f1e1bac3c2874306ce2c12091c0410246008c169809d164a164c1de8ad885a70d34011809d0082048c169854f0f3d0b4e57285590b8e0b9a0b5c04102d60b4c04e82e102462c145668aeb05030bec14042d3893e214404e816b05c2048c0208acd141a1eac575428187e62e24415875284670bc42b985c682d743e40b541c782ea05cc4f5416b82d6048c04e81a300822c942c9854f141a05cc2978b050b1e1b547258dd50b56050c5de8b4506fa2baa0b5c123008202740118b250a9e03843c387131142171c460412382d6395c27981c702d6010404e85990b920b8436c8b0502462c142a7859310961a8414083bd083a15cc1af87528247153c20585db0eaa1d5c3ad87350e161dcc0708a8305a62b341fa83d7072a3e7411986a114ee1ec415090cf062e0c6409182b68bb72b341dd8aa48b93071c07f816a89e7071c428816a838f05ac72b81c688570f5c26286c70d0220ea1bbc40b0da23e2c1bb4281872a0e6455e41c782d6010404e85db038e2c942e4809d008205ac2ed8b2509e6071e59282811652071c2bf83e70dbe392c215428181c21e1463d8a0d01aa3c6c07883e70dbe2a94140842a8bb7010404e86d5164a13cc2e4d129224214be43f8acc82d7008c04e804102d62c942c983bd160913ce070878518f628341a28b04877b15641de416b8046010404e8b2501c21e1c279849f134a1c4c0b5834d055913ce011809d00822c9424f839d07c6010450680d51a622a9224fc023013a010459280e10f0e1c4c24f8e5f1599127e02089a486bf1ddc7b5852c85e3) (ReplayFast.packedGroup 6 0x8e40b1852507c60eac2d3830307fe37fc4af833103623a4c38786d500c628122d3c6d5062208e40b183ab0b4e06c43568041027a022c3e4847d0f121b9c4f88a05142e1a9c20286e518f220aa2d3c3110d5a04f4045895f06630c44356813d011601042a682c10b263bec45a42c186221ab409e89cb01170c4435680410a9a022a10acf5b0471022e11c8f5b042a160c04583110d5a05a41fe823902c601042c9852505c61a6c01187a9184e1fa41d08cef10c21d4c63d8c6b040605bc07884a30fb21dd4198421584723d6c18886ad0082164c2cf878f0dd61e1c389816907fa1c740bc8f2301f603e404582390356169c3f489950582122c42f82148b4f0c4411c81ab12e611a40f581ed10660852045c3110d5a01042a6831104723b0435680410a4a169c2c186f30f51018e5ab8e0b00c6022c19445a7862208e41d583e30d5a05a41fe81630e3a05bc2d3870f079a10922d3c3110d5a01042c9859f0f121b9c3c3871302d20ff438e816f06ea08e41f18ec10fbe169c3d686990d42235445186c30daa3df42458905055a02cc305815311f11f7e1fe871d02fa0dd447544478fd23ce422347a9931a09cc4d447018a9a2c9237ccb0b04e62b72377c47d14f51ab611c8eb10e0d1a7623e8b0a82b72c2c0be8adc81fb0e840ad40bd823e160c1fb8595203e180c3a9875518f61c4c63582030916013409a80bd016a052c07e86f90e011a6e2c189728bbb3a9c6d5459d818a281228bc17d0d45112601f8e808097012c37789628617073c6c74237846e23ba11cc01104720c440408c990b321b6411c83110616020211cc01104710abe335858d1a021aa4356801f055e16bc34e84491981130e27784e911f10e762c986c705c108e62cc86d9073a048c22a8239098611f4488878518f63e44720893a8987048c04e894e873b0e7418886c701010e761ce8f4910b90e762cc86d917ca39047a48311010216642b784a31b563ed42d88fbd0ca50cfe25188ec835338343c3405780ae0262070c7f510a6222a040c0e10daa02040d4895309c6252a0d4c0810082395c14a892503510a562c1890c8353131c02080e101020a5409e891107fa0e741f1859304023e7c0b780f10f521eb41818c0f1ad2075c0d4860085e3254c2778890852b0204020813d122224ec139cf9102fa31ec3c2847d0ae6167417842338b1a128c261408180820384263813d0a9e0f8c04083fd02e603542b98c150d4208cc1ff8303073a09cc2f082951d1108ce04080d50b06395c119898c81031b5404042958d360a52040c40501020e7450b83e318f2022c4e0839b0a2d0206292808081c3004402084c7027a038419f893f1cae0fd42c9854d136a243219fc1230bba0cfc3ef80d5035e26b427784e91146128c11f80db1a151f7e2a7859307ea26d44af45dd867e0b8c2ee433f98e6048a070c041098e04f472b80e1127e0fd4613841b0eb61dcc486858308f9038672b80e10b061f24171897307fa01fe03f834481c30354070878f0dd6443c4fe427382860ff42c9852501aa05cc2b98c35182a0de43508e25067e33ca020c7070daa131c09e8707101609cc6c180411426201c45087df0912036c1fe88ad1e4603c40974273901609cc25685ab165a29ec44ac63917d10106256804084e704f426387071016284c44a8273164922ce2aa8b1884e729ec17088a10fbe0eac1fe8595135209cc2cf8549002a024c6454895827a131c383880b112a284a450ccb705c12256403889514f622b41fe88a0915b15644a748a18b0616542cf8f230f0e03c444ec713091602cc44cc4a3112f1f3c26b489585c232dc4d4488f826204bc03c80ca90171c1c6c1880a84e71e1c389878518f60f8424581eb016609ca415c3871381194604286509013170c0f140418082253a403c123128d142e2b0859514ce3df438987870a16167a3fdc55509aa2bda3eac2a11d51182604886088f93160c4af4779939602dc45a45c781b60b32285c55515fe135627b84570126126c22283010956040c26a44c782d22a1a139c143098d056e18183eb02b63acc439870e82d309cc6c18168898f0eac1f18201040605bc07881db0e1e01e404283d11b02302a0b4c273027a171c2a489d7153215342aa8aa915420fdc3bc8a8f070a05a44bd811f07b6236c04987fa82d313dc3ea827916aa163c0b4850b001e131c2be8445100d085601382148f5f153454945c7827a09cc4eb859515320fdc7ad89b512f509ce54387070daa04f4383892902461ebc65b89d70ab216341f1897b0b06171c547839d0f92036c87e84a3146209ca3e4c5590f5e048c4eb8595196e25ec2c1859f0f0e1c4c5568a53091602cc0a984e915411ebe36a816a846705cc2ac8232827b43e409e47978e261e1c23e413d8f9204f40b5c8db09de2ab209ed0f90f5e04f40b58809001e1e5c46f890110ea22ec6448d8f0daa23740b788e3096b153425a4797901205ac3d7813d10de12243e48ac310ea32243ca80f10f2e160c2778ab714520b6635382d9123120263d788e502d61ebc09e87c9101220ac7bd82e1130e13bc2c988d914b51e5e4c2897d12c215343cb482b89de2b02404c16b0f5e04f47608ac28f931ebc09e876f8daa2b0a0b5c7af11ca1ebc49987af02d60cb62778ad482d71b543b787af027a05ac244854f024616644bf8c9b1b1e))) (q (q (ReplayFast.packedGroup 6 0x165425487e90a92180c3a9814318f6146c28e8c6b085e05bc5b18700826b02fc05e80a5004e018c4d28669032a37dc6e084d7095625ec4b9858100c635b44c386970a920884376864512d102fe05e807512be02fc21d89d6817f01d40528a0c817b009c32080a5a09a009a039c16f0d45009e03980a50b2a009c05e899314ca2c0c2c18f7d0e261e1c2cf8549047d02f605f8027804e01cc7a48d9b026a03ba013c4ad017a0294039811d044e09fc2ca85830b3e1e1c3898063104e29545288a1b08e60ff40138f230e3a03e4213427f814a165411385830b3e22743c3422780e6265209ac093087e15ac7d48683094102f603980bd0a9204d41138b03047f137457e84d50a9a2c22113c54d1e922c2210ec54909c615343fd8b00817b02f42c180a50b2a01cc2cf87870e261b1c09a817794ca3df458141358d8e02fe03984e3160902f603989930d8e138c4c740ad991a1d2c36140a580e601d4052830b1e924422052c07500e6255c2c189fb138a0c2c7a489f71ec21e1c389848b0166054c27489f280e701cc2a480ad014a02f453a854d14f2135426e8a6c817b15347a48a78814b01cc05280bd015a02fc1fb8549026a1534174821d184a2c8c26a855502ed08765518aa70086425c1bd8a8c82ef2c4c6128a9e826b0f6c1fb854900c615347a48aa7159e1fa4301875502860c54059908b026902fe2a4823f1e92089a056c0730a9202b410e85490a9a155405f8a7b012610fc24d84f720de11740a886f2817f3d2453540ad80e6029405685490c5a13a405f854d162a135459240bf8b06427c3aa871301ea02cc1fb8603028613a42a4908b0a9a3d2458d40ad8a92138c056854d1e9226a205ec0a507ee1654039811d00c60b5405e86c7053e0f6c17a8a5b106229d42a68a79212e297c1bd8b890d460f0c3a98177017e09fa17ac3f70a92153417482f50aaa0bf484b869b16450bf657784d515c10bd61fb837b00862ca2174c06315962b3c26e84d5158d0a7e36380bd00e6152411fc9a309ba266c26a82278a9a269a09ac54d116502f605280730d8e04d405e8549043b15342aa821d09c629a210ec4d509c629c205ec3db0b060b541fb8595023a06ac05e909f0c061d4c3aa8149028a31ec3898c6b040603d41e286e0826b152427180ad8a9a267c26a80ac814b01cc03a821d014a27244ae866521f6180c50581430a9a28448378555140502961138075047e089c09a80a4844f01d411389cb0b06366c3e780b301ea1c4c3aa87e913ad089e03a854d1e92256a10ec075142e01cc36380a5026a01d411f41358c5a152403a854d140e13542aa89fe814b01d420f407380e604d411380a5043a160c2c089a2843b0fdc2ca821d0b3e17ec3c786eb071e0a7a052c3f700c602942c1858109fa18ec4c1896d05421fa41de87530eaa1d5c4c48c7b0e721d343738c6b05f205bc1bb838f0d4210aa113c0750846089c4e4866521f6282a113c075047e01d421182e90c5a089a09ac073004604d214fc063203e296a10ec21d0aed04d6052807500c614ec21181351392282c7be87130eaa1e1c5c48f6113de425c508413580ea04d411fc4e3138d04d6211806300ea14ec3168135044f1d6c3b98f61140e1fac0a5c56109a904d680f89b70b360bd44dd4073823a06ac031858d0d8e052c2ca83f7047e04d42c18979100625c44c282a1077a0f6480f8af50ea61d5463d874d0e6a31ac10182fd009a03e431f822704420c4c13d807301220e9c59f4135829608fc1fb85950b3e1e3c5768134847f02942748d9b047e024c21f856b1f5243bc25040a58b2a06ac77b89b10b3e1e1c3c787130dd6427c10e80a4829701d43e4807502960a7c03a814b09223d843efcf491425124603a829f1e92167c2c9895a8297018c4f2413580c63cf44c240a5809a018c438882318da03d401381350296029424847d392ae27144fd89f5113627321c5c38b0fa51dd62ca88888a2f0dec28b4697888e12cc34b45b587ee2c722bbc063130a138c4c1453b93c6270c4ef862d12a9108e03a895d083f138c4ac430b93ea138c4fd42e98fd2273c31689d4843b0f5c6b641198166286a023c0471c760ca203ac06321f201d408c8ec10daa21b4075821d0bd20584222808d008e0ba4250421d823243e436a80750ad617a208cc41100c634347ce811921be163c64487951a863b7c10e841f1f7a044401f8d5b0e2a15ec18f831b0a7504662088d0d1f3a018c1f787950232104478084111b1e32240c0877483c315ac222808d04d6011c250828d03c10ba60f2828d04d7111428f8e4d008d01d620880630b1a1f7c644907710d61e9436a886d00ea0ba40b083d3084609ac28f81e50de200cc2bb426b8fbe18a487c86d520ee10440318c890b1a1e94174807507a6108c17f84a310d60c2c2b5804909a6163403185b517ba3a6c2e8826b1042231a3efc81f1e92163420880630b3241dc43587a50c5213ec1f78a1d0db21f6682687751d361abc00f42a385461b623d6c57719951dd62d890e11a051bce2c6857d094e1fb2372d04b02791b0e1bf86a70dc91ab61bf86a710011a6e1c780428c9f05bc327429f871e0a7a2d3ce870ea50cc64d684ef11450b060b181b0842b08cc045c4fb0f49018e10a82c106221ab409e808b0f9201040b4847d0f1e1bac3f489fd06221ab4020813d0116) (ReplayFast.packedGroup 6 0x167a00ac5950352167a001c01f09ca000c00a88f2803f007c00a8b048007000c00f815d1ac2034403980f3174501ce03a801f002a000c582815d1ac227f437c81b710e610d403c81dd0ad6137457f4015803e005453b807301de00540bf80c505c204d42728229058e232a09ac3d70b020fdc2ca837b172e04d2062c3d70b0203120bfc073002a018c27288c8826b0fdc2ca837b17121a8c3a9816f18f6080c0789071045101ce0778015003e000c53b858100c635cc2ca81350eb61dcc2cf84dd0a9201cc5374135979208fa039c09302ba06c40ee837900e503ce0ae8ef5026a358422280c7117903be00a807513950056031801501e603bc0bf84e511ca2f243a98c7b18d605bc22c81f682ff03bc079807502fd06560b7838f0d4504d60ae856109ee31bc6b081df03ba0f2406380790e9d03ce00a801f000601d40318a0d0b2a40d477a8d5907b22b341c7903d0d4503be00a801f000605742b08ef51ac200fc0638ba3117a1f7200ac3d9000601d4031815d01e6160407782e1142616541fb8ad1071e1a8c40d816f0a921f7400a40ef81e604d42c080ee817b164c05e40ef87b203ba09ac0f300ea04d40bfc4e5116904d62c980f30b02000c1ec807500c6279468681350a9a0e3c40d817787ea275a09acee918dd03ce00f8b2507b2007c001807500c6164c0798667141a2b3428b8aeb026a051647f8cef154904d60db815d07b235840598873086a01e432b81dd06f20e9c2a4881b150609ec110844681e7000c00f807500c6283409a8d0d0cd62b342c9815d0b1e0e3c0e280f301e236ac6fb856b169e35da09ac003081e31bc1e58edd1a1903162a680c481df15346b640c587ee1dd205ec54d1111007e00180ef017a007c06288f309d62bfa077c0bd003e000c03188f309d6057457f8fb10de23ea205fc561206a3bd40dc844b1ab2129c39e40bd800602f405f8d0d018a13ac53740bf817a007c46a40bd817a427c3a98c7b0b2a0fdc10180f1028902f600f800300ea22d405e84eb0b3902f603a8003003e22d42c884ef09d6280c0ae808b1f523ec40a987b50f9a19bc22d8c64803f3b94001c01f017a160c0bb80bf000604d45334003800603c400f80bd02ee02fc03a89fd0b2a03ac2c180630e221c4c63d8787040607fc2cf83fb07fa05bc2a48add13da06dc07787af043205840f041359de608da05fc177017a007c00180f1021e089c2ca80bf026a294438f903282ef05dc05e8583003e000c0788075094606544fe858d1e9219a46d6817f1f26054c70a8dcd0c860c6c7ce83f1042905fe3348dad00be16340458dab043217f4225846319c63a6c2b5877f0c862cea0bbc0bd003e000c078807504ee05fc08787d30b2a0a7c1fe82030e3e1c4c0bb800300ea007c05e827702fe043c3e980f1053e0ff42c1821d1e450a7e54884e3152d09de00f8b0f003e065427788f2844f01d400f89fc842b03bc7914213820604241198029087e15ac27d8cca817b007c4ca40b58ad6078a026c17d0d59009e0e88c4c803f007c0138595000603c41fb820318f61d4c858401f80ea084c00f804d138e1394453404d80ea009c109801f01d641a445a401f80ea272c1098075003e009c2c1804d0eaa1c4c3bc80f4809b1fa443c84c6803f01d44e58213004e160c03a801f0eaa1d6c389877318da03d47798143016602f42cf8549211622c47a4854b05c1007e02680750426009c00180f100c602d45c484a30cda045c6d589f10d5e1aac3588dad08c6007c7da40bd9e920e7205ac3db0b0622ac05b8ef3203e306c37e871707820fcc39b82b713b213ac13b89dd0a0e26ca026c0750426009c031804d016a02f2026c063009a22aa109c02707b6000c07882130b2a3202109c075139601d401381950006043c4eb8c25141906de0c18620832b000c052c58d0429009e0138595000603c41fb820318f61d4c031853510e1009e03a895e8007009c0018145014a23342728a62814b009c00180a5028a03ac03188f3016e2dec5cf84e516622af404b808d146609040db417f978a23bc27188f0828b413468640a5932a000e03a80a50006047c0a2817f09ca271a0bfc583023e01d40318c1b071e27920a2c0a50006413403a8063016a047c27789c8816b047c2c18c1b071e013627789e2800702942c1802700c6089c001804d028a234446485b5045219a482880b4828b009c001822707ee02941ed858321f6106c3aa8713055902d623e8900809b000c013804d11a2138c469404d8006009c11380a50b06018c02685b50bd20fdc1ed841b0ea631ec635816f08fa0652026c8e30c5a2382001c02711aa06ac01380a5044e09fc1fb859507b6160c6b68603083605240a287530eaa366c63d871318d6080c07a804d016a1b2c1098bef0dc2000c29483bd02fd09fe03188e4844f01d401388b4817b160c1c7841d1e921d6c4228900814b02f405284e51349065622c82e0817b029405e904d032a13bc4b841958b2a0f64677904d09de41d44bc40bd814a01d482684ef12b902964518027804e029405e904d14ce02fe4ca82e3017e1e1c582850b0d3904d653380bf8e263df458240bd814a01d44fe40a5804e01d405280bd017e04d42c18195044e309411f85b509ba29bc05786ee847f018c52e422794a6131c1fb869a832b2a9453b86691b8237dc26c8c0f07ee)) (q (ReplayFast.packedGroup 6 0x6a405980d3143606e4389878708fa2aa2091c093114a080c0994025804e024c00181230daa155c2028cc901de0d340d48e7f001206e450b8a13062215344e0860d0ad600948488c4c8247009c09190f90296284a091d0f901920c442c1812308f908a61fa80bc840703c405982030eda286a0f0c3df0b0602f20cac14b13c1009e0018e8f004d05fe3658542805716541fb81e0804f065401580c9004e000c11484051992189400184051992155c5508b21149205fa114c22915fe3cf42a68041159108a62c183df15420ff41148b2109c6089e7a48b14832b1b5401381950e0e2b220cac0c9004e00ac36a8227154203242c180270daa0f7c1fe822906221d942ca8aff15c606545e487fd05f6362c3a980910d421d0c5258a4084532bfc05e8b1a844f089c0088ac8844f160c1ef8aa107fa2bfc05e9097163505fe5718d13148100ae01390f91409009e0018e8f000600ac36a840519921894654802711522b52013c0c90056000c36a84051992189401385830aaa16542cf87870e260f942128a1b016605fc1fe8f2301e204a40ec8be4804f155400183e5080a109466485570daa05fc11382290c1608dc01389c1049a2924617423795e23dec4f842298daa285c3df8b2c844f000c2028cc90aae1b542748226804f009c6c742278aaa313c50b8a4f1b1e183c0b786c882ff13a4556415b80060c44002817f019100ae0158d0c824708dc4fe402b8aaa03242c18229048200ac020880b0246152c3c3878f0e261bac11f827307fa3c8c38e80f102b60f6c07a82270166191211fc0c90a961e3c37587870e2605fc001402b848215540648243047e160c56e86f915320fec27b85610cd23c8c01582da848708a4121800284830044120417f8b0627f41ed8c6d01ea05fc0a180b30bb62702120c22900060904121c67104f909062aa80c90b0616542cf87870e2608fc561840b000603242c18599143602cc334832a847f03242c185550b2a167c3c786eb0f0e1c4c1ed8ef71e3e03d4078838f072e02cc3228a2a846f27943c786eb02ee14d2114c40d0005089e56e8a8f02fe28ba064c003019208565ae910683c30e3c88b40c98006078410a80930266036c01186d501a603240d481b90402103445280f1044e255c4ba899107fa21f2113c0f112be401477b421d8ad61a3a10ac00303c219c44d284dd1339084e1d6814f0cbd04163ca8d8f020a060400d8ee284030a9c336810f1dba1bdc2038eb883c3000c68683e5040226b4686800307ca0784100cb5d01ae07c443181f7825205340f2c0ef0d19078627180031a1a155c4c681e503c2000c686855707ca10146648425134a25a406d860d049a1e343128439189a30bc0ec8ebd025107964bd81e1800634342ab82ea837313fc18041b1a1f2257a0d4c78d02da006a0c8c5530a5906362c686bc82ff0fd427940e181c20c5a0b4c3f90fa905862d685fe82bf0f5c0af408b8b1a022a07ecf6701f905460848ec2826b115418b412b835608e2040c31101010106188804082470c440b440ef81920aa2056c1ab024501d620786b480d3163c51f404d87a20d8a00fc3470e050016085813c8007000c36a800514fe138c0028a77003e000c00286d509de29fa023c56b087e11cc50d8143016602b47d885d90f59007e00f800511a9007e002804714de13a400180050daa29fa002c00300ea1654002801f009a01a407784ef1dfa3bec272871118f61534170845902de064410083fb0daa2ba2077c0030daa0134034834311fd02b62b58fb120ca13e434f4069809a007c2c180050f02054c17080b30f2e122a026c075003e160c002856b0b2a000c7608093008e229409980f1014e02cc219848b00521c4483d81dc808f084c452401f803e000c7608047114601342d580eb0e622692026c0031d82011c0318987000a15ac03a878102a63ea417087a90de20b142a683a50f41011e0018ec100c6261c4d680050ad601d404984d51a4626a44bd804d131a0e940db81b103c605840c68135020604ac07740058006001402388f909de1b545904047803e13ac00284c31209007e36a8002800b000c36a800300ea165400283af0122007c2c18133026202cc078848b0e221c4c63d878703fe167c0b7902c803f000c760899d00063b044d68003000a0ebc04880751d82018c4c38047053a1aec04883af053a0a4c2fb861f0ba217547608439003e158427b90970bd626344d2837f0c72317200fcec1087202441d7829d052617dc30f85d1080a10944d480ad131a06dc751897b05420ff43048023134a007c31c87871076315a023c06300063b044c383af1ac601a421c804680d3175c35f8dd311f9011e30580470ac2425c62d837f1319011e14d878b065100160238b21008e18940318069000a293c110860f179900166b78e3f000901a60318ad4808f189403184e309d22b240238cb31481011e0318d631d5635bc71f8e4d00d22c52002cd630482090c7038575008e00142d48f3081df138c4d2407580061b5403a8a1700ea03bc27788b481df01d450b800300ea018c0bf80930ad605441d78c6903c605840d480ef052506a66b182490c3612820a8c56b012605444f290d9138105fe03a84e9140905461208d6f1c7e09aa09ac5bd190e004a077c16102a201840098103203103162b081e480e720240f2401f8b2a) (ReplayFast.packedGroup 6 0x13bc4d6864d09d63ea44ce4047800a003c17080e1008d02f602383d7000a003c17080bd01f204ac6398119225104ae1eb87c9023300ac0788c6281f3003c17080e1871e1ffa05ec38f07ae164c05e858101c243340a2912881c3160c13a87c9126a25ea05ec3d7017a08a41fb89d6808f00540238a99081e001400780e105ce0fb46d58679009a304a070c015000a003c170807508fa1e1c38988f30b321c9c4ca81ed097202cc58290890db1011e00a8075000a003c170854d11e60c441ba89fd0822011c64481b917022b72023c0150a9a0014479837513fa11f43c38713062216644ca84b9160a011c2c682a280eb448486682e280c7018c03a814b00ea0054001893f071e10743ad877301c224a483b809d026a11f44a740e1802a000c49f807507ae018c1fa80e1013a04d405e894e81c3224427584ef128a128c4a9808188821df4826407580c6000c4888015127e0f5c01580f100ea224402080d90352226203ac0150b3213944a5904d0db1018e001890d00c6331c03180150256000c49f8891023e2442031c003121a018c87c807480c7046433d80150006243414a80810006018a040c015127e06a44a940758006005414a8063927e224449187191251005600a812b00c6005400783e50475018e03a827f00c61b54196407580ea331c00a407580ea038400a80810159038609680e100ea02b400a859101f2130a096c0e100ea1b5448280ad0b22005436a84eb164203e60a986790f4a037c3f340e180ea1b5409680f881870e8c7518e9280eb030c0a4807502d61b54070416b802a10144348883076d052603a8c73018503ee853900e8187000c06140758daa03ec07080230daa000c244847d0f0a1e2463d86e7029213bc00180150912164c45a8f9111d60e9403a800309120054463860d0a9a0e4c2ee41498046122423e8787120a26b438984b9165103ee06180150006020615383e5080a33446d5867911ee20f411a8d2b1069005600a81ab010203ec0a4813d098e02b465b818b13ca03547a48ad08293052400a80ad01f632dc0b589a902f33d24056416b815a0d3448487de8293005448b80ad01f632dc4bd834d0a9e164c4af83fd01aa05cc7ac85730e42022c3bd82330a5611446b440fb802a02b44168015015a03ec2e6813d0daa245c19840fb81f600540d580810daa2b5427788e481f703ec00a86d5001e0b8448b80ad02d613bc4d68aad0292285a0b5c00f05c2245c45a88db114605261fe8fdf072a050c87940fb802a02b436a814909de1b5400a80ad029203ec1f3840511aa22d446d83dd07fa128c2618fb502a618d405480b307a60be4717414994fe2ab450b89050342196c27584a320222c8207dc01501f604b627788b51212228a07dc0150daa03e653f89ad142e24142ca87c6802b00541a680fb09de03e444840fb81f21b544a940f9802a04b443786d5000a05ac00a86d5025a001464488751ef60b843ca80f101f213bc6c7816f1ef600141708c8911d612d446340f9935a293c57a858305b1030e36a82f0802b005409686d512a613bc44880410946036c68584e91289005676080050daa05ac0968015000a003c17084ef03c500560968005001e0b840f188a3116a09d4002812d002a23941d583fd001e0b841f2840504e615344758f230e3a0c0c078816f06e20db40b183030676178411881d70c02136c103401587be0ff400287cb001e0b84159847d0a9a1e1c791871d002a1c4c07c80fb02f2052450d86db0dea138c06141e3800a1b544d68a17120a160c0f0c54d06e904b636a811903c2000c17841198006018c4a98933025a13bc4a588910946022c7a482330232135a0f0ccb7008104660018295121a253c23e87870f9e1c4c08c41df8bee0dca0dcc3ed1a860d941a584208343320c07b83fd0db9056e02a81a082a3128c0a882d282571b1c02040c98192056c0dc812b008227940ef89870daa2b0c80081ef07aa1f120efc12b035e1dba0dcc0410dca056e02086c70a4a056c36a8041151603642cc81df13fa06e437c41df8192056c36a8041151603642c9859907ae21fc4eb83f5045214d42b987530eee06440dc89f082b703240ad891712be21fc36a899482b718bc02040c98daa00140648005127e056c0d441b988161fc450e41a987ae010400289110fc600aa0cac005121a24441fb81e082b7052c7288727000a24a449f8005052a08a20a5ca8b008302b4002894b00820014056812c80831b54020412d89c6254a020c005015a010449f40c9847224ca020c005013a02b44a78005047202b44998005015a04d402083f707ae02f2020c00521f202b4488402783be078c03c8028800b009c1e78004804b005c1094005804e000c012800501de01042ab8405035232a4004815b03722b42020c0c90b0600140a5804108fa1e1c3898025098e0ff42a68f2301e209cc00180270126166409680b301ea1b6411f8adc8297001401284c702960ff42ca80c90a9a26d4561414b804e052c568415b84e62ae2002c025000600140ad8405195227920adc027004a131c00180050192160c0ca89db008211f43c3878f0e261bac0ad4195898e000c002820300820652101c3f517060322012c027012603242c180250b2a08dc1fe8133040604c211fc66903922e44103868b0c2e0a9211bc00301de032404985830266)))) (q (q (q (ReplayFast.packedGroup 6 0x8347878526817b000c32a8b0c80cb0164231402d87d20eb48568065005a185418380e481631e2c056c4cd1c5502762c58f84811b005400fc003003e398c595401f803e398c87c800300c602740018063011a0e3c0408a150006165c1fb83d905660cf402186a30ea62c9c0b78c7b1f3e03c43098a4d21b6436204ec081142a0d7c579408d80063fdc1c78081142a2aac2cb800307b20acc19e8043038a1d5459380f1062a128c82680b3112d020600189aa803f007c33d8e630db101a60498624803f007c0018b2d0da62caa00fc00300d2398c59789ab14fa020450a810b020a1e546448aab149a0ec4078801f15e5020600187ab15e6165c1fb838f07ae0624593858502462c7c2a8840b07ee287433481c90d421a2c30284c480d3000c7318ad2808f00141708f03008e3c02010c00505c200840348081039a07640e9858f206a13dc6378edf1dea3cac1e485df1ab2113c76387f30a890206034800505c201fe0ae90351dbe158477a844921aa077437d80cf117901a600282e10aca057427b80691af1008600282e100fe02042c784f70ac20082040c00505c21594046886516d6216203fc00505c20574062402b890211fc241847918c1008679580bf1745004634482ce800b395c177800315a63b040018011000a2c344f38c891b1e1a843ae8af2800b008c00280030042000c0088a15161a29f42cb83f7071e3db43a9875518f61cd439f8f9b01e219e47788d9b149a2c9c11084e101760c8458f858f02ba1a642b58260800b000c002802195e61eac50a40058022001436c4011802201fc0108ecf150d0086760801100fe0204644858b1d9e06ac6c7879508221b4c17f886f0302086c40f856d004205642d58b4500921ef46188c491b0e00fc01e85ef16ca310c611826d00550206040807f1d9e004456189e50b2e03dc04e8c731aea320204ececf159a1b4c2738ad4810301fc767801111c90036001800c80ff004403ac04b00c7000c569404b80061e42023c3c71d2d00ae235804a80230044023846d191200ac5478a990d4e0f5c1bd83f3082e1d4c3278d8e808f000c555802b80c61b4c015801100c601d440f8d8f0f2a1fe40c0816f1912085c0ac87bd0166011c57a8a610c622baa03acd8f0f2a1fe40b7846d19122b7453383f905f60dfc35383dd05420d443a287350da62c3c15d881f1609018e008806300060f5c20983111912363c5798f1902de1a9c12887470eae345a031c0031d822c32015c02b002232246c788eb02de011e2d38b8880570044011846d11e5008e00189028023008c0018aab0022008e36980228023000c00883f507ae240c0238a148047000c01188db155a2aac2b684ed1541008e015801107ae008c0318a1702be1d5439a8cd70ad2272c15082bb1a7e2832031c02b00220f5c0208047a04231ec3a9909a805700441eb80231dbe0f5c0af87550e6a02cc66b856911aa3a7469f87628047000c481906b142900467608011101a0052008c00300221b4c586401580062c32008ccd713fa23cc54c85ab160a299c76f80f7101e405c5ce400f878e082a002c3ed016219b420380dd1825000e00180110101000e0028003004604f483b8662800b008c001809d0279000e040800301920014011893302f22b42001c02313ca018c00780030102008c00a859507ee00ac1708489008e2e2c6ba86cf0fc6445a015c02311ca047c01583f714ba01fc499402b8102008c3318825130d003e0118015098e018c0078d7501be20743a98c7b19062792007c02300c6000c47280e10179000e0118063000602b44f2400380ea000c040800f07da00ac17340e18046038203ac023098e000c244807507ea164c07c80ad106e255207cc0230006037c070cc7309ca2b3206fc02311c901d60018023002a237c03a81e113b5035633c840f20c502f649989e5035e261a056c8e5023e261a04ecccd0005020600a8d0c80c7008c00a8ac2809b037c3244047813a003c001404187ee05da011c047009a008c02080ad0b221044045886b19c6037c3e6877d1ff2088a026c041004602b400a859900c6008c02080ad0b22022c02680d906aa08cc671904d1b3631cc6a6404d804602b402684a305c221fc45a84ef09d6285c502905d02a501360118179004601040268015015a2a2c47984a309d613bc57f8081161d013600a80231616010405689fd0df2102c02680150b32018e04586d920fa044c10c81170fdd0136011801513fa05cc2ac8599153203541fe857310ce3052020c023008201340318179135206bc87c8a1280c701340208023122e21fc0d8404d804602b400a8995122e3d24585404180820b84023c17900450106011855900820e3405683110a4a245c43f88a312be13bc6c789ad02de011c32688a309463ed40d3899c808f1044056858d002a16641f79077143a022c314886b0fb1010601180ad002a23cc4ca84eb122e13bc57f82e10a722c3a015c40f0cd6304c0268daa8047018c011804112523a3c0318023008224a4153840f002a24fc1eb8599112213bc4a9866b1cf6304c446824b01e200ac48889e70cea1a841a7893b06d6099a020c0630046005449f804121f20f5c448848909d608a44a2813510320a52020c0630046005449f83d712221654677889100823d244a78c730329008e05e886f000a011c2c182750046) (ReplayFast.packedGroup 6 0x8ba0dfc0bd035204040f1817107060fcc0df85ed083206543a98c7b0cd207f477780f10396249a0dfc3db07ae02043e18062820306fc1eb83d900c604040a441bf82e20e0c1f984190ea6212c3a186a11fa21c120d6c2910c4906660438e3082b305640e38ae480231b5c008416b82d60e541c9813c82d704b41cd816a80230044061811880233904031801107ca052486c801107ca09a472080631b5638ec71f8e07033e0dac1ae81db02960e4448a401184d239046d58401084a0d741ab81990022067c6878e06802338ec2eb82a700221d820ccc26900c612fc2f988b7212a43640a4418f98a219f462941138dae042e36a81e08183293c2f28a44817702ec0e280c1021502ee05d80b7022503e614b829d06ba3d3a017c1ad0b1e13dc2be802f099a132c34a402f89ee00bc2a085490a8e06b4428858f034e1b640df857d09562f643df8f49041a00a408e80150cd216bc10480f1022a007420e87590dfe063c10b8ec7079207e40598d47024a192c035806d01f1063e350844d16961c52017c1ad10a213dc2c781bf0afa12ac5ec818f0f7e066400e802f082228742d785cf169e25320dfc45708b21eec3fb41ad835a06c67a481d2817302e405d8972835b069c0d684e703c106b60c78063035a06be36a8014835b1efc256820d034e331c78381ff01020e345fd41a7a1f2008a0c7d0f90095062e1f482cd05da0b220c3c4f7041d06160eb836e82fb2ef45a481ad175505de62c84b1171d05d62b38ce882b3071c0b88a06824706fc5dc40e1932603844d34117872a43ca072c3f30701038608e80db03c20384731890a81c30784731858b041a03643dc85a30a22338a06dc1e101b626b42c580e103ea050c0f78a1681c30f548008a1681b743e448240d3838615c40cb409d87d638e404e87950b86363a064c5c10b1619840ac884880e7049c039409382e21c92046c5891d3502161fe80f70dba408203bc877141901764b88443134501160b9817513dd00a6014814a805b012c00a838f00c500a61cc8014804f022c119904c804b037c2e481a8801700a40138215011a0114005805d00ee3e0c54484bb0bee187c0168131093e00940f2407780ba0fa410a840d008a009c014800b01b603bc0988133021e0424069801b029e302c0ed833b030633a473f807701ca308413884670f0611e45af407782ee032407c8c290361017600582c0808b00a436c80db0126024403c80ef00522d74013808d063a0fa4005808518160cec67485e1030e19440db822f00ee13ec0e7822d041e34ec6df8319022e062c0d381770b9206c2013c00b01de009c00580ef031e22f4042828280530c3c005c00b0daa011410a8029011a0e841bc840d075a039402e80e103520654082c0df0e520202070c0e1030206bc0d083f902fa165c35383530e921c8c10280f111490176082805d0261041608280d300ba002c3348045042a00a404683ad074239fc06d80ef021207940a7819f0d9a34ec269857b226a074419a41058266017610a8029011a03bc32881cd045d0116100800b820a00a40058091075e02341b280d707da07dc0f8400b80520414747800b1b5e01742ab8e7d1b51002e082802901b603bc02e800b07ca024c03c80850ca236840e681d9008a13ec029404591020ce428f400b86f200a42068105001601742ab804504162f9a022c8a5105203c40228b4d026a04ac0968e8502450176878808c80170414206802901de18940c285d50ba6017406b808d0aae05b42b5851f001608720c2cd190ec236a2082c3ab0db1039609a81050256048c2e4811e805300a40c781cd030a006c099402981ca03bc2b081dd0432118401442198ac239aa0f5c05307920b2a072c0db01de024c03c8085012219446d081d904f213fc76380530a820f24186845f067218dc07282cf0585009e2b0802681b7036c09980ef011619420f4c1eb03d215fc7d2421397a22cf40cf826d15ce175c5e3400380063fda106c003062d082e0018770840f000c4874203800643220ffc0031f8907b60018cbe83c7000c55541e180062cba0e9c003164d071600188fa8373000c55a41b180062b7a0d7c00315b506a60018af2834f000c58b41a180062c1a0cac0031655062e0018a008313000c5044181800627e20bcc003127905de0018afa82d7000c498415f80062afa0a5c00312a105260018a7c828b000c539413d8006246a09ac003148d04b60018a268257000c4de4123800628b208fc003146904660018a4c822f000c4cc411380062682085c003113d0416001896481f3000c51e40e180062a5206fc003142903760018b1e8193000c54e40a7814e049c85440c58b16324401040bd80062c3406480bd0aba2c2a05ec0bd21f227f205ec003161a02f43698b0e817b000c0648b0d0ad224fc0b98597017a43dc0ff8a9901e219e406e40bd800624fc05e8b0d019216840b985970a922bfc390877b01be038406284510996324c29540c59ad20312070c00301be19cc05e8aff161a182c49f8525019216840b981fb0212133c07090c7177503860018b0d0192168433d80bd15fe374c3af85d10982031206fc0030e421dec05e8aff161a24fc06485a102e6165c2a480dd01be36b406240df88a214ac27a8e2881bb02f457f8d9b0189032600187b3161900c6018883f05e5031626f8b04817f)) (q (ReplayFast.packedGroup 6 0x52c0ab80df0bda121c0ca407980f2053c00b8103111d053e0a78229030616dc328813284530e8418181db0e1e02441e387b0844f35bc86c4225a1f2037c0b881a8844732dc06b87d6844343e40a586d31122254c0ff86550295087602f81c684371b5c0a54219801a076210bcbf303e22cfa037c4bd0d1200aa002c00505c1000621e800100dd08262f385c50ed21dac65e879b0416139c10442159d1e008a0dad0f1004504f659f8bf5036a2ed2020c04100da04f2109cec1041904d609a85ed025508460c28904841f10d46b0420b88ca1842104c465086d01be2328452808301bc020420589c20102100c55b008107fe276804083fb11e402041f988ee01020fbc551008107c6238804083df11bc02041e988ce01020f2c48300810616305804082cf102c0c2414d90a21b6205fc167017d01462f78050827306ac09c40c9829a032200fc413003d0776093884e83b3047401041618b7205820ebc0bd11e50146028872d042107463d38658832f11d40204165828e0fec0b881650ae20df20b2c39502ca065c35b86c0839b0a9c1f2840107a501b60368040839720bc106407780ee285a0c7c18f0cfe1a0462a41c78bea02b60568462838b021c03d8012813b02745f3401b80360bda0e1c495022d06fe0ed820d0d9e24520ddcb6d175e06ec62e402b80561284020418789be01020b4cb2901c22b542c2825a82c7125c0d64117851e1892089c6b31652042e5f4868117cd03ee6e987930c3d01e603c8d2e81eb154c3f240e5872a038e006806281bb0fdc386407180e2010206ac4b71a3503160bb84af171902de24e8329008102a600680b8813b19fc5f5404f87c202dc7798e9d0ae21f843994049828e045a020c0dd0dae2bfc04e80dd01ca012433d80e315422c540208e731b9229bc2d58639044a02cc3de85110d65010602480dd01ca43e450280e31542027458a80410cf6267464b889b0b0a0aac20d8a6f01661d4c3aa8c7b0e261cac0a185871cc625140278f5915922c6c0c5855d030d027602490f901ba027464b80fb07ea106c502875318f6398c7a489451eb22c6a04ec0dd1476012607180dd01f60fd4024899d192e106c3a987550eee1c4c06a80c5128a2c541cc858902260b8404e8a050d4a21ac74d8ce309ea07a431a80b30152051c12f80f5159229bc2b884310215044e024899d01f60fd464b841b0eaa1c4c06a8226818b03ec1fa8049133a325c20d87550e26035406e80c51a7e2c5204ec049192e027407d40c58ad2037204ed06b11f1012606e8dc901ba03144a280dd0092188c1cc841d0ea631ec0898a048093104c06e80c5041a0e640b18a05013a01246c78bdf17c60ecc1dc835b068e09a41278bd082c708341cc841d0ea631ec06e8113868a105207dc0e31541039659086d301b9038e0b188f902c6039408980e307b203740b480c5128a400407d82e082d3058c07280e302260fdc1ec899d0cf2366c37480f10ae23202072c0dd0da62c8458a80e511f1058e06e8163020a037469f81630ad225120b1c1630226038c1ec90010d8e03746e38b1082c712b406e86d301c60acc2d588951641044e6638a048217064457140e394de042c06e86d30226267459080dd01c6039458a4113998e2814085811d07ee044c17088930ea61d5463d87131f3e18f407890751629044e06e811311261d54389863d048a0a9c58a85890cf236ac6cd86a905a20cfa089c3f70826429c3b28bfb044d042e47c8e8f14dd0416731820c81e715bc7a38bf481cb19ec2738b2081ab3d2c47c40bb8b7e113a05cc1190726018a049c55701261b5405c81e303c209a43068be71c9e323c0d440b984d20a9c06a40938daa0784005802309ce074c08c809309da0372049c0970ad610fc15f82de80eb1014109405b9b1e016c3ca4027823a02e2012c025023a024c0f0814b004e042c03a811d002a06a41888021010202ec06f811d002a0c44010808117121d54389863d03a63e0404b90a0817706a43d5819503522e243aa8f4900ff1c4c31e81d2804f0784012809302961b5408c81a9070e047400a802702920034031802107620f5c04080e50eaa1c4c31e81d300fe04147a4819480ff046421481a903c60bfc6144027856604640d48387023a012c03180210762088404080b721ad009604981e1029606a40118113002a0fcc1c2807f0232009c7ad80810016052480f87530e72058c05d802501e6010c0ca81e3055e074a05dce510f2a078c0788168804f01fc08980150352008c049814b0762009c04080630232335c76f81491ade0e2a03fc113002a06a41c280230126052c04881bf00c6009c04080bb00fe065205dc0bb1d0a03c437b4027802a0e1401381e0837f0eb400a90450351051672882fe81e70f6c23d87530eaa1ce4389800b02923df40b487e303a5009e00a83f30016009c0a4804303a501fe079807e8177205406f40b9817202ec0a240938216024c0d4801501be070c0258063050206fa0e1c09321f2037a0dfc02f032905963a08322820306ac0f381470d25024e0858093035205c41fd801500960e0c03182fb07ae24dc3a9874305ae0d447f881e2812706a408580bd0706078408081e3037e05241ec85ed0126216c0ca806301e219a46cd905109ae370426c8eef03da03742558cc5184a156c04083eb02ca07e416d84350a6e) (ReplayFast.packedGroup 6 0x2fc42f382090b8a082c3cc8000805f0014013861d023a0034016855f0c4e1ae422c853d1ab21262013c00f023a00b4033814b009e163c00a800d0772010406f811d210600bc01382e0805f047429284f70abe3cac04c8f9700ae016402a8b9917a62fcc5da80f702e2014200ac11d00ce003c006814b005a00541dc8041167e01ac096811f025604841eb83f71e3e04d43a9855f18f6335409e401580ce052c00a806d167900565ac811d00ce0034002861d1f86005416282c30009005614e829707660d64129825906b63662007c067001a052c08e802d002a0ecc0178d8f0b96003c040810101c5003e0428005002a019c0178d8f0cd23eb402d81a5026e1e5420884f107da003a042c067002a00bc08e802d001a0ecc6c785cb02963d1c2b7806d12722da2007c067001a001400a802f1f7a356c2d883b30b1e331c042800f0c3a163c17f866909a615ec182852109260a62033c00d00cd0216266831a80cf0764027c0970009009e0ad81731769001636c80051d821b640028093023a013c07580270b56080c5c3404f8102019c36c811d000a3d241708c89074a037c02781e317be030c054404f8db2024c0f090210e3e1c4c0a480850cfa013a033c11d000a3d24170858d09461b6404981e1080a06a43538bef0b623ef4329831f1f52262c03340058db2001410d4067830a2f9a002c6d901f200140a7800d00ce06ac5d080df002a1e7c6c740f98356001408e81fb00ce0b840b9800d029e2ecc0e88ba0800b019c0d5885101f2064c00283e7001a047403382e1035605cc36f816b0b1e37540a181c10e1231ec78d80f116b22a6c5d9406783c2139c0d84005822204740338005043601ac08c86df10a2044408e8067000a03e60d182071765039e1ca83890371019e0338ec10abe01b407c406787ce048c0a6806701fa0e8c07f819d01cd03f6033806b02220462033c12300ce047407e80f8829b019c5ac4125839a16aa091c4f70246128c2c8857c82473b04106806d08ae0f9c4288d4509ee39ac7f68c168223044476081ca822301b42b38dc881ff019c09e81b3024503f600283a506d103e67a4820c81cb16240a840d1830e05e448240cf8192077c30f40c98c4a023435f403f807e04ca05fc84d011a189204bc67b00060092038c1db1c26194200ec0711679005600a801d07462f7c00a834d00463224072821a803b00541a6802310a2322410d814f0f2a363c02d8ba10a46170c7e14015998e1e5400a800301fe025c64482211cae003c2c78115022200740f98023005a10743ac86ff01e2430c33480b3024a019c036861d0d160b1407c4097829a000a026c0970169012e07e8002808f1edc0468dd28043161c2b385110a02143c172400f801e011c01087d1009500860078a8b0041010601180a100822cfa010c00f10a2011c010802d183100865b08020808f003c2c8804703ea08ac71c80cf1009011e0078d57009a0f1c00786fb017e3392007c1970342335c2c5804701921ef40fa80d1018e0ac400741a1832e086440a8022832f395c0cb419b87ae005209cc13917bd065e106885107722f7c4288138817f142405f419390a2037a0a7c14f01010606345818f03c105e60ff8205165104167ae86d0811b17542e885d30c32186c2d4810503c202345948205120a05e40cb84af03fa07a4604818105222de42d08131093e071a0c0c1e1040a241425781e9181206044208dbe830307f40cb8b7903361684058813082f317545f04177968207c45fe408d8baa186408281e10ba202320a9c67d02a5041630d818702ee074c36b810482ef17542e88f24820b186c0c381ff0bae17542e88105004643e40eb81d301be132433b85c71d360fdc0598081029215fc3e0901e820b186c0c381ff0baa1744082808d11fd041605e85d10baa023430d810507322f7c5f0829103fa2cf20afc0dd0cfa31140fe8b6682a731140f48c4a81bb03740f481f116e5037662f81fd16e9036640986d30b16392c53d80d9164a16ac44a40d98b16392c53d86d7017a0f6487c8a1301b21ee43e88d3f0266050c2a481d50f3a019c06e894e81a72d040fc8b46818b2cdc0f78b3480ff2ea40f28b3280f307f4600406f873e0d0202ec17709660312018c05d12e618e44d2401f890a144405d84628017002c60081e9180d002e0fc81ef17f9000e00a804300de002c38d801f00061b1c03c4003881601bc021800b0db219a433d80150e36007c1d08a1d0d5e1aac64481b70006043c19388850061000e0408003029243ec0f6406f802a0204011802d00de107403f875480df008c021909701a615ac7d481530db219a46cd81c903ba01ba069c0d303fe0782069c40b1f3a19a46d688471b35010e0218cc7032608a4021808101a6037c014833d07ee1d4c63d90a705c20d147cf820d01e241d2069c02902f206040af80d3214e0682069c55302e63fc406941938326010a114c0430096064e3158e8f0296331c0408015005211a407ac0df0bda0652021c0290102010c0c9801503c6052c0318d8f1e0e05bc0ca80f50e161d5c1dd4193802a010c03180810296000c06f871b030701240ca414f828e038a021c6d9009602040a78015030620440a481e307ea010c0c981d2830700540018081029e121c06f846908321d4c0abcc7b03c6052c87b8194829f005404083db0096))) (q (q (ReplayFast.packedGroup 6 0x2012ce630001006669f8000802f005c00c81328037000469f884319ca008c09385f91b35005e00d820d002e124c24680238002162467181271ad1006e106801b1086005a00dc001041a162400d8ce30946049c26b88171ad1006e10680010b1203946714019841a04c4084808b0195005e0008d3f0419005626481128023159c000400f8aba0002002c17901a223fa001c6d70003003c00d81ab000a000c04080430022078c00a80df07fa000400d818300c5005600786b1065e00540f08185007d003e00a86d9004a1014656801b035600041da82690082000e00b8024800300a4016802500061014397804b1c820c3c7568001001e0462000c04b003606ac0028001004639046be8049005e009400a801903160efc66c8055025100660128005002a1014397804b1c820c3c00d81ab034635f41f4823d06660c940b09043003216bc3398da8809700040118e41003608945d940498002008c01280490ce6191a024c003002a02740f0403f80062f9a017c025000203bc011402d804a000410a4025804a00040118003002a19e436385ab030100960f1801503c200940018fee804b00b400a81e1004a0204014801b0356000c08c803f005e06141008c4d1e9215ba017c0150002001406f8149004a020400d82a107c206ac0018023012a0a6c14e821f1f5218d44e889d305722ddc0ab8732805b00540f08149004a020444d81d2804b00a4001801503c200040118cb7040616ac628842d0309006e00a86d90002006c0118cb70425006e0a580291b0600a4049814900c600a400d80110102024c001802f004a0f2c762802c805f000c000802321b2046401f8ed8805b04642898e07033d0096014800100360d9c011401b8052006c01283af0352018c1bf8bde804b00540f080031fde046200dc029002a07841d2801b004a183408c4025800602e461c401b8052078c04981490052024c000802300060e94048829d043e006c12585a507aa001400a82a101be0ff40128203005a03c416e873b0e6a0adc0598132805b0964000802301221f6c0944025800a000406f83fd002a0784150821f0006008c15c87330e720b7407888a5025206141628c508037000c00080230122095a001c003004a0a1c002802d003601240d18207005e00a410d80e7177d012600a80030bee009c014802f005a0094144828700360014202855f09ee2f6c12a804906c2336483781cd041a080c2d580e703750126012808d005210140168015000617dc013802f0abe13dc5ed80cd1cd605fc35485af1ab61d9c41f85bb0a3e15e471981250c6500be014872f004900b60168e41005100b601480250006094c0f180150bee009c36f80810036001406f814b00c60ff402481950abe005400185f7004e00940468b9a804b00540008023000617dc01380251c9e041c1324025800617dc014800100460044131801502da009a00dc0030bee005400d8027004a004401440278c4a023430f4025805a006c00185f700520e9401290130169009600d8001004600a41d290190f1a15ac039401b80061b1400a85f70036023430f800100460a1c0128d2319b90096030804c8037000401180030d8a3f340984003804a000c0148027005e0054312830f0386125c0518d210a3d000e013804b0036000c00d8027005e009400a800100460ffc7208cad0c4a423c0b1848f092a28dc16681271b6e338428c401b804e00a404983e5005e009400a80050002008c2028cad035a058c1da848f011201f400d804f09fe28dc2a0853f19b2365472e404f800a068c117404b802a000401183ed01ae31cc3eb402f811a00540008023005e0092013c025002a00040118027011a00be04a861f019217c400a88fd0db1009e01280150c4a125c013802f04062fa2017c029080a00543128ae70ba63e3a016c0150002008c0488068804b0054002800100460094016802f0052078c0258cb707ce046414683a30752088c10180df029206a403183fd05f60f7443d8e2e809700a4012802d0083020401fc119000a037c1d183a9075e06a40318165029500be00080230cf2230a016c025005a0a4c08c402d8bae0004011802d0052101421283e31c760664124402d861e00a600a86d8804f0054281402584d2005403a86d8802b00540d74017800206d200ac01508260004011867b004a012c00190f100c63b7c637815d0292031c43983c900e20e9c1138118802b104c014814b000a19ec0128413002e05241ec8014802f104c33d80250006001400080230f86018c0cd80158e3603d2007c2bd097d003601c803e800f021c01f4005834e000600286d5002a013c00b8001000e00cc42a4001800a009c000801505220b0c3428067001a001408e800f009e009c00083b3002a00b40f18017050a0a441458c951a92046c6b084ab0a2a2dfc5f38bc717a22fac50c8be0805b06f43368d4507961a4200bc017004e0054033814b01063d1c2b78be4802f0004033800d0766121c0024001801e001401780af004e00540178083011e000408e804f0b1e019c007814b005a0b840b98bb502b6353c00b84fb1a8a35841f687a501d100be08e8067029600b407982050361000608e802d00ce052c000820117ea15bc00782051e920622000c02704d2005408e8067029600b4002867b0c3a2fdc01782e10aa62fd4246849317e6) (ReplayFast.packedGroup 6 0x62003c8430025001601f8001000e013c0088004800f006400880070826002c007800d802a210c007800d0025005601f805d002d002e2518029001614cc6c7400b8822128c02480290086002c41c4007800e00543588051000e005430380291796006200ac019000e006c005c03f0816004405f84a30a1a210c13787511fba002c3c58015052e0a6c1cf82c480370004001802f117d001e00180011e92240400d88af0b2e239c1fd806d110e3d64390877b000e064200dcf4900da1b8a00ac04900c9004e01f8014801b012400d4009800201643d1400789ea1a92000c04b009e01cc000800700f600b400681c509f600cc352804d00c200d4004400d800e013c0168001020612ac01984d6800f0004098805f0266001c014807d0195001e00380010262134402780670075001e000804d00c10006006804f000e00040098008801b001c02e80018002002a003c001001601cc0008689000e007c0994007800e000401e4007824e0cda000c03f009e010c010804f001a1444012820d000e000400e8041001e1404013857d0262133c0c74021801a018a00ec00d19d2013c2878511000e00940078001052e0a7400e878b1cba000c16683b30812005a000c04f001e00340038001000643e400b401d809e003c0068ce90a2200941068007052e0a745f4878b0062015c0a38b4507520e7c0a28016801b210c0274007800e1a1c027800d1bb6003c0308dac800f189402380071bb5005e02a80390016010c0038049002e0104288850100a615f406a810b01c2011400e8ad5028e2ea40f78ba4803b01ec288850f00920e7c0378021006e178c0c684a5003901160d1804500d1015601c800b0086001c02480170a22140487887b91cae016c06a8055017a01dc43f8b44807301240058053007201ac00240238072008a00fc28f003d01ce021804e805f09a40148043005d01760098dac808f1d9c0234015807a005402e405b80b60b82038c011005d01b60248018808f011c6d6405380a607c40f28c0680bb0174069406580ca006c5d64023804601b200dc059003601b63d18d10808b01145778171142101ae32e8d6880d32edc0f78bba80af031402b81f11761015e0f280c4808701ac034804300ae012400880a1007e084403c8b4680d700440354069802201a4035c03f0c4901a6024801100860284034806d00ae034a034c049002200fc0ff895280bb079403c4057807e004402188430009014e5a381ef1685010e02180531ad2029402140538022010c024804100ae01f411940438092003c008806700a601840218057826204bc02c817a80a7004401f8625001600440338049001a0974287851119d20104280857d0156014c1068003077204e2029ce571cba03b2021c4d1007500f60bb81e903fa2d0a01dc68b0011007e264801e806b006c2fc80670d1500ce02c8bcb0bf1009e08e805c8003016401c80008037016400d401d8612059a00ac5f5004d004e2f8802680130024098812f09b2016401980010026189404680fa8003247c000401380121364098805909ae04bc0558033002637dc033801501da0074106804303aa02440e78463028244d402985a90792091a00ec131025e00cc26c80590356027c0c78dbb020a0a2c1188ad5072a01a200ac00909b204c402c84d7025e02ac01980131b76055400e40098206002401a8015009200f40058067031e083408e800d00ae00ec076805d83ce34e402d80db017900f601e800d1bb500f601a80c9003a009c2fb86250206043c004801509a615ec086802d00ce0174018806b0166049c076815f00e600f4594829306f20ea405e8665078501ae3598153165101763128103002a134c2bd804918ca043403380dd024e071402e80270b661894046800f054a068a01dc067031e00ec0054055982207bc604403b80aa0ad453f4015805a38a401a8009005a01f400a401d805a44640fa4015805a02c410e81090a620434081806700260124107820d0f4e0054053803d02fa0d2400e80c0802b00340338014806b14142888009021a040c084802d00ce00ec01a812703aa368c00983bf1c52005402ec20d019206b40468547019e08bc02e86b302b2054c5e181e9178101765948ad5072a017201dc103021204cc01d801302aa03b2004c103021200b40338009002601ac0388075027638a402480670a2202dc117807f1a423d7405f407f816e009c2d480cf00061b3c10b407580ce0424038800900d6040c009802d00ea015403e84d3016e15ec3128dd1028208c414683cd195a06fa03ec4fb1c5101d627d81eb1c2501c609382cd00aa045c00a4009801214ba035c109021a040c0168067077e004c09f8e2900d601c406486251bb601cc118810480e71aec290407182de43c42a48067031e02dc02a80570a1e397402481a315aa083403f8169003a051c201896680d7049c1668d8900aa002a034cbf703f22fc2033c03f00ce018c002406780ce2eb4013800a80cf2eb4002804f005a01a4033813080d304240564067801e0192031c00d1a3501866df86cd0261007e16686b3056a29da000c01f0001016e06c80008043008400040578176000202ac1750001014642b8000809f1ecc000404d9b8e0002025c655000101262b480008087158c00040418b0e000201fc6d3000100be2d18000805b168400040298b12)) (q (ReplayFast.packedGroup 2 0x13c000804900220052000c04b0356000c2088013000a00040058001000d002e435802a801301245f2400380960014001800a800300040068008800335a408a8023000100260048d10800b00fc0bc8004802b00fc4a94013807e02fa000c0010cb900460ff8004801f0004170400d8002026a005c04d001a) (ReplayFast.packedGroup 1 0x9a0004007804b0009000600180010419000e0148071000500160fb80088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28240 : (runProg 6 (evenMask 217) (s28240,get4 s28240 0) p28240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s28240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4166,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z5272,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2617 113)⟩,⟨⟨Z176,(R (R Z4715 u62 62) u126 126),Z176,Z176⟩,⟨Z1017,Z5510,Z1017,Z1017⟩,(R u40 Z1836 40),(R u40 Z2852 40)⟩,⟨⟨Z329,(R (R Z4892 u62 62) u126 126),Z329,Z329⟩,⟨(R u29 Z1267 29),Z5719,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u106 Z2164 106),Z3412⟩,⟨⟨Z539,Z5117,Z539,Z539⟩,⟨Z1418,(R (R Z6935 u16 16) u80 80),Z1418,Z1418⟩,(R u45 Z2331 45),Z3741⟩⟩,⟨⟨⟨Z35,Z4314,Z35,Z35⟩,⟨Z894,Z5336,Z894,Z894⟩,⟨(R u128 Z1639 128),(R (R Z7506 u24 24) u88 88),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R Z2676 u124 124)⟩,⟨⟨Z192,Z4764,Z192,Z192⟩,⟨(R u29 Z1044 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1870 u104 104),Z2999⟩,⟨⟨(R u40 Z360 40),Z4953,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1329,(R (R Z5784 u62 62) u126 126),Z1329,Z1329⟩,(R u106 Z2187 106),Z3463⟩,⟨⟨Z560,Z5160,Z560,Z560⟩,⟨Z1442,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1442,Z1442⟩,(R u128 Z2473 128),Z3814⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4398,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R (R Z5380 u62 62) u126 126),Z930,Z930⟩,⟨Z1751,(R (R Z7646 u24 24) u88 88),Z1751,Z1751⟩,Z2757⟩,⟨⟨Z267,Z4789,Z267,Z267⟩,⟨Z1131,Z5604,Z1131,Z1131⟩,(R Z1971 u104 104),(R u60 Z3072 60)⟩,⟨⟨(R Z455 u77 77),Z5015,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1357,(R (R Z6783 u16 16) u80 80),Z1357,Z1357⟩,(R Z2237 u111 111),Z3566⟩,⟨⟨(R Z586 u16 16),(R (R Z5206 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),Z7357,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2519 113),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4546 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z984,(R (R Z5452 u62 62) u126 126),Z984,Z984⟩,⟨(R u103 Z1809 103),Z7748,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2817⟩,⟨⟨Z292,Z4829,Z292,Z292⟩,⟨(R Z1172 u24 24),Z5668,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u40 Z2043 40),Z3321⟩,⟨⟨(R u106 Z500 106),Z5075,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,(R (R Z6822 u24 24) u88 88),Z1400,Z1400⟩,(R u106 Z2272 106),Z3632⟩,⟨⟨Z615,Z5241,Z615,Z615⟩,⟨(R u29 Z1508 29),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2557 113),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5280,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1591 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 Z2643 60)⟩,⟨⟨Z180,Z4741,Z180,Z180⟩,⟨Z1025,Z5521,Z1025,Z1025⟩,Z1848,(R u128 Z2877 128)⟩,⟨⟨(R u103 Z333 103),Z4911,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1292 93),Z5739,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2171 106),Z3432⟩,⟨⟨Z544,Z5129,Z544,Z544⟩,⟨(R u60 Z1423 60),(R (R Z6943 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2357 109),Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z5348,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7567 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z226 65),Z4770,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u103 Z1911 103) 109),(R u127 Z3037 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4977 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1337,(R (R Z5812 u62 62) u126 126),Z1337,Z1337⟩,Z2199,Z3491⟩,⟨⟨Z564,(R (R Z5181 u62 62) u126 126),Z564,Z564⟩,⟨Z1450,(R (R Z7196 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2506 113),Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4415 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R (R Z5406 u62 62) u126 126),Z934,Z934⟩,⟨(R u106 Z1755 106),(R (R Z7655 u24 24) u88 88),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2772⟩,⟨⟨Z276,Z4800,Z276,Z276⟩,⟨(R Z1142 u88 88),(R (R Z5615 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z1976 u104 104),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z476,Z5025,Z476,Z476⟩,⟨Z1368,(R (R Z6788 u16 16) u80 80),Z1368,Z1368⟩,Z2242,Z3578⟩,⟨⟨Z593,Z5218,Z593,Z593⟩,⟨(R u93 Z1485 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2528 49),Z4030⟩⟩,⟨⟨⟨Z153,(R (R Z4583 u62 62) u126 126),Z153,Z153⟩,⟨Z989,Z5464,Z989,Z989⟩,Z1821,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z296,Z4840,Z296,Z296⟩,⟨Z1190,Z5676,Z1190,Z1190⟩,(R u40 Z2047 40),Z3337⟩,⟨⟨(R u106 Z504 106),(R (R Z5086 u62 62) u126 126),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,Z6832,Z1404,Z1404⟩,(R u106 Z2281 106),Z3644⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5248,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5299,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2651⟩,⟨⟨Z184,(R (R Z4749 u62 62) u126 126),Z184,Z184⟩,⟨Z1035,Z5533,Z1035,Z1035⟩,Z1858,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4935 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,Z5755,Z1307,Z1307⟩,(R u106 Z2177 106),Z3451⟩,⟨⟨Z548,Z5142,Z548,Z548⟩,⟨Z1427,Z6994,Z1427,Z1427⟩,(R u109 Z2364 109),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4353,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z5363,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7573 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z244 u77 77),Z4774,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1091,Z5588,Z1091,Z1091⟩,(R u40 Z1937 40),(R u127 Z3044 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4986,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R (R Z6716 u16 16) u80 80),Z1347,Z1347⟩,Z2217,Z3512⟩,⟨⟨Z569,Z5194,Z569,Z569⟩,⟨(R Z1461 u124 124),Z7259,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2511 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4470,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,Z5420,Z962,Z962⟩,⟨Z1765,(R (R Z7673 u24 24) u88 88),Z1765,Z1765⟩,(R Z2781 u126 126)⟩,⟨⟨Z284,Z4804,Z284,Z284⟩,⟨Z1146,(R (R Z5641 u62 62) u126 126),Z1146,Z1146⟩,(R u103 Z2022 103),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u106 Z489 106),(R (R Z5049 u62 62) u126 126),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1383,Z6799,Z1383,Z1383⟩,(R u60 Z2250 60),Z3613⟩,⟨⟨Z601,Z5229,Z601,Z601⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2549 113),Z4054⟩⟩,⟨⟨⟨Z161,(R (R Z4616 u62 62) u126 126),Z161,Z161⟩,⟨Z997,Z5475,Z997,Z997⟩,(R u40 Z1825 40),(R u127 Z2828 127)⟩,⟨⟨Z300,Z4855,Z300,Z300⟩,⟨(R Z1197 u88 88),(R (R Z5696 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u40 (R Z2051 u39 39) 40),Z3352⟩,⟨⟨Z518,Z5098,Z518,Z518⟩,⟨Z1409,Z6842,Z1409,Z1409⟩,(R u45 Z2297 45),Z3690⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5256 u62 62) u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1553,(R (R Z7434 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2602 113),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4247 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7494,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2667⟩,⟨⟨Z188,Z4757,Z188,Z188⟩,⟨Z1039,(R (R Z5540 u62 62) u126 126),Z1039,Z1039⟩,(R Z1865 u104 104),Z2946⟩,⟨⟨(R u103 Z346 103),Z4946,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1317,Z5775,Z1317,Z1317⟩,(R u106 Z2183 106),Z3456⟩,⟨⟨Z556,Z5152,Z556,Z556⟩,⟨(R u60 Z1432 60),(R (R Z7071 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2435,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,Z5373,Z924,Z924⟩,⟨(R Z1734 u42 42),(R (R Z7637 u24 24) u88 88),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2750⟩,⟨⟨Z262,Z4785,Z262,Z262⟩,⟨(R Z1117 u24 24),(R (R Z5596 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1960,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z440 65),Z4997,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z6779 u16 16) u80 80),Z1353,Z1353⟩,Z2225,Z3536⟩,⟨⟨Z579,Z5198,Z579,Z579⟩,⟨(R Z1465 u124 124),(R (R Z7300 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2515 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4507 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,Z5434,Z970,Z970⟩,⟨(R u103 Z1797 103),Z7692,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2786 u126 126)⟩,⟨⟨Z288,Z4817,Z288,Z288⟩,⟨Z1161,Z5654,Z1161,Z1161⟩,(R (R (R u103 Z2028 103) u104 104) u111 111),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z496,Z5064,Z496,Z496⟩,⟨Z1391,Z6811,Z1391,Z1391⟩,(R u60 Z2261 60),Z3617⟩,⟨⟨Z611,Z5235,Z611,Z611⟩,⟨(R u29 Z1502 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),Z4074⟩⟩,⟨⟨⟨Z172,(R (R Z4702 u62 62) u126 126),Z172,Z172⟩,⟨Z1004,Z5495,Z1004,Z1004⟩,(R u40 Z1831 40),(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z314,(R (R Z4866 u62 62) u126 126),Z314,Z314⟩,⟨Z1254,Z5711,Z1254,Z1254⟩,(R u109 (R u106 Z2115 106) 109),Z3382⟩,⟨⟨Z525,Z5111,Z525,Z525⟩,⟨Z1413,Z6864,Z1413,Z1413⟩,(R u109 Z2315 109),Z3718⟩,⟨⟨(R Z722 u77 77),Z5263,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2613 113),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4173,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z5273,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2626⟩,⟨⟨Z177,(R (R Z4716 u62 62) u126 126),Z177,Z177⟩,⟨Z1018,Z5511,Z1018,Z1018⟩,(R u40 Z1837 40),Z2867⟩,⟨⟨(R u103 Z330 103),(R (R Z4896 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z5721,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2165 106),Z3417⟩,⟨⟨Z541,Z5118,Z541,Z541⟩,⟨Z1419,(R (R Z6936 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2333 45),Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R (R Z5338 u62 62) u126 126),Z895,Z895⟩,⟨(R u128 Z1645 128),(R (R Z7507 u24 24) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R Z2678 u124 124)⟩,⟨⟨Z193,(R (R Z4766 u62 62) u126 126),Z193,Z193⟩,⟨(R u29 Z1056 29),Z5555,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 (R u103 Z1899 103) 109),(R u60 Z3003 60)⟩,⟨⟨(R u40 Z366 40),(R (R Z4964 u62 62) u126 126),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1330,Z5803,Z1330,Z1330⟩,(R u106 Z2188 106),Z3465⟩,⟨⟨Z561,Z5161,Z561,Z561⟩,⟨Z1444,(R (R Z7191 u16 16) u80 80),Z1444,Z1444⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z5386,Z931,Z931⟩,⟨(R u106 Z1752 106),(R (R Z7647 u24 24) u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2763⟩,⟨⟨Z270,Z4790,Z270,Z270⟩,⟨Z1139,(R (R Z5606 u62 62) u126 126),Z1139,Z1139⟩,(R Z1972 u104 104),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z459,Z5017,Z459,Z459⟩,⟨Z1358,(R (R Z6784 u16 16) u80 80),Z1358,Z1358⟩,(R Z2238 u111 111),Z3572⟩,⟨⟨(R Z588 u16 16),Z5209,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z7365,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2521 113),Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4547 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z5455,Z985,Z985⟩,⟨Z1815,Z7749,Z1815,Z1815⟩,(R u127 Z2818 127)⟩,⟨⟨Z293,Z4834,Z293,Z293⟩,⟨(R Z1173 u24 24),(R (R Z5670 u62 62) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u40 Z2044 40),Z3323⟩,⟨⟨(R u106 Z501 106),Z5079,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1401,(R (R Z6823 u24 24) u88 88),Z1401,Z1401⟩,Z2275,Z3633⟩,⟨⟨(R Z616 u80 80),Z5243,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2558 113),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4202,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z5281,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7468 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u60 Z2645 60)⟩,⟨⟨Z181,Z4742,Z181,Z181⟩,⟨Z1029,Z5527,Z1029,Z1029⟩,Z1852,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z334,Z4917,Z334,Z334⟩,⟨(R u93 Z1293 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 Z2174 106),Z3434⟩,⟨⟨Z545,Z5133,Z545,Z545⟩,⟨Z1424,(R (R Z6971 u24 24) u88 88),Z1424,Z1424⟩,(R u109 Z2359 109),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R (R Z5350 u62 62) u126 126),Z905,Z905⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7568 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z227 65),Z4771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u103 Z1912 103) 109),(R u127 Z3038 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4979,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1341,(R (R Z5855 u62 62) u126 126),Z1341,Z1341⟩,Z2211,Z3493⟩,⟨⟨Z565,(R (R Z5185 u62 62) u126 126),Z565,Z565⟩,⟨Z1451,(R (R Z7197 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2507 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z5408,Z936,Z936⟩,⟨(R u106 Z1756 106),(R (R Z7656 u24 24) u88 88),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2773⟩,⟨⟨Z277,Z4801,Z277,Z277⟩,⟨(R Z1143 u88 88),Z5621,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u103 Z2015 103),(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z483 u42 42),(R (R Z5027 u62 62) u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1374,Z6793,Z1374,Z1374⟩,Z2247,Z3579⟩,⟨⟨Z594,(R (R Z5220 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1486 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),(R (R Z4041 u62 62) u126 126)⟩⟩,⟨⟨⟨Z158,Z4599,Z158,Z158⟩,⟨Z991,Z5467,Z991,Z991⟩,Z1822,(R u127 Z2822 127)⟩,⟨⟨Z297,(R (R Z4847 u62 62) u126 126),Z297,Z297⟩,⟨Z1193,(R (R Z5678 u62 62) u126 126),Z1193,Z1193⟩,(R u40 Z2048 40),Z3339⟩,⟨⟨(R u106 Z505 106),Z5089,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,Z6833,Z1406,Z1406⟩,(R u106 Z2283 106),Z3649⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5249,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2587 49),(R (R Z4114 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5301 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z7476 u16 16) u80 80),Z1606,Z1606⟩,Z2660⟩,⟨⟨Z185,Z4751,Z185,Z185⟩,⟨(R Z1036 u88 88),Z5536,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1859,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z342 103),Z4939,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1309,Z5757,Z1309,Z1309⟩,(R u106 Z2179 106),Z3452⟩,⟨⟨Z550,Z5144,Z550,Z550⟩,⟨(R u60 Z1428 60),Z7017,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2383 45),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4361 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z5364,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2731 u125 125)⟩,⟨⟨Z247,Z4775,Z247,Z247⟩,⟨Z1095,Z5589,Z1095,Z1095⟩,(R u40 Z1940 40),(R Z3049 u124 124)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4989 u62 62) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1348,(R (R Z6749 u16 16) u80 80),Z1348,Z1348⟩,Z2219,Z3527⟩,⟨⟨Z573,Z5195,Z573,Z573⟩,⟨(R Z1462 u124 124),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2512 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4490,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z967,(R (R Z5429 u62 62) u126 126),Z967,Z967⟩,⟨(R Z1788 u39 39),(R (R Z7674 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2782 u126 126)⟩,⟨⟨Z285,Z4809,Z285,Z285⟩,⟨(R Z1147 u88 88),(R (R Z5645 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R (R u103 Z2024 103) u104 104) u111 111),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z491,(R (R Z5052 u62 62) u126 126),Z491,Z491⟩,⟨Z1384,Z6800,Z1384,Z1384⟩,(R u60 Z2252 60),Z3614⟩,⟨⟨Z605,Z5230,Z605,Z605⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7412 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2550 113),Z4058⟩⟩,⟨⟨⟨Z162,(R (R Z4686 u62 62) u126 126),Z162,Z162⟩,⟨Z998,Z5476,Z998,Z998⟩,Z1828,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z302,(R (R Z4857 u62 62) u126 126),Z302,Z302⟩,⟨(R Z1198 u88 88),(R (R Z5700 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u40 (R Z2053 u39 39) 40),Z3359⟩,⟨⟨Z519,(R (R Z5100 u62 62) u126 126),Z519,Z519⟩,⟨Z1410,Z6843,Z1410,Z1410⟩,(R u45 Z2298 45),Z3691⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5258,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2603 113),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5325 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7495,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2670⟩,⟨⟨Z189,Z4758,Z189,Z189⟩,⟨(R Z1040 u88 88),Z5542,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z1866 u104 104),(R u106 Z2982 106)⟩,⟨⟨Z347,Z4947,Z347,Z347⟩,⟨Z1321,(R (R Z5777 u62 62) u126 126),Z1321,Z1321⟩,(R u106 Z2184 106),Z3458⟩,⟨⟨Z557,Z5153,Z557,Z557⟩,⟨(R u60 Z1433 60),(R (R Z7079 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u40 Z2440 40),Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5376,Z926,Z926⟩,⟨Z1735,(R (R Z7638 u24 24) u88 88),Z1735,Z1735⟩,Z2753⟩,⟨⟨Z263,Z4786,Z263,Z263⟩,⟨(R Z1119 u24 24),Z5598,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1967,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z5000 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z6780 u16 16) u80 80),Z1354,Z1354⟩,Z2229,Z3538⟩,⟨⟨Z580,Z5199,Z580,Z580⟩,⟨(R u29 Z1468 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2516 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4530,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z5439,Z979,Z979⟩,⟨(R u103 Z1798 103),Z7712,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2787⟩,⟨⟨Z289,(R (R Z4824 u62 62) u126 126),Z289,Z289⟩,⟨Z1167,Z5658,Z1167,Z1167⟩,(R (R u103 Z2029 103) u111 111),Z3317⟩,⟨⟨Z497,Z5067,Z497,Z497⟩,⟨Z1394,Z6812,Z1394,Z1394⟩,(R u60 Z2262 60),Z3618⟩,⟨⟨(R Z612 u80 80),Z5236,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2554 113),Z4075⟩⟩,⟨⟨⟨Z173,(R (R Z4703 u62 62) u126 126),Z173,Z173⟩,⟨Z1005,(R (R Z5497 u62 62) u126 126),Z1005,Z1005⟩,Z1832,Z2840⟩,⟨⟨Z317,Z4871,Z317,Z317⟩,⟨(R u29 Z1255 29),Z5712,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 (R u106 Z2116 106) 109),Z3385⟩,⟨⟨Z529,(R (R Z5113 u62 62) u126 126),Z529,Z529⟩,⟨Z1414,(R (R Z6886 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2322 109),Z3719⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2614 113),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4182 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z750 u13 13),(R (R Z5275 u62 62) u126 126),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7454 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2628⟩,⟨⟨Z178,Z4735,Z178,Z178⟩,⟨Z1023,Z5517,Z1023,Z1023⟩,Z1846,(R u128 Z2868 128)⟩,⟨⟨Z331,(R (R Z4899 u62 62) u126 126),Z331,Z331⟩,⟨(R u93 Z1286 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2166 106),Z3422⟩,⟨⟨Z542,Z5123,Z542,Z542⟩,⟨(R u60 Z1420 60),(R (R Z6939 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2338 45),Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z5341,Z899,Z899⟩,⟨(R (R Z1653 u80 80) u88 88),Z7516,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u1 Z195 1),Z4768,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z1905 109),(R u60 Z3008 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4968,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1335,(R (R Z5805 u62 62) u126 126),Z1335,Z1335⟩,Z2189,Z3467⟩,⟨⟨Z562,(R (R Z5163 u62 62) u126 126),Z562,Z562⟩,⟨Z1445,(R (R Z7193 u16 16) u80 80),Z1445,Z1445⟩,(R u49 Z2490 49),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4402,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R (R Z5388 u62 62) u126 126),Z932,Z932⟩,⟨(R u106 Z1753 106),(R (R Z7648 u24 24) u88 88),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2764⟩,⟨⟨Z273,Z4795,Z273,Z273⟩,⟨Z1140,Z5608,Z1140,Z1140⟩,(R Z1974 u104 104),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z465,(R (R Z5019 u62 62) u126 126),Z465,Z465⟩,⟨Z1359,(R (R Z6786 u16 16) u80 80),Z1359,Z1359⟩,(R Z2240 u111 111),Z3574⟩,⟨⟨(R Z590 u16 16),Z5211,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7398 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2525 49),Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4567,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,Z5460,Z986,Z986⟩,Z1818,(R u103 Z2819 103)⟩,⟨⟨Z294,(R (R Z4836 u62 62) u126 126),Z294,Z294⟩,⟨Z1186,Z5674,Z1186,Z1186⟩,(R u40 Z2045 40),Z3325⟩,⟨⟨Z502,Z5083,Z502,Z502⟩,⟨Z1402,(R (R Z6824 u24 24) u88 88),Z1402,Z1402⟩,Z2277,Z3635⟩,⟨⟨(R Z617 u80 80),(R (R Z5245 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2576 49),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4210,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R Z5283 u62 62) u126 126),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1593 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2646 60)⟩,⟨⟨Z182,Z4745,Z182,Z182⟩,⟨Z1030,Z5528,Z1030,Z1030⟩,Z1853,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z335 103),(R (R Z4919 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1299 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u106 Z2175 106),Z3437⟩,⟨⟨Z546,(R (R Z5136 u62 62) u126 126),Z546,Z546⟩,⟨Z1425,Z6982,Z1425,Z1425⟩,(R u109 (R u106 Z2360 106) 109),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4346,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,Z5358,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7571 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z232 65),Z4772,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1924,(R u127 Z3042 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4980,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1342,(R (R Z5858 u62 62) u126 126),Z1342,Z1342⟩,Z2212,Z3505⟩,⟨⟨Z567,(R (R Z5188 u62 62) u126 126),Z567,Z567⟩,⟨Z1453,(R (R Z7199 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2508 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4462 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z941,(R (R Z5410 u62 62) u126 126),Z941,Z941⟩,⟨(R u106 Z1758 106),(R (R Z7667 u24 24) u88 88),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2776⟩,⟨⟨Z281,Z4802,Z281,Z281⟩,⟨(R Z1144 u88 88),(R (R Z5623 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u103 Z2016 103),(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨Z1381,(R (R Z6794 u24 24) u88 88),Z1381,Z1381⟩,(R u60 Z2248 60),Z3589⟩,⟨⟨Z599,Z5224,Z599,Z599⟩,⟨(R u93 Z1489 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z4614 u62 62) u126 126),Z159,Z159⟩,⟨Z992,Z5469,Z992,Z992⟩,(R u40 Z1823 40),(R u103 Z2823 103)⟩,⟨⟨Z298,Z4849,Z298,Z298⟩,⟨(R Z1195 u88 88),Z5693,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u40 Z2049 40),Z3341⟩,⟨⟨Z506,Z5093,Z506,Z506⟩,⟨Z1407,Z6834,Z1407,Z1407⟩,Z2286,Z3651⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5253,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2588 49),(R (R Z4115 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4234,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5305 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7489 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2661⟩,⟨⟨Z186,Z4752,Z186,Z186⟩,⟨(R Z1037 u88 88),Z5537,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1860,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z344 103),Z4941,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1315,(R (R Z5759 u62 62) u126 126),Z1315,Z1315⟩,(R u106 Z2180 106),Z3454⟩,⟨⟨Z551,(R (R Z5146 u62 62) u126 126),Z551,Z551⟩,⟨(R u60 Z1429 60),(R (R Z7068 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2386 45),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4362 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z5368,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7612,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734⟩,⟨⟨Z255,(R (R Z4782 u62 62) u126 126),Z255,Z255⟩,⟨Z1114,Z5593,Z1114,Z1114⟩,Z1943,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z408 1),Z4991,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z6755,Z1349,Z1349⟩,Z2223,Z3528⟩,⟨⟨Z574,Z5196,Z574,Z574⟩,⟨(R Z1463 u124 124),(R (R Z7296 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2513 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4494,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z968,Z5432,Z968,Z968⟩,⟨(R Z1791 u39 39),(R (R Z7678 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2784 u126 126)⟩,⟨⟨Z286,(R (R Z4811 u62 62) u126 126),Z286,Z286⟩,⟨Z1148,(R (R Z5648 u62 62) u126 126),Z1148,Z1148⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u106 Z492 106),Z5060,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1385,(R (R Z6806 u24 24) u88 88),Z1385,Z1385⟩,(R u60 Z2259 60),Z3615⟩,⟨⟨Z606,Z5231,Z606,Z606⟩,⟨Z1500,(R (R Z7416 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2551 113),Z4062⟩⟩,⟨⟨⟨Z164,(R (R Z4687 u62 62) u126 126),Z164,Z164⟩,⟨Z999,Z5477,Z999,Z999⟩,(R u40 Z1829 40),(R u127 Z2831 127)⟩,⟨⟨Z305,Z4859,Z305,Z305⟩,⟨(R Z1199 u88 88),(R (R Z5703 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2083,Z3372⟩,⟨⟨Z522,Z5104,Z522,Z522⟩,⟨Z1411,Z6851,Z1411,Z1411⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3694⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5259,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2604 113),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5329,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7501 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2673⟩,⟨⟨Z190,Z4759,Z190,Z190⟩,⟨(R Z1041 u88 88),Z5546,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z1867 u104 104),(R u106 Z2992 106)⟩,⟨⟨Z353,Z4948,Z353,Z353⟩,⟨Z1322,Z5779,Z1322,Z1322⟩,(R u106 Z2185 106),Z3460⟩,⟨⟨Z558,(R (R Z5155 u62 62) u126 126),Z558,Z558⟩,⟨Z1440,(R (R Z7113 u24 24) u88 88),Z1440,Z1440⟩,(R u40 Z2446 40),Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z5377,Z927,Z927⟩,⟨(R Z1736 u42 42),(R (R Z7639 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2755 u62 62)⟩,⟨⟨Z264,Z4787,Z264,Z264⟩,⟨Z1127,Z5599,Z1127,Z1127⟩,Z1969,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z446 65),Z5007,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1355,Z1355⟩,Z2235,Z3542⟩,⟨⟨Z581,Z5203,Z581,Z581⟩,⟨(R u29 Z1469 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2517 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4531,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,(R (R Z5441 u62 62) u126 126),Z980,Z980⟩,⟨Z1800,Z7713,Z1800,Z1800⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z290,Z4826,Z290,Z290⟩,⟨(R Z1169 u24 24),(R (R Z5661 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u40 Z2041 40),Z3319⟩,⟨⟨(R u106 Z498 106),Z5069,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1395,(R (R Z6819 u24 24) u88 88),Z1395,Z1395⟩,(R u106 Z2269 106),Z3619⟩,⟨⟨(R Z613 u80 80),Z5237,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2555 113),Z4078⟩⟩,⟨⟨⟨Z174,(R (R Z4704 u62 62) u126 126),Z174,Z174⟩,⟨Z1009,(R (R Z5501 u62 62) u126 126),Z1009,Z1009⟩,Z1834,(R u40 Z2843 40)⟩,⟨⟨(R Z323 u39 39),Z4872,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1260 29),Z5713,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2121 109),Z3393⟩,⟨⟨Z531,Z5115,Z531,Z531⟩,⟨Z1416,(R (R Z6932 u16 16) u80 80),Z1416,Z1416⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3724⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5266 u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4183 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z5279,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u60 Z2637 60)⟩,⟨⟨Z179,Z4740,Z179,Z179⟩,⟨Z1024,(R (R Z5519 u62 62) u126 126),Z1024,Z1024⟩,Z1847,(R u128 Z2871 128)⟩,⟨⟨Z332,Z4908,Z332,Z332⟩,⟨(R u93 Z1287 93),Z5738,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u106 Z2170 106),Z3427⟩,⟨⟨Z543,(R (R Z5125 u62 62) u126 126),Z543,Z543⟩,⟨(R u60 Z1422 60),(R (R Z6941 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 (R u106 Z2356 106) 109),Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z900,Z5347,Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5573,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z1906 109),(R u60 Z3009 60)⟩,⟨⟨Z380,Z4974,Z380,Z380⟩,⟨Z1336,(R (R Z5809 u62 62) u126 126),Z1336,Z1336⟩,Z2198,Z3488⟩,⟨⟨Z563,Z5179,Z563,Z563⟩,⟨Z1447,(R (R Z7195 u16 16) u80 80),Z1447,Z1447⟩,(R u49 Z2505 49),Z3823⟩⟩,⟨⟨⟨Z87,(R (R Z4414 u62 62) u126 126),Z87,Z87⟩,⟨Z933,Z5403,Z933,Z933⟩,⟨Z1754,(R (R Z7654 u24 24) u88 88),Z1754,Z1754⟩,Z2770⟩,⟨⟨Z275,(R (R Z4797 u62 62) u126 126),Z275,Z275⟩,⟨Z1141,Z5613,Z1141,Z1141⟩,Z1975,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z471,Z5023,Z471,Z471⟩,⟨Z1360,(R (R Z6787 u16 16) u80 80),Z1360,Z1360⟩,(R Z2241 u111 111),Z3575⟩,⟨⟨(R Z591 u16 16),Z5213,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),Z4027⟩⟩,⟨⟨⟨Z141,(R (R Z4582 u62 62) u126 126),Z141,Z141⟩,⟨Z988,(R (R Z5462 u62 62) u126 126),Z988,Z988⟩,(R u40 Z1819 40),Z2820⟩,⟨⟨Z295,Z4838,Z295,Z295⟩,⟨Z1187,Z5675,Z1187,Z1187⟩,(R u40 Z2046 40),Z3333⟩,⟨⟨(R u106 Z503 106),Z5084,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1403,(R (R Z6825 u24 24) u88 88),Z1403,Z1403⟩,(R u106 Z2279 106),Z3642⟩,⟨⟨Z671,Z5247,Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2578 49),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4214,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7471 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u60 Z2648 60)⟩,⟨⟨Z183,Z4747,Z183,Z183⟩,⟨Z1031,(R (R Z5530 u62 62) u126 126),Z1031,Z1031⟩,Z1854,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z336 103),Z4932,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1304,(R (R Z5748 u62 62) u126 126),Z1304,Z1304⟩,(R u106 Z2176 106),Z3439⟩,⟨⟨Z547,Z5139,Z547,Z547⟩,⟨(R u60 Z1426 60),Z6987,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u106 Z2362 106) 109),Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R Z5361 u62 62) u126 126),Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7572 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z233 65),Z4773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5587,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u40 Z1936 40),(R u127 Z3043 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4985,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R (R Z5864 u62 62) u126 126),Z1344,Z1344⟩,Z2214,Z3506⟩,⟨⟨Z568,Z5193,Z568,Z568⟩,⟨Z1456,Z7243,Z1456,Z1456⟩,(R u113 Z2510 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4463 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,(R (R Z5413 u62 62) u126 126),Z960,Z960⟩,⟨Z1761,(R (R Z7669 u24 24) u88 88),Z1761,Z1761⟩,Z2779⟩,⟨⟨Z282,Z4803,Z282,Z282⟩,⟨(R Z1145 u88 88),Z5639,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u103 Z2019 103),(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z488,(R (R Z5045 u62 62) u126 126),Z488,Z488⟩,⟨Z1382,Z6795,Z1382,Z1382⟩,Z2249,Z3591⟩,⟨⟨Z600,Z5226,Z600,Z600⟩,⟨(R u93 Z1490 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),(R (R Z4043 u62 62) u126 126)⟩⟩,⟨⟨⟨Z160,(R (R Z4615 u62 62) u126 126),Z160,Z160⟩,⟨Z993,(R (R Z5471 u62 62) u126 126),Z993,Z993⟩,(R u40 Z1824 40),(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z299,Z4850,Z299,Z299⟩,⟨(R Z1196 u88 88),Z5694,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u40 Z2050 40),Z3351⟩,⟨⟨Z512,Z5097,Z512,Z512⟩,⟨Z1408,Z6841,Z1408,Z1408⟩,(R Z2293 u124 124),Z3689⟩,⟨⟨Z714,Z5254,Z714,Z714⟩,⟨(R Z1552 u126 126),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2591 49),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4246 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5308 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7490,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2666⟩,⟨⟨Z187,Z4753,Z187,Z187⟩,⟨(R Z1038 u88 88),Z5538,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1864,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z345 103),Z4942,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1316,Z5774,Z1316,Z1316⟩,(R u106 Z2181 106),Z3455⟩,⟨⟨Z555,Z5148,Z555,Z555⟩,⟨(R u60 Z1431 60),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2395 45),Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4363 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,(R (R Z5371 u62 62) u126 126),Z923,Z923⟩,⟨(R Z1733 u42 42),(R (R Z7633 u24 24) u88 88),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2744⟩,⟨⟨Z261,Z4784,Z261,Z261⟩,⟨(R Z1116 u24 24),Z5594,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1956,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z434 65),Z4992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z6758,Z1352,Z1352⟩,Z2224,Z3531⟩,⟨⟨Z575,Z5197,Z575,Z575⟩,⟨(R Z1464 u124 124),(R (R Z7298 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2514 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4506 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,Z5433,Z969,Z969⟩,⟨(R u103 Z1796 103),(R (R Z7679 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2785 u126 126)⟩,⟨⟨Z287,Z4815,Z287,Z287⟩,⟨Z1160,Z5653,Z1160,Z1160⟩,(R (R (R u103 Z2027 103) u104 104) u111 111),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u106 Z495 106),Z5062,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1390,Z6807,Z1390,Z1390⟩,Z2260,Z3616⟩,⟨⟨Z607,(R (R Z5233 u62 62) u126 126),Z607,Z607⟩,⟨(R u29 Z1501 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2552 113),Z4070⟩⟩,⟨⟨⟨Z165,(R (R Z4701 u62 62) u126 126),Z165,Z165⟩,⟨Z1003,(R (R Z5479 u62 62) u126 126),Z1003,Z1003⟩,(R u40 Z1830 40),(R u103 Z2832 103)⟩,⟨⟨Z308,Z4864,Z308,Z308⟩,⟨Z1200,Z5708,Z1200,Z1200⟩,(R u109 (R u106 Z2110 106) 109),Z3375⟩,⟨⟨Z524,Z5106,Z524,Z524⟩,⟨Z1412,Z6863,Z1412,Z1412⟩,(R u109 Z2314 109),Z3716⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5262,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2605 113),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4306 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z5335,Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7505 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2675 u124 124)⟩,⟨⟨Z191,Z4763,Z191,Z191⟩,⟨Z1042,Z5547,Z1042,Z1042⟩,(R Z1869 u104 104),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u40 Z357 40),(R (R Z4950 u62 62) u126 126),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1327,(R (R Z5781 u62 62) u126 126),Z1327,Z1327⟩,(R u106 Z2186 106),Z3462⟩,⟨⟨Z559,Z5159,Z559,Z559⟩,⟨Z1441,(R (R Z7173 u16 16) u80 80),Z1441,Z1441⟩,(R (R Z2458 u16 16) u64 64),Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4386,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,Z5378,Z929,Z929⟩,⟨(R u106 Z1749 106),(R (R Z7643 u24 24) u88 88),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R Z2756 u62 62)⟩,⟨⟨Z265,Z4788,Z265,Z265⟩,⟨Z1128,Z5603,Z1128,Z1128⟩,Z1970,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5010 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z6782 u16 16) u80 80),Z1356,Z1356⟩,(R Z2236 u111 111),Z3564⟩,⟨⟨Z585,Z5204,Z585,Z585⟩,⟨(R u29 Z1473 29),(R (R Z7332 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2518 113),Z3974⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4545 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z983,Z5450,Z983,Z983⟩,⟨(R u103 Z1808 103),Z7736,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z291,Z4827,Z291,Z291⟩,⟨(R Z1170 u24 24),Z5667,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u40 Z2042 40),Z3320⟩,⟨⟨Z499,(R (R Z5071 u62 62) u126 126),Z499,Z499⟩,⟨Z1396,(R (R Z6820 u24 24) u88 88),Z1396,Z1396⟩,(R u106 Z2270 106),Z3620⟩,⟨⟨(R Z614 u80 80),Z5238,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1506 29),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2556 113),Z4079⟩⟩,⟨⟨⟨Z175,(R (R Z4714 u62 62) u126 126),Z175,Z175⟩,⟨(R Z1010 u24 24),(R (R Z5504 u62 62) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u40 Z1835 40),(R u40 Z2846 40)⟩,⟨⟨Z328,(R (R Z4874 u62 62) u126 126),Z328,Z328⟩,⟨(R u29 Z1266 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u109 Z2122 109),Z3395⟩,⟨⟨Z536,Z5116,Z536,Z536⟩,⟨(R u60 Z1417 60),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2329,Z3735⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5268,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2616 113),Z4154⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28240 ok28240)
