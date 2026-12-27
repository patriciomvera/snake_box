import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s19836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749699845455888) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 1130512368188047382) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443482329) (lf 1153040265150922822) (lf 16443482329) (lf 16443482329)) (lf 1711436585663037532)) (node (node (lf 40133852274697) (lf 1135012669415194648) (lf 40133852274697) (lf 40133852274697)) (node (lf 9002857885867424759956) (lf 1130538759688732742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056415) (lf 3457353)) (node (node (lf 79724190736521) (lf 918839888643194924) (lf 79724190736521) (lf 79724190736521)) (node (lf 15369609413) (lf 9003074032256896827400) (lf 15369609413) (lf 15369609413)) (lf 8929278100447367282850) (lf 1008913528579162128)) (node (node (lf 119309428007049) (lf 8265060189303468556360) (lf 119309428007049) (lf 119309428007049)) (node (lf 59928820162629) (lf 107764488110136) (lf 59928820162629) (lf 59928820162629)) (lf 1958123) (lf 107215270084660))) (node (node (node (lf 1335443) (lf 105565331259408) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 16846225512) (lf 11611185293) (lf 11611185293)) (lf 65426915254295) (lf 3383707)) (node (node (lf 7379454317793767399558) (lf 918828892587393068) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825639465) (lf 140754334580840) (lf 3825639465) (lf 3825639465)) (lf 16980386013) (lf 3408225)) (node (node (lf 10182836929063844724740) (lf 12886393006) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 48933166964805) (lf 1153011673955860492) (lf 48933166964805) (lf 48933166964805)) (lf 16443547813) (lf 1008913529116033048)) (node (node (lf 319523) (lf 1130512367248523272) (lf 319523) (lf 319523)) (node (lf 16040730823) (lf 17181474884) (lf 16040730823) (lf 16040730823)) (lf 1941713) (lf 117660629778499))) (node (node (node (lf 13221568645) (lf 95668116062232) (lf 13221568645) (lf 13221568645)) (node (lf 12953428137) (lf 1130512369261789222) (lf 12953428137) (lf 12953428137)) (lf 9076798002144061571270) (lf 3375389)) (node (node (lf 112711552835723) (lf 109964048973896) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466539) (lf 7305586267904576503816) (lf 1466539) (lf 1466539)) (lf 12986944728738600517712) (lf 3162479)) (node (node (lf 118209782161559) (lf 105565331554356) (lf 118209782161559) (lf 118209782161559)) (node (lf 48933703852041) (lf 108861583835156) (lf 48933703852041) (lf 48933703852041)) (lf 16040911047) (lf 123155906297923)) (node (node (lf 1324114368224616482) (lf 1130512367516958732) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 53331750395921) (lf 134154915053656) (lf 53331750395921) (lf 53331750395921)) (lf 16980549861) (lf 1008918473160097859))) (node (node (node (lf 4765048839) (lf 105564794454040) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 140754334187576) (lf 64324987297813) (lf 64324987297813)) (lf 14564384921) (lf 3457325)) (node (node (lf 96217938911371) (lf 1008906383364194344) (lf 96217938911371) (lf 96217938911371)) (node (lf 581699) (lf 7674728314962298044424) (lf 581699) (lf 581699)) (lf 1153045214564909264) (lf 3359103)) (node (node (lf 48929945346057) (lf 918844287360794696) (lf 48929945346057) (lf 48929945346057)) (node (lf 119310502109321) (lf 101166076067876) (lf 119310502109321) (lf 119310502109321)) (lf 9224444023324234301610) (lf 105564659540012)) (node (node (lf 57727112241161) (lf 16845537300) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432081) (lf 8707836071577133973542) (lf 14027432081) (lf 14027432081)) (lf 7986815065) (lf 774706006990356496)))) (node (node (node (node (lf 1106053) (lf 9297933711458680799248) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 16845668388) (lf 15637749897) (lf 15637749897)) (node (lf 16443482309) (lf 9003074071839315427408) (lf 16443482309) (lf 16443482309)) (lf 9335178535360133824700)) (node (node (lf 79791760533807327459983364) (lf 7896125281440327368728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107957927) (lf 1130533262801600592) (lf 101717107957927) (lf 101717107957927)) (lf 2056395) (lf 3244369)) (node (node (lf 9731940489) (lf 8265042159511796252716) (lf 9731940489) (lf 9731940489)) (node (lf 12027736542807803314182) (lf 90169349013516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7047258181) (lf 774708756306296856)) (node (node (lf 1302683) (lf 9298167931624653324364) (lf 1302683) (lf 1302683)) (node (lf 100344237589254090412032012) (lf 127555697705016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248936173) (lf 1008913530995081268))) (node (node (node (lf 872488965) (lf 918839886764146704) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 16846323828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 103367511432038939215151126) (lf 3326217)) (node (node (lf 13624254603) (lf 12215238814) (lf 13624254603) (lf 13624254603)) (node (lf 101717107974313) (lf 1130537662861443182) (lf 101717107974313) (lf 101717107974313)) (lf 1826911) (lf 3539297)) (node (node (lf 10268876933) (lf 112163072360524) (lf 10268876933) (lf 10268876933)) (node (lf 57729796874311) (lf 8707836057283482812428) (lf 57729796874311) (lf 57729796874311)) (lf 7047274567) (lf 94568940027948)) (node (node (lf 1466531) (lf 1130533257969762312) (lf 1466531) (lf 1466531)) (node (lf 13624729743) (lf 129755660517446) (lf 13624729743) (lf 13624729743)) (lf 2105553) (lf 138551351017539))) (node (node (node (lf 11074183301) (lf 918821195603345432) (lf 11074183301) (lf 11074183301)) (node (lf 1581225) (lf 1130534359494672422) (lf 1581225) (lf 1581225)) (lf 1777753) (lf 3490077)) (node (node (lf 774698310208405636) (lf 138551351296124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1126003272882405530) (lf 107761266884616) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1585320401323098192) (lf 3482023)) (node (node (lf 118208171532423) (lf 1008911881727639604) (lf 118208171532423) (lf 118208171532423)) (node (lf 114912455614661) (lf 135249863294996) (lf 114912455614661) (lf 114912455614661)) (lf 15503777959) (lf 95668787241000)) (node (node (lf 127005875364007) (lf 1130531059214909452) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206733) (lf 135255500439656) (lf 15101206733) (lf 15101206733)) (lf 2023543) (lf 1008923977362178134))) (node (node (node (lf 13355786375) (lf 1135002773810544664) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 1130522266879852612) (lf 101716973740197) (lf 101716973740197)) (lf 14564270233) (lf 3547567)) (node (node (lf 10671480967) (lf 7896125290236420390952) (lf 10671480967) (lf 10671480967)) (node (lf 1630403) (lf 1153029265873731592) (lf 1630403) (lf 1630403)) (lf 1892581) (lf 86871082819600)) (node (node (lf 48932092846089) (lf 1008923976489762902) (lf 48932092846089) (lf 48932092846089)) (node (lf 128107668906121) (lf 129753378816036) (lf 128107668906121) (lf 128107668906121)) (lf 13429720636300764741676) (lf 918841537910636588)) (node (node (lf 57728185999369) (lf 1130511268542185492) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206673) (lf 8560181070686570725444) (lf 15101206673) (lf 15101206673)) (lf 7852597305) (lf 900806796556959760)))) (node (node (node (node (lf 1597573) (lf 963865987433283600) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 16845930564) (lf 11745452171) (lf 11745452171)) (lf 990910679371776148) (lf 141304224555201)) (node (node (lf 79791760605869320014209028) (lf 100066833711144) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 135802102669463) (lf 1130533263338471512) (lf 135802102669463) (lf 135802102669463)) (lf 6510321741) (lf 3473751)) (node (node (lf 10134659219) (lf 9298077842039919706156) (lf 10134659219) (lf 10134659219)) (node (lf 13490512007) (lf 108861046964236) (lf 13490512007) (lf 13490512007)) (lf 7852564517) (lf 105564056256536)) (node (node (lf 19059671060) (lf 1130484879457419272) (lf 19059671060) (lf 19059671060)) (node (lf 121509793800333) (lf 17181376568) (lf 121509793800333) (lf 121509793800333)) (lf 17248936145) (lf 123157516910659))) (node (node (node (lf 2483134469) (lf 7527172381168909221904) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 2097403) (lf 16040452263) (lf 16040452263)) (lf 119311441748119) (lf 3522833)) (node (node (lf 1155085) (lf 117659422408790) (lf 1155085) (lf 1155085)) (node (lf 106115288703129) (lf 76974940848136) (lf 106115288703129) (lf 106115288703129)) (lf 15101321431) (lf 3342691)) (node (node (lf 1237015) (lf 1008916279371497544) (lf 1237015) (lf 1237015)) (node (lf 57729259986953) (lf 108861181181966) (lf 57729259986953) (lf 57729259986953)) (lf 7986798663) (lf 12886237342)) (node (node (lf 88255274414891845003001860) (lf 140754333794312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 999913480043151502) (lf 118761215164496) (lf 999913480043151502) (lf 999913480043151502)) (lf 16577880275) (lf 963880284506996808))) (node (node (node (lf 1543577607) (lf 7895963151853741735960) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1130511270958104632) (lf 12282405043) (lf 12282405043)) (lf 5973401673) (lf 3309861)) (node (node (lf 918828891648401540) (lf 7379472340983537303592) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980091061) (lf 127552476479496) (lf 16980091061) (lf 16980091061)) (lf 123709890961617) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 7896125296833490157620) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 119311039013063) (lf 108861718052886) (lf 119311039013063) (lf 119311039013063)) (lf 7047258185) (lf 900827139132686376)) (node (node (lf 8486322021408760414342) (lf 140747891376140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712329) (lf 135255903092846) (lf 1712329) (lf 1712329)) (lf 135805928259766) (lf 783709907710050320))) (node (node (node (lf 11208417415) (lf 7896017195049270280216) (lf 11208417415) (lf 11208417415)) (node (lf 134702859493557) (lf 1130538759554515012) (lf 134702859493557) (lf 134702859493557)) (lf 1558297154291384394) (lf 3260741)) (node (node (lf 1187857) (lf 918829993038544940) (lf 1187857) (lf 1187857)) (node (lf 11953940561512800755778) (lf 1153030365385375752) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1876131) (lf 105564056190992)) (node (node (lf 10330573028832560971784) (lf 1008916280579457096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8560262142083443769480) (lf 108862791794726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906676909) (lf 1135014320024813612)) (node (node (lf 128104447402149) (lf 1130531059751780372) (lf 128104447402149) (lf 128104447402149)) (node (lf 1990867) (lf 8707800059272789360708) (lf 1990867) (lf 1990867)) (lf 1693418338862694456) (lf 6346436645261274316816)))) (node (node (node (node (lf 1597575) (lf 7379508356586416799760) (lf 1597575) (lf 1597575)) (node (lf 164929764360204) (lf 16846028880) (lf 164929764360204) (lf 164929764360204)) (lf 1098999269854576788) (lf 3187075)) (node (node (lf 6198790635083801870468) (lf 810742501530304556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1107986675685277846) (lf 1130533264412213352) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 761933) (lf 3490139)) (node (node (lf 7748434236364146507923) (lf 918833291707646004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503777927) (lf 129751768203276) (lf 15503777927) (lf 15503777927)) (lf 15638241445) (lf 918841536568459288)) (node (node (lf 122056462254230) (lf 1130493675550572552) (lf 122056462254230) (lf 122056462254230)) (node (lf 8707854107422429315212) (lf 127556503011396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906709713) (lf 109964250579016))) (node (node (node (lf 4630814725) (lf 9298077826646756917264) (lf 4630814725) (lf 4630814725)) (node (lf 1433769) (lf 1130534359360454692) (lf 1433769) (lf 1433769)) (lf 135804250415303) (lf 3277079)) (node (node (lf 42334217707533) (lf 918833290633904180) (lf 42334217707533) (lf 42334217707533)) (node (lf 864792845495894168) (lf 81372987424776) (lf 864792845495894168) (lf 864792845495894168)) (lf 14967038111) (lf 3342697)) (node (node (lf 118207768879251) (lf 1135019267961356364) (lf 118207768879251) (lf 118207768879251)) (node (lf 57730333745221) (lf 135249460641806) (lf 57730333745221) (lf 57730333745221)) (lf 16577798375) (lf 109964250300488)) (node (node (lf 8412526040113757855906) (lf 16845471756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1071978770662473870) (lf 17181573200) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8389566565) (lf 1135017070347386952))) (node (node (node (lf 2617368583) (lf 7379472332187444281368) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 1130531062167699512) (lf 1482805) (lf 1482805)) (lf 6510288921) (lf 3227943)) (node (node (lf 9731956871) (lf 819754099502645288) (lf 9731956871) (lf 9731956871)) (node (lf 17248559289) (lf 8707601867903835865096) (lf 17248559289) (lf 17248559289)) (lf 9445746397716005191888) (lf 3416479)) (node (node (lf 13745439023113) (lf 112163072426060) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502125705) (lf 135249997512726) (lf 119310502125705) (lf 119310502125705)) (lf 15638012073) (lf 1134999476013858856)) (node (node (lf 22542605918217) (lf 1130533258372415502) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712273) (lf 8707610890496253411364) (lf 1712273) (lf 1712273)) (lf 1112522164304265398) (lf 7526956208386795044880))) (node (node (node (lf 13745036271623) (lf 900825488791502872) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702859460757) (lf 1130531063107223622) (lf 134702859460757) (lf 134702859460757)) (lf 2056413) (lf 3211591)) (node (node (lf 44531361882121) (lf 7527082324569524437036) (lf 44531361882121) (lf 44531361882121)) (node (lf 11953940561512599404548) (lf 8707836055084459556872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1892515) (lf 918841536031588368)) (node (node (lf 119309428007063) (lf 1135019269169315916) (lf 119309428007063) (lf 119309428007063)) (node (lf 13758980235) (lf 129753513033766) (lf 13758980235) (lf 13758980235)) (lf 139104127393965) (lf 123158389964896)) (node (node (lf 101716168335497) (lf 1130538756333289492) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564352197) (lf 8707908145663846449220) (lf 14564352197) (lf 14564352197)) (lf 2056427) (lf 7527028265980833103888))))) (node (node (node (node (node (lf 155653) (lf 864785696119160848) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 1130517865746268182) (lf 128104447385737) (lf 128104447385737)) (node (lf 16443449541) (lf 8707836094666878156880) (lf 16443449541) (lf 16443449541)) (lf 9445872513900345131196)) (node (node (lf 40134926016521) (lf 7896107267041817853976) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002839869819446395028) (lf 140754334302278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1826971) (lf 3457357)) (node (node (lf 9731956877) (lf 963875884916981804) (lf 9731956877) (lf 9731956877)) (node (lf 13758931077) (lf 78074720927756) (lf 13758931077) (lf 13758931077)) (lf 1876069) (lf 1134986279256612880)) (node (node (lf 828746454143238280) (lf 9298077857433082495048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535388872717) (lf 108863999754296) (lf 44535388872717) (lf 44535388872717)) (lf 1958119) (lf 918841538447507508))) (node (node (node (lf 1597587) (lf 963870385479794704) (lf 1597587) (lf 1597587)) (node (lf 15906218149) (lf 15838961772) (lf 15906218149) (lf 15906218149)) (lf 65426780905495) (lf 3178761)) (node (node (lf 7379454317793767399556) (lf 963864888861179948) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825639449) (lf 1130534364192292972) (lf 3825639449) (lf 3825639449)) (lf 1810637) (lf 3440993)) (node (node (lf 99516071190675) (lf 117659959410774) (lf 99516071190675) (lf 99516071190675)) (node (lf 57729259987013) (lf 9002893890470824935436) (lf 57729259987013) (lf 57729259987013)) (lf 15369543845) (lf 1134996726496591896)) (node (node (lf 1351843) (lf 1130517864806744072) (lf 1351843) (lf 1351843)) (node (lf 14027382927) (lf 114362497499206) (lf 14027382927) (lf 14027382927)) (lf 17248886993) (lf 123158188548192))) (node (node (node (lf 10000375941) (lf 100066162573336) (lf 10000375941) (lf 10000375941)) (node (lf 1417385) (lf 1130522264866586662) (lf 1417385) (lf 1417385)) (lf 8191327264458147414166) (lf 3391773)) (node (node (lf 95117487743109) (lf 112163072229452) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056371) (lf 90169080578056) (lf 2056371) (lf 2056371)) (lf 1585320401457348696) (lf 3211631)) (node (node (lf 100615985488019) (lf 1008906384169500724) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729796874249) (lf 114359142055956) (lf 57729796874249) (lf 57729796874249)) (lf 16040911015) (lf 123158389833824)) (node (node (lf 10847144904496058220550) (lf 936833944040112140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750363153) (lf 135254426697816) (lf 53331750363153) (lf 53331750363153)) (lf 16980549813) (lf 1008918479804039244))) (node (node (node (lf 9597689991) (lf 918829991696367640) (lf 9597689991) (lf 9597689991)) (node (lf 1387172460663054372) (lf 1130512371275055172) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 119311441666201) (lf 3391797)) (node (node (lf 10671480971) (lf 7527172394363048755240) (lf 10671480971) (lf 10671480971)) (node (lf 614467) (lf 7969876220142187741192) (lf 614467) (lf 614467)) (lf 1153045214430691536) (lf 3383707)) (node (node (lf 31337759285257) (lf 963880283634581576) (lf 31337759285257) (lf 31337759285257)) (node (lf 128106595131529) (lf 114360215797796) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 107215270019116)) (node (node (lf 31338833158153) (lf 1130493676355878932) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 8707908129171172032550) (lf 15101206729) (lf 15101206729)) (lf 7986815033) (lf 95668115996688)))) (node (node (node (node (lf 1138821) (lf 100067236249616) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 16845684774) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832672917) (lf 8707908156658962727000) (lf 14832672917) (lf 14832672917)) (lf 210014640652382)) (node (node (lf 79791760605864921497911300) (lf 8265105198911463276568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107957911) (lf 1130537660848177232) (lf 101717107957911) (lf 101717107957911)) (lf 1663131) (lf 3359063)) (node (node (lf 114908697043081) (lf 9298059827641410191404) (lf 114908697043081) (lf 114908697043081)) (node (lf 98531217821732469624815622) (lf 91268860657676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7047258149) (lf 95667712712728)) (node (node (lf 1269907) (lf 9298167937122211463254) (lf 1269907) (lf 1269907)) (node (lf 112713566560397) (lf 129754720993336) (lf 112713566560397) (lf 112713566560397)) (lf 1958125) (lf 12886392995))) (node (node (node (lf 1409359877) (lf 963875883037933584) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 16510050422) (lf 11745452199) (lf 11745452199)) (lf 103367511432038939215052822) (lf 3244303)) (node (node (lf 11476787339) (lf 12886327454) (lf 11476787339) (lf 11476787339)) (node (lf 101717107974297) (lf 1130538762775740532) (lf 101717107974297) (lf 101717107974297)) (lf 6510338135) (lf 3162467)) (node (node (lf 12147957909) (lf 117660630499414) (lf 12147957909) (lf 12147957909)) (node (lf 44535120453641) (lf 82472901722126) (lf 44535120453641) (lf 44535120453641)) (lf 7047274535) (lf 11678277790)) (node (node (lf 1351717) (lf 1130534357481406472) (lf 1351717) (lf 1351717)) (node (lf 14966907023) (lf 134153707094086) (lf 14966907023) (lf 14966907023)) (lf 1153052362330144976) (lf 138551552901244))) (node (node (node (lf 13221798021) (lf 1134993977717522456) (lf 13221798021) (lf 13221798021)) (node (lf 1384593) (lf 1130537658029604902) (lf 1384593) (lf 1384593)) (lf 53332287348809) (lf 3522845)) (node (node (lf 918813498284261508) (lf 918844285750181960) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953559221) (lf 108860778528776) (lf 12953559221) (lf 12953559221)) (lf 123710025179345) (lf 3252619)) (node (node (lf 118209782210711) (lf 1135012671294242868) (lf 118209782210711) (lf 118209782210711)) (node (lf 119310502125765) (lf 17181081620) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266164902) (lf 810740302842593320)) (node (node (lf 6715398561535624495238) (lf 1130533258238197772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712333) (lf 17181769832) (lf 1712333) (lf 1712333)) (lf 974935) (lf 1135024762163740739))) (node (node (node (lf 10134610055) (lf 864790094702608408) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 1130531062973005892) (lf 134702322573477) (lf 134702322573477)) (lf 1008925627905540248) (lf 3178821)) (node (node (lf 11745222791) (lf 8265060171711282511912) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 7674737322161552801800) (lf 1663171) (lf 1663171)) (lf 1925349) (lf 878296495001272336)) (node (node (lf 10330428896601853558792) (lf 1135030263614505056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8560262142083443769540) (lf 135250937036836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093) (lf 1008900885470511148)) (node (node (lf 11342766245) (lf 1130512368053829652) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 1153030369411907652) (lf 1728595) (lf 1728595)) (lf 7852466233) (lf 918821195066474512)))) (node (node (node (node (lf 1138823) (lf 1008901983707070480) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 13288824902) (lf 15772016811) (lf 15772016811)) (lf 1098999269854691476) (lf 17248821441)) (node (node (lf 110511187370119) (lf 900812295054622760) (lf 110511187370119) (lf 110511187370119)) (node (lf 135801968320663) (lf 1130537661385048152) (lf 135801968320663) (lf 135801968320663)) (lf 8389402717) (lf 3359067)) (node (node (lf 14161191059) (lf 9298122878036193493036) (lf 14161191059) (lf 14161191059)) (node (lf 127008023060679) (lf 114358605185036) (lf 127008023060679) (lf 127008023060679)) (lf 6778560549) (lf 105563317362712)) (node (node (lf 19059671052) (lf 1130485978969063432) (lf 19059671052) (lf 19059671052)) (node (lf 8707854109071898132676) (lf 108864805060676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105583) (lf 123158390030432))) (node (node (node (lf 4630618117) (lf 7896107262643771342864) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1130494776941264932) (lf 131403384938639) (lf 131403384938639)) (lf 122610110881991) (lf 3277077)) (node (node (lf 1140957195) (lf 138550143336572) (lf 1140957195) (lf 1140957195)) (node (lf 864792845495992488) (lf 1152998479547695112) (lf 864792845495992488) (lf 864792845495992488)) (lf 1843423) (lf 3178857)) (node (node (lf 47830433718279) (lf 1135017068938100808) (lf 47830433718279) (lf 47830433718279)) (node (lf 48933703852101) (lf 114358739402766) (lf 48933703852101) (lf 48933703852101)) (lf 7986798631) (lf 12886196291)) (node (node (lf 99517413531813) (lf 1130481581190922252) (lf 99517413531813) (lf 99517413531813)) (node (lf 1071971074081079438) (lf 127557308317776) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16577880243) (lf 1008916274136809539))) (node (node (node (lf 2617319431) (lf 783720903363362840) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1130512370469748792) (lf 12148170899) (lf 12148170899)) (lf 5973401625) (lf 3326245)) (node (node (lf 1171471) (lf 7527046293573482151976) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 129751499767816) (lf 16980091053) (lf 16980091053)) (lf 141302345474265) (lf 3187075)) (node (node (lf 7896026205551489900678) (lf 8265060178308352278580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 128107132035271) (lf 114359276273686) (lf 128107132035271) (lf 128107132035271)) (lf 7047028777) (lf 918841537642201128)) (node (node (lf 8486322024707295297670) (lf 140754333827084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399313) (lf 17181818990) (lf 14027399313) (lf 14027399313)) (lf 135805928128694) (lf 6641512492847125954576))) (node (node (node (lf 13355901063) (lf 9297969744653746339864) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 140754334285892) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 3293509)) (node (node (lf 9346855575561) (lf 1008901985586118700) (lf 9346855575561) (lf 9346855575561)) (node (lf 11953832472922519257092) (lf 7969930263337716285448) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1925351) (lf 105562780491792)) (node (node (lf 84122774184073) (lf 1135017070146060360) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560262142083443753096) (lf 114360350015526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16980484301) (lf 12886327459)) (node (node (lf 12416524455) (lf 1130533258775068692) (lf 12416524455) (lf 12416524455)) (node (lf 1728659) (lf 8560262135479863541828) (lf 1728659) (lf 1728659)) (lf 1693417238545760312) (lf 819747500822167568)))) (node (node (node (node (lf 1204363) (lf 7527082309176361648144) (lf 1204363) (lf 1204363)) (node (lf 11611234469) (lf 14496784472) (lf 11611234469) (lf 11611234469)) (lf 1761367) (lf 3227907)) (node (node (lf 7379382255801213173892) (lf 100067102146604) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1107986125593821334) (lf 1130534363923857512) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1024093) (lf 3539291)) (node (node (lf 1220629) (lf 963869287981432884) (lf 1220629) (lf 1220629)) (node (lf 8486466154191170060422) (lf 134149814779916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443613413) (lf 963853888912908312)) (node (node (lf 122056462254222) (lf 1130494775062216712) (lf 122056462254222) (lf 122056462254222)) (node (lf 8707854109071898083468) (lf 129755526299716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941737) (lf 112163072270412))) (node (node (node (lf 9463472261) (lf 8265105194513416765456) (lf 9463472261) (lf 9463472261)) (node (lf 12953444497) (lf 1130537657895387172) (lf 12953444497) (lf 12953444497)) (lf 119311441649815) (lf 3375385)) (node (node (lf 5167751181) (lf 1135006072748081204) (lf 5167751181) (lf 5167751181)) (node (lf 864792845361676440) (lf 8707529810309797806088) (lf 864792845361676440) (lf 864792845361676440)) (lf 1826975) (lf 3178861)) (node (node (lf 100615985504407) (lf 1008923975952891990) (lf 100615985504407) (lf 100615985504407)) (node (lf 48933166948361) (lf 8707836058382994440206) (lf 48933166948361) (lf 48933166948361)) (lf 15638257863) (lf 112160789856323)) (node (node (lf 8412490009117514285188) (lf 1130494775330652172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 127557845188696) (lf 1712209) (lf 1712209)) (lf 8389566517) (lf 963882476215304259))) (node (node (node (lf 4764852231) (lf 7895981166252251250712) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 1130533261190987832) (lf 31339638464533) (lf 31339638464533)) (lf 5973286937) (lf 3260711)) (node (node (lf 96217938927759) (lf 7379508369780556333096) (lf 96217938927759) (lf 96217938927759)) (node (lf 140750441906360) (lf 7305658325498614562824) (lf 140750441906360) (lf 140750441906360)) (lf 1013431976714764496) (lf 3441021)) (node (node (lf 31337759301653) (lf 117660630564950) (lf 31337759301653) (lf 31337759301653)) (node (lf 128106595147913) (lf 17181098006) (lf 128106595147913) (lf 128106595147913)) (lf 1049465172316979368) (lf 95669055676460)) (node (node (lf 57727112241189) (lf 1130537656418992142) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556937) (lf 8707836070477622345764) (lf 123709085556937) (lf 123709085556937)) (lf 7986913385) (lf 7895891089861657165840))) (node (node (node (lf 22541129293831) (lf 918839887301017624) (lf 22541129293831) (lf 22541129293831)) (node (lf 134702322458773) (lf 1130533262130511942) (lf 134702322458773) (lf 134702322458773)) (lf 1810587) (lf 3260743)) (node (node (lf 1224988445433233416) (lf 9297969755648862617644) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 13758963909) (lf 1153040260990173192) (lf 13758963909) (lf 13758963909)) (lf 1925315) (lf 963849490866397200)) (node (node (lf 101715094446217) (lf 1008923977160851542) (lf 101715094446217) (lf 101715094446217)) (node (lf 1925323) (lf 134151559610406) (lf 1925323) (lf 1925323)) (lf 9298226494919463764140) (lf 138550143057987)) (node (node (lf 12416524453) (lf 16845553686) (lf 12416524453) (lf 12416524453)) (node (lf 16443449555) (lf 1153051260133146692) (lf 16443449555) (lf 16443449555)) (lf 2072701) (lf 7895963147455695224848))))) (node (node (node (node (node (lf 548871) (lf 7379472327789397770256) (lf 548871) (lf 548871)) (node (lf 12416524425) (lf 1130531059885998102) (lf 12416524425) (lf 12416524425)) (node (lf 14564237461) (lf 1153040265822011472) (lf 14564237461) (lf 14564237461)) (lf 9445872513900345000124)) (node (node (lf 40134926082057) (lf 8265042148516679974936) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857884217955877012) (lf 1130522267685158992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1728715) (lf 3178833)) (node (node (lf 9731956873) (lf 7527172396562072010796) (lf 9731956873) (lf 9731956873)) (node (lf 8412634141899923931268) (lf 81373255860236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315726437) (lf 1135014318145765392)) (node (node (lf 972861642219094152) (lf 9298167929425630068808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 59928820162573) (lf 114361557975096) (lf 59928820162573) (lf 59928820162573)) (lf 1958063) (lf 963869282075697204))) (node (node (node (lf 7158066364012550996100) (lf 1135007171320184848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218125) (lf 16846258284) (lf 15906218125) (lf 15906218125)) (lf 103367511432038939215151174) (lf 3211529)) (node (node (lf 1006739467) (lf 1135001674701570092) (lf 1006739467) (lf 1006739467)) (node (lf 3825541145) (lf 1130537662727225452) (lf 3825541145) (lf 3825541145)) (lf 2072797) (lf 3490145)) (node (node (lf 10268876947) (lf 123157517549664) (lf 10268876947) (lf 10268876947)) (node (lf 40136939708425) (lf 1153029266142167052) (lf 40136939708425) (lf 40136939708425)) (lf 1892455) (lf 1134990677303123992)) (node (node (lf 1368227) (lf 1130522262853320712) (lf 1368227) (lf 1368227)) (node (lf 16040730767) (lf 118760544075846) (lf 16040730767) (lf 16040730767)) (lf 2105577) (lf 123158390112352))) (node (node (node (lf 11074117765) (lf 105563720712216) (lf 11074117765) (lf 11074117765)) (node (lf 1581229) (lf 1130531060959739942) (lf 1581229) (lf 1581229)) (lf 9076798002144061571222) (lf 3440925)) (node (node (lf 112709673787525) (lf 117660630368342) (lf 112709673787525) (lf 112709673787525)) (node (lf 2056363) (lf 91268592222216) (lf 2056363) (lf 2056363)) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 118208171532435) (lf 900825490670551092) (lf 118208171532435) (lf 118208171532435)) (node (lf 57730333745161) (lf 127553281785876) (lf 57730333745161) (lf 57730333745161)) (lf 16577781959) (lf 138549069316163)) (node (node (lf 10847144904496058220550) (lf 972862741059141644) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1513254010118275088) (lf 17181638744) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16443547829) (lf 1135019264605519939))) (node (node (node (lf 10134560903) (lf 963865987970154520) (lf 10134560903) (lf 10134560903)) (node (lf 1387172460663054356) (lf 936856485035114564) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 15101272265) (lf 3424565)) (node (node (lf 11745222795) (lf 8265042157312772997160) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 8560172030501967134728) (lf 680003) (lf 680003)) (lf 843877) (lf 3408255)) (node (node (lf 48929945329673) (lf 1008916279908368456) (lf 48929945329673) (lf 48929945329673)) (node (lf 119311039013001) (lf 118758262374436) (lf 119311039013001) (lf 119311039013001)) (lf 68726792233005) (lf 900827139401121836)) (node (node (lf 57728185999397) (lf 1130494775867523092) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709085524113) (lf 7674737355146901635140) (lf 123709085524113) (lf 123709085524113)) (lf 7986683961) (lf 810734804009386000)))) (node (node (node (node (lf 1204357) (lf 105564794388496) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 16845832248) (lf 11745468587) (lf 11745468587)) (node (lf 16443285653) (lf 8781713156148537688168) (lf 16443285653) (lf 16443285653)) (lf 17249050849)) (node (node (lf 79791760605869319544422404) (lf 9298122867041077215256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107859607) (lf 1130538760359821392) (lf 101717107859607) (lf 101717107859607)) (lf 9224371956932425629850) (lf 3408215)) (node (node (lf 14026940553) (lf 7896125292435443646508) (lf 14026940553) (lf 14026940553)) (node (lf 14430052551) (lf 101164465455116) (lf 14430052551) (lf 14430052551)) (lf 7315693637) (lf 810737553325326360)) (node (node (lf 1269899) (lf 1130480481410842632) (lf 1269899) (lf 1269899)) (node (lf 130306155323589) (lf 134152767569976) (lf 130306155323589) (lf 130306155323589)) (lf 17248936169) (lf 13087801526))) (node (node (node (lf 2483101701) (lf 1008911879311720464) (lf 2483101701) (lf 2483101701)) (node (lf 11745452175) (lf 16846340214) (lf 11745452175) (lf 11745452175)) (lf 103367511432038389123694614) (lf 3408145)) (node (node (lf 13624270987) (lf 109962841014344) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719513) (lf 140754334679156) (lf 106115288719513) (lf 106115288719513)) (lf 794719) (lf 3195235)) (node (node (lf 12147925125) (lf 123158188638304) (lf 12147925125) (lf 12147925125)) (node (lf 57730333745223) (lf 91268994875406) (lf 57730333745223) (lf 57730333745223)) (lf 7449927751) (lf 13087654046)) (node (node (lf 29140078370853) (lf 1130537656016338952) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040648847) (lf 135253218738246) (lf 16040648847) (lf 16040648847)) (lf 7986913395) (lf 918844288233209928))) (node (node (node (lf 1105927) (lf 864783497632743448) (lf 1105927) (lf 1105927)) (node (lf 1581201) (lf 1130538757541249062) (lf 1581201) (lf 1581201)) (lf 6510288983) (lf 3178789)) (node (node (lf 7527046280383705464964) (lf 1135017067864358984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16980123837) (lf 114358336749576) (lf 16980123837) (lf 16980123837)) (lf 141302345490649) (lf 3375481)) (node (node (lf 7895918115861830975622) (lf 8265042163909842763828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 128106595147973) (lf 8707800032884510294036) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 100066833752104)) (node (node (lf 8486322024707362447522) (lf 1130537656284774412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027432081) (lf 135255768875116) (lf 14027432081) (lf 14027432081)) (lf 135805189939383) (lf 1135030259721961539))) (node (node (node (lf 11208351879) (lf 7379508360984463310872) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1130533261996294212) (lf 134702322573461) (lf 134702322573461)) (lf 778333) (lf 3195205)) (node (node (lf 11745353871) (lf 100067236479020) (lf 11745353871) (lf 11745353871)) (node (lf 1728707) (lf 7969885227341442498568) (lf 1728707) (lf 1728707)) (lf 1990885) (lf 95668451541008)) (node (node (lf 10330573028832560988180) (lf 918844288031883336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7969930299079227113608) (lf 17181212708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061) (lf 1008900880973979692)) (node (node (lf 101716168335525) (lf 1130517865612050452) (lf 101716168335525) (lf 101716168335525)) (node (lf 7718232147) (lf 7969930296323065118788) (lf 7718232147) (lf 7718232147)) (lf 7047159865) (lf 963857191340261392)))) (node (node (node (node (lf 1204359) (lf 1135002773273673744) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 16845946950) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1098997070428668052) (lf 141304157438144)) (node (node (lf 110511187370117) (lf 918826693564137512) (lf 110511187370117) (lf 110511187370117)) (node (lf 828762948696850582) (lf 1130538760896692312) (lf 828762948696850582) (lf 828762948696850582)) (lf 794717) (lf 3391835)) (node (node (lf 12013723795) (lf 9298167914032467279916) (lf 12013723795) (lf 12013723795)) (node (lf 15503909063) (lf 118756651761676) (lf 15503909063) (lf 15503909063)) (lf 16443580645) (lf 107215269855256)) (node (node (lf 156136825323532) (lf 10402988040) (lf 156136825323532) (lf 156136825323532)) (node (lf 8117504253868195217548) (lf 114362363281476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958097) (lf 109964049014856))) (node (node (node (lf 2483200005) (lf 8265042144118633463824) (lf 2483200005) (lf 2483200005)) (node (lf 12953444525) (lf 1130504672546062372) (lf 12953444525) (lf 12953444525)) (lf 135804653084887) (lf 3162391)) (node (node (lf 3020038157) (lf 105565197156404) (lf 3020038157) (lf 3020038157)) (node (lf 864792845495992472) (lf 78074452492296) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101321375) (lf 3211625)) (node (node (lf 1252013892092182534) (lf 963882482120966220) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 57729796874309) (lf 118756785979406) (lf 57729796874309) (lf 57729796874309)) (lf 6912794663) (lf 13087801502)) (node (node (lf 99517145063557) (lf 1130484879725854732) (lf 99517145063557) (lf 99517145063557)) (node (lf 1071978771065159822) (lf 129756331606096) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2007157) (lf 1008916280780783688))) (node (node (node (lf 4764803079) (lf 6641602569237720039448) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1130517868027969592) (lf 12282388627) (lf 12282388627)) (lf 6510288969) (lf 3162407)) (node (node (lf 1215980696489771014) (lf 1008901985317683240) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12953559225) (lf 135249057988616) (lf 12953559225) (lf 12953559225)) (lf 141302345474257) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 8265105214304626065460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 114912455614601) (lf 127553416003606) (lf 114912455614601) (lf 114912455614601)) (lf 13282128667113555558440) (lf 963877533915988008)) (node (node (lf 1384489) (lf 1130494775464869902) (lf 1384489) (lf 1384489)) (node (lf 1843409) (lf 135256305746036) (lf 1843409) (lf 1843409)) (lf 1112522164304265398) (lf 864774701002719248))) (node (node (node (lf 13356032135) (lf 105565331324952) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 1130517868967493702) (lf 134702591025317) (lf 134702591025317)) (lf 1810643) (lf 3342661)) (node (node (lf 44531361898509) (lf 1135002775152721964) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681079912863791333380) (lf 8707800026287440527368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990887) (lf 107215269789712)) (node (node (lf 101715094462601) (lf 963882483328925772) (lf 101715094462601) (lf 101715094462601)) (node (lf 1679563) (lf 118758396592166) (lf 1679563) (lf 1679563)) (lf 16980484269) (lf 109964250431560)) (node (node (lf 11342766217) (lf 1130534358286712852) (lf 11342766217) (lf 11342766217)) (node (lf 16309215443) (lf 8707836088069808390212) (lf 16309215443) (lf 16309215443)) (lf 2072827) (lf 864783497095872528)))) (node (node (node (node (lf 1335435) (lf 7896017190651223769104) (lf 1335435) (lf 1335435)) (node (lf 15906218155) (lf 16846094424) (lf 15906218155) (lf 15906218155)) (lf 65426915254343) (lf 3350935)) (node (node (lf 7379454313395251101828) (lf 105564660285484) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515577) (lf 1130537662458789992) (lf 1515577) (lf 1515577)) (lf 1843421) (lf 3318163)) (node (node (lf 1677893651) (lf 1008905284255219764) (lf 1677893651) (lf 1677893651)) (node (lf 1646665) (lf 135249326424076) (lf 1646665) (lf 1646665)) (lf 15906676901) (lf 963877532842246168)) (node (node (lf 999886538786652302) (lf 1130504670667014152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14027415751) (lf 134153572876356) (lf 14027415751) (lf 14027415751)) (lf 17248919761) (lf 112163071557699))) (node (node (node (lf 10000343173) (lf 9298122862643030704144) (lf 10000343173) (lf 10000343173)) (node (lf 1581231) (lf 1130504672680280102) (lf 1581231) (lf 1581231)) (lf 135804250415255) (lf 3408153)) (node (node (lf 95117487743115) (lf 12886392990) (lf 95117487743115) (lf 95117487743115)) (node (lf 1548467) (lf 1153002877594271752) (lf 1548467) (lf 1548467)) (lf 1843297) (lf 3244397)) (node (node (lf 118208171548823) (lf 1135024765519495254) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259970569) (lf 8707908115977032499214) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831) (lf 112163273556044)) (node (node (lf 8412526037914533249156) (lf 1130504670935449612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750395977) (lf 129756868477016) (lf 53331750395977) (lf 53331750395977)) (lf 16980549875) (lf 963882483530252364))) (node (node (node (lf 2617434119) (lf 9297933715856727310360) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 1130537659237564472) (lf 64325255864357) (lf 64325255864357)) (lf 15101272279) (lf 3309863)) (node (node (lf 10671497359) (lf 918834390816620584) (lf 10671497359) (lf 10671497359)) (node (lf 1597507) (lf 8707610875103090622472) (lf 1597507) (lf 1597507)) (lf 1153045214564942040) (lf 3506557)) (node (node (lf 48929945346069) (lf 123158188703840) (lf 48929945346069) (lf 48929945346069)) (node (lf 128107132035269) (lf 7305658333195195957270) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939) (lf 100067102187564)) (node (node (lf 31338833174537) (lf 140754333843470) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432137) (lf 8707908128071660404772) (lf 14027432137) (lf 14027432137)) (lf 7986913369) (lf 9297843639466133225488))) (node (node (node (lf 40133315338247) (lf 963875883574804504) (lf 40133315338247) (lf 40133315338247)) (node (lf 6936804533563976614036) (lf 1130534361642156102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827027) (lf 3293511)) (node (node (lf 1225023080250851340) (lf 963870387358842924) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 13490495621) (lf 8707908112678497615880) (lf 13490495621) (lf 13490495621)) (lf 1990851) (lf 963877532305375248)) (node (node (lf 119307280490633) (lf 1135024766727454806) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663115) (lf 135251071254566) (lf 1663115) (lf 1663115)) (lf 1957999) (lf 105565197197364)) (node (node (lf 11342749833) (lf 1130494776001740822) (lf 11342749833) (lf 11342749833)) (node (lf 16443400389) (lf 7969930297422576746566) (lf 16443400389) (lf 16443400389)) (lf 208915598835804) (lf 783720902826491920))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7895981161854204739600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1130538756467507222) (lf 15637881001) (lf 15637881001)) (node (lf 16443449493) (lf 8707908152260916215888) (lf 16443449493) (lf 16443449493)) (lf 9445872513899808129212)) (node (node (lf 79790579942186610048679940) (lf 9298059816646293913624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9002857885867424645268) (lf 1130531063778312272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056403) (lf 3211601)) (node (node (lf 114908697059465) (lf 7896107278036934131756) (lf 114908697059465) (lf 114908697059465)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (lf 7852597349) (lf 86871619690520)) (node (node (lf 972878684850651272) (lf 9298122895628379537484) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 59928551661581) (lf 118759604551736) (lf 59928551661581) (lf 59928551661581)) (lf 16040960233) (lf 1008905279020490804))) (node (node (node (lf 1089541) (lf 900825488254631952) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 16846274670) (lf 130303739076749) (lf 130303739076749)) (lf 103366625961301253300994070) (lf 3293449)) (node (node (lf 9597722763) (lf 98967724736564) (lf 9597722763) (lf 9597722763)) (node (lf 106115288719541) (lf 140754334613612) (lf 106115288719541) (lf 106115288719541)) (lf 16980353229) (lf 3514795)) (node (node (lf 12147925139) (lf 109964049104968) (lf 12147925139) (lf 12147925139)) (node (lf 48933703852103) (lf 1153035863212032012) (lf 48933703852103) (lf 48933703852103)) (lf 7449944167) (lf 1135014318682636312)) (node (node (lf 1400995) (lf 1130531058946473992) (lf 1400995) (lf 1400995)) (node (lf 16040681671) (lf 127556637229126) (lf 16040681671) (lf 16040681671)) (lf 1908945) (lf 138551351337084))) (node (node (node (lf 13221601413) (lf 900806797093830680) (lf 13221601413) (lf 13221601413)) (node (lf 1417361) (lf 1130533259983028262) (lf 1417361) (lf 1417361)) (lf 9076798001593970114710) (lf 3473693)) (node (node (lf 112711552835717) (lf 123158188507232) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056347) (lf 101164197019656) (lf 2056347) (lf 2056347)) (lf 1585320401457315920) (lf 3342703)) (node (node (lf 100615985488007) (lf 918839889180065844) (lf 100615985488007) (lf 100615985488007)) (node (lf 99135164195684672269221896) (lf 129752305074196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781927) (lf 774711505823563816)) (node (node (lf 1324114368157466630) (lf 1130522263121756172) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027432137) (lf 129757942218856) (lf 14027432137) (lf 14027432137)) (lf 1135041812513980596) (lf 1008923970718318659))) (node (node (node (lf 11208302727) (lf 1008901984243941400) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741415444) (lf 1130517868833275972) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 15101272217) (lf 3350935)) (node (node (lf 96217938911367) (lf 9298059825442386935848) (lf 96217938911367) (lf 96217938911367)) (node (lf 1614019) (lf 8707745983091911983112) (lf 1614019) (lf 1614019)) (lf 106994141370981130044981282) (lf 112163272884259)) (node (node (lf 48932092846101) (lf 963882482657837132) (lf 48932092846101) (lf 48932092846101)) (node (lf 128107132035209) (lf 127554355527716) (lf 128107132035209) (lf 128107132035209)) (lf 13429788191944845590604) (lf 918828892922937388)) (node (node (lf 57727112224777) (lf 1130504671472320532) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399313) (lf 7969885260326791331908) (lf 14027399313) (lf 14027399313)) (lf 7852597337) (lf 105563720646672)))) (node (node (node (node (lf 1335429) (lf 918829991159496720) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 13154607172) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269854691524) (lf 9003074085033454960744) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17249050817)) (node (node (lf 79791760605869320014209030) (lf 9298167903037351002136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 135802102669479) (lf 1130531064315183192) (lf 135802102669479) (lf 135802102669479)) (lf 1810525) (lf 3424599)) (node (node (lf 1543675923) (lf 8265060173910305767468) (lf 1543675923) (lf 1543675923)) (node (lf 15503794375) (lf 107761535320076) (lf 15503794375) (lf 15503794375)) (lf 7852564549) (lf 100065759223832)) (node (node (lf 19059081228) (lf 1130481580922486792) (lf 19059081228) (lf 19059081228)) (node (lf 114912724033677) (lf 135252279214136) (lf 114912724033677) (lf 114912724033677)) (lf 1958121) (lf 117659958689859))) (node (node (node (lf 4630585349) (lf 1135012668878323728) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 2097307) (lf 11745419407) (lf 11745419407)) (lf 119311441748167) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 112161864269900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107875993) (lf 140754334695542) (lf 101717107875993) (lf 101717107875993)) (lf 778327) (lf 3228003)) (node (node (lf 810731505810817156) (lf 138551351427196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 48933166964745) (lf 101164599672846) (lf 48933166964745) (lf 48933166964745)) (lf 7449927719) (lf 12215107651)) (node (node (lf 88255274378863047984037892) (lf 1130538755527983112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978771065159878) (lf 17181491270) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16577896691) (lf 963880277192015939))) (node (node (node (lf 1006706695) (lf 7379454317788934766616) (lf 1006706695) (lf 1006706695)) (node (lf 864786797510852752) (lf 140754334040102) (lf 864786797510852752) (lf 864786797510852752)) (lf 53332287348761) (lf 3195173)) (node (node (lf 918828891648401546) (lf 1135019266887614540) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685058221) (lf 118756383326216) (lf 12685058221) (lf 12685058221)) (lf 141302345490641) (lf 3408249)) (node (node (lf 7896026205551489900690) (lf 9298059832039456702516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 110514274869385) (lf 8707908119275567382548) (lf 110514274869385) (lf 110514274869385)) (lf 7047274537) (lf 105564391890984)) (node (node (lf 8486285992611741450374) (lf 1130538755796418572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206729) (lf 17181802604) (lf 15101206729) (lf 15101206729)) (lf 135805928259798) (lf 711652313672122384))) (node (node (node (lf 13355835527) (lf 7527082313574408159256) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 1130537660042870852) (lf 103916265447589) (lf 103916265447589)) (lf 761939) (lf 3227973)) (node (node (lf 6420178585566483398790) (lf 105564794617900) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1613893) (lf 8560181037701221892104) (lf 1613893) (lf 1613893)) (lf 1876163) (lf 107214061830160)) (node (node (lf 10330573028832560988168) (lf 963880284305670216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8560226109437932765320) (lf 101166210285606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941) (lf 1008913530458210348)) (node (node (lf 92919941079177) (lf 1130522263658627092) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761491) (lf 8560226106682844512324) (lf 1761491) (lf 1761491)) (lf 1693418338862825528) (lf 1134993977180651536)))) (node (node (node (node (lf 1335431) (lf 864790094165737488) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 13959913552) (lf 1417261) (lf 1417261)) (lf 1098999269451923604) (lf 3162371)) (node (node (lf 110511187435657) (lf 95669055635500) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107986675685277862) (lf 140754334449752) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 8389369933) (lf 3440987)) (node (node (lf 14161207443) (lf 105565197287476) (lf 14161207443) (lf 14161207443)) (node (lf 14430036103) (lf 127552744914956) (lf 14430036103) (lf 14430036103)) (lf 15638241477) (lf 900827138058944536)) (node (node (lf 87421510402190) (lf 16845438984) (lf 87421510402190) (lf 87421510402190)) (node (lf 8707854109071898132620) (lf 118760409858116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248919785) (lf 109964048269379))) (node (node (node (lf 4630683653) (lf 7896125277042280857616) (lf 4630683653) (lf 4630683653)) (node (lf 1433773) (lf 1130533259848810532) (lf 1433773) (lf 1433773)) (lf 122610110881943) (lf 3211543)) (node (node (lf 5167521805) (lf 900818892124389428) (lf 5167521805) (lf 5167521805)) (node (lf 833265998702641304) (lf 8707502788712033533960) (lf 833265998702641304) (lf 833265998702641304)) (lf 1827031) (lf 3309929)) (node (node (lf 10256777027746147745798) (lf 1008918478394753100) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 44535120437257) (lf 127552879132686) (lf 44535120437257) (lf 44535120437257)) (lf 16040927463) (lf 109961766568003)) (node (node (lf 6641602578041397330052) (lf 10403020812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1071978771065127054) (lf 135253889826896) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 8389566579) (lf 1135017065582231619))) (node (node (node (lf 1543626759) (lf 864785696656031768) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 1130522266074546232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287234073) (lf 3211559)) (node (node (lf 9731956875) (lf 1135002774884286504) (lf 9731956875) (lf 9731956875)) (node (lf 141300197728441) (lf 17180983304) (lf 141300197728441) (lf 141300197728441)) (lf 141302345441489) (lf 3391869)) (node (node (lf 1253401) (lf 109964049170504) (lf 1253401) (lf 1253401)) (node (lf 128107668906183) (lf 129752439291926) (lf 128107668906183) (lf 128107668906183)) (lf 15638257865) (lf 1008913530189774888)) (node (node (lf 31338833174565) (lf 1130531059349127182) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101206673) (lf 17181884534) (lf 15101206673) (lf 15101206673)) (lf 135805122822326) (lf 7379382255796850196496))) (node (node (node (lf 1122313) (lf 963870386016665624) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 1130522267014070342) (lf 134702859460773) (lf 134702859460773)) (lf 1810635) (lf 3162439)) (node (node (lf 44531361898505) (lf 7379508371979579588652) (lf 44531361898505) (lf 44531361898505)) (node (lf 11953940559313576148996) (lf 8560262102494514708488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1892547) (lf 900827137522073616)) (node (node (lf 119307280507017) (lf 1008918479602712652) (lf 119307280507017) (lf 119307280507017)) (node (lf 15772262603) (lf 127554489745446) (lf 15772262603) (lf 15772262603)) (lf 15906480301) (lf 112163273687116)) (node (node (lf 15637749927) (lf 1130537656821645332) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 1153040265016705092) (lf 14430134419) (lf 14430134419)) (lf 2056435) (lf 7379454313390888255504)))) (node (node (node (node (lf 1597579) (lf 9297969740255699828752) (lf 1597579) (lf 1597579)) (node (lf 12684992677) (lf 15570526312) (lf 12684992677) (lf 12684992677)) (lf 48934106488855) (lf 3514795)) (node (node (lf 7379454317793297612932) (lf 900814494077878316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339638497305) (lf 1130538761970434152) (lf 31339638497305) (lf 31339638497305)) (lf 15101305037) (lf 3375457)) (node (node (lf 3556974613) (lf 1135006073821823028) (lf 3556974613) (lf 3556974613)) (node (lf 44535120453701) (lf 17181016076) (lf 44535120453701) (lf 44535120453701)) (lf 16443547845) (lf 1008889885857701912)) (node (node (lf 303139) (lf 1130511267736879112) (lf 303139) (lf 303139)) (node (lf 14027415695) (lf 135253084520516) (lf 14027415695) (lf 14027415695)) (lf 2105581) (lf 112163273834572))) (node (node (node (lf 11074084997) (lf 774706007527227416) (lf 11074084997) (lf 11074084997)) (node (lf 1433745) (lf 1130511269750145062) (lf 1433745) (lf 1433745)) (lf 135804116066455) (lf 3424537)) (node (node (lf 112709673787531) (lf 109963377885256) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056381) (lf 6124994647185017716744) (lf 2056381) (lf 2056381)) (lf 12986944728738600517712) (lf 3309933)) (node (node (lf 118207768879239) (lf 1135030263077634144) (lf 118207768879239) (lf 118207768879239)) (node (lf 57730333810761) (lf 107762072190996) (lf 57730333810761) (lf 57730333810761)) (lf 16577847527) (lf 117658348077123)) (node (node (lf 8412526040113556504708) (lf 882790748511567884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388905489) (lf 130856380121176) (lf 44535388905489) (lf 44535388905489)) (lf 16443662517) (lf 1008918477656555596))) (node (node (node (lf 4764917767) (lf 810743600639279128) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 1130538758749208632) (lf 64325255864341) (lf 64325255864341)) (lf 14564384969) (lf 3326247)) (node (node (lf 11745239183) (lf 963870387090407464) (lf 11745239183) (lf 11745239183)) (node (lf 565315) (lf 7305793433487435923464) (lf 565315) (lf 565315)) (lf 1153045214564942032) (lf 3539325)) (node (node (lf 31337759301641) (lf 138551351492732) (lf 31337759301641) (lf 31337759301641)) (node (lf 114912455598217) (lf 91270471270436) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 105564660326444)) (node (node (lf 57728185999399) (lf 10403086356) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206733) (lf 8707800042780114944038) (lf 15101206733) (lf 15101206733)) (lf 7986913337) (lf 756691608480841744))) (node (node (node (lf 22541666230281) (lf 1008911879848591384) (lf 22541666230281) (lf 22541666230281)) (node (lf 9002857885867424759972) (lf 1130537660177088582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827019) (lf 3342663)) (node (node (lf 1225023080250834952) (lf 900825490133680172) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 125907571875973) (lf 8781713103371979554824) (lf 125907571875973) (lf 125907571875973)) (lf 1990819) (lf 1008885487811190800)) (node (node (lf 119309428007061) (lf 1135030264285593696) (lf 119309428007061) (lf 119309428007061)) (node (lf 1679437) (lf 17181229094) (lf 1679437) (lf 1679437)) (lf 201218077835366) (lf 105565196410932)) (node (node (lf 15637749925) (lf 1130504671606538262) (lf 15637749925) (lf 15637749925)) (node (lf 14161584277) (lf 8560262136579375169606) (lf 14161584277) (lf 14161584277)) (lf 208915598770268) (lf 6641602564839673528336))))))
set_option maxRecDepth 524288 in
private def p19836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30de0fc8c3699bf019c0d281f5045e073a66ec4770769336e1028105013132f619c8cbc99b3041464e4cd7806e32f266ac35905d210e46484cd388e611dc1d8465f8cce197a668c1df0abd333e1bc839685130a241644ccd86ea0e5a665c53f0b9d316e62d8554999301041b08c928c3314a430c4c99993215520e8c1a503a2073c144822a997f07cc61b440b85c232fa1ffc40b07fd0bde16f82f6838b06840e2455f834214ac0e2421d8abe0872663c1f3051a0ae20e1c1a1038608b233bc5290ced074e03881a50526074a662c529061130de0d28c36998700ac0b2808c998303940124cbf883e0c2a65ec2df0a120bda34bc4250d1f11c434786d10d2d30de1468c368d7318a435c85549977043c0ae8136996b05ec65a4cb98cbe139c33386b087570eac246443f85d201cc21f831a8c73017431c43b786ea12321d9c3b308fe0eda65bc17d196b00f404f439b89460e6a0e3c1a1038d16be2d785ce89cb13941844cab82fa00f404d46d580c21b546514c9f834a30da20cc173013d105620a84750831024603080908dab327c32f466d8cda1b540308caa8c6b00dc08782f7026e19ac298c6d30c69024629884370121328602a8ca1011932ce1ba83b4812306840484cb18aba15a2657c41b09e906660cc8c7098a3043c09b4437886e19f21c8c391071612321abc2e90a720d5c628422d8a5a0c2210ec22d043a02ac10a46ad8daa1ab42734cad834a07421a6c53b069a145c2ad4cab8cf2318a654c1a100a6024629981c4811f023c0008090994b0b7c6524c5d98ba19b2653c02f192d329601782f69947068429a81c4838719f421b81c2994318a464fc6670cfe318a298c2e10a6210741854c9d830208140504c9b987219e221bc69d0cb910c621b84310919326662686b2992f0b7c28782f68007014409b80030119325629884230615189e34e8626992705dc032809e99231514034831a991f14542ad4b2d833e2cb2362c1a10d8900560a88015001a037404d46598cb218ae365862a8d8b14ac02e81c48c730684087815b038a04dc32d82878d8a18e20dac3d7166104b60da812d05070a1c15e8282991b12dc18684409917127425884da986f01d461b4c8987aa054e25984de829f0f6c63f40cd8076026400980cc802b054c00a814e990f321c6448b6703c62e22644c1e703d22d82643cad1158e07945614c85834601140db4c8386ea0ec2640c111025d31fe24e846509b531f630684de8cc31b243304c7b876e0ebc05680ee98f3148c0df43ff87fe123263bc0a7019131d6071802498e7127426d46b98cce1ae230cc6190d6531c605380ee98df12dc24645d7814e03322e9c5f50c2913d62e984f50bad045e0c481170919074e2a381d298db11cc23b83ae89c71274598419989760662270c4e308e61382635c5d10b9e0a4c2214c698522110a633c4b509b5316602a8c588cef188c30cc6190cee0c22632c0170a01318e29a830985c20c22630c2e100c20c2a62fc1a50a86140262ec6d50c49316e32a86b298b30b84184808b18af19dc369862298ab0d0c19489a093ef297412d89f68b6314042fb85b10919314e251839485eb0b7c17a4b07806200e45834c4d8da619da624c47b09160e52620c06501350fee1fd848c96e30b7c284833505e92cde1ba8394966312cc26d4b2d84b6142c01a81b09657170c30240d1827a12e40ce40cf819e002c068463f89460bec1ca46078b8216f4280453d8b96182a1a9c5650bfd08060c4819883ef129c30340a3834600fc2908275040206f2050c0a3001202820d7c065014101f6368863e80f301440298055009e013403c8b3116a22dc411781a50a7a2e9c03e8547175a178c5c181f3051a072a03ec53d174e069462081d317060a4c2f18bac80f7142c0d7407981f20144027807916a60e8c595407981f2014c027804d00f22ccc5b9822f0a9214f461e8c4117660a4c5c285e3176d01e603d807900fa014c027804d165a15241a98c4103ee0e8c29e8c49166d07de2a48c4106a608bc0fb8c49966a17b45974c41834a314a1a9c2e9188107de0d28549045e2cdc1a981f718923132629c1f3051a0742624cc4903a1314621c831a88130ff4204848c8a7b069429e81f7039d175614985d4989f128c1cb4c4d85d20d4c29d831a9897094414b4c498282213a596c3a31659311e1f7848c988b128c24646c18da61b02621c52300960c12339c69d0ce5193e36a864e8bab16bc2ea4c4188760d4418d46538872175230ec61d0ca502be0c680ae845708ac1644129893e0dd41e48394824b04940948024987f128c208419b89760624076819a987b06942a481d28ce3048433886338d8a18ca35ec6cb0d7930ee2fa860698731b543364c378a92074261ac6bd0d9619ba345c6e30d1530ce32186a098631b5c3504c2f894e0e62616c66d0daa1ad2615c61f0db930a60d381a90591309e2fa82d30af21822612c1db16d5308e24d8c218b7617f2321c6d90c85045e08b81988cc71b643314c1f85d60bb4246420d84a2083416782c8983b126c0c846218c421a2c2144c1b893617f260cc12b030d305e0c4813b0331305632686558da61952355c6190d56139a609c111004930460c4819a8dc30fbc20946d78db21b5a324c6e30dc1187e30f86488c5b03f4264c6430db218b21bbc3770725131e264846d098d) (ReplayFast.packedGroup 6 0x201405b8904943f284c1918a1e99df33bc17a4c51870e0cf417a4a65883601440ac8c50938710e414c49bf93860e141c089be9387270c1c38a648d371294168869a995b152403a8cac8adf02ec0c9456b8ad615bc2804db785da0ba42214db5892a35620a4c14502920092303c3dd0ae6129c1f7845f05f60c4c20783770c0d36ce25684950c3536c61f7845f082106fe13d81be9b5f0b9c17583929b5b01fc07f4dab8972052c1004da98276065a6d3c4b9027a08026d2c5730731368e24a8d9c9b4312546ce8c330985367e24a8d9d0d5330cc26240fd898e03f4318c6310d510c4e2ab831306d532ce1e58cb29b3b02d40c94d5f86ea0e625eccad917ba07845ec4b37879a2cda0dfc521037d0d4e2488d5f06a5366e2b983929b3318346b24d75894235d26c2c4a11b09365e1fb81189b2b0c5c6414d938792136a6c8c46709b9363e1668c3a9b1b01b40e54d8b887e1b2414b4d8986fa02ba6c3c51d037535a608d8d689b0b184461d4d67894218446b34d838a3a06e26c0c49d19111a0e24e86829aff06e4290851d0c1135f624b83529af70dd41c94d758c1a32222b8c37d1ae915b62b8856d0a0135e62da8c1a9adf041405740c385a635ba05ec0c3017935de0d9827c817b02f40124d7581ae02ba6b9c47f072d06d624e81b49adf12846b74d7189660f5426d4d6f8c1a35826b6c3ef088535ae18a85009ad316d41404d6787ae054a6b2c4b309b9358e24e84de9ac315d461d4d5f8dba199c25f4d5d896a305a6adc44d098d356608f81909aa71b5c610419581620652341c4b11aa50e2634183889aaf036c5954d55893a13726a9c45d09b91a0e341864696bb14840dc4adb809206da560c2ad05b52afe5ae8ac100c2017c55f4ac196ba2b6c02e8ac096bb0144029805516b9315e029832f0a6a023462b830a9987146401f81ba982701ac609408f811a01e40474cbd8056330c62e8cbc846701b41194d51808a06ea688c5131a2132b6291804b1959353e024852104f606f26a6c2150591352e017808c9a9307ec13a81bc9a8f00a429380f90d731ae40454d4582b2023264cc5271931350e28b835d071f011c1c743ab87520eaa6a0c273037934ee28982f499d714bc01480f31a7518ce2898cea82430484319865a9a7f01d40e84d3d8a5e014c07b8d3b9a1a022a69cc08d19ca189269bcd3503a213a40de81bb1a6309a46984d35843e09bc0db4d338a92073a698c21b05910226027822d18ae0222697c067013d31060bb8c409a5b0bd461685549a5700dc12d81b09a5301740e24d278a4206f2370c12b0dc104e609c81189a4b01940ba809e9a4714640dd4d178a1e00dc68b4c6f87de31ba690c4a31999340e6818554995b32b40e781bd041a06ea68fc5230379347629181ba9a3708840dd4d1980ca05d404c435b80d20d6c04e4d178cda0bda68ac4bb0401344e02083630139344601c82f69a1f14ac0f081c49a1b33f43114d0b80a6078466146d9966e0dd423983ae846708cc36c4ce999d23252205c05f081517562a385d48d0f00cc1c184e48d0b130c30d86a089cb0f143438685187231342724c9b8a8e073a109c2130a01120e241848b07610b5e64d822c84e309c416b82ba9a130e045b84cef99de0f12145c28b02a1334602e8cd09a0f1a4c3204d0588b211343ed4c9999320c22681c6b3189a318a680c52919ff318c62686b319b533f632a81c499f7049c08c4c958066325206acc2d05e1001e00380d499f3010467bc517060933d629c855a992f019c0fa809c8c5700dc64b40a98152032a2d7c5390b5d001e315800699e71044242839499e307d403386e299df1a243374ced98720bca675c38305e9139627282f499d330b466d4ce799b6142401b86b519cb30e417b4ce3896611aa441c44d08b2220a66dc5090aa9335e2a0831a886f10dc6514c9587062dc2088c1110da131ae23e84850761092e125809a965712d4608465981aa19640e246e384621b662a181ce8da712cc64146d1829a1b2e25d8c108d93152418d46358a760c6a0aec15d0c691ac62a38c6a83a307cc0e8401580d600520e1c52d03850e3e173838e8d5f01b467246a78076338a352c06319b51a761708c9480f7067c03d469b8bea2caa29ec4af0a7906c60cf81b085e30b7c17842f385be0bca17cc2df05f10c2e170830a838306840e046698672335a325c6690c9518c633486308d2b1a9c34a46678d4e1a92314c6670c5119f634e867c8d071b2434146818d921a02317c6c90c5d199636886648c371b6430d46938dc61a4a344c6cb0d11185e369861689cf1ac427346998d5e139a238c69b08e11a4e34984708d2b1a64238461b8d2a11c2003c61b000d185e30b8006845b016c1164c8b88ba322a651c061194532461748c9098f3068c63c4c6380c2318a583c035160d03460c480d083ef17d40fb4b2d83ca2cb208cc18b023108560d38214839f06940e741cd834a07320dfc1a3037d06f60d181bc8373068c0dc41bb834606ea0e5c1a5039515862fc85608c0b17d430246038bea180a18dc2e90635095e0d48256836f068c0db419d831206720cbc189032d18262fa8608860b0b9c182443f8a8a10fa10ec1a7043930f603a8c3c98870b9c6214c27894e309a1c7c38f060906be0fa8105035d33960fa81050139338e1028109013133860ba8205035d)) (q (ReplayFast.packedGroup 6 0x307c613857907e60ff40608c2e807700ec06540c1818e03040a38e629d57126c7494e71889239c2685c2e705d63a1c6854ea9823e063a753c5631b1d14ee29d85009d4b129c2b9837518ed3a8e2528d8e9d4328c45178de49ad735ac322460b8afa17243054e9f8afa14f274ec51903793a6e2b1839a9c470f747114e998c961b7c6114e939d26308a74bc57719813a5632186d7183a097c60d4d1f8096347a749c6dd0c3e3562300c49b0c0237ba748c01d001e032a747c2ed05ce103a6efcbb1159e03dc59a42859bbe0a12746c281009209fa743c01f0022032264bc03b192d06ae0d5819b1d0d3a2e2518399090a105a744cd21007e09f2743c8c7047a06aa728c46f0851145628c8515050531ae25b8c6a9b13117c1f78c3f85f630fa108c2111b110dee1bd8c6e9a4309f469081ba988f0fbc22f84a305f6103a0a3c147028600920d5ce5101e206ac49282a70552093a562c4a3188d2b0e5688ac503b62b0a742cb0b162e2ac40f08b0b162e2ac45848b13163200b428581b10686193c35a8dba9bd7129c2b98dea8abf014c2af4e839966033a740c3f7091935ae03e816c9aa30ed41d9837b1ad51efe3df87c3004935366908d5104f9348613e8521050106ae4968e6d03553336058856319830f2c69041ab925a0b2c6a68e51127e23cc66080b50c8e1984492825104fe06ac10c4c77999a0e4c0238c769cff12bc2144c7198e2002463b4d4d8b86353273ec3811a7539ee1ba8e1282df0a940b74e79897632ca73bc5450ba1395e25d8c169c5b38b41604e2b9c5608626a6c5b51ca23532300c64b0c01394e05a8e569a9b24fc7168cc0815b1224056837b1a992cbe7298b89165e07845634e75890e11e42084e739ca62b1c5b781e1171139c6098816c9cdf014c0e24e6d8c1e1a6a735c27d1c5f16d47174e69823630722b0c56d0ac21402728c2371ca1399e12882949c9f02c472746018dbe1802732c20100d63042731cc75032d39861868e5f896e0eba72ec6151789396e01d809a9c2312dc7084e5980c6026400580ee9caf37bc26480fa9cab39540f181dd16bd395656281d71585394e72981df03ba2b42729cb7703d22b12728c2451259393609d8e4d1be1393e30f8dee9c9b0a642a381cf00da065a725c13104013926040845b02e1391e24b83850bfd31ae63584429c87046c7214e458ba628c2721c0b1031d390625b86c89c2338442214e3f861a0db2700c2ab04a2380271dc4a505a238ea0fbc57303ed38f61688573094e38ee2e186089c7305e41004e37861a0eca71ac4bb0b0a03b46594e33985637ba6b9c4731ae538c6031809c99830b044794c7581d231d2075c0eb198138be08d8e1d893638b40c840e781ce3872597cb2f1b1a2dba716cc2b183538ae33086469c530bec6d84e2780e2073a2b4cc350ad138962518e0c9c470bec1cd4e21850633e420a4e1f82560a0a70ec0e10049386e100811702a11dbe13f8281009206ea3b5c76b0ede14022b0c37b0ac1386625182fb1bc2103a70bc49b058230ac2ff4e158256382a709c4a30725384624283ae891711ec2458dcf072d2dce5d98b6303b62dca109cc2904260b22691c0451a4508a611482849b830bac6e04d31859e34c2707c0670395383617d83929c170bec23484149bc70f742518de29c130f1c1cd4e07823616d420a4dff836237f660a81c49a37011468d4de385f635ea6f0c48507250b0624d8d9c84530b0411445818b02160c2804d47896e0ed269bc3431a8d1a1e18f868683db07b469b4dc98652378232cc0590cb136ee2958dc89b4b014c6dd4cbd867232f269fc5491a7d32661948c9899d30cd46744ceb80b233aa687c5111bc50c2602a83089a17129c6d2408f8052023a319c3451a150a2e0298d0e806300c43194115822a0a2a441c455110537de2598dfe9b0b12cc6fb4d3b807234ea653c33b194d175621e85d49a6b07ec69a469d80be1a7268ec4bb1bf933e60258d1c99870b346c242038406330a1b1c36319f11b2603a86c898f3012c63c456f893215ba6c8c4b51b21381624a84590986380e6198db49ad3126c32186d7032235a460d4e0185a204ac2e182809bff0dd41e483b49bd312646f44dfd81da06726fdc4ad0985271e2558495098527164e389c5091937e60a581969bef127c1e484d89beb12d430984de9be712ec06e8c109be304ec14a4def8936064a6f6c57903ed37ae1e58ccc9bd302dc0c94de7807e07f46c343b789460fbc1db4de589460dd46374de384c206c26f0c0611931377e0fd82809bbb0bec1b94ce58072339262dcc5b0389376e1e38c829437283c50d83211425070e03081c283e307c41134c6580323192695c5131a55376628482f4871b0d241c68c42844f01141134dd78096361a6e3cdc71445089e28e82270375361e1118d869a9314846a44dd58b1e0ee2184c3250611374e02180c89ba3042c01d809c9b9f122c23d818d019e0324023839291a7034c1d847f191a61fc26e6cd49037a372e13984128cb314bc32c48d3816a234a6e4c50503c215526e3c59f145d371624d85fe9a6701d46994dc38686142c0f38d4698af058420f8c56943f287c5074dc185d20eba6dfc18b031a0b9c0208024906320c405d88048fe31fe405d87f098b314b462c41bf809206fa6dec055061536ee0ee8169011936e62908416920b) (q (ReplayFast.packedGroup 6 0x2a041988cd102be19743138639811e02342f489cf00562aac11081bf13f1110e0fe8abf03fe0b0c14a854b0a4a07fc0fe81d50902121c0e2865b0cba0a1c313867d09ea106c2218ecb14f228044d0863902be27ac001833d080a298a765c1fd03aa0c2c7648331140a311431c840513e13b260fe81d5134e264c1918639133e10144c849238b96248a763ca73064a26c2762c9af15020c945384ec3933629041928a3e9d773aec4d28a77064a29a275dcebb133e0cbc5314ebb86420cec4d04ea79d4e29a419a8a849d73295c1968a529a1f343c52f8eb38bd22aaa687c5e31a1d3a9e19c833f14cd3a6e5468e858bc62952741c5e314a139ce53085e3155d38c67188329066a298a718ca750646299a6efcddf06460cb45344ddf94ee0ce45314d9188f2121c6c84ddd8ba22932030ca5300c228f226dc4db0ba5373e2f185e114ad00561ac843b02ee00526e1c5f90bee068c17385230a013646290840e9b1b17a45254d8b8a5214ac5204d238bda178452f4d218806343e2ed8a5c98b729fc2018a76988b29e45358325134d3006284850714dd2dce1668b7283df019c01f81ef01392fde2958c5a97d7127c6444afb896a0802578c37518891066032803d08312ba65748af117d60cec6004ae995d22bec1928bf695d30c841978ae899d719546514cdd80c6026a64bc22119f131861108d228a6b14d46304b6196c22dbc0ec8ac698ef12742074c71890a11dc2074c4b9c620ee25dfc4a3081d2dd622c84c696e718443024229859e06cc11444bf893612fc6188c1a96cb1a8432186d71bde37140588e9a8fe70f3c59841f7859a183c0fb456189561134261442b8b9610aa272c56107650d360848c96861f12746c84211806a343a072c0e50421057618f84e482ab0b7c0ae407380e6362a09cc43b0fe502ae2cf8e3b097a02ac12686148247116475340e9824604e2055cec30156164c2d48af719ba0ecc2d2859f01d20c3c25e82cb048a0b6411e824902aa2d940678dcf1af637941a641559a6605525b2cd331ce62ad43ef4155825611842348127030610fc0398c4b02a92cd62018280966730ac6be4b2f8bfe1b743338dfa869b0d2c23540e981d20d3257bc48109120ed246ec4bd1d711fde25b8442869b3b1460c834c8fe701cc18d47f180260024064476f8a9214021a6c5930b5202ac762834d0ede220c3eb84b71d062ad23b7c30f0156377c5678bb10b4a2eec1a187e8869b0f441d9830d06220d346828ab50b4a3774067434d863a377c5678b35170e2ec45df804f069a0dcc5dd82fb03d2033c58a8dc319d62d945ba81eb1d650d3618e8559069915866a3831a841f1404107856088032b8c7428af6861f02ac365425396e6105a127c48508ee104a07ec19b049d03be1be83b08157164c05540ed870e2c4a055c0ab01d312f476340ad890212241d740ab8b5212f4055859f047a3b22055c59f0b4a02b46388ec5097a38ec30a824905963304076844918e2034c07780ab01d103be50c8a0d144a265c51089b903d20e143f840ed98e2034c12c8c1901da02ac6c687f70ede0dc2055c2511d7603bc0c680ab059103b650e8a0d0bda2882056c4bd015a3b1c25183cb06ea167c63b40ad81da12ec76280d31d860b2c100859f0b4a16a4124824511ba11240568ecb01d3363459780fd0fe502b609380e908d2117c0568150824f003412981271a4102b607684bb0312094405683af1a660c3c14b85cf09da100246ec0cf01da034c60c88dd1d9636343fbcb2f0fee2cca765c4bb040203a4076818904a236ac0568d8b075d2376076825906e234cc3b740fd81fa23741e087f09d9338ec30a47d788aa1f5a3fdc3f30ff51f5e22c87d69d8f3ad412286149d8b0b64761c4bd0c2a3b062cf8e3a9d73185475ac5751c751fde3fb8acd17662e141a28169109d33ee6b486a097ff12b42624bf399f62fcc1928bfe9d0b0c8c5764cfb86620cf45f347f98a3a15ea3fbc7f91d6a1fda677cc310bf9237675c88dc96f3129c1c9434d869a2de40178b9696f3165c1a68bbd172e0e042868cee82730fcc09c4b6996d21f825b9cc4305052da62b787ea818b03140124ac386ea384c1a683ae8ff7094c67d413984a604e23b7c373061a0bec67c80cf1d0a2ccc3b787fb16e62b0c1c28b79178e076c5b44ac3889a20da3b7cec116e603e456144018b7e1dba1fdc40107f503f607e8ec1816e1fc275fc3c112d9317662e8da49a6f190c2b74b3397762b3c69b81e116e92ad655a8b33162603cc5664659814a076c32c4b3381ea03dc5584b0380d200fc04e4ab596662c0c07c8ab49d7b02d405d87ea9d6733e475983728ff30f0c1de87f89a6f2c545dd8bb1177e2dd45de8acf0a0a014c69b4463827a118c2214ebb80d601b47334eb9878203f275bc45511813ad61e088e28ff711343fd4ea7889a216a728ce511841371e23d8ea71b8d3ab629085c698cb3ab463285009d6700fc04c4c6598ca007c07745b3875a0e941b542578b66095a758c4a5081d2d7625d8e4a8c072d746c186029d5f2c346428b609973068465c81c08b6315142d840ff877e03fa6f6c2d31bd93ab600e801701dd0e2e251848d0716105a751c11b082d398e021812e99bb11cc66e4c2f8036003406545798aea183c75143fd8bea12941f784610756110a060c1890bea12ec2538375091a) (ReplayFast.packedGroup 6 0x120417481a308f217e424482c70a4616c44d78a81134e001435689a2800b0e34177899f1b86068c291876f13360c742928a81134e0c6435d86550aa600140e2438d83460bbc4cf85230ede266c0d08dc30a8226ac24082e908f217e424482c70b6226bc292831d00962a044d386ad13460e3418c89a90d7a157434c85ad135a35242f1899c8d5b0cfc4d284030bb626b218ccdc30a8226ac621837f000633e410b838d196226a2177c2e90bf217dc0d182ef0a020c640d185f70bf20ba417785010a821494240847909120b1c2d8876f15060cd419c833d0a120b7c18e8abf1346266c4d789ab0746263c02c81a10b4226a42ae857f0d861b1c356865f0b5a07144d681df03fe267255fc1a305d2000c16282c3090e00fc58181bb157e324c65b8119004a02f42b84abf821a2a12273ccb703020a02177ca83066a0ce419e82ef063a000c290804d13463a9c545803f00d2027c0c085e914a90136290851d0a120b7c55f804d00ea01a44cd89a5135226b429583a11356157427386c5135d139e0d085ad09ce197c0e34abf89d20c6c2908abf134a26b421c85db135d2afe0018aa9821a2c0a541ca211503068c28c80908ca717dc2a286529387327c4e186c882bf01440af865a949b28a42f48a0c940f29742f38a56940b00bc684476f8bf217dc174876e800707ac001443d887a27d2500c62513fb30e421b49f58bee151c2e746398c72290c0ff8a4b0d8a176c52646c58bee175a31cc2e90bf21224163848108f2068c2f08a4d0b6214842f38a4a800707ec00145d983fe26b22ebc5450872173a21bc509086d14ee19e8a66886f0cf465241ff8bee17d413a8eac837f17dc2e7841b037d000e00181ff144109ee2d18a82837f10dc29a40918bf217dc174853a8007283400181fd012209ec4cd81bf133d0a1602282210207040c2eb41bf83fa0a144d085ed134a10ec31c85f7037d0a1629581d5064633fa13dc091141a000c0ea85f70bea068c2f685e30bd20a142908ead04f639d436285d913d60cf4652866b0cea195431489f5087a173c29285451cde29024faca4d13f2014c0b1865a93d717e424482c7090211e45388a6305d216c2362c5090a0a29cc2cf8a6c8bb30cc402a81d50006024450685ed0bc617a414285f70bea3ab413d85d913ca28fc01581631a711766198852903aa340a142c5f718022a4c5558aad149610f466580530b9e2aa42a28a7f193216a45454091941a17643628285012217b40e1c5e91525024620680910bda290a048c1d513fa0cc46e189eb005627bc04889f90a7e070c4fa49fd82d2058c4f7428588060afc1618405050927ae1988ca08d8b2834362840303fa17a44d646c583fa17b44d245d98a460b9c0fe8a0d0bf21224163848108f2068c2ec89a10b6218e62f189ae8bb3176431c8a7b0b3e2a0a31cc5d9141a148c17385f909120b1c2408479034616c431c859f1ce518e62f18bcc8bb3283415f82c30bb218e42028403050b0a141218c788c73120429181a305ce11e42fc8489058e16c42f18d23152917660ea8a0d1b86149452080530bb2186667e86b28bb336ec1a285e918b5141e2ed8dcf08062972221c02901f2022a0dfc5450b9d000e0fe81d50bee0b0c14a81ff0006267451e8a5913fe014c295844314be18e40df8a5119b61adc283862714a6196c2a281610bb210e452b450799d61aca0dfc1fd133a07fc52c863900a617e424482c7090211e40d182e70a4616c4529861903fa26740ff8a590c7207542fb85f50a0e29740df81b31d59141e29585070aa906fe24081a305ce11e42fc8489058e148c2d88a53037e279c0158c570806295a31cc33d0662294452985451b85110e0fe8003133a28f402989ff03fe29640ea82bf05861b1432e8627088618e41a2833d14ae29442028b3518f118e62ed8a5d037e279c0158d44888707fc0018a59147a07544ff86c50cae30e40fe899d0446088452d89bd0886294431c83451a42295a31cc505147a27fc36286550d6614ac2aa444380521414628408f870e0bd2001c1ff03aa000c0478443148a28140298ca902be1974313863914d600bc0468337150e19f62d48aa08c7307fc2ef85e5153a100c54744438bc6000a047c1ff03fa178c4d3400383fe0b0c14a81fd03aa17dc001808f1cee26ba047c2e90bf212242fb82c7090211e40d1808f148a27f4526805102be15142d88dc30bb2148451f84391496196c52184430c49023e029808f0a8a2a7c5038cd102be1974313865b14e218e41a28a9508063aca32dc33d1a95023e02982e90bf217dc0d18dc30a0214840478eb30bb210e42fb8481090e1744222408f811e17dc5028a9f14d62a740af85d9005e023421c8625151e110e61c8ca6811f17dc0478a9f14d6176419d8439151d023e2fb8345067a29c43298a68800707fc161829503fa07542fb808f1b86000c7628ec3188a3aec2ec8d8b0836110c198833d14c5110e0fe8ec91341000e55f85f7000617444d740038cb6000c221465b8bee1744503400382be000c6518cd114f1000e2fb865b0cba0a1c3138003011a106c01785d914e1110e2fb8ddc811f07f455f81ff05860a540ea8525088629144cd89fd14822934198808f0c463134657830a811f057c198808f011a26ec015822113ca06fc6c6444383fa2afc0ff81d5088614fc54f89af140e)))) (q (q (ReplayFast.packedGroup 6 0x12401b800107260c1c00280030bee068c543838111c61d4c17a836f0cde00fc35e81bb042e32c42c08a9a85e7012408d8e750092046c0008393000a11e42438417019a068c24085f7091217e40018005060e1484179845f0ea214042c183ae85e707fc2908307000617e424485f709020b0c17985c90b961d5446f829718be0eba179c5210bf217d41798503844615ea179ca990b5e2f32066c52919cd01260008393000a000c23c84870a06353c20786ad009200cc1c188e30ea60bcc22f866b11d219542e58553019a14a467445538bf217dc0d185190d61033654f89f519462912024c6ad0006140c6a7848708f2103c0008393060e001402485d70aa60e0447182f106de11a461c86b5112203344e448918a52336a2a9c0030aa616b4139851d15b608844e545538006353c44880491322089c2a989bc9323296c2f48a989123000c55282271399175e284850f1539012602488910a32000c68d85d69123146400280030bf217dc0d186bb8702238c3a986b18aae1402356c0011431033611081090199023e019808e8baf000c6c389ca8aa717a44e44503800227b42eb8393000a000c23c8487082e39d429085530a0627c22ebc00307020e0c4f982271369154e471845f11d216bc2e589f88a0714a42818ce91369140e0018d1a856f179c15b400180021124083800108920c2e23c8487081d0ade2f68a5c80031aec00082b700c316a42f48a608003169c51080010a121414536859d14e5000618586b50d661adc61c86270aa628a462682b70bae001400181a30a42353c030800114e229444f4850306ca267c34cc055005617560b1808c8a0731342fc85f70ea214042a38c63147d000600282f70002331200dc0030912120423c84870b42006a185c5530a520adc00285030aaa01860018d4f0a520adc2eb80050ba2297c52889e7006e0bdc3358c4d00c217544fa89ff0836017c18540618a520c1c00280030586018451e830b03c2106c4ce84f50d320a522e8c1e903be282c0018d4f0a4200142fc85f703461ab44d789910baa151c4fa89930a02117c230815b0e2d140e0028a5d0aaa07a40ef89ad0d5a292a15bc5d7145a0adc358428f8bee151c14785d0856f16a40ff8479090e105c2d38005000617dc2d6827302fe2b6c28184e90a3a0adc2e7828f083627144488a6b134e2a64522802f0a6a19e461c822105ea0e1c4e449c586ca0bba448c9b1149e07840df467d8cfa1552358c5d7060e001400185f70902121c5348a9503fe2a4c35889ef0b5a13a42e78c690ba11ac618385f7090e12043588d1714851b1e23c8487082d006e5488d1b0035175e2eb86bb8b4e28822ebc5a70b52175a356c365021a07ba34cc03f06ca324a33ec9b103c2293a2ebc5c90aa207fc73945ad809235022ccc5db0aa7041c54945519542176c556427b83ba32a2083c0031a9e39d200dc3871389001618e801b020e1544621800504f6168c763427b84f60cac1928a6684f7268c18f899e800b006c18e85511886001408389a114c60cdc13d8a748aa3041c00184810aa233e46e18537053a15dc6a18ac28aa3041c1c98003091211e42d08c6107310e4e001848908f20e541138392853b000c2448479053a33e41ca859907310a7624484790aee169c1cb41079442001400d8a150662265a057cc5513460cc453a401b800a0c74001803f0036041c74e8d1f015e29e47188ddf05de019c0328a4100c612041618181053a294a057c0050006041c68f803f1d3a02bc00d806300ca019c0868551064628822a8c31d09020b0c5358a3f1bbe327414e8a50820f006c0318481000a122408383b089cf16b462140af9c6202ba083c31d0006041c177c10d0141041e00d80630902006400285f9091217dc0d182ef09ce29e428c81070a01139e00d8065000a019c520806300061204161829d14a60604273429d833a0a740ef829511210bbe00d8063090201940ce806700060b0c177832d0646154414e82950aa60afc1618a43147e05f459a455383be22422a8c2bf0586139c0c0817d166a2942273c00508f2121c75c80a31b950bbe1778a208773120424483b885df006c0318005091212046ea41078a6e0ee200dc03f000a0c74001809f013a006c17384ef09ee06f4086831d057e0b0c1778e3109ce323c05eca79015f29ac18f8a8680370c74001803f013a027c1628489057e0b0c2a980af0036175c2a88d1e803712241628003063a00fc04e8553015e006c04f8005057e0b0c0d182ef196e060408380bd1a9a06da083c003007e0c7424482c5013a35bc2a940af9ba2041c0574553800600fc18e809d0586121c0d180250232154a2ebc31d000600fc04e800505de091c67c4553800a0c7424484791bce0434084839718860bbe177855314ee0c7c542455386660c8453a42ef94c6299c1938a68800b0c7400182c5091211e4161848703460ba41778005007e2c0c0348a831bce04340848105072e02bc62180251d4e04666498cb70231154620184e685df0bbc540831d0aa229ac62185530b5b000c24484791bae325c1cb45538aa22a0433e455185de0d0c1a28507871a15442f185db0a0e07fc54585a91559154624082e9034611e42fc8489058e148c2d88a8d0a4b16a4557438d8bee29a418c85d714e10c662f185db14a207fc53740059502269c2a882ef133e) (ReplayFast.packedGroup 6 0xeec27380018006006c1dd867d000234cc03a830a8003012433e8a810002006c002804d14d600bc286838105ea19bc34483c50cfa2a04000801b07760e4c07b80f913ae0a144e4404d80920004002804d147e36ec35980f58caa0a2a026c01b009219f40008005140a30e435a8dbb009a07a431c8a3c809b001400080490036281461c86b51b76336c2938a4f0b262922024c67d15020ba4000801b07760e4c00280030bf217dc0d1804901ea29b454c802f0706272c022804d154615042808521154a041c52381e100a60a1411089d9036e03dc0458625187218ac2f489f304e6296a083c0f50cfa0134551800300ea1b8a026c0f5003619f40268a47000634cc2be83bb0589013607a801b009229b41c189cb0cfa2a0454c8001005e0eec1c9800503c234f414289d88093006c1dd83930092140c53640498cfa2a0400d83bb07260134000802f00ee19f4540801b077601241b98b710cd6195407a8107000204642af8a46823319f40d1876f0a421752083c67d0002006c1dd839303d2140c52d81ff0ba9012633e8a810002006c1dd8393000a000c24488e30a062a640f08a471a66152403a86e3045e1392000c04900022a044d08203042e298c28c801b07760e4c00280030a06346c53d89c10a1a0e04047866f0d7a32c42c78a7c8093000450a801b07760e4c0248119020e140c4d440f580360eec07a41078002068c2bd81a105d2006c1dd83930bee068c08382270bce17845528aab0a6a15142b6422785d217e424482c7090211e40d18a91152614742ed85b11529068601f801b07760e4c002800305860d6414781a1070625820d0c003144a089c4dc41198092006c1dd8393009b140c54c4049809204645108a11007e000c161804d193e0a3c0d0430b8dc60b161178af6851f01a41ac8cd5013e324c0c082988343068c0268d910edd0136513801b0702282c0d185f70bf20ba42a085010a42006c1dd8393000a000c23c84870342077c02688e28343068c2fb85f905d21504280852100d200fc001830b06b2027c0c08a0c8233012417485f90bee068c4d389ab0a8214042908061935a176c2f389af0d8a2692024c01b000a000c2ae8049134e267c2828527070201844c68ce9192a19ac33786bd0d12159c29b898f0232266c1178d328233267c16f81a103be1aac4ce85b70bb1018600d857d07760e4c1428af68093006c2be83bb009213a4030806900061224581831b020a351a030c0490a42121c23c804d86b2103a024c049007e000c0dd82210002068c18c803f000606ec10b848105d2068c23c85f909120b1c2d8850500d2006c1c08cb10d7e19cc64a8d09139e00dc2f08599136a0d6465b4049807e006c2ae8005000629ac2868381009a06ec68d821700922722026c069007e0ba400182c50586121c0d1852106160d6408c8b03004a04242b8401b803615a4000804d0b4e29e2026ca830037006c2b4867d0742289a00dc569051e19f431485270b5e141400280030bea01342928c3900c2006c2248351141a07a447385a90a0e00bc0478dd90aca234411089d2803716bc2828001000a068c2a881e90aaa1acc35b86550c4e006c53785210ede27ac13d8a3e80371414002802f011e37642e88a930a42006a2e8c005005e37641bf81e902d219a46d2865b009e17444e6828513b5174600181a30a42353c2eb45518006294452b8a5d0cd2353c4f340618ad20a3c03045258a4e1574361857e809b16bc2828005133a013435a85550bd2178c2f689ad0ba22692026c99f0b5e141400280031872023c4c68d1b0bda0132147c67d0c52149c2d7855d051e1acc1c6c6c10afd0a3e0ff82e90b5e00142fc8489058e120423c81a30aa21a742f385250b621b141478a431b7601341c6469d935a2aac6dd828f149515460ff854d0b52154233ec001142918a60008629021a19f41b28a770d3a17b4529469d8002028c2f38a7e8cfb00fc2be800309121204625462980060d52026c9a506a201322ebc76f13c9175655285db0d8a2f322d7c5a10b522a9a1aac355155115ee536851d06330c644f54569800229d45408a8706d2000453a8a81150e0ba42fc8489058e120423c81a30a4216c40ff8e9a8a6b17e42fa87f886d32a2c2ed85e7151a1b1454240498ad2023a000c6ad0af6163c29a857b009200041c983070006122424082330b5e17542eb8285137607840ef898d06d226f22ebc9d513660784110898f0212033a2eac3070912120446945af860e122424089c9008a088408183b08a6b15ec5088001060e00140018489090216bc2c982330a6a2a64522850d0cda023a29ac4810912000c18380010af608cc508805b192a19ac61c8c4d0d6a00142fb8a4f0a6a106c2ea8ccb1ce5175650885090a5200041838005000627741b4867c8b5f000407ac3930a05016e02d80f50d0d15ee1838001015914de1c280f50789140e2fc85f50a3a140a1b4c03f00c60414352809d03020daa024c04914210bce02d8cc4846708cc1d840cd8a6e02b2024c0010726001400185f90bee068c17980cd0a321aec066851905e6143402480370236000400280030af639d417b81ff0cd619d452a8c4d0c5216bc4d1803f06d2324c67a8a030d3a2a322d7c0550ba915ee08d86c6819b012408d8479090e36e406645539a1230b444840cd8092001406682f30a1a)) (q (ReplayFast.packedGroup 6 0x28641d88bb880f30a1403c8465051d01e603c828503420e4c099811d08d23aac390413380f2068413a80110046007c00c807909461efc23d8479050a11a4390879302661de20d0c0790ef208ec3d24171859609441538d688267126c27d84f709de13f40b886dd0c3e15bc6ac813282e313ec27b84ef09fa35f461081338ed608343c4411d85ce0bb415b407982e20a1408e80790266131c22483c703fd04ce08e8079050a0b9c35086430dae37bc6e280b10ac6382208ec3c5023a1a8432186d71bde0e1c6e2411d82e2126c5ff40b387a60db203cc171050a126c11383c5050a126c17386a10d46190c36b807d183a37bc60d8dc5006e023c2da856303420bd4335844908d2117c61087190f7a1e0c03c86f905d20f4c1854079983a04746f780b102361b9c16e82c101661da430b822900f204cc0b78752871302dc1c443c582e20b9c1e28b94844f13142548226878b0f44142422785d20bb42638d5b08b21ef438c84630e79080e113820305ce133c26a8a11141e307a13ac49b0bf613bc27e82e70e020e4c0d58c210b8e1b7420a861f1cd1089e1738b94838713dc27e85ce82e30a14113827502e20eec0e143b189a6133460f417182e209d427d84f709de13f423283b10dba187c2b7876b0f4a08d43bc43b18776126c61083930e860db617482eb09760db213ac1710892126c13a835d0d4237ea1b6c0dd076109d60b8849b06da1a8413a436d82e20eec24d82e905ce190c36b8def1b8a02c42b1839b04ea1a7c22f82f50c921ef474f8c6c8617334c06e873c84eb11246fd422788ca05c20e1c7c3094609d20b8c28f07760b9c174836b0ab20c2c0e186cf0c7a15341b680770bf613bc0118019002213f400f875703fe1efc11381710e42025c3808393019602dc0d585bb0b8e2c8a0b8c2a5078a046c60e816b02e2192c09884530dbe1f2460d8db70b6a11cc74743c585d20b9c1768415082216d423985ef0be6172422984410f910e4e38081ab0f110e3e1c28b9a86170b9c256838f0616126c26183bb05d20b9c1b681ff089a11643de871d0782025c37e435d8c861b5c7238dee86170eec17381a10dca0bac1768c8d0c163982142c28506161ed41ae86f707260eec1e081ff0f590e4e18587b5050a126c1748393098e131425484ab0e721ec46b6813d08b21c5a1c9c28505ce0e3e35081a18c861b5c0d0435d86161ed4142849b05ce0bb40e186a1095a13141dd835d056f0adc207435d85d2334c06e8738844f0e0c1c08226869730ac6e2430b850a0a3e17382ed093a0a3c15bce2f08210a3e17382ed18ed0a1600882e7003e112414287ad06160a3c37b80cb016e37a4321864b0d421b7c4e38dc50f6a0adc26b84d3099a26fc18cc9b9183d0ade1738b2513a20e0415b8b26851f0a3c39c8d570ee90bd617382ed0c861b5c60e8c1b023616d420b428f88920a143d6828f09361ed426186a10c8615bc17a430b88920a143d6828f09361ec422e87b509861a843218de90ade1bdc17ac2470ec90a3e25787b108ba0a3a14ec4d7145e0ada142c285053a1ce40c482b7051d0a7613a849f051f12b43da4285851e0eec14e82b7050a1ed215bc4d7099613445188c1e853b0eec23d829d0f6a135c517429d89360b9c17684c3097e1a842da86431d463072147c49b05ce09d424f87b516ca130a142c2e7098e12fc35085b50c861b5c60e8def1b8a046c05885631d1509d617582e71b5e0e542b182338162089e7198dc484070b9c5d041ff85d60b9c17684a3081e384c1ca85b50ac602c430041c38dae190c17381a19836381c60e416985d20b9c1a0832f17c9041e0338cb4810f03cc04340f9809e03dc1a1808a819b142c2aa408f8a1a023a00dc01b17762ec41948ba4809b01345a884211759013620f841d16b101262f48baa8037006c5d9832d1745006e19f8327174d001618f866d1cf9000e2508b728003012400d8005150a00046e180031a3e033452a82751516179c2ee804c819b17942f6804d951a14e454340058006000468f8523000a09d4066804d18860e3c2d4829d020d01360008005019a000c68f82751a9e370c1af835d06920134000835d019a16a407c404d93ce29644ce8a531a46151c51e863303c20132083ca6101f317b455040cd809216a454b40058006000402480050a4616b423c8487082500160248001000a0d740668a0714b10336000800506ba012407c8049019903e62f482b7152503360668a9c800b000c0008d1f057e0b0c140812b0092169c07c810700060bbc024800502d216a44d8416983d2213c0b481c2820f16a453040f9953a2964066c5eb151d012602485a914610126001800119f2139c23280488037000c0008dd700362892026cceb0c45006e1dd80011b86006c54080cc803700041dd84e7003601341b08996809b000c0008cf9048a01341dd85630912120423c8107046603e2083c3bb000201346e181070a7e02b208cc48108f2136a083c001009a370c29182e70bee068c2c0854a809b00041dd84e70036148c17385f909120b1c2408479034616c41a5834f134a013469189a68037158c1dd80011b86000c67c848108f201dc00d84e7048a155c1b8854101f3136c2d5404d8002148c025800308f2121c6e6401b8002006c29182e70bee068c2c04049848a391200dc00100360d2c1dd80ac8037) (q (ReplayFast.packedGroup 6 0x13a42e7401b8bea183c6e382c88033004405f80c48023006c00887351cae1e32008c011064e042c08e8011064e007c0244011892a006400d801101561a843218d9d00461c5400d8db50ec63ad43c0402380360e4a008c4490022116420940118046004417682750b8604ba055c495003e0ba417580aa8033006c00c86f48157130c26384a907760eba024c3bb0091006600c801b0f3202ac114830a81570064055816908d6006c30a80df0ba602ca06fc01f05d20bac1dd8e5e8167129417482eb05ce0a3c50f8c6e8157007c1f48048803300641f3801f05d204141d9401980320ba4173814d01562e845d78ad7005e015400f8bd3063a03c417482e707ce0dbc5dc8c590d0e05740ee81e3163e0e045bf8b6d03e22f3a055c0190166053405580de829b03c417482e717022e0c5638b91005e01541f3836f170a165c5c5838102b9037e06f801b05461e0206fc01b0e2902ce00f83e5009102ae055832680330f9c00f82eb1cc2006c19782bb057202cc12884f70046006427e814d0386037c2e781cf05350cbe10383d285bb38e416d4227895a381200dc2450035070e00f82e90385080e256820283870f641d9411585ba2db203cc1150591006e1268079064e070c1dd8227095a006a113c24d1d0e08f4307832f0dde0db41138b1e86db02d458f401b892a006c3548400853b12b46d04227844e1baa0e1c24d05d2007c1d982eb075e12ec27d84f709de13f411e8c6480f3042c14e8049003f070c193801f093e0f7c03c85891911007e0e18327003e0c663098d80803f070c193810b0022007c3cf836d01961bd405b8319077e11943cc436d8e6a070c19383e906d90c660858b1309a2132c4db83188387070c2ca85931771036e06d8df8838716540e1836d0b0a1cb20e1c1c30b0a1bba0e1c1c3078216143bb41c38842070c2c8832e8843108417582e7095a10d424a84c50d42190c0c980b118a510d6210859107ba006c18587b888430bac17383bb0b16384a20ec38307022c62076cb9501da2ed220ac0b7163d0f4e17482e707a60dba1c4c4950711104e00d872686170b9c1858ba088031c146d18770878b34dc35043b181762c7a197c32f1bda342a1cccd530d410e4e00d87aa8713380c260434b854e0b6a199c2d31ac10cbe1f081c3894e070a140c2cb05010c9e3d2823d0ef10c8625c8462812f025c0c342ed85ce0bb4252841085030944153828086170ba45d7828f06462f2a17ac56f1866131a16ecad703b22dfa101c3c10989070e17582e71b35042e0e183e30406042c27041c382d20f54270860d03850ade24f83c91661080e0b482030f320ba417383cf06d50a1625a8d54840705a417482e707aa0dac27086110387006c3dc416982d20adc193828504060a3c0e1420382d20adc196828504060b9c2d18b98856f0b9c14282e917250a160b4832106720ccc174828f174d080e0b482e905ce2ebc1908ba083870ba417381c317d20cfc5f241c3865a0c9c5f74169838605a41048bbb04060c8c1738b9684070ba45d241c385d22e9418e84f709de156c1738bbb06462e5a0b4c2e705d2070c0b482030b462ba2101cbf3065e0d1419d8be8838705a410185a303860a12101c2e705d22ba20e1c2e905ce080c190832d15c905a60b481c2850b0ba4173840084eb0b9c1768eb0844f02dc3b4420395be0ce457741c385d20b9c0e18ae315da0c7c57941c385d20b9c0e1832b066e2f9a0e1c2e905ce2fb41928bfc821716340244079893e36ba024c4b31b81006e17482e700f2012408581c30036286c509831f0239070e1748a1506460c7c1478a208037070c08582eb05da080c00d84cd09a6123200dc2e9050a0a3c00d420385d60bb426784d50919070e08582e9175e08a4190811d1789042e10182e905ce28445d08b93141e0c9c1d88b96809301e418e82e905ce09d4147804917262e545cc8331065a2b245cb810b098e1a8436b8c1b038606042f48b808387006400881c28217012417382e9172601e413a828f17320cc45648b95021604341c9410b80920b9c1748b9300f209d41478b99065a2e5c1988ac90bf609641138b3f023e042c39081811701089e011801102fa04ba085c25909de13f4173825f0b8e2e72024c07904ea0a3c18e801900920c94190832317662eec56882b71712089c058810b1bde32ac321864b168a1a8436f84c71836097c1c9422780f201241918275051e0c745d9832117760c9456882b717122f2c01180190022007c58b803305ba0c2c6558c4101362d145aa8157021e0bd435084c707261efc12c822685eb3a5433882f4861701e413a828f00920c8c1928ad1021a2eca17ac6d71836143c17c42dd870e16745e342b78032004415b404980f209d4147831d05d200640088ba3174e0cf419c8acb174a01245c182b78302070e086809a809301e41748275051e2e9c19c8ba5142a0b9c50f82eb00920fec2f18bad086a070a024c2e904ea0a3c0248ba6851f16942d38bb8850b0ccc18f8ba484eb01e413a85a5045109d617482e704ea2e4c1948b9884eb0c7c19a8ba684530ba41738ba1063e2eba0b4c16905d20b9c1148adf064e2b82114c33306422baa0b4c33b02d1089e2fd84ef09fa171c17582e705da128c20b83990236158c1a58c1c83ff09441678d7683432ccc2b74133871237a208ec29d142e) (ReplayFast.packedGroup 6 0x90622589c684530f54645420b816a02dc3b3420788ce0ada0ebce6b04fd061e618856082e702d40c7416787f20e420a8c3dd1c19026619a8d2c8073184c5f54021834a005c01081a9052e054201ac1a503462db45bf81db0b4e2f2a002c0f1001e007404c8005006a00e40b380c9161a08242f48b1682cf00d40d281a9052a068c00281a5006a082c01c81d50132005c1148b0916162c34558851104ba00b40d8864d0ca219543138ca304f62c4458e8357087e2c5418e8da48073075c01a800503aa026407881a5001e06a40d1801d052e0a540648b0916162c3401c840708062c145878b070a2634ac32686510caa19cc65182f716220c7421f4039813203c4007801d03ae03244db81a71372001401a81a9034a0a541648b0d1616068c5848b1500722c1412d816702e6061c2f68209162d05ce38687090b8638b4391403984f210346408b0f02e600e42898ab10676317465241d781e2003c00e809901922c6a01ac0f1001e007404c800505520abc06481a51616068c58481d5001e00840978b05006a075c1308b1b040e081458b8ab10a56014c0e286570cba30e431384370c662c3c2018b1483af069458581a3161207541038205162e2ac4285852b00a637fa002c099034e06a40028229137226dc3a782c9059a0b2c1204005800a0264078800f003a032408cc1a503462c2458581d71619001604c80f1034a003c00b81a304522c24585811903b6076458b8ab106b6344c2d3859b16222c3c58980051631046604c8229136e26e427c84f109fe06a43a4811904960b343a7424b84960a9c3a7424b813208a4120c74b0eb213c427f85c70b762c6a114c0f1001e00740644099816a1d6c04c82390e8d026611480b501321ca207ec2d5185102660ea80f1034a003c00b81a9034603f45b08df1013103f66d584f9034a13fc0d480fd0276173c14d40fd83120754078800f002e0264384807f132e30a416a80fc845302d405b876703aa03c400780170346069472a809d016209040ea80f1001e005c0d181a51caa027405881d703ca08a45bb424196be077c5b3822986b6344c1b3839b0b0e1b62112c5c30dc108760d58834842712dc1868dda80f312d47328afb165606242fa82cd1986184416d821d00f1083e1e18b7483e3113c26141cf889e271a0e1cafb00222caa0e0c30d0fed029e1468e0e8127025404980248023029c0218010810f0a0c67c8e8a8053013c0148086837f2edc59c80f715a903ee07d84c9032505762a18231051207320a6c5090a4e0e1c69640118022304a0a4c011041d051e0088146827300446a8412580221602075c01101d504760088c7481cf004407341198022084a085c0110291040e008812481bf004430340d5802215aa05ec0110a0100960088024815f08940814061808201a41a7831b1bca0c1202ec1eb195901260fe8354802b28c402e8049029a057403085a9023a15340008489057e120416180af017a10fc09c82970a820ed400a820b01be101413e84030232236205ec0af05860a5432980bd08060354546833514e1035606a83351d0903562018e82817b02bc16182950ca6343a057c2c3015e153405e84030082042c14a8d0f09ea06fc06a85d3049a1184050410b82ee042a0dfcc8b09e901de24984ad19de130a030c15d029a01242a6805d1462000403b820b00c2035612485d280c3047400084d71432282c5048a0d0a16178c5168cd5142a372403081be80ef0174024815d023a01dc2408c11112501de02e804902ba047400080771416265c06a8a0882d3124c597407780c601dc069805d0092057408e814d00020afc1618105195609f40b48a09141a278412d894482d3000416182bf04fa17d45048a0d13c2096c4a788db1032090472988f682bb070402e814d02d20b0c0e1806703ea33c40ae83b902ee06ba0e1c05d039e070c5188049029a07c408c8229087a343a114c00105860afc13e818313f621b44cb815913c107c600082c3057e09f40b4854d0bee17d42d485c70806146c6438001142a28244cb8a1114322894016855283c7019c0fa8cb6839f0174024814d080e29320e1c1c114620174024814d02d215340e185a9015d070e161806703ea05740bb8cc905de02f20e0c05d029a05a4118822f077105a616186c90872152409c8299187a08e44e1415d99360a640e5411d8002057408e8a3482bb00040f281df14650536024805d143a17b4506411d83ca076c51e41198002046451a8a3b04be278a08cc9f704ba09844f3410b80ca092c04f40bf83ea34ba030c53f144d017651885a900ba02fc0248061000207840f38a3280c301740248061146202fc2c98001021628e452480d58a56014c06a410b80ba01240308a310002149c08c8053038a042c32a86b31b76167c51b4119817e282a085c52701a9017602e804900c202fc000899b133214ac0ed80cd0d6619540e040d58c32033202ec04900c228c405f8593091212041da800101aa27ec5058a0900ba142c0ed8bf681ab0414670404980922882030c049144228c403082d9023101862c980d500c2100c06fc0df06860cd44cf40df8a76268a030c0af00c20d0c1b440d58912120466c83b4818b042464e40bf9462164c05f40bd9c6202f205fc1f3015a0b1469940b381aa1552055ccdb19ca1ad2024c5a51461008e10282ee803f))))) (q (q (q (ReplayFast.packedGroup 6 0xf40ea81e903c2079c2a78b8f16fa2dac0308a2b145a34cc69f8231043e09bc5e88d830afe15745e6407180a601445be8cbf16b101861848bac80970bac0258bc8807b1ad43128001173e0bac5e485090aaa14a42938bad17a200045cf803315aa00bc1758bc9075a2ce407c82c4806700f41758bc900c22df40008b9f19e20d345e88b1d0066053402bcbcd0b3e2f5a01ec03d175a01845be82eb179200045cf81d500e22dac0f28b8f069a2c7404e8bc3030233641778056813b01845be82eb179201c45b581e5171e041c5a48cf117a200f45d6852900022e7c334866b189a102c1168b59167205d40d74071807a2eb40308b7d03de00fc0008b9f069a1abc0868b1d00af2ce402d8bb6807b01845be86c9083615247208067034a00045cf82eb179214240fa834d19be327c6998b3901ca001c5e1803d169219a433a861d00e200fc5b58b2d171e30dc5ac805702a901c603381a5017e00940a082551b2d00f601e8419004a044c2224007869a07d469980e5193e152466f8b390d92106c03381a505d62f240f1843b16922d640878057000e2e3c4e1815b04aa04dc0128637007e193c5968b6a800f0d3458e80a500022e7c01982df145605ec64e8b6b01e2067c003406185d62f240388b6b007e03340ea81df171e028c5ea809d175a01a404f818100c102760008b9f00e22dac1758bc9019a379c5e680c5163a023c3358c4d03aa00fc0ef8b8f1a4a2d64295840b1786327466c810d013903160388b6b05d62f2406681df171e028c5ea80c500c103360388b6b019a03ce6f38bcc819b01c45b582eb179214ac0008b9f0a12155435a8c39011e2c740668bad03fa042458140cd80022e7c1758d01179101c61758bc90a5600045cf81db00e21ad466d408985ae2f42038cc3900020aea026ccf117a1000600082eb17910006000840d17aa0134030c5e7178501362028001809a00045c782eb05aa2f22000c2eb17920004025c529050e2eb2000c04d05d62f245a48a2b145a01845be81f3037a2b54066802b16d6012c2918d35000207b468d81bb175a01b40388b1d04360cc459c8b5902ba03cc0ac8088819b01845be80cd05d62f2402681f3037a2b540f38b49030a06c431b40cd80c22df40f9804d037a2b541758bc903ce2d2406686b50363193c0d841bd80820d840c08d2e830b0c741988bad197e1b245328b5880c301845b582eb1792076c0c2850b169206f45ea82110c9e1ad42aa41bd880601320c2c06116d601341758bc9037a2b540208205030906f61758bc903b6014c6fe82e7009906c6108840317a9061618e8181013e0bbc0348bb706522eb2030c04b0a4607ec0dd8a2b04ea06f2026c2eb17922f0c1388b8f03620bac5e4804d175a09c45c782871786018456a8b4903ce06145be80531a1a18ca0c2c2eb1792018456a81e70a1601345d68271171e0a1c5a48bc302ca0d140158cbf03e62d640c2884f1a6601441a4822f037e1ae2143c52b0a4e2df45e8807503e61b8a138c2eb04e22f22026cb491786018456a82eb17920d1402a804d171e07a433b8698809b0bac5e48b491786018456a804d03632dac0258d4905e1013602a8529060e05941a2802b0a16079c04686250c462f5c3278c4d05b206c46de8259009a34345be81f3051a0aca030cbc305d62f245a4829b16d60abc0308bad0bda2e3c5eb820505da0b6433d867f050e197c1798b5902ea331c5be81db19450bce02f841f19750bb61758bc90a5201042058b591a4a34641af8105013b2edc13e8b3880c32f0c14d8b6b05d62f24020834f00d228ac51685ed0bce2e3c5ea82050a3e0274182806101e2041408482ed0a822ce458e8b7d0cb22f42157c04105d62f2418e832d067e2eb45db8069021a0abc04e429b85d62f245e1829b01460bc62f38bd485db3794364408981122f42175c5a517ad0ba62598af085cf100c5a4821117a90b5620185e917a90b461d68b38858b0e845db42bf87422f4215dcd11173d026629381d5066a336c35a8c390a12026469d802f16d607f456a427783d22b52135c5270afd07e61c08527066a1424178855d071a19aa01bccf117a22e3c0fa81e516d600fc6f38bcd04e20d841b28b9f176e0e042f48bd51a9e349c13b826b16923a2401b82171a1230d40fc42718bda2f0a0bdc067007e07b209acb9f178607542a6831d145628b42f685e717ae2e3c5ea80a316d6076c5be82bf16720aec61b8d3f16b209c402b815702f62d24688810f0cd614c409a42bb8a9a0aea15fccdf0a920aee2d4836a857316a45eb42af840a0a6e2f68b8e853300445a4429788fe11f431f8e43187d0a561f88af0851f0ab427a41cf9b6a30cc0e74225895e10aa0a8c4a302a1017623082248003000402e427f806e0be20afc1e902bd07e62828cb0820f07e4083427d86520bca13dce651c3509e625b83fc827312dc09c4149824a052213ac0011a6107b600081ec84c30f346f28483031a062c18b8019004a0c0c624425f87de117c0e0425d88b205a2105cc2516f9032e06580f10bea003c0d381a9003a097411b80c904c2082c4db823904be0b44164426184ba08dc078800f003a03246f5425f81e2003c00e80c9000a1d3c159811884bb1dcc065c0f10bea003c0d381a9003a0b340fb82450196082c4db82c884b702d43ae424b816a3aa20bcc1790571) (ReplayFast.packedGroup 6 0x9447464075893203ac066849901ce127425a80750c261372075c09301aa037c228813115f61cda073c22901261e5c3d0845101a9037e17282e3095e1a3c04e40d585ca0b8417184af0b961a5a066c2290e7d01d622484990452024c57d813100ea1ebc6f986fb077e033203ac4af00e9033616f82e30265032e60e849b1a0d0326250861109b9031624784dd018a184424c879c818b126c24c87c480eb0b9417080748183117415b40bf893e364a05ec60d0d3500d61ba8c6f07de06340c58035027e0c5c6b64035806a008c18184108167005424640af85be0b840408346815713d400040a7827a09e2052c2fd1b6101b617d806d0b6a38646388563046618fa051c30d0fee384463583f507ee16342d9804905fe010a03ac0750d1a109a04fc5b50bfe158c70c402586ee009204ec2e505c2172c21640998ac63892049c49d08ca1fca048c4b91ad900fe01f819c811f131c3188dac811b019c045cc331bd1022624b820280eb0b8c172861a80e30f24369406f88de11b42e5842480db128c70e8c1b02361b747278cf2802701bc31a400f801e004a033c4910405018624988830985017e10e894c800b00141304011800a004202dc0050125015e00281c28033001400c4055800a0242029c0050291013e0028146809b0014060404b800a04e2024c0050249011600280ea8087001408e403f800a039a01ec0051b7d00de002810a806b00140814033800a037a017c00501a9009600280bc804700140124021835a086200ec4b509420fa463e401b97b2006c5f181d915f9006e0f381db15b9005e0d6826680271074587400f81da10741c74005800a093411f8772800b004c11e872b00260914124801b000a1d3400d8013048a00140c4800f003a032412d8022802700bc009801b034a003c00b81a316fe2db4010874f022a00d40ed8bb917960f042c7859b06b6344c3cd8c6d1af50086009801b04861d7c007801d004100be01787a2802700bc0098614805f004c01787a68063172c000402f805e006c24e803100660f8c633873080671c44007801701361e54040845b159d00c624e8711003613e4007801708ca117404d8795063602045658c8907aa1694566832915a100be233802f0062306c36e861f056e006c6f4879a806316d40d18e1f05561e2a017c467003613c427f80130b8e1df42dd82b71d221e6c05b8b1a804726e407e8118804303241b6401b8de208f43764013834e06a400982cd0035004e06586f0801b37a46d18910800f38b4466400180022e7c1758bc900260c741918335067a0ce45d68bb715aa2f0c00680070092082a006c2eb179200045cf8013067a2b5419a8bb706462eb4006804916d500360108b8f00260c740008b9f05d62f2419a8bb706462eb4030833917860cf456a800d02ee05f45ac8b49165a193432a8d29000e2df2006c021171e004c18e8001173e0bac5e48335176e0c8c5d68061067a2b5403483391786001c0868b7d1956026c5a4800d165a193432a8d2916b210ec1d186d080430bac5e48001173e004c19e8ad5066a2edc19c8bc3063a0604011401380022e7c1758bc900622b5401f8bb70026189461c8a0500ad004e01e8b8f05d600040188033007e0dbc5db8b9f15aa00bc0098bc90a1203e40af8b3916b200840298b7d034a15241178e27006e07ac5e88b6b0a4e02641c18555163a1ad4008864f165a2d22010c2eb00660004018803f06de0dcc56a803d171e2e7c5e4815f16b210ec0178013176e03e459c808d0886055c0b18b1d00420a6201ec2eb00660004018803f06de2edc5cf8ad5005e004c5e4804b00e2010c35a86b71872189c6ec8a05192a022c1bf8bcd163a00f40df404385d600040258b9f0026336c5e4403f80622b540008b9f05d62f24500803115aa004c01982eb179200045cf803f06a20e8c186831117862ce40278cbd0cb62d240ab816102222d6201fc001173e00c456a82eb17922eb402a8cc513fa19e201bc04f05a100c60098001173e0bac5e4850900622f3415c8bb7070202cc1758bc90a56149c0268b7c806300c42c58bd0806300045cf8de716d6004c1758bc90a12149c055401380262f3401b803115a900de01b8b7d03aa0bac5e48a2b145a07a40f38b8f00862daa018c013179a00dc5be803303aa0bac5e48001173e019c01f8b6b03ca2e3c09a835906ca06045d68bb70d4e2c74018805b0cd62ce4626822f198a029c02f8b58807f004c079403785d62f240f081db15aa379c5b5401383aa00cc0008b9f05d62f24284801316fa07840ed81df15aa2dac5c78135007e06041ac83650d4a2eb45db8b39070209f402d8679163a30e41108c8504fe09cc5a44013806600045cf82eb1792004c5b581e715aa04d4678836517a207e45db4013806600dc0ea8001173e0bac5e48a2b00261b8c5e8855d03da011458e808f0cd61b04135403785d62f245c7803704ed004e0ea82eb179200045cf8a2b145a004c004806d00ce01d459c8ad5175a07a45c78d35013a088410d8b1d02ba0224047409d9a6a06dc0dd826909d213ac11581cd042a0a22021c51d0446361c0dc800b001209bc13481d1045613cc10a8289039500f60008b9f05d62f24057804319ce2d22019c03315aa00045cf82eb179227f401e406185d62f2429382be807b00cc56a82eb179200045cf86790d86)) (q (ReplayFast.packedGroup 6 0x28a08cc0f90af2042208bc0f90c1e042607c8d75021225ea089c5a11771042607c8067022625d42538573095a045c4818d9f1b420eec0848d7a822f01bc462410988aa0422089c08d00cd042617d896e81ff12b46cf40f981f203fc11e893c81ff25f407cc10901f2042407f8112822b033c081c103163d044e089892a81f3081c07c4109821208f4084811383362312086c493098a30c46be410981f20424495810d11610446234806c821b043472b8968821b019c1228111055a0a3c086411180ce0914124811105b62e4415e8e4d09ea000447e85df1c5904460c480670b3e16a4088813b182e36a46b987f10331044627a810d800212b447e8e2d0bba3682085c3c31b3d042649d8067011224d2081c0b7016a2432044cde90c861a8404440f981d625f4030803901d6040c4be401d803a32e2075c0eb01f221f2075c0eb01f3040c03080f907be025c3098245002a127c03384b31b0a228c70b8563091635ec083c3f915e1040e03080ff847a24d403380b7048a033c076c613163d003e00780ec81d70184462806701d60f7c24f84b503120dd408189031c2e158c6608d7b1c4a011c07f410386ea0f7c24f84b5031215dc6608d7b1c4a031c07fc301002a010c14a80491bed03ae25a806712ea37a405b86470c5e0f5407580fd810203fa07cc3db08ca01b2075cc7f12dd018603080ea813f126c6ac406180c221f407c806100ce03f4256809f1bde37a40588e9712e9027e24986430c961a8436f8089098613144ba844908ae0eec04f896e81fb033448140f992fa018603080eb9316222c033849b03563a4c4aa40cd895a035204cc2fb08d6093a030c0eb00ce02640758067095a124c066808909861314030888908920eec03640cd8d42190c36b8c1d1842306c43b811b019a21c204cc0f907760f041e18245095a026406a890c813312b404c8e2d1c2e36842da85630892386444140998246241c1ba809902d103e61228493095a131435086d70c86367c6f48def1b8a333448640eb81d6091448940eb911a11642568da100cd027e04f85fc81ab11646d0406780ce20aa04ec2cf036609440eb406780ce1fb406a8079013903563f680d5107a091440381a1012e20da06ac067013b12b441d40678fda019c41d809d105601e625a82cd0c2201e416e80c8813b20ac122883d100e068404e8836812f127c04b409d80ce20ec24f87ed012f0f246fa406780ce0274307882a80df15d425d85f50312309c1ba83cb08122de2033c09d097a019c41b8615107a12543f6806f0986341472b882280df1a8436b8c231b8a01bc40e4067907a027425e86150fda025c35088230c861b5c72b8066813b20ac122882b100e027406a81f71079027604e880681cf09441538cfa81ab1fb40d088371c6a2042033cc1d18361f6c2da8066819737bc6668dc4813b20dc06783b0812f126c25684c3098a112422a83bb00da20ca037c5631c7620f42b28245100d019e08d811f05022072026c45f078e01b200ec04d094a0274065801d092a0b9417184ad0d0a1124037864b1b661a8406a8da708aa064439b872f023638a415680970e76019c37440d5813a0074256849505ca0b8c6d986a1098a0eec342844900de192c2b084550e7e03543dd87af0f1e0a5c60b404d813a0074256849505ca0b8c6d986a1098a0eec34284490d2a1b74037864b01ce369c075804d1bde306c2ff8e47023602c42da8563049e313c2b087ba81cf027400e84ad092a0b941718db30d42131434a86dd00de192c342874508aa01346f78c1b1c8e1cdc08d85b51c161cea04ec0e7003a125417282e31b661a842b0871b0e1e1c1c04e8d1d0e15039e00e84ad092a0b9417184590d09032e3998df3003a12b424a82e505c636cc35084c500de192c37980e70786368c3cb876106ea15dc0a8406f803a125417282e3095a11c200ec0fd0039013617282e30195007600e86ff01f212643e081030e3e06ac3c3811f020e00740d58787023e126c3e685f509321f0424782e106ea31bc3e384530f2201bc3a0868d009a190c0b9876c820f0b7c0c58a0f13be0c0c0974103803a041a07cc01d05c60b9408186930c8203e438f81078e82007425d8c170f2103e600e81ab01f1040e00e84a9095e1d043e38da70e3e06ac3c38d59023e191403e82a31c921ecc22f830d1ada052c3c840fd803a37cc3a0403588c200d207ccd590f0d00d6251803481e70c341ba83c71cbd03c61f7821306ea30fc008863e81d711343e540e78de60f043ce40df8732130a06ac3c101d503362da8280818b118472e40af9bca0dd41e585f7002a0544017845f05f60c4a04ec14b02821c1a049c493030e3082021c04315e101d62e5807480870fcc0214075854617c200ec09305ca0b8406684af0b9601d43cb80e708a2126c21287a90d1a190c399860d003a030c187869b0de61d84389824b0efd01d604e80750e76024c066809d018a02bc3a240c5893603542288736815f18445f5409d819a12bc114809315f604c406f809d091e126c3488681018a112423380790f6e1c940788703015e0eec6fa40f19aae1dea062c48f096a319c1e480c4819b01d411487bb040e08a403a80cd0f7503ae6f986fa819b024c11487a10e7e01e43e580150e3612d47328b2b0312127c755878505960dd407182b704f6045c01183fb054e) (q (ReplayFast.packedGroup 6 0x256a068c3cb0092034206ac4a302a20bec711848501aa105a043c6d70c8637bc60e85ff0162046c2b1808681bb0f840c480dc81e30f1c078825e826b12ec0c48053879637940248052826713d44918000824b116422688648093160c1ba8139009200bc1808e1280db1124226888300da2232091c1430ff50456226810882271a84120410d897a220c2358bc481c716ec2f886cd0d9e1a2c36b8e5081bb128c06e84bb027232cc2c58049060235ea06bcbbd15a605945a340c995f2302c0f08be0814b09340524019896e050400c40a5847e24b2047c11f02da023c052863a8047035c06c802300320c0c1ca40b9896217d425080e301720322071c4a10c22137a06ac11b0329031e063831901a9037e00983b481ab035411b886081ab031c43d88571aea068444040c790fe08f443340bb817638ac2b740b9873e10c2047c08f1ab102962378620806f116406f400d892a00dc05280b900160034055cec10d35003605c808b0d42190c0068979125208dc48082c1047e20a2006c08b0d421b5c32185cb0322046c0558939046a08ec00688388157306c2da8281015502e604586a10c86035404586a10c86113c255824d017235646d08919046e23e2052c037001625d40058037095a116470284c312ce25443508251054e0b2c6b48e6d130d023e08f8d6a807f013c01f408b895607c2025c07f02dd00de0458491001600dc0258109089e12b426186a10c8637a409b408b801600dc0258109092212b422784bd09861a843218e45011637a40c488211ab2205c106880c811712442568109089e130c35086431bd21f9a025c037011e0914025844f095a124426186a10c86022c1e080c68117012c122808b092212b422784c3014a1a82063c23d02450296321844f095a0e242b78e6d0ffd023e01b82450096113c256849109861a8404783c10c860d742b78808811f00dc02584ad089e0914047808b892212b4227808b0985023e24884c30d42190c06382f5011e05c4404404b8016019c08b8119022900c627a8030806f08fc1238df3095a124422c80a48017012c01b800b0336230a06acd59128d02e66ac881a806f002c0cd8036811f35643ff40178546005a01bc037011e12b424884c3098a0f0409a408f806e03bc06786a10c862da41e08415016e16a4589404b847a002a01bc23f001712b4005804b01de23c440780d510c5002e025808f00160f0401b881502661f42047c00b0782012c07787fc8017012c0778037095a044c005810d08b221a2005c037009603bc07184ad0016044c05c835310d2023c12488d6822723b46d5889681c7049440a40c790020d4c412404b849a002a01bc00b006e031c02583c1049a1f5a063c00b006e124402583bd078209340778805095a0f14261404b8016183c16684a5022630ea01bc30d00160b3430783d1006e031c22484a518761814124824d0b36012c72c8370818f002c24880370af212b4052c4c30d42190c0524037818e002c6f980ef006e37cc07783c1092212b426186a10c86048a063c3d10016183c5dc40a58ade225a01bc44907de323412f84a5059a17d40c481450296031c071837d042a00dc16482fd014a095c136840e814b129405240f188be03c2075c5fb01d504e62fb8294823303bc08c404b8b7a170402541338aca0972005c8ab001612b443d8459026603bc4148da1120104ce06e8df912b1002e00583c102662032005c00b115504de2b788028097012402541258ffa0494407400b9252124425684c50d42190c005856f11dd002e005813381ba37e4490412f8176200a092c4ad0219048e2b787fc81df091400540e38bf20dea063c5f5094a31ba01ac4b70069029e1868cd280a7122473080148017002c3f3800b1b562082005c0531d42014c005869b014e232404488c2814f002c0298dab0d36257c044895880bb129402e40a388ea3782035c12b1b11014e46e800a8077171409240278606031c1cd400b80a6009c3f383d108be0fbc0e080f1061a0c840a580e302720ad409b813b014604cc00582fd1c7e0dac5c0803b0b2e1072013c05307a2117c1f781c101e212f4013806b0c2a2ee41e088c280d715d425282d30c1217042de806a804f014c22f83ef096e0c3422081c107a20c7411b83210296074c0718139056a04dc5b780a307822e0c631802705fa19e46768b8080a7029c3f380a7096e03bc2ba84a505a6182419985c10b7a0124029831501a2048c09740ef897a0054077813d092a048c26386a10dae08dc4978c21122d04f60538eb6825f16a425b857505a6129430485c10b7a0124029831507de012c0358a17088e09e42e6813881df379430a8a2e81a30dd41e583ae80d7014c18a8049096e012c11b806b18f5029e00a81891bca03bc0688575094a0b4c0a386090b8216f40298049062a0ecc0538dab0276052415a81370806048c5c58b81070220a2068c0150312379425b84bd0c2a038c230813d1ada04bc0918c0507460342077c23701dd05261d98139014f06240534147894a16a419940ef88aa249a071cdab056a04dc5c840a387a20c3425b80a3006e038c077414183163a0209fc08d119504ee15a8137170d04e609b82b5170904de43a82a3128104d622c87ce826711643ec412f905e205c2dd8076824b0c045df412387863afa08ec09b1882018c0ce40a387a2) (ReplayFast.packedGroup 6 0x1bc013808d125102560118df31019024e0118df30fa2395c405406f80622182021c1cf00c100de42e810b110d00be25d806f012a3042013c3cb0aee01246f180271cf200540214023806e01b4017822710810016057818b058e008c002403781b222cc0178093006e2102049c0d9116600bc049803481b3036401a884100ba22aa06cc5791155035625684930f9e1f940068db5039e190c03386a1009a130c22b87e8806f124c2568036819b00d443c84550155032e057800a818b003404688628017002c0778034815700d46d088568127024c08c4025804a1f4a03bc0b71201016e31681928033129c2fa8deb06ea016c00c403b8156113c255803b0926130c350809907c2106c0368076807702ac06280cb0076033402e88ba819b02ac06280cb007622d2065c099008a03160e780ab849a37cc03688448133026411d806d1be60034420409980da37cc0068844810f2194049886880db091c01a404987960122035c00b0199010e25d804280bb055c073405b81b20262029c02f123900ee0ab8024801b055c0064035806a00ec0188087114202343f0403b810e014c0558007006a00c401d805383ee017201dc8990126229201ac05d0492021c01a805300b600c424a803b0b76308436d86dd0cca187c6d187df054206b4131403b810e014c01887ef011a12b401d88ce80b700c400388bb00b60f2c088405380ba0924043805d006207dc75e80cf006a183c03684a5059a001c6bf8b21035a1f7c0468894806b021c02e8031006a1fa409f84ad03ee00ee02981251b4100d601a824900b900d622a80070062021c035803b092a12b401a8c21018a1b7201dc08700ba00c400382cd0c1e07dc30180cf1d7a00ec59081ad01fe1f7a062c031092a199c25684c5098600ec22580ab80a603e2035c06b116d021e126805c80d71154035406d819e001c3f280b511720f441e08b2680d70a743f2405d80ba01ac018808680bb00c4036806b012a0f2c464811100b9008e1e68022812b0f2c752406d806201ac03680878fce0234461406d80622274018806b095a1f9c6d08d9f07862304109811480d700c411f88aa80bb230402980cb0226231202dc8991172068445d40518ac6378a018cdf3006201446d380cf00ce045c0814051806237cc0c480af01f207dc08440459c6a0182018c41b006100ee1e183bd0fd500d66d087ee800f0964003802e8057032c3504007847e08e4055803b000e00ac07c819b00a200943f781a108aa1fac03587e88057113401d400780a20094095803b089200ac0cd803505960ac40938e210b6a113422a80f9008a001a01ac025097a04544648e45034200d44614051807600ac11e8025089a115407c88ff01d2011604a805b01ca011410980ce807700ec015819b004a04ac24a87ef0fc21f9c0d082cb05621fac74482c300ba1a844e3805080bb1b5c6bc808680a300d407c403b853a066c0158025025600ec16582b11d12094444d403b853a2272015c02500560174028802b004a00ec158819b08aa232444e88c1034201ac46140518056009401d82b1097a0312015c0ab04b2009401d82b102120aac25e861509ea2b5c000844d02ae2f140bc817f16b62d2c0878051084600ac5d78c9f16fe14cc09081c68077009460c819b047a22f411e80251c020094128819b097a185456b8b9102561184234803b030601cc5d08baf064a224c0ee81e916fe2f2c0e485150ab500ee201813a804b009412c8237005d009601d844d004a02ac06a403b804a04e40a040258266051471e802511060f7403640258266112401281450286115443c402587de00ec2518024826738f409c81451096124c25681470986210c16586a104a20a9c099414588b205140a18147892612b426186a10c8604e412c802f113a368c11f87e6828b050c09c8e3d119103ce2c280f28287096411e802e8283125425684c3001a1a8432188490ade20fa09ec0af01f104ee67c84050505035600580d4827309640cd802e826735a4425402389460dd4011410d85960d2a06ac0d5001a216c0d0888c81ab003444440cb8c861b5c0654053896e014c1638034804b0f7462382fb0b7e0c4c01240cd801a21f204cc4b7079a3652017c0d500c203340868099005d049622680f88133093404c84ad0fc6368471681a108aa16d44578e151159043606680611166380445440e783ee0032066c0cd01ab018445340cd80c200bc420800d03ee125422c82cb116612b426180e7115102661228896805f01844554025805e0092030c0611b4e022e72b813280c337cc0304077897a0262030c4bd00ee018442f800d03ee247c2498135123604e4045406180c2003443187d10782022443484ad1b3e3ad44294061897a07dc09a80610956033440a8869089e368412288f4819b12f40fb813500c212ac06a8125048a033206ac4bd03ee04d403082450926022c35086d70c86113c2558c1d1836046c2da82811016368447640cd8fa236844294077901a2184006813b019a23bc03b806f125d01de430800d0aee042422c84bd0bf6124c03b86150ac216d4350864301aa043209dc459095a20340778da111dd00c672b803082731a841e580988163368447d40998946190c36b8c1d1bde306c6e2811b016216d42b18397090a0262021c189008502662518099082d04de27a80010b96)))) (q (q (ReplayFast.packedGroup 6 0x222011c003003a25cc2e18bc1000600744b9896f0b9612bc0448021096a1124233887900ee00041008131087e0a4c1488027128a170c5d58b8d16f60a9436a40218006230200ec003002a00644138089010e23044938d5d031221e47168eab014a23fa00cc0031be62302001c0230032025c01180190062000c01089830ade0072010c0031bde0084122805c804337cc00c401d8126242a00cc021108e000c00c88cd013e22dc011861300390066011861100321a6c45b40198046184401088470006356408f8499031e232c6f6889f016a00cc3f440038046000c00c8031116e008c02980188067359c01140198046184c00c8003116e007608688be8033008c25a80191ac6184c0114019804619040198afb02622cac25a81890d160f5c00e84d5002a0e7c1d283a3091a00641f580f908a6172c73f401d80460f5c320800300662bec098864b0dbe191403e868b0c9200dc224868300ee03e4112810d0b9612bc4a78819000210a4025829307da306c6e2853d16fe16e42ae852d003900de14280228067000c32586df00460084002888710da00cc25a80bf183637142da856300ae030414080768067008442340039d32008c3098021093a00cc0fb8005023e359401180c30006101c0fb824d00ba033c582403380461274309864500fa0084443811f0546233425a8afb1ce21372011c0330046008403780371d5600840378037023e011400681f7049200ec021804f014202dc03f8ab3157a30bc7314033849a01d2011c02100de183c0228eab049a017a010c023014e00cc126803b00be02d405680450582191c33080210492013a056c2cd158201aa019c2450065029e3098016814b08344a2409d88ce001204cc2a9013902561068086812708d44994057893e015c2028d5e80bb0174482408b9aba01da043c9570132184c341807789ea00042e5896280eb002c036c017015d01ae00b809480c3016432a805a803f13b400f405d842e02d4418405b8a5e0712028c0b500ed006602880ad00320f3c00a40518032322c00c8b2b03120e7c01ac49d18dd00961ea8c6d191100666d38135000a006475580348033009400c8051026a15e40584051804a04d40454019804a02ec25c8189003202d40284019804a12e40c4801900a301b403585f5076d00666d38051000a006403a405180a236ac00c809280a300940628087023e063c3238661011600841248050804b009401ac0c51b560292012cdab01260dfc05d8da7000a37a4323862f093202dc01280fd00b6034c0cd80950c1e00d41e880a71c6e162c6c7402583360dfc05d8da7000a37a4322807d023e025401280d301ee065c098816b053e092402e402586fe02ec6d380050492009403f80608177003405d40c59be6002c05dc19b019902e615481fe81572d5c5698159168d0136151804c80a7184434d404d895e172c22980e2802f08f412680cd048a032c1248061016a02ac062800b00a606b408f80bb031e013432281f70cca005c05c40ab819a002c0668245019602d4124806100a606b41508eaf055a02aa00bc5bb002d023672b808c818f0e742464005800a031a02fc00500bd033600288128197001447940c5800a219a05cc005127d02c60028988815f001441640ab800a2492052c005128502660028964812b00144ae4093800a25aa047c005118d0236002887e811700144bb4089800a25c2043c00512a501e6002894880eb0014447406f800a2212036c005122901ae002890e80c3001446a405d800a2382028c00511d5013e00288e4809b001449b4045800a2612021c005130100ee0028834806f00144a64035800a24c2019c005121100c60c4807915f602e4595402f81c2013a015c005119225fc6ab892e804f0a8c0474025893202dc07d402388ce12746b8400d800a0292005c0050355001e03a86cf0cc60992002c005005e001a002c023000a08ec0134005804600d40068e35004a12b4015810b006600c400580eb006a0034002802301e622da015c0330062002c0758035001a00940178005009a23dc015820e801712b401a800d004a00bc002844f1b42002a01ac033004a0224256802f0062001442a886f0216385c028886c804b00140198031004a00340118e3501a900ce256802f004e00c40028033006a017422c80b0806b21cc42a81f71b3e0f044374033804e00c4002802500ba207a013c031000a21ac0068005004638d445a400b808a2262002c005047e008a002c005006a009c00584ad08b2113422a811901f200cc02685bb0fae38b442c40338fba03c401b400b80160492002c005047a008a002c033006a1164036844d0132001443e4033804e00d4256844d00d604640848459006603343ea4027806a11340134035806a008c11d8495095a130c35086431b6a00ec01a806d10e900ee01a80230476008c01a84ad092a130c35086431b6a01b4422803b01b621f201ac023047a00c4256802f092a130c35086431b6a02ac24a84ad09861a843218db50fa900c601a802f846e008a013c03500da0462011c0230312009c0068031005e37cc02e813c805f00c4013800d0046062406e80af0211006600c802e8063009c0218022804f008c0c480271be60464065803110c9009e01180610836009c049806f010e022c011406f804607dc04580c4804f008c25d8189012a) (ReplayFast.packedGroup 6 0xfc014801680270c1c006801906c600a4044805d00820c1400f80010846026c03280128033003402e8307011200a40528c8300c633740208018801b00341838024801b0c1c044800c805700a405d800480530224056807e804b16942c78024801b00a4006804500662e9a014cba300962eca00cc0710031006e034803d0033396c059401780ba0824050401580820472009cb5116aa010c5a9400984a21b240398e668007017405680670116002400180010032008402d85cb10a1000e0048003015a022c02e80a100ce017c0448075006601da004c0a5015a022c02e80a100062b240048ad100a6022403a4009815a022c02e80a100120224566400981460eec2d28096800f265456480ad00ce022c04f8acd0012014c56880130182020c02440038116005c00a83f9000602b402e80a1014e001c4ca80cc800f001c3ea805b1099000e00b80a70116017405680050006001e00380210fe9000e056808b00ba02844ca805d002e02bc04580150036022c00b805d0056013405680a10b3e000c0148385156100ae02e8017015e022c00a80ad01220284014802b00861694568402b87f2028c4ca8acb07562ad400dc047003500a6056808b00ba028400b80911599006e1fc80a3091a059c05440178112028c035400d95a2010c565400b8b9621f2004c07d0076015c56540038006022456980451769000e5d480890006002403c8af48013000c02b8bb48007288c0018009002e002c04780a5013e0dd400d80bd001a31bc2c680de8037027c0368e7a8017000c0058017953229b428b8054801702245cd80a50012000c511800b006a288c00b80a3180e123402783f91815002e621800900060ea41d3800b0d92005c603801b009e302c201840517ba2cf46068be3181e2d3c0158c150421002e23b80090006019c005800d811a301a005c0a50b4a024a004c00314462b9c57e89a90a2e002c18280a3001218d46378067073a02da005c9a914460dd406683f90072004c03740039446000c57389a900162be40188af5001a2c04052839d0811003600585e715f1002e005843b001a1014055809c801b002c21789a914460332005c9a90a9a288c03686c915ba26a45118c43080a2b6400d8abb0146100c1fc80a507562c042468ab704220e9c326806115fd000e5118033000600340038029005a1b2401b8c43080a028c20183f9001601ec5a6400b814a0e74005407b80662f7c5b18c09042203d4326403794460252016c00d08761014055402980060034019803718062a4451180a5073a0ffc06b400d806600dc2a680c5001a300c05886c901922f841d1809f1676310c5ed828b0cae1974327802d0c4e01ec0148217019e2ca2058c037006603146018a91144602c405183ef018d03160198a23013a025604a8a8900d9025604880c480071534001803317e202445fd403d80d200f2036c3f90199002e005848d00da0252013c023004e205a03fc0a3016d002e03f800a810f021c005406f80de002a01cc0390015027604e800a806b00d400540cd85d2002a012c025001502fe05f800a819735d400540c597d6002a061cc73001503066fb800a817b361400540bb829e002a05bcb31001502d663f800a816704a400540b18962002a057c4cd001502b6233800a814b12cc00540a3893a002a04fc3c90015025e26f800a812b1374005409389b2002a048c4d70015023e24f800a811b013c605403d8016005415b803d025201c40808cd71bed01c6005849f166e0404038403d801600f40828070807b002c2598069007a041a045c465001502261ea800a80db002c232801480d7054c005406788ba002a00bc635001233da005c01700d6002c047404d803a20a2013c067009a392c3f3400b803a023402e806d001636ac08484af08a6172c5ae8026810f1274232840507f2100c129408589ea006400040838866338a040c0cf001d01fe26a80b280fb2b240228b9280f3015c569407780ae2e6202ec23f1be60934455400d836a0032001c00317ea00dc5fc400380ba000c605404b80962b3203ac075159900fe01f8077173200ec5d3407780a6010c5c9403f97462e5401f8bb2805f04b40174075976601745ca406f9bee16346c2403989622b1200ec01d049a0c64036401d802e00e4122824d019e08f400e80ed002d019e259806c80bf007c67a40038676000a02ec33d0005016e041800280b30efc0014057866e000a029c3350005013e1a0800280970cc400140458656000a021c329000500fe191800280770c7c0014037868a000a019c343000500c619f80028057016402d4023805620ba010c0810005007605a80b711e1002e00b800b00f100662e58066800f0214001c00301120f54001808909c6000c00e89450112001c05e8972800f000c01088ff0112006400e8945000e16d424e88270342385c00a896d0ac623041ef848b096a249c0438123006212341bc80330736101401140339ba60e2a018c3f90145008e7458ccf060600fa010c003003a251400a88c103120254493401d8006022400e844908ce117443c896f095e172c013813115f6230200ec003003a25cc044849d1b3100762dd80078042001c001808908ba062400e89730bea127425a83ef091a021c0a58df907520242003c00312de0084018887908a6008c4a2811f0546001a018c0030116)) (q (ReplayFast.packedGroup 3 0x3e405a800d002e008400e801f0b96000400988b51a2a10fc00c8ba300b2251a009c0a500ba022403380b5001a007400180990012001c067801315623244588401f814a030c03381368013029400182a9011202d40618067001a021c0048018800f003400c80290036001a00cc0a51426034200bc0a500ba005c04480c300ce021200bc0170006092402e87e6802f029402e80cb000609246d58201026203e43658017011200a43ea802708a60aa424d80b5001a089434686d70bfa16d4017880c802f032c00182490045004e02e8051025e0132001c0a50112000c061400d80ba003400e8108801b0c1c009800d0112) (q (ReplayFast.packedGroup 2 0x19c00480b9012e008400389790b3e0202007c05d014a0074065801700260224014800f1686030c05a8067004201640068ab912f223245a080150035003e00980a5003a032c00b80890146030c05a8067080a025c0108007119225e42cf8d150d9600440074013814a0224061805d014a022475580cb00ce) (ReplayFast.packedGroup 1 0x29400e80290006001401580bf00ce003400580190002211421f8d148007029402e80890196007400b801f0006004c007811b023e252c05180c3016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19836 : (runProg 6 (evenMask 217) (s19836,get4 s19836 0) p19836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h31 h60 h63 h64 h80 h88 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s19836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4801 u27 27),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z6260,Z1029,Z1029⟩,⟨(R u106 Z2174 106),(R Z7781 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z3183 u30 30) u61 61)⟩,⟨⟨Z159,(R Z5010 u32 32),Z159,Z159⟩,⟨Z1356,Z6596,Z1356,Z1356⟩,(R u109 Z2320 109),Z3656⟩,⟨⟨Z380,(R Z5455 u32 32),Z380,Z380⟩,⟨(R u106 Z1755 106),Z6875,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2521 113),Z4032⟩,⟨⟨Z611,Z5756,Z611,Z611⟩,⟨Z1936,(R (R Z7434 u16 16) u80 80),Z1936,Z1936⟩,(R u120 (R u103 Z2816 103) 120),(R Z4428 u32 32)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4838 u27 27) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1133 88),(R (R Z6328 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2199,Z3341⟩,⟨⟨Z192,(R Z5213 u15 15),Z192,Z192⟩,⟨(R u60 Z1428 60),(R Z6672 u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2358 109),Z3759⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5521 u23 23) u27 27) u32 32),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1820,(R Z6958 u64 64),Z1820,Z1820⟩,(R u113 Z2557 113),Z4104⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5996,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2009 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u120 (R u88 Z2882 88) 120),(R Z4531 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4923 u15 15) u23 23),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1238 88),Z6416,(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2236,Z3451⟩,⟨⟨Z283,(R (R Z5258 u15 15) u32 32),Z283,Z283⟩,⟨(R u93 Z1493 93),Z6770,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2457 u16 16),Z3818⟩,⟨⟨Z548,(R (R Z5587 u27 27) u32 32),Z548,Z548⟩,⟨Z1836,(R (R Z7193 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2613 113),(R Z4235 u15 15)⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z6068,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2045,(R (R Z7471 u16 16) u80 80),Z2045,Z2045⟩,(R u106 Z2989 106),Z4603⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4968 u23 23) u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R Z6532 u64 64),Z1327,Z1327⟩,(R u106 Z2272 106),Z3531⟩,⟨⟨Z340,(R Z5358 u27 27),Z340,Z340⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6840,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2486 u80 80),Z3880⟩,⟨⟨Z574,(R Z5663 u27 27),Z574,Z574⟩,⟨Z1859,(R (R Z7400 u16 16) u80 80),Z1859,Z1859⟩,Z2731,(R Z4327 u32 32)⟩,⟨⟨Z999,(R (R Z6176 u16 16) u80 80),Z999,Z999⟩,⟨(R u120 Z2072 120),Z7613,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u60 Z3060 60),(R Z4769 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),(R (R Z6296 u16 16) u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u106 Z2179 106),Z7809,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3209⟩,⟨⟨Z163,Z5023,Z163,Z163⟩,⟨Z1388,Z6612,Z1388,Z1388⟩,(R u109 Z2325 109),Z3691⟩,⟨⟨(R u88 Z391 88),Z5468,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1788 u39 39),(R (R Z6932 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2525 49),Z4062⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5809,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1946,(R (R Z7438 u16 16) u80 80),Z1946,Z1946⟩,(R u120 Z2868 120),Z4452⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4850 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R (R Z6340 u16 16) u80 80),Z1146,Z1146⟩,Z2212,Z3359⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5223 u15 15) u23 23) u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1441,Z6692,Z1441,Z1441⟩,Z2382,Z3764⟩,⟨⟨(R u106 Z500 106),(R (R Z5533 u23 23) u32 32),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1824,Z7017,Z1824,Z1824⟩,(R u49 Z2578 49),(R Z4194 u15 15)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2016 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u120 (R u88 Z2886 88) 120),(R Z4547 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4928 u15 15),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6436,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,Z2242,Z3456⟩,⟨⟨(R Z294 u78 78),(R (R Z5266 u15 15) u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u93 Z1499 93) u95 95),(R (R Z6783 u16 16) u80 80),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,(R (R Z2461 u16 16) u64 64),Z3830⟩,⟨⟨Z556,(R Z5603 u32 32),Z556,Z556⟩,⟨Z1845,(R (R Z7200 u16 16) u80 80),Z1845,Z1845⟩,(R u113 Z2617 113),(R Z4258 u23 23)⟩,⟨⟨Z980,Z6080,Z980,Z980⟩,⟨(R u103 Z2058 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2999,Z4676⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4977 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,Z6544,Z1335,Z1335⟩,(R u106 Z2283 106),Z3620⟩,⟨⟨(R u103 Z344 103),Z5384,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2506 113),(R Z3983 u15 15)⟩,⟨⟨Z585,(R Z5693 u27 27),Z585,Z585⟩,⟨Z1864,(R (R Z7406 u16 16) u80 80),Z1864,Z1864⟩,(R Z2757 u56 56),Z4336⟩,⟨⟨Z1009,Z6196,Z1009,Z1009⟩,⟨(R u120 Z2076 120),Z7735,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u60 Z3067 60),(R Z4774 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4820 u23 23),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u106 Z2184 106),Z3306⟩,⟨⟨Z167,(R (R Z5196 u15 15) u27 27),Z167,Z167⟩,⟨Z1396,Z6636,Z1396,Z1396⟩,(R u45 Z2331 45),Z3721⟩,⟨⟨(R u65 Z434 65),Z5479,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u103 Z1798 103),(R (R Z6937 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2531 49),(R Z4078 u32 32)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z5964,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1968,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1968,Z1968⟩,(R u120 Z2874 120),(R Z4495 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1181 88),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2219,Z3399⟩,⟨⟨Z247,(R (R Z5229 u15 15) u23 23),Z247,Z247⟩,⟨Z1451,(R (R Z6716 u16 16) u80 80),Z1451,Z1451⟩,(R u109 Z2409 109),Z3774⟩,⟨⟨Z512,(R Z5546 u23 23),Z512,Z512⟩,⟨Z1828,(R (R Z7073 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2589 49),(R (R Z4210 u15 15) u32 32)⟩,⟨⟨Z907,(R Z6028 u64 64),Z907,Z907⟩,⟨(R u103 Z2025 103),(R (R Z7461 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2933 113),Z4568⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4946,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z6496,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2250 60),Z3495⟩,⟨⟨(R Z299 u78 78),Z5317,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2472,Z3861⟩,⟨⟨Z562,Z5619,Z562,Z562⟩,⟨Z1849,(R (R Z7298 u16 16) u80 80),Z1849,Z1849⟩,(R u60 Z2642 60),Z4276⟩,⟨⟨Z986,(R Z6098 u64 64),Z986,Z986⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z7484 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R (R Z3047 u124 124) u127 127),(R Z4737 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4985,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1346,Z6564,Z1346,Z1346⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3637⟩,⟨⟨Z353,(R Z5422 u23 23),Z353,Z353⟩,⟨(R Z1733 u42 42),(R Z6855 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 Z2510 113),(R Z4006 u32 32)⟩,⟨⟨(R Z591 u16 16),(R Z5712 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1869,(R (R Z7414 u16 16) u80 80),Z1869,Z1869⟩,(R u120 Z2773 120),Z4364⟩,⟨⟨Z1019,Z6212,Z1019,Z1019⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7743,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 Z3075 60) u64 64),Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R Z6320 u16 16) u80 80),(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,(R u106 Z2188 106),Z3318⟩,⟨⟨Z188,(R Z5209 u15 15),Z188,Z188⟩,⟨(R Z1409 u95 95),Z6656,(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u45 (R u14 Z2338 14) 45),Z3739⟩,⟨⟨Z455,(R Z5512 u23 23),Z455,Z455⟩,⟨(R u103 Z1810 103),(R (R Z6941 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2552 113),Z4088⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5976,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1975,(R (R Z7447 u16 16) u80 80),Z1975,Z1975⟩,(R u120 Z2878 120),(R Z4516 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6388,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z2223,Z3427⟩,⟨⟨Z263,(R Z5238 u15 15),Z263,Z263⟩,⟨(R Z1464 u124 124),(R (R Z6749 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2421 109),Z3800⟩,⟨⟨Z542,(R Z5557 u23 23),Z542,Z542⟩,⟨Z1832,(R (R Z7080 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2603 113),(R Z4216 u15 15)⟩,⟨⟨Z931,(R (R Z6044 u16 16) u80 80),Z931,Z931⟩,⟨(R u103 Z2029 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z2957 60),Z4584⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4956,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z6512,Z1307,Z1307⟩,(R u60 Z2261 60),Z3501⟩,⟨⟨(R u103 Z333 103),(R Z5340 u27 27),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1650 88),Z6801,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2482,Z3875⟩,⟨⟨Z567,(R (R Z5654 u27 27) u32 32),Z567,Z567⟩,⟨Z1853,(R (R Z7305 u16 16) u80 80),Z1853,Z1853⟩,(R u120 Z2673 120),Z4306⟩,⟨⟨Z992,Z6152,Z992,Z992⟩,⟨(R u120 (R u103 Z2066 103) 120),Z7496,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R Z3051 u127 127),Z4742⟩⟩,⟨⟨⟨Z146,(R Z5002 u32 32),Z146,Z146⟩,⟨Z1352,Z6580,Z1352,Z1352⟩,(R u109 Z2316 109),Z3644⟩,⟨⟨Z366,Z5434,Z366,Z366⟩,⟨(R Z1737 u42 42),Z6864,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2514 113),Z4016⟩,⟨⟨Z601,(R Z5723 u32 32),Z601,Z601⟩,⟨(R u109 Z1906 109),(R (R Z7418 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2780,(R Z4404 u23 23)⟩,⟨⟨Z1023,Z6228,Z1023,Z1023⟩,⟨(R u106 Z2164 106),Z7754,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u109 (R u93 Z3151 93) 109),Z4790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4802 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,Z6264,Z1031,Z1031⟩,⟨(R u106 Z2176 106),Z7798,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3206⟩,⟨⟨Z160,Z5015,Z160,Z160⟩,⟨Z1357,(R Z6600 u64 64),Z1357,Z1357⟩,(R u109 Z2321 109),Z3675⟩,⟨⟨(R u88 Z382 88),(R Z5458 u32 32),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u106 Z1756 106),(R (R Z6886 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2522,Z4043⟩,⟨⟨(R Z612 u80 80),Z5759,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1937,(R (R Z7435 u16 16) u80 80),Z1937,Z1937⟩,(R u120 (R u103 Z2819 103) 120),Z4436⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4843 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1134 88),(R (R Z6330 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2209,Z3351⟩,⟨⟨Z193,(R Z5216 u15 15),Z193,Z193⟩,⟨(R u60 Z1429 60),Z6676,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 (R u106 Z2360 106) 109),Z3760⟩,⟨⟨Z488,(R (R Z5526 u23 23) u27 27),Z488,Z488⟩,⟨Z1821,Z6998,Z1821,Z1821⟩,(R u113 Z2558 113),Z4114⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6000,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2010 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u120 Z2883 120),(R Z4534 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4925 u15 15) u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6424,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,Z2237,Z3452⟩,⟨⟨Z285,(R (R Z5259 u15 15) u32 32),Z285,Z285⟩,⟨(R u93 Z1495 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2458 u16 16) u64 64),Z3820⟩,⟨⟨Z550,(R Z5593 u27 27),Z550,Z550⟩,⟨Z1837,(R (R Z7194 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2614 113),(R Z4236 u15 15)⟩,⟨⟨(R Z959 u23 23),Z6070,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2048,(R (R Z7472 u16 16) u80 80),Z2048,Z2048⟩,(R u106 Z2991 106),Z4604⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4970 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1329 u25 25) u30 30),Z6536,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,Z2277,Z3564⟩,⟨⟨(R u103 Z341 103),Z5373,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6841,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2487 u80 80),Z3881⟩,⟨⟨Z579,(R Z5666 u27 27),Z579,Z579⟩,⟨Z1860,(R (R Z7403 u16 16) u80 80),Z1860,Z1860⟩,Z2734,(R Z4328 u32 32)⟩,⟨⟨Z1003,Z6180,Z1003,Z1003⟩,⟨(R u120 Z2073 120),Z7618,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 Z3061 60),(R (R Z4770 u15 15) u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4814 u23 23) u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,(R (R Z6300 u16 16) u80 80),Z1039,Z1039⟩,⟨(R u106 Z2180 106),Z7818,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z164,Z5042,Z164,Z164⟩,⟨Z1389,Z6620,Z1389,Z1389⟩,(R u109 Z2326 109),Z3716⟩,⟨⟨Z392,Z5471,Z392,Z392⟩,⟨Z1789,(R (R Z6933 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2526 49),(R Z4067 u23 23)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5855,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1957,(R (R Z7439 u16 16) u80 80),Z1957,Z1957⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4470 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4853 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1175 88),(R (R Z6342 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2214,Z3385⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5224 u15 15) u23 23) u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1442,Z6704,Z1442,Z1442⟩,(R u45 Z2383 45),Z3765⟩,⟨⟨(R u106 Z501 106),(R (R Z5536 u23 23) u32 32),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1825,(R (R Z7053 u16 16) u80 80),Z1825,Z1825⟩,(R u49 Z2579 49),(R (R Z4198 u15 15) u23 23)⟩,⟨⟨Z883,Z6016,Z883,Z883⟩,⟨(R u103 Z2021 103),(R (R Z7458 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u120 Z2887 120),(R Z4548 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4935 u15 15),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z6440,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,Z2247,Z3458⟩,⟨⟨(R Z295 u78 78),(R Z5268 u15 15),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1527 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2466,Z3854⟩,⟨⟨Z557,(R Z5606 u32 32),Z557,Z557⟩,⟨Z1846,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1846,Z1846⟩,Z2626,Z4262⟩,⟨⟨Z983,Z6084,Z983,Z983⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u63 (R u60 Z3005 60) 63),Z4687⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4980 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,Z6548,Z1342,Z1342⟩,(R Z2293 u124 124),Z3632⟩,⟨⟨(R u103 Z345 103),Z5385,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6848,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2507 113),Z3992⟩,⟨⟨(R Z586 u16 16),(R Z5700 u27 27),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1865,(R (R Z7409 u16 16) u80 80),Z1865,Z1865⟩,(R u120 Z2763 120),Z4350⟩,⟨⟨(R u88 Z1016 88),Z6200,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2083,(R Z7740 u64 64),Z2083,Z2083⟩,(R u60 Z3068 60),(R Z4775 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4821 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u106 Z2185 106),(R u120 Z3310 120)⟩,⟨⟨Z176,(R Z5198 u15 15),Z176,Z176⟩,⟨Z1406,Z6644,Z1406,Z1406⟩,(R u45 Z2332 45),Z3733⟩,⟨⟨(R u65 Z441 65),Z5497,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1799,(R (R Z6938 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2532 49),(R Z4079 u32 32)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z5968,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1971,(R (R Z7444 u16 16) u80 80),Z1971,Z1971⟩,(R u120 (R u88 Z2875 88) 120),(R Z4496 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z6352,Z1193,Z1193⟩,Z2220,Z3417⟩,⟨⟨(R u14 Z249 14),(R (R Z5233 u15 15) u23 23),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1461 u124 124),(R Z6730 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 (R u103 Z2410 103) 109),Z3793⟩,⟨⟨Z521,(R Z5549 u23 23),Z521,Z521⟩,⟨Z1829,(R (R Z7074 u16 16) u80 80),Z1829,Z1829⟩,(R u49 Z2590 49),(R (R Z4211 u15 15) u32 32)⟩,⟨⟨Z920,Z6032,Z920,Z920⟩,⟨(R u103 Z2026 103),(R (R Z7462 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u113 Z2934 113),Z4571⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4952 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z6500,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2252 60),Z3496⟩,⟨⟨Z300,Z5318,Z300,Z300⟩,⟨(R u93 Z1535 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2473,Z3866⟩,⟨⟨Z563,Z5620,Z563,Z563⟩,⟨Z1850,(R (R Z7299 u16 16) u80 80),Z1850,Z1850⟩,(R u60 Z2648 60),Z4280⟩,⟨⟨Z988,(R Z6100 u64 64),Z988,Z988⟩,⟨(R u103 Z2063 103),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R Z3048 u124 124) u127 127),Z4738⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4989,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,(R Z6568 u64 64),Z1347,Z1347⟩,(R u109 Z2313 109),Z3639⟩,⟨⟨Z354,(R Z5426 u23 23),Z354,Z354⟩,⟨(R Z1734 u42 42),Z6856,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2511 113),(R Z4007 u32 32)⟩,⟨⟨Z593,(R Z5715 u32 32),Z593,Z593⟩,⟨Z1870,(R (R Z7415 u16 16) u80 80),Z1870,Z1870⟩,(R u120 Z2774 120),(R (R Z4378 u23 23) u32 32)⟩,⟨⟨(R u88 Z1020 88),Z6216,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7748,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3078 60) u64 64),(R Z4787 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1122 88),(R (R Z6322 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2189,Z3321⟩,⟨⟨Z189,(R (R Z5210 u15 15) u27 27),Z189,Z189⟩,⟨(R Z1412 u95 95),Z6660,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u45 (R u14 Z2339 14) 45),Z3741⟩,⟨⟨Z459,(R Z5515 u23 23),Z459,Z459⟩,⟨Z1815,(R (R Z6943 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2553 113),Z4099⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z5980,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1976,(R (R Z7448 u16 16) u80 80),Z1976,Z1976⟩,(R u120 (R u88 Z2879 88) 120),(R Z4518 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4889,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1235 88),Z6392,(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2224,Z3432⟩,⟨⟨(R u14 Z267 14),(R Z5245 u15 15),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1465 u124 124),Z6759,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 (R u103 Z2423 103) 109),Z3810⟩,⟨⟨Z544,(R Z5572 u23 23),Z544,Z544⟩,⟨Z1833,Z7153,Z1833,Z1833⟩,(R u113 Z2604 113),(R Z4219 u15 15)⟩,⟨⟨Z932,Z6052,Z932,Z932⟩,⟨Z2030,(R (R Z7468 u16 16) u80 80),Z2030,Z2030⟩,(R u60 Z2959 60),Z4599⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4960,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z6516,Z1321,Z1321⟩,(R u60 Z2262 60),Z3503⟩,⟨⟨Z334,Z5342,Z334,Z334⟩,⟨(R (R Z1655 u80 80) u95 95),Z6809,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,(R Z2483 u80 80),Z3876⟩,⟨⟨Z568,(R (R Z5657 u27 27) u32 32),Z568,Z568⟩,⟨Z1854,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1854,Z1854⟩,(R Z2678 u124 124),(R Z4314 u23 23)⟩,⟨⟨Z993,Z6160,Z993,Z993⟩,⟨Z2067,Z7547,Z2067,Z2067⟩,(R u60 Z3054 60),Z4745⟩⟩,⟨⟨⟨Z147,(R Z5003 u32 32),Z147,Z147⟩,⟨Z1353,Z6584,Z1353,Z1353⟩,(R u109 Z2317 109),Z3647⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5441,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u106 Z1749 106),(R Z6868 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2516 113),Z4027⟩,⟨⟨Z605,(R Z5738 u32 32),Z605,Z605⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2785,(R Z4415 u23 23)⟩,⟨⟨(R u88 Z1026 88),(R (R Z6236 u16 16) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 Z2165 106),(R Z7762 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3158,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1032 88),Z6272,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u106 Z2177 106),(R Z7802 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3207⟩,⟨⟨Z161,Z5016,Z161,Z161⟩,⟨Z1358,Z6604,Z1358,Z1358⟩,(R u109 Z2322 109),Z3689⟩,⟨⟨(R u88 Z385 88),Z5464,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1761,(R (R Z6902 u16 16) u80 80),Z1761,Z1761⟩,(R u49 Z2523 49),Z4044⟩,⟨⟨(R Z613 u80 80),Z5781,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1940,(R (R Z7436 u16 16) u80 80),Z1940,Z1940⟩,(R u120 (R u103 Z2823 103) 120),Z4447⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4847 u27 27),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1137 88),(R (R Z6332 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2210,Z3352⟩,⟨⟨(R u1 Z195 1),(R Z5220 u15 15),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 Z1433 60),Z6680,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 (R u106 Z2361 106) 109),Z3762⟩,⟨⟨(R u106 Z489 106),(R (R Z5527 u23 23) u27 27),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1822,(R Z7000 u64 64),Z1822,Z1822⟩,Z2575,Z4115⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6004,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2013 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u120 (R u88 Z2884 88) 120),(R Z4536 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4926 u15 15) u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6428,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2238,Z3454⟩,⟨⟨Z286,(R (R Z5262 u15 15) u32 32),Z286,Z286⟩,⟨(R u93 Z1497 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2459 u16 16) u64 64),Z3823⟩,⟨⟨Z551,(R Z5598 u32 32),Z551,Z551⟩,⟨Z1838,(R (R Z7196 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2615 113),(R Z4247 u15 15)⟩,⟨⟨(R Z960 u27 27),Z6074,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u106 Z2992 106),Z4615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4973 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1330 u25 25) u30 30),Z6538,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,(R u106 Z2279 106),Z3566⟩,⟨⟨(R u103 Z342 103),Z5377,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6842,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2490 49),Z3882⟩,⟨⟨Z580,(R Z5667 u27 27),Z580,Z580⟩,⟨Z1862,(R (R Z7404 u16 16) u80 80),Z1862,Z1862⟩,Z2754,Z4332⟩,⟨⟨Z1004,Z6184,Z1004,Z1004⟩,⟨Z2074,Z7733,Z2074,Z2074⟩,(R u60 Z3062 60),(R Z4771 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4815 u23 23) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z2182 106),Z7833,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u120 Z3304 120)⟩,⟨⟨Z165,Z5045,Z165,Z165⟩,⟨Z1394,Z6624,Z1394,Z1394⟩,(R u109 Z2328 109),Z3718⟩,⟨⟨(R u88 Z398 88),Z5475,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u103 Z1796 103),(R (R Z6935 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2528 49),Z4070⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5956,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1962,(R (R Z7441 u16 16) u80 80),Z1962,Z1962⟩,(R u120 Z2871 120),(R (R Z4472 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4854 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1177 88),(R (R Z6344 u16 16) u80 80),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2215,Z3393⟩,⟨⟨(R u65 Z233 65),(R (R Z5225 u15 15) u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1445,(R Z6708 u64 64),Z1445,Z1445⟩,(R u63 (R u45 Z2385 45) 63),Z3767⟩,⟨⟨(R u106 Z505 106),(R (R Z5537 u23 23) u32 32),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1826,(R (R Z7069 u16 16) u80 80),Z1826,Z1826⟩,(R u49 Z2587 49),(R (R Z4200 u15 15) u23 23)⟩,⟨⟨Z894,Z6020,Z894,Z894⟩,⟨(R u103 Z2022 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2895 49),Z4556⟩⟩,⟨⟨⟨Z88,(R Z4941 u32 32),Z88,Z88⟩,⟨(R u120 (R u88 Z1247 88) 120),Z6444,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,(R u60 Z2248 60),Z3488⟩,⟨⟨Z296,(R Z5275 u15 15),Z296,Z296⟩,⟨(R u93 Z1530 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2467,Z3858⟩,⟨⟨Z560,Z5612,Z560,Z560⟩,⟨Z1847,Z7267,Z1847,Z1847⟩,Z2628,(R Z4266 u27 27)⟩,⟨⟨Z984,Z6092,Z984,Z984⟩,⟨(R u103 Z2060 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3045,Z4703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4981,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z6552,Z1343,Z1343⟩,(R u45 Z2297 45),Z3633⟩,⟨⟨(R u103 Z346 103),(R (R Z5419 u23 23) u27 27),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2508 113),(R Z3994 u23 23)⟩,⟨⟨(R Z588 u16 16),(R Z5708 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1866,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1866,Z1866⟩,(R u120 Z2764 120),Z4351⟩,⟨⟨Z1017,Z6204,Z1017,Z1017⟩,⟨(R u45 Z2095 45),Z7741,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u60 Z3072 60),(R Z4778 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4824 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,(R (R Z6316 u16 16) u80 80),Z1091,Z1091⟩,(R u106 Z2186 106),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z182,(R Z5199 u15 15),Z182,Z182⟩,⟨(R Z1407 u95 95),Z6648,(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u45 (R u14 Z2333 14) 45),Z3735⟩,⟨⟨(R u65 Z446 65),Z5501,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u103 Z1808 103),(R (R Z6939 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2550 113),(R Z4080 u32 32)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z5970 u16 16) u80 80),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1972,(R (R Z7445 u16 16) u80 80),Z1972,Z1972⟩,(R u120 (R u88 Z2876 88) 120),(R Z4514 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1229 88),Z6360,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2221,Z3422⟩,⟨⟨(R u14 Z261 14),(R (R Z5236 u15 15) u32 32),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1462 u124 124),(R (R Z6733 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2412 109),Z3794⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R Z5553 u23 23),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,⟨Z1830,(R (R Z7075 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2591 49),(R (R Z4212 u15 15) u32 32)⟩,⟨⟨Z923,Z6036,Z923,Z923⟩,⟨(R u103 Z2027 103),(R (R Z7463 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2946,Z4572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4953,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),Z6504,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2259 60),Z3498⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z5335 u23 23),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨(R u88 Z1643 88),(R (R Z6791 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2475,Z3868⟩,⟨⟨Z564,Z5638,Z564,Z564⟩,⟨Z1851,(R (R Z7301 u16 16) u80 80),Z1851,Z1851⟩,(R Z2651 u56 56),Z4292⟩,⟨⟨Z989,Z6120,Z989,Z989⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z7486 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R Z3049 u124 124),(R Z4740 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4991 u27 27) u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z6572,Z1348,Z1348⟩,(R u109 Z2314 109),Z3641⟩,⟨⟨Z357,(R Z5429 u23 23),Z357,Z357⟩,⟨Z1735,Z6858,Z1735,Z1735⟩,(R u113 Z2512 113),(R Z4008 u32 32)⟩,⟨⟨Z599,(R Z5719 u32 32),Z599,Z599⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u120 Z2775 120),(R Z4384 u23 23)⟩,⟨⟨(R u88 Z1021 88),Z6220,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z2121 109),Z7749,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4788 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1125 88),(R (R Z6324 u16 16) u80 80),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2197,Z3328⟩,⟨⟨Z190,(R (R Z5211 u15 15) u32 32),Z190,Z190⟩,⟨Z1413,Z6664,Z1413,Z1413⟩,(R u109 (R u106 Z2356 106) 109),Z3756⟩,⟨⟨(R u14 Z460 14),(R Z5516 u23 23),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1818,(R (R Z6944 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2555 113),Z4100⟩,⟨⟨(R Z776 u95 95),Z5988,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u103 Z2004 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 Z2880 120),(R Z4519 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4892,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6408,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z2225,Z3433⟩,⟨⟨Z276,(R (R (R Z5247 u15 15) u27 27) u32 32),Z276,Z276⟩,⟨(R u93 Z1485 93),(R Z6763 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2435,Z3813⟩,⟨⟨Z545,(R Z5575 u23 23),Z545,Z545⟩,⟨Z1834,Z7158,Z1834,Z1834⟩,(R u113 Z2605 113),(R Z4220 u15 15)⟩,⟨⟨Z933,Z6060,Z933,Z933⟩,⟨Z2041,(R (R Z7469 u16 16) u80 80),Z2041,Z2041⟩,(R u106 Z2978 106),Z4600⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4964,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z6524,Z1322,Z1322⟩,(R u106 Z2269 106),Z3505⟩,⟨⟨(R u103 Z335 103),(R Z5354 u27 27),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1659,Z6813,Z1659,Z1659⟩,(R Z2484 u80 80),Z3878⟩,⟨⟨Z569,(R (R Z5658 u27 27) u32 32),Z569,Z569⟩,⟨Z1856,Z7323,Z1856,Z1856⟩,(R u49 Z2682 49),(R Z4322 u27 27)⟩,⟨⟨Z997,(R Z6168 u64 64),Z997,Z997⟩,⟨(R u120 Z2068 120),Z7552,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3055 60),Z4749⟩⟩,⟨⟨⟨Z148,(R Z5006 u32 32),Z148,Z148⟩,⟨Z1354,Z6588,Z1354,Z1354⟩,(R u109 Z2318 109),Z3649⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5448 u27 27),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u106 Z1753 106),Z6869,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2518 113),Z4028⟩,⟨⟨Z606,(R Z5741 u32 32),Z606,Z606⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2787,(R Z4426 u32 32)⟩,⟨⟨(R u88 Z1027 88),Z6244,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u106 Z2170 106),Z7769,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z4799 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4807,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1033 88),Z6288,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u106 Z2178 106),Z7803,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3208⟩,⟨⟨Z162,Z5019,Z162,Z162⟩,⟨Z1359,Z6608,Z1359,Z1359⟩,(R u109 Z2323 109),Z3690⟩,⟨⟨Z386,Z5467,Z386,Z386⟩,⟨Z1765,Z6907,Z1765,Z1765⟩,(R u49 Z2524 49),(R Z4055 u15 15)⟩,⟨⟨(R Z617 u80 80),Z5805,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1943,(R (R Z7437 u16 16) u80 80),Z1943,Z1943⟩,(R u120 Z2867 120),Z4451⟩⟩,⟨⟨⟨Z35,(R Z4849 u32 32),Z35,Z35⟩,⟨Z1140,(R (R Z6336 u16 16) u80 80),Z1140,Z1140⟩,Z2211,Z3357⟩,⟨⟨(R u65 Z221 65),(R (R Z5222 u15 15) u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1440,(R Z6688 u64 64),Z1440,Z1440⟩,(R u109 Z2363 109),Z3763⟩,⟨⟨(R u106 Z495 106),(R (R Z5532 u23 23) u32 32),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1823,(R Z7015 u64 64),Z1823,Z1823⟩,(R u49 Z2576 49),Z4116⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6008,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2015 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u120 (R u88 Z2885 88) 120),(R Z4546 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4927 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6432,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,Z2241,Z3455⟩,⟨⟨Z292,(R (R Z5263 u15 15) u32 32),Z292,Z292⟩,⟨(R u93 Z1498 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2460 u16 16) u64 64),Z3825⟩,⟨⟨Z555,(R Z5599 u32 32),Z555,Z555⟩,⟨Z1840,(R (R Z7197 u16 16) u80 80),Z1840,Z1840⟩,(R u113 Z2616 113),Z4254⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z6076,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u103 Z2057 103),(R (R Z7474 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R Z2994 u124 124),Z4675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4974 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1333 u30 30),Z6540,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u106 Z2281 106),Z3613⟩,⟨⟨Z343,Z5380,Z343,Z343⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6843,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2505 49),Z3938⟩,⟨⟨Z581,(R Z5674 u27 27),Z581,Z581⟩,⟨Z1863,(R (R Z7405 u16 16) u80 80),Z1863,Z1863⟩,(R Z2755 u56 56),Z4334⟩,⟨⟨Z1005,Z6192,Z1005,Z1005⟩,⟨(R u120 Z2075 120),Z7734,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u60 Z3066 60),(R (R Z4773 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4817 u23 23),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2183 106),Z7834,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u120 Z3305 120)⟩,⟨⟨Z166,Z5049,Z166,Z166⟩,⟨Z1395,Z6632,Z1395,Z1395⟩,Z2329,Z3719⟩,⟨⟨(R u1 Z408 1),Z5476,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u103 Z1797 103),(R (R Z6936 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2530 49),(R Z4075 u27 27)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5960,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1963,(R (R Z7442 u16 16) u80 80),Z1963,Z1963⟩,(R u120 (R u88 Z2873 88) 120),(R Z4491 u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4857 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1180 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2217,Z3395⟩,⟨⟨Z244,(R (R Z5226 u15 15) u23 23),Z244,Z244⟩,⟨Z1447,(R Z6712 u64 64),Z1447,Z1447⟩,(R u63 (R u45 Z2394 45) 63),Z3769⟩,⟨⟨(R Z506 u78 78),(R (R Z5540 u23 23) u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1827,(R (R Z7071 u16 16) u80 80),Z1827,Z1827⟩,(R u49 Z2588 49),(R (R Z4207 u15 15) u27 27)⟩,⟨⟨Z906,Z6024,Z906,Z906⟩,⟨(R u103 Z2024 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u113 Z2921 113),Z4567⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4942,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1248 88),(R Z6448 u64 64),(R u88 Z1248 88),(R u88 Z1248 88)⟩,Z2249,Z3489⟩,⟨⟨(R Z297 u78 78),(R Z5283 u15 15),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1531 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2469,Z3859⟩,⟨⟨Z561,Z5615,Z561,Z561⟩,⟨Z1848,Z7278,Z1848,Z1848⟩,(R u60 Z2637 60),(R Z4270 u32 32)⟩,⟨⟨Z985,Z6096,Z985,Z985⟩,⟨(R u103 Z2061 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R Z3046 u124 124) u127 127),(R Z4734 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4982,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z6560,Z1344,Z1344⟩,(R u45 Z2298 45),Z3635⟩,⟨⟨Z347,(R (R Z5420 u23 23) u32 32),Z347,Z347⟩,⟨Z1712,Z6850,Z1712,Z1712⟩,(R u113 Z2509 113),(R Z3996 u23 23)⟩,⟨⟨(R Z590 u16 16),(R Z5711 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1867,(R (R Z7412 u16 16) u80 80),Z1867,Z1867⟩,(R u120 Z2772 120),Z4352⟩,⟨⟨Z1018,Z6208,Z1018,Z1018⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7742,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3074 60) u64 64),(R Z4782 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4827 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R (R Z6318 u16 16) u80 80),Z1095,Z1095⟩,(R u106 Z2187 106),Z3317⟩,⟨⟨Z185,(R (R Z5208 u15 15) u23 23),Z185,Z185⟩,⟨(R Z1408 u95 95),(R Z6652 u64 64),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u45 Z2337 45),Z3737⟩,⟨⟨(R u65 Z447 65),(R (R Z5510 u23 23) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u103 Z1809 103),(R (R Z6940 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2551 113),Z4084⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R (R Z5972 u16 16) u80 80),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1974,(R (R Z7446 u16 16) u80 80),Z1974,Z1974⟩,(R u120 Z2877 120),(R Z4515 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4870,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6384,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2222,Z3424⟩,⟨⟨(R u14 Z262 14),(R Z5237 u15 15),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1463 u124 124),Z6743,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 (R u103 Z2419 103) 109),Z3799⟩,⟨⟨(R Z536 u27 27),(R Z5554 u23 23),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1831,(R (R Z7076 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2602 113),(R Z4215 u15 15)⟩,⟨⟨Z930,(R (R Z6042 u16 16) u80 80),Z930,Z930⟩,⟨(R u103 Z2028 103),(R (R Z7466 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u60 Z2947 60),Z4583⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4955 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z6508,Z1304,Z1304⟩,Z2260,Z3500⟩,⟨⟨(R u103 Z330 103),(R Z5338 u23 23),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1645,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1645,Z1645⟩,Z2478,Z3874⟩,⟨⟨Z565,(R (R Z5653 u27 27) u32 32),Z565,Z565⟩,⟨Z1852,(R (R Z7302 u16 16) u80 80),Z1852,Z1852⟩,(R u120 Z2660 120),Z4296⟩,⟨⟨Z991,Z6148,Z991,Z991⟩,⟨(R u103 Z2065 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3050 u124 124) u127 127),Z4741⟩⟩,⟨⟨⟨Z141,(R Z4996 u27 27),Z141,Z141⟩,⟨Z1351,Z6576,Z1351,Z1351⟩,(R u109 Z2315 109),Z3642⟩,⟨⟨Z360,Z5433,Z360,Z360⟩,⟨(R Z1736 u42 42),Z6863,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2513 113),Z4012⟩,⟨⟨Z600,(R Z5720 u32 32),Z600,Z600⟩,⟨(R u109 Z1905 109),(R (R Z7417 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2776 120),(R Z4388 u23 23)⟩,⟨⟨(R u88 Z1022 88),Z6224,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z2122 109),(R Z7753 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4836,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1132 88),(R (R Z6326 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2198,Z3337⟩,⟨⟨Z191,(R Z5212 u15 15),Z191,Z191⟩,⟨Z1427,Z6668,Z1427,Z1427⟩,(R u109 Z2357 109),Z3758⟩,⟨⟨(R u14 Z471 14),(R Z5519 u23 23),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1819,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1819,Z1819⟩,(R u113 Z2556 113),Z4103⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5992,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2007 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u120 (R u88 Z2881 88) 120),(R Z4520 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4922 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z6412,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,Z2235,Z3434⟩,⟨⟨Z277,(R (R Z5248 u15 15) u27 27),Z277,Z277⟩,⟨(R u93 Z1488 93),Z6766,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2456 u64 64),Z3816⟩,⟨⟨Z547,(R Z5579 u23 23),Z547,Z547⟩,⟨Z1835,(R (R Z7192 u16 16) u80 80),Z1835,Z1835⟩,(R u113 Z2612 113),(R Z4231 u15 15)⟩,⟨⟨Z934,Z6062,Z934,Z934⟩,⟨Z2043,(R (R Z7470 u16 16) u80 80),Z2043,Z2043⟩,(R u106 Z2982 106),Z4602⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4966 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,Z6528,Z1323,Z1323⟩,(R u106 Z2270 106),Z3506⟩,⟨⟨(R u103 Z336 103),(R Z5357 u27 27),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2485 u80 80),Z3879⟩,⟨⟨Z573,(R (R Z5661 u27 27) u32 32),Z573,Z573⟩,⟨Z1857,(R (R Z7398 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2714 113),(R Z4326 u32 32)⟩,⟨⟨Z998,(R (R Z6174 u16 16) u80 80),Z998,Z998⟩,⟨(R u120 Z2070 120),Z7607,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 Z3056 60),(R Z4768 u15 15)⟩⟩,⟨⟨⟨Z158,(R Z5007 u32 32),Z158,Z158⟩,⟨Z1355,Z6592,Z1355,Z1355⟩,(R u109 Z2319 109),Z3651⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5454 u32 32),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1754,Z6874,Z1754,Z1754⟩,(R u113 Z2519 113),Z4031⟩,⟨⟨Z607,(R Z5745 u32 32),Z607,Z607⟩,⟨Z1924,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R (R (R Z2810 u23 23) u39 39) u56 56),(R Z4427 u32 32)⟩,⟨⟨(R u88 Z1028 88),Z6252,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 Z2171 106),Z7776,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19836 ok19836)
