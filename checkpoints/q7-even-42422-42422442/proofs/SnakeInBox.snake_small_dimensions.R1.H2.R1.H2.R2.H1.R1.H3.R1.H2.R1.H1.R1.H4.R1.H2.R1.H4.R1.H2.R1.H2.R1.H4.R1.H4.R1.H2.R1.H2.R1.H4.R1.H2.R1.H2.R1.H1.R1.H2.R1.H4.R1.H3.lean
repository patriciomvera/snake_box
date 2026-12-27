import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s34394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 1044926379994841126) (lf 57349)) (node (lf 99517413499013) (lf 1008906378532118582) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 11208417415) (lf 3490145) (lf 936856480538820676) (lf 11208417415)) (node (lf 11068316684945203691532) (lf 6346391609265000529936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 9371810779537410097204) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 6051171642093026263048) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 1008885487810928656) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 7896161305839299887120) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308434414017740820) (lf 1130493675550572552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975031351) (lf 8707610877302113878028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282224791) (lf 900814488306286627) (lf 12282224791) (lf 12282224791)) (node (lf 2056381) (lf 9372080983420424912926) (lf 2056381) (lf 2056381)) (node (lf 138553499295956) (lf 738675561106538518) (lf 138553499295956) (lf 138553499295956)) (node (lf 1157564759124213952) (lf 891794095985967124) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1335431) (lf 3391803) (lf 1044926379995103270) (lf 1335431)) (node (lf 100616656707719) (lf 1008911880586788928) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 9372080991117006307372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907717) (lf 3482023) (lf 9076734941847163109446) (lf 9731907717)) (node (lf 61026049777679) (lf 8264898028930557345808) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495239061718728716) (lf 9371810780636921724982) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16040927441) (lf 7674593206973476683784) (lf 16040927441) (lf 16040927441))) (node (node (lf 79724190736521) (lf 810734798842003486) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 9371702681051725103134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130538755527983112) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 8560181039900245147660) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302683) (lf 1144008874291871788) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 7379508369780556333096) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 1130512369127571492) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 1044917583901818902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 140750642249784) (lf 2483200005)) (node (lf 31338833158153) (lf 1135017065582231619) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 7379562416274619760686) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 129752774836312) (lf 15638241481) (lf 15638241481))) (node (node (lf 3020005387) (lf 3441023) (lf 9076843033735778336848) (lf 3020005387)) (node (lf 11745435793) (lf 7379481334988652527632) (lf 11745435793) (lf 11745435793)) (node (lf 1712209) (lf 8265096213702441074752) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 891787498916200456) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 1130533258238197772) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347516) (lf 1153055654421626892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841503) (lf 1135002774548742190) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1062940781927301158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 140747555405846) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1062977062656868408) (lf 1543577607)) (node (lf 1044928033423917192) (lf 1008923970718318659) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333810761) (lf 9298122879135705120814) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484331) (lf 1099008061853302892) (lf 16980484331) (lf 16980484331))) (node (node (lf 25839664226315) (lf 819744752043212816) (lf 1153056760107286632) (lf 25839664226315)) (node (lf 7717953587) (lf 7822239221555506102288) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 9298122900026426048596) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 639588116658765836) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408773) (lf 963877533915988008) (lf 14295408773) (lf 14295408773)) (node (lf 3825639465) (lf 7896071241543333707806) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 140754333843470) (lf 1810635) (lf 1810635)) (node (lf 141304358953183) (lf 140747018534926) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 138004547862584) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 882795692824231972) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 1107976775717552166) (lf 155655)) (node (lf 8412526040113757855906) (lf 1135014320695902262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1130537660042870852) (lf 1892455) (lf 1892455))) (node (node (lf 1122313) (lf 3195235) (lf 1044942872669519940) (lf 1122313)) (node (lf 11068532865973856010252) (lf 7379409277394614468624) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249731208) (lf 9298059832039456702516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718383) (lf 1152999579059339272) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222791) (lf 1134996725959720976) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 8265105194513416765456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 137997836550152) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323415) (lf 76971719983116) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429905047) (lf 954857684640038947) (lf 14429905047) (lf 14429905047)) (node (lf 2056383) (lf 7379472340983537303592) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 137998776336406) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 8707800032884510294036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8781695105466144456742) (lf 1597579)) (node (lf 6715398561535624495238) (lf 1135012670153392192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 7822230230848925761582) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 140754334302278) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 3187075) (lf 1107994367903858758) (lf 13490069641)) (node (lf 11142328850567594819598) (lf 6641602564839673528336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730823) (lf 9298113876334496874550) (lf 16040730823) (lf 16040730823)) (node (lf 1958097) (lf 882780298319167496) (lf 1958097) (lf 1958097))) (node (node (lf 1187983) (lf 864777994370547742) (lf 1187983) (lf 1187983)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 8707800028486463782924) (lf 7852597337) (lf 7852597337))) (node (node (lf 19059408916) (lf 819750793317302307) (lf 19059408916) (lf 19059408916)) (node (lf 499757) (lf 7084369471799921393704) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 1130531060825522212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 882787996242837526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 140750776483896) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 963886879429279828) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852103) (lf 9298023799943902789678) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 138005219033176) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 734173610343907344) (lf 1153056758496673872) (lf 3020038157)) (node (lf 1433745) (lf 9297942718657935556624) (lf 1433745) (lf 1433745)) (node (lf 53331750363153) (lf 9298122889031309770816) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 936823495189987336) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 7084360459103108497438) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332425) (lf 140754333827084) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719069) (lf 747675607227482126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1843359) (lf 819754099167117364) (lf 1843359) (lf 1843359)) (node (lf 8523341879) (lf 9298113868637915480104) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 140754334040102) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 1099008059235991608) (lf 2617368583)) (node (lf 7181033515) (lf 1135024766928781398) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527523827993837576) (lf 9372080992216517935150) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676909) (lf 1130538762373087342) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750411) (lf 864770297789153296) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 9371765723749927010320) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9372081013107238862932) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 7674521151578461880332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 7896107270340352737310) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1130494775867523092) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106302) (lf 747678905762365460) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 138005219033144) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 1153035864822644772) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 1153029267886997542) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 900825483422752832) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8265096202707324796972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 936857584546742342) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 140750642413636) (lf 9740205138888510980100)) (node (lf 12684992653) (lf 9297870661063897497616) (lf 12684992653) (lf 12684992653)) (node (lf 15772246155) (lf 8265105214304626065460) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 738665109437841416) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 1143993478645571600) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 9371954874934276915216) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 1130517864806744072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144050111280365782) (lf 140746884055052) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 100615985488007) (lf 963864884029186092) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 9371720700947792756776) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1130534358420930582) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 1153055654958497812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3473729) (lf 891820483057057848) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1144019866924638272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 9371756733043346669614) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 1130531063778312272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3416479) (lf 1044949469739286608) (lf 1138699)) (node (lf 16040452263) (lf 7822194185559232315408) (lf 16040452263) (lf 16040452263)) (node (lf 14966907023) (lf 9298167919530025418806) (lf 14966907023) (lf 14966907023)) (node (lf 17248919761) (lf 1107960283043135496) (lf 17248919761) (lf 17248919761))) (node (node (lf 1187981) (lf 954852741804097566) (lf 1187981) (lf 1187981)) (node (lf 65424633258007) (lf 8264916051025648255006) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1130512367516958732) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1153035863212032012) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1288063580368977934) (lf 900815593925050414) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16980123837) (lf 7379562412976084877352) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 140754334023716) (lf 15101321425) (lf 15101321425)) (node (lf 3375377) (lf 891795195497594902) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 1071971067906097208) (lf 11074117765)) (node (lf 92919941079177) (lf 1008922871206674499) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 8265042160611307880494) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 1062977065811017832) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 774698303698001936) (lf 140753058463832) (lf 774698310208405636)) (node (lf 12953395345) (lf 7379508356586416799760) (lf 12953395345) (lf 12953395345)) (node (lf 14027399313) (lf 9372081002112122585152) (lf 14027399313) (lf 14027399313)) (node (lf 68727329415221) (lf 1153035862943596552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704425491) (lf 810740302842593320) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558581) (lf 9297969747952281223198) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 137998239203342) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513899808129212) (lf 882783596854050830) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843393) (lf 900818886352986164) (lf 1843393) (lf 1843393)) (node (lf 12953575607) (lf 6641611587432091074604) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 138001997414456) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 882795691481956388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 1108019656671526968) (lf 4765048839)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 8264961099116549947444) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 6124949611188743929864) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 900799095143686160) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 8265006115321614434320) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 9372081019704308629600) (lf 64327135158293) (lf 64327135158293)) (node (lf 1103514964915290292) (lf 7231862344203410636812) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777031044682629126) (lf 783720904101576748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1007679) (lf 7896161313535881281566) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 137998642118676) (lf 2056403) (lf 2056403)) (node (lf 17249067261) (lf 882786895388934164) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528894308389) (lf 864791188510081078) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926223028280) (lf 7822239236948668891180) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 9003056033251550101540) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 936839987864404006) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 963875879145439267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182341) (lf 9298122878036193493036) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798631) (lf 138001997561926) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205152083120300036) (lf 3211631) (lf 1153055658179723332) (lf 9740205152083120300036)) (node (lf 25841409253391) (lf 6641584550441164013584) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315529797) (lf 7822284278442500816950) (lf 7315529797) (lf 7315529797)) (node (lf 16040960233) (lf 1153011673687425032) (lf 16040960233) (lf 16040960233))) (node (node (lf 1224988445433233416) (lf 878296495940796446) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 846776247694688404) (lf 6715371534432717832222) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653250196) (lf 1130531058946473992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050110474928310) (lf 8560172032700990390284) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1237141) (lf 1008913530458210348) (lf 1237141) (lf 1237141)) (node (lf 1548349) (lf 8264925063722461151272) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 90170355810340) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 747680007421476886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1062957271447273528) (lf 4630585349)) (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 7896026214343152943150) (lf 15503909063) (lf 15503909063)) (node (lf 7047028777) (lf 1130538760359821392) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476787339) (lf 3539325) (lf 1107999865461997648) (lf 11476787339)) (node (lf 11745468585) (lf 9371720687753653223440) (lf 11745468585) (lf 11745468585)) (node (lf 1071971074081079438) (lf 8265042170506912530496) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2105577) (lf 882780299661443080) (lf 2105577) (lf 2105577))) (node (node (lf 14026940553) (lf 963877533244899358) (lf 14026940553) (lf 14026940553)) (node (lf 93696104703966975552176150) (lf 6715398556030482104350) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 137998105247756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 140746884317196) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777367054) (lf 1008901980485435427) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135012671898681516) (lf 9298023796645367906344) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821457) (lf 1130512369261789222) (lf 17248821457) (lf 17248821457)) (node (lf 3522833) (lf 1153035863883120662) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 127550328864824) (lf 13221798021)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501035) (lf 1130538761970434152) (lf 8389501035) (lf 8389501035))) (node (node (lf 94567463469188) (lf 783715955024183312) (lf 140753863868504) (lf 94567463469188)) (node (lf 864786797510852752) (lf 9297969740255699828752) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 123709085524113) (lf 9298167929425630068808) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329300533) (lf 1153049057083326472) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981059645083369476) (lf 864783491928686632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543159) (lf 8264961087021922041886) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1130531059349127182) (lf 680011) (lf 680011)) (node (lf 14093884496544902398014) (lf 882783598196326414) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 16845045816) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1044925280483213348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 891820484265033796) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 1144052854756982908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 7822284277342989189172) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648378493627318318) (lf 8559919828922833928200) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731956871) (lf 954870333050617872) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 7896107262643771342864) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 698136016694919176) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 1153011673955860492) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 1564861) (lf 9298122870339612098590) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 1130533258775068692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 1098959680723943444) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274414891845003001860) (lf 963870386754863158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2105537) (lf 9371765739143089799212) (lf 2105537) (lf 2105537)) (node (lf 15638241445) (lf 107760394633284) (lf 15638241445) (lf 15638241445)) (node (lf 3457321) (lf 882796790993584166) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 1062940778772758566) (lf 155653)) (node (lf 125906229502117) (lf 1008913531129298998) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 13355901063) (lf 3514795) (lf 8560226106682844512324) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 6420178585559972954128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560226109437932765320) (lf 7822320306140008218676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1958119) (lf 6124958618387998687240) (lf 1958119) (lf 1958119))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 8265096187314162008080) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486509076) (lf 747682759421771784) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204310421719) (lf 9002758782482003574796) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429708439) (lf 900814494413422636) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 6641602578033813061672) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1153030366190682132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3473723) (lf 1062940778773020710) (lf 1597575)) (node (lf 127005875314855) (lf 1008911876090257472) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 6715425586424339398702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 1130538759688732742) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3252619) (lf 1153035867104346182) (lf 11342520453)) (node (lf 11142112669538808283150) (lf 9297915697060171284496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1495254454881517580) (lf 8265042165009354391606) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1958121) (lf 747672310840082440) (lf 1958121) (lf 1958121))) (node (node (lf 9731956877) (lf 819744752982736926) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319459988) (lf 6420241643651337650206) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003799) (lf 140754333794312) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986815065) (lf 1153030365653811212) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269907) (lf 1144008871808360492) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 90170356072484) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1098960780235571222) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 108857557303352) (lf 4630683653)) (node (lf 57728185999397) (lf 1135017070347386952) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 7822284274044454305838) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241449) (lf 138004547862616) (lf 15638241449) (lf 15638241449))) (node (node (lf 106507) (lf 3506559) (lf 1153049061915164752) (lf 106507)) (node (lf 1433769) (lf 7822203192758487072784) (lf 1433769) (lf 1433769)) (node (lf 6510223433) (lf 9298113881832055013440) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 8560181037701221892104) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 1134993975838007326) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1130537656284774412) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756220) (lf 738668407972724750) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8191210140077751713934) (lf 1135002771931029550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9298059825442386935848) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1130533259983028262) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 9003056025554968707094) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1099005860212703288) (lf 2617319431)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 9371909855430677545006) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 1130537662727225452) (lf 15906726061) (lf 15906726061))) (node (node (lf 17043571204103) (lf 819734301515366416) (lf 1153056760375722092) (lf 17043571204103)) (node (lf 3691405331) (lf 7896026197850478526480) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 9371909876321398472788) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 1152999579327774732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295670933) (lf 1008898686447255592) (lf 14295670933) (lf 14295670933)) (node (lf 4362543145) (lf 8265006123018195828766) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 1130485979774369812) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 1153049057485979662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 130852286480440) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 891802892078989348) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3195187) (lf 140748628885542) (lf 548871)) (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130538759554515012) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133315338245) (lf 3228003) (lf 1062957271447437380) (lf 40133315338245)) (node (lf 11611234469) (lf 7822131135164449013776) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 9371846808334429126708) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 6124994647185017716744) (lf 1958063) (lf 1958063))) (node (node (lf 11745353871) (lf 1134986279256612880) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 9298122862643030704144) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 1130511267736879112) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323383) (lf 1044912086343680012) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985488019) (lf 954857684640227372) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 7822194198753371848744) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1044920335768289302) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 1044916484390453268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3375425) (lf 9003056034351061729318) (lf 1335443)) (node (lf 8486322024707362447522) (lf 1135012667535679552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 7896017207143898185774) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 114359611883600) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261177481) (lf 3219847) (lf 140750776631366) (lf 110512261177481)) (node (lf 11745452199) (lf 6715389541134645952528) (lf 11745452199) (lf 11745452199)) (node (lf 14027382927) (lf 9371900852629469298742) (lf 14027382927) (lf 14027382927)) (node (lf 17248919785) (lf 936823494652919816) (lf 17248919785) (lf 17248919785))) (node (node (lf 14026940559) (lf 900809546275553310) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508519) (lf 7379472335485979164702) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 137998104985612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 8781587004781436207116) (lf 7852597305) (lf 7852597305))) (node (node (lf 19059408908) (lf 864786790262095907) (lf 19059408908) (lf 19059408908)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818520) (lf 1062939682415673380) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162383) (lf 9076680872263355498518) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 114355115524152) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 963886874261880899) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 9371810776238875213870) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960491) (lf 17181139032) (lf 7449960491) (lf 7449960491))) (node (node (lf 3020005381) (lf 711647910458277904) (lf 1062977062656868440) (lf 3020005381)) (node (lf 1417385) (lf 9371729694952907980816) (lf 1417385) (lf 1417385)) (node (lf 1513262256791027728) (lf 9371909865326282195008) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 774711505823563816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 7379508364282998194206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 1130484879860072462) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 7674593210272011567118) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100797073) (lf 819754092724666420) (lf 15100797073) (lf 15100797073)) (node (lf 4228243487) (lf 8265105207707556298792) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 107762541953080) (lf 1876131) (lf 1876131)) (node (lf 3293463) (lf 8707610890496253411364) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764852231) (lf 3211609) (lf 1108015258624950328) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 1144031964036055126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 7084369478396991160372) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484269) (lf 1130538762775740532) (lf 16980484269) (lf 16980484269))) (node (node (lf 25840603750407) (lf 878307490117713936) (lf 25840603750407) (lf 25840603750407)) (node (lf 12148170899) (lf 7379562399781945344016) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 9298167937122211463254) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980628) (lf 675616915825278988) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30238650327059) (lf 1144006675268616232) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007677) (lf 8265042151815214858270) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 85222083723284) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 747678907909849108) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 1144013269854871604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 17181139000) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1044925280483475492) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 891803991590617126) (lf 1106053)) (node (lf 30239724216359) (lf 900827140743299136) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 9298113870836938735660) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 1130517868967493702) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 8707908145663846449220) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 9371657637358869921808) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315480645) (lf 9298167918430513791028) (lf 7315480645) (lf 7315480645)) (node (lf 17114718439) (lf 7231862342004387381256) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 1144021517400522768) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 9372080975723843518480) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 85221278679048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144050111280365750) (lf 7305793435686459179020) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118208171532423) (lf 1008900880973791267) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 6715398561528040243240) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1130538756467507222) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 738672808166719510) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3506497) (lf 936856480001851448) (lf 872488965)) (node (lf 1384489) (lf 1144021520621748288) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 7084369475098456277038) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1062963871671484496) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3441021) (lf 1062963868517204048) (lf 1006739467)) (node (lf 16040452239) (lf 7895981161854204739600) (lf 16040452239) (lf 16040452239)) (node (lf 16040648847) (lf 9371954895824997842998) (lf 16040648847) (lf 16040648847)) (node (lf 2105581) (lf 140746615619592) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 954849988058832926) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 936833944040112140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 1044912086343942156) (lf 1024123) (lf 1024123))) (node (node (lf 1288081172555022350) (lf 954858784151855150) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12685058221) (lf 7822284270745919422504) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 91269867438118) (lf 17248821471) (lf 17248821471)) (node (lf 3408145) (lf 936831191771381782) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1098992666072973368) (lf 13221601413)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 9298059828740921819182) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1130533264412213352) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174300680324) (lf 774708755769425936) (lf 1108015258624950360) (lf 79174300680324)) (node (lf 1581225) (lf 7822230214356251344912) (lf 1581225) (lf 1581225)) (node (lf 1843409) (lf 7896161336625625464904) (lf 1843409) (lf 1843409)) (node (lf 8389566549) (lf 1044909887320686600) (lf 8389566549) (lf 8389566549))) (node (node (lf 3556941829) (lf 819747502097350696) (lf 3556941829) (lf 3556941829)) (node (lf 31339772813353) (lf 9371756724247253647390) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 1130511268139532302) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 936826793187803150) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075601) (lf 954862087988478004) (lf 15101075601) (lf 15101075601)) (node (lf 12953575599) (lf 6715398563727063498796) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 138002668585016) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 891802890870915108) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 140753863868472) (lf 9597689991)) (node (lf 11745452171) (lf 1135030259721961539) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 9297978767246163886132) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324271) (lf 630578718380752904) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448981879765196810) (lf 900827137522073616) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308920467) (lf 9298023783451228373008) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 129752774959212) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 738667310608580620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044239291965458) (lf 878297596391964716) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 417835) (lf 8265096195010743402526) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667)) (node (lf 141304359002337) (lf 936830091722686484) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078338053) (lf 900819985864613942) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011896) (lf 7896026213243641315372) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 1153049058962374692) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 8560226090190170095654) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 963875879145463872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276696404162) (lf 9371909854331165917228) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 1130531063107223622) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907719) (lf 3244399) (lf 936857580050448454) (lf 9731907719)) (node (lf 61026049810471) (lf 6715371526736136437776) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436383245) (lf 7896071254737473241142) (lf 5436383245) (lf 5436383245)) (node (lf 17248936173) (lf 747672308692598792) (lf 17248936173) (lf 17248936173))) (node (node (lf 1225023080250851340) (lf 783713201077731358) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1098981675319574692) (lf 7084306415907579953182) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 9002893890470824935436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237129) (lf 1135001672419213347) (lf 1237129) (lf 1237129)) (node (lf 4362575925) (lf 9371729708147047514152) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 137999715598372) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 8560036930209727168534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1071964470836232248) (lf 1409392645)) (node (lf 31338833174537) (lf 963880284506996808) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 8264961095818015064110) (lf 14430036103) (lf 14430036103)) (node (lf 13282128667113555558440) (lf 140754334384208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3359103) (lf 140751447720016) (lf 13624270987)) (node (lf 12953444525) (lf 6641611572038928285712) (lf 12953444525) (lf 12953444525)) (node (lf 1071978771065159822) (lf 9298059838636526469184) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1908945) (lf 8560172030501967134728) (lf 1908945) (lf 1908945))) (node (node (lf 14026940553) (lf 1008895937332641822) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 7084333437505344225310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1044920335097200652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 8707908114877520871436) (lf 2056435) (lf 2056435))) (node (node (lf 10671546511) (lf 1008901984982138926) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 9371810772940340330536) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 137999850078246) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178773) (lf 1044917583902081046) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 134148203937848) (lf 7231862348606289805445)) (node (lf 11342749833) (lf 1144030864524427348) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745221) (lf 9298113871936450363438) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389501029) (lf 140754334580840) (lf 8389501029) (lf 8389501029))) (node (node (lf 94567664820356) (lf 878297594512916496) (lf 9076861061328427384936) (lf 94567664820356)) (node (lf 1466419) (lf 9371756716550672252944) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 9371954905720602493000) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1153051256106614792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 900812295390167080) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 9297978755151535980574) (lf 3825655849) (lf 3825655849)) (node (lf 1558312547588390986) (lf 1062934733740933134) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 14093884496544365527102) (lf 8560172033800502018062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319523) (lf 963869282075697204) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 127553751547960) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1062939679261130788) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 1417261) (lf 1144052852273938499) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 7896071253637961613364) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718443) (lf 8707493781512778776584) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671497359) (lf 963849490866135056) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 8265042144118633463824) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 1130484879457419272) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800663) (lf 747674507715854348) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 9371909846634584522782) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1130534358286712852) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 7674728321559367811092) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414894044026257412) (lf 963870381587324982) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 138001863344196) (lf 16443613413) (lf 16443613413)) (node (lf 3195179) (lf 891803990382542886) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 1071947978161717286) (lf 548869)) (node (lf 125906229436549) (lf 1135007172595253302) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 13356032135) (lf 3539297) (lf 8707800059272789360708) (lf 13356032135)) (node (lf 11068532857727317475340) (lf 6641539514444890226704) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 639585917635510280) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911367) (lf 1008885487811190800) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 9298113855443775946768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 1130494775062216712) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 882782497342423052) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282159239) (lf 900814488306475052) (lf 12282159239) (lf 12282159239)) (node (lf 1564843) (lf 6715389554328785485864) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 85222217941014) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 936830092259754004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3506491) (lf 140748629147686) (lf 1204363)) (node (lf 100617059360903) (lf 1008913531800387648) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 140750777180230) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 3424633) (lf 1044943972181147718) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 9371702673355143708688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1495254455284170764) (lf 9371846809433940754486) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 17248936145) (lf 8560036922513145774088) (lf 17248936145) (lf 17248936145))) (node (node (lf 9731956873) (lf 819741998096760862) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 936825694213242892) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 8264952085320225423400) (lf 499765) (lf 499765)) (node (lf 53332690018385) (lf 137999715860516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 7305793441184017317910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 1044943972181000248) (lf 4630814725)) (node (lf 57727112224777) (lf 1144024264971190339) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7896071250339426730030) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 138004682096728) (lf 15638012073) (lf 15638012073))) (node (node (lf 3020038157) (lf 3539327) (lf 1153051260938453072) (lf 3020038157)) (node (lf 12953444497) (lf 7895990169053459496976) (lf 12953444497) (lf 12953444497)) (node (lf 5436416017) (lf 9371900858127027437632) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9076689871766028861448) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 1144003926154002462) (lf 3422740499) (lf 3422740499)) (node (lf 855784546461073558) (lf 9297942726354516951070) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288983) (lf 1130538755796418572) (lf 6510288983) (lf 6510288983)) (node (lf 1711436586065690684) (lf 8560027918612425900046) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1302673) (lf 1144009973803499566) (lf 1302673) (lf 1302673)) (node (lf 4228309039) (lf 7896161319033439420456) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 747687701855387684) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 1108013059601662008) (lf 4764803079)) (node (lf 3020251147) (lf 1135024764781297750) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 9298167915131978907694) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 1108015261108060268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25839664226311) (lf 878301992559493136) (lf 1153056760912593012) (lf 25839664226311)) (node (lf 7717969971) (lf 8264961079325340647440) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 9298167936022699835476) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 7674512144379207122956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 9298023791147809767454) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 738675560972320788) (lf 1810587) (lf 1810587)) (node (lf 140204310388927) (lf 675621313871790100) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 7822230229749414133804) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 138004682096696) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 936838888352776228) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3277107) (lf 7674728331454972461094) (lf 548875)) (node (lf 8412526037914533249156) (lf 1144014369366499382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5704851525) (lf 9371846803936382615596) (lf 5704851525) (lf 5704851525)) (node (lf 7047274567) (lf 140750642962500) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926016521) (lf 3309923) (lf 1071964470836396100) (lf 40134926016521)) (node (lf 11611185293) (lf 7895918111459421437968) (lf 11611185293) (lf 11611185293)) (node (lf 1925323) (lf 8265096207105371308084) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 7305586267904576503816) (lf 17114718443) (lf 17114718443))) (node (node (lf 6420178585566483398790) (lf 1135014318145765392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 9371909838938003128336) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1130512367248523272) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 1062926485121597452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532435) (lf 954870334929666092) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 7895981175048344272936) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1130531059885998102) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 1098959680724205588) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1153049059096592422) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1135014321366990912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 138002668650576) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490266249) (lf 3375485) (lf 9003056051943247773766) (lf 13490266249)) (node (lf 12819226791) (lf 7084324422609508073488) (lf 12819226791) (lf 12819226791)) (node (lf 16040730767) (lf 9298122883533751631926) (lf 16040730767) (lf 16040730767)) (node (lf 15906709713) (lf 74772696727560) (lf 15906709713) (lf 15906709713))) (node (node (lf 9731940489) (lf 900806791725080606) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508503) (lf 7822194193255813709854) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 882790748511567884) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852466233) (lf 9002947933666353479692) (lf 7852466233) (lf 7852466233))) (node (node (lf 156134677839884) (lf 864786796906020910) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 7822239234749645635624) (lf 1024061) (lf 1024061)) (node (lf 193520556818512) (lf 1130537657895387172) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211535) (lf 1153029266813255702) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 1044949469739221048) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 963886881576763476) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120453641) (lf 7822320302841473335342) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 17180876888) (lf 16040960235) (lf 16040960235))) (node (node (lf 106501) (lf 878288798419763216) (lf 1099005860212703320) (lf 106501)) (node (lf 1581229) (lf 6715425569931664982032) (lf 1581229) (lf 1581229)) (node (lf 15101206729) (lf 9298167925027583557696) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 878296496611885096) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 7822230222052832739358) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 1130494775464869902) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 8560036925811680657422) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1581201) (lf 864790095440904244) (lf 1581201) (lf 1581201)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 138001863180344) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9002758795676143108132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3277145) (lf 140753326932024) (lf 2617434119)) (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 140754334679156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81604190059559036492267526) (lf 900799095143424016) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 7822284257551779889168) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 9371954913417183887446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980596) (lf 6125057699778824273932) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836371475) (lf 1144006672785104936) (lf 47830836371475) (lf 47830836371475)) (node (lf 516147) (lf 9298059819944828796958) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 137998641856532) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 8560036929110215540756) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 24741763391493) (lf 864791188308672547) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 9371756731943835041836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 17181925432) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 140748494929956) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 8560181054193896308774) (lf 1138821)) (node (lf 30239724199943) (lf 954868679756505152) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111478853765) (lf 9371900847131911159852) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 108862053744710) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1153049061109858372) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 6346436645261274316816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5033730061) (lf 9371954894725486215220) (lf 5033730061) (lf 5033730061)) (node (lf 140203773452463) (lf 738665111585325064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 878294296917508126) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 6346436652957855711262) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098995421161226388) (lf 137997836812296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050111280234678) (lf 7674728317161321299980) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782210711) (lf 1008900885470511148) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 7084333443002902364200) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 747687708499165220) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 747680005273993238) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 107758045659192) (lf 1409359877)) (node (lf 31338833174565) (lf 954873083104755784) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 7379517380278345973806) (lf 13490512007) (lf 13490512007)) (node (lf 7047258153) (lf 1130533262801600592) (lf 7047258153) (lf 7047258153))) (node (node (lf 9597722763) (lf 3473789) (lf 1071971067906162768) (lf 9597722763)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159878) (lf 7822320312737077985344) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941713) (lf 7305793433487435923464) (lf 1941713) (lf 1941713))) (node (node (lf 14026940557) (lf 954870333990141982) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 9371720695450234617886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 1130517865075179532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 1062926485121859596) (lf 1040507) (lf 1040507))) (node (node (lf 1288081174635470870) (lf 963865983540813870) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16980091061) (lf 7896071247040891846696) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 137999849816102) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 8560226081394077073430) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 1107999865461932088) (lf 11074183301)) (node (lf 11342766217) (lf 1135023665269669972) (lf 11342766217) (lf 11342766217)) (node (lf 48933703852101) (lf 9371846805035894243374) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1130534363923857512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774698310208405636) (lf 774698305241579536) (lf 140753461166168) (lf 774698310208405636)) (node (lf 1384593) (lf 7896017190651223769104) (lf 1384593) (lf 1384593)) (node (lf 1712273) (lf 9371900862525073948744) (lf 1712273) (lf 1712273)) (node (lf 8389566517) (lf 1107960283043397640) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704425477) (lf 864783491727163427) (lf 5704425477) (lf 5704425477)) (node (lf 3825655861) (lf 7084369466302363254814) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1130512367651176462) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 1044913185855307790) (lf 2089087) (lf 2089087))) (node (node (lf 123158188507280) (lf 954862082686738484) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575583) (lf 7084333445201925619756) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 10402594872) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 936838887815708708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 140753998102584) (lf 10134560903)) (node (lf 15772016811) (lf 1135030264486920288) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9371765743541136310324) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 7231754255613330292744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879765196806) (lf 954842291477176336) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8929043885775664726162) (lf 9371810759746200797200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 698134917183275016) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041811574325428) (lf 8560027917512914272268) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10256777044238822162438) (lf 810742494416699427) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007667) (lf 9298113863140357341214) (lf 1007667) (lf 1007667)) (node (lf 2056395) (lf 1130531059751780372) (lf 2056395) (lf 2056395)) (node (lf 141304359002305) (lf 81369766494228) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528894341157) (lf 954863187500105782) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581247) (lf 8264961094718503436332) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1130517868833275972) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 1153051257985663012) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8707800042780114944038) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 963877535526600768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 9298167914032467279916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 1062958374113345606) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520455) (lf 3285391) (lf 8560226107782356140102) (lf 11342520455)) (node (lf 61026049810447) (lf 7379454313390888255504) (lf 61026049810447) (lf 61026049810447)) (node (lf 7315529741) (lf 8265006136212335362102) (lf 7315529741) (lf 7315529741)) (node (lf 1958125) (lf 7231871349203642138632) (lf 1958125) (lf 1958125))) (node (node (lf 1225023080250851336) (lf 878297595452440606) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1098981675319574676) (lf 7822176178857304195102) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 1153029266142167052) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220745) (lf 1135001675037114412) (lf 1220745) (lf 1220745)) (node (lf 4362575917) (lf 6715425583125804515368) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 882795697320525860) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 882787994900561942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 1098986069003108408) (lf 2483134469)) (node (lf 57728185999399) (lf 1008916278633300040) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 9297978763947629002798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 127553751547992) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 8707908152260916215888) (lf 7453250302387237781643)) (node (lf 1433773) (lf 6715398548333900709904) (lf 1433773) (lf 1433773)) (node (lf 1071978771065127054) (lf 9371846814931498893376) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2105553) (lf 1153029265873731592) (lf 2105553) (lf 2105553))) (node (node (lf 1712273) (lf 1008893184392585246) (lf 1712273) (lf 1712273)) (node (lf 93696104730988573316399126) (lf 7379481342685233922078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 1130531059214909452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1153051256375050252) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 1008901980485607470) (lf 12819095703) (lf 12819095703)) (node (lf 4362592311) (lf 7822320299542938452008) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 1062931982679998486) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3424597) (lf 135247849783352) (lf 1105927)) (node (lf 15637749925) (lf 1144030862041055299) (lf 15637749925) (lf 15637749925)) (node (lf 48933166948361) (lf 9371900848231422787630) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1071986464089030764) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 810737552788455440) (lf 9076897090125446414440) (lf 1171471)) (node (lf 3691421747) (lf 7084369458605781860368) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9372081006510169096264) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 1153052355618258952) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 900827139132686376) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542185) (lf 7379562407478526738462) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1130537656418992142) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 936826793724870670) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 8264925065921484406828) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 138004279394360) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 1098968476816965668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 9076689904751377694788) (lf 11208351879)) (node (lf 24741897609229) (lf 1144052856904466556) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958123) (lf 9076428662987640897544) (lf 1958123) (lf 1958123))) (node (node (lf 11745239183) (lf 963849490866397200) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 9298059812248247402512) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544182333624451366932) (lf 1130485978969063432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800631) (lf 7231871351402665394188) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429642899) (lf 878301994438541356) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 9298167906335885885470) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130537656821645332) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 882786896731209748) (lf 17249050817) (lf 17249050817))) (node (node (lf 99517413531813) (lf 963877534855512118) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 936839987327336486) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 1098969576328593446) (lf 90119)) (node (lf 6641602578041397330052) (lf 1135007169977540662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7822320301741961707564) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1098986071620747332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7305658333200028598407) (lf 3162467) (lf 1153035866970128452) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 7084261372214724771856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747592) (lf 8265042163909842763828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2089199) (lf 8559928836122088685576) (lf 2089199) (lf 2089199))) (node (node (lf 10671480967) (lf 1008913528579162128) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 9371900831738748370960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 85221278416904) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805995245751) (lf 936825693676175372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642887) (lf 900827139401121836) (lf 14429642887) (lf 14429642887)) (node (lf 1564827) (lf 7084324435803647606824) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 137998776074262) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 8560226080294565445652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8707908129171172032550) (lf 1335435)) (node (lf 127005875364007) (lf 1135012667535654947) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 7379508373079091216430) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 140750776918086) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342585993) (lf 3449251) (lf 1098987168514900038) (lf 11342585993)) (node (lf 11142328850567594852366) (lf 6420241635954756255760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415751) (lf 8265096208204882935862) (lf 14027415751) (lf 14027415751)) (node (lf 2105583) (lf 1153012773199069192) (lf 2105583) (lf 2105583))) (node (node (lf 9731956873) (lf 864780749256523806) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 6715389548831227346974) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1130484879725854732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 8560226075896518934540) (lf 7986683961) (lf 7986683961))) (node (node (lf 19059081228) (lf 810743593928343587) (lf 19059081228) (lf 19059081228)) (node (lf 8389107765) (lf 9297969753449839362088) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 1044925283906158628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 1098987168514752568) (lf 9463472261)) (node (lf 57728185999369) (lf 1144024269602144328) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 138005084799064) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 139277) (lf 98966985793588) (lf 1153055658985029712) (lf 139277)) (node (lf 1581231) (lf 8264925050528321617936) (lf 1581231) (lf 1581231)) (node (lf 6510223377) (lf 8265105220901695832128) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1153030365385375752) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 1144001175226966046) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 9371729702649489375262) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 140747891376140) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719085) (lf 1153011674090078222) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 1144009971319988270) (lf 1581215) (lf 1581215)) (node (lf 4228309023) (lf 8265096200508301541416) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1130538757541249062) (lf 1990885) (lf 1990885)) (node (lf 3227927) (lf 747687704002871332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 140753058463800) (lf 1543626759)) (node (lf 7181017131) (lf 1135024762163740739) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 9371954891426951331886) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484325) (lf 140754334613612) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603766799) (lf 864780748316999696) (lf 25840603766799) (lf 25840603766799)) (node (lf 92487031301390908245950482) (lf 9297978747454954586128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 9371954912317672259668) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 8559955859918876213260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 1134999476013858856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499763) (lf 9371810767442782191646) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 1130493676355878932) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 6125057704176870785044) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 7896017206044386557996) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 138005084799032) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 8560226089090658467876) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3309875) (lf 882796792335859750) (lf 548883)) (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512325) (lf 7896161321232462676012) (lf 4899512325) (lf 4899512325)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061023700435124228) (lf 3342691) (lf 1107993268392230980) (lf 9740061023700435124228)) (node (lf 15906218149) (lf 8264852992934283558928) (lf 15906218149) (lf 15906218149)) (node (lf 1663115) (lf 9371900851529957670964) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 6125057697579801018376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 1144003925214478352) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 9298167898639304491024) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 936833943771676680) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805189939383) (lf 1107962482066391052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 963864889196724268) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 1062934734277804054) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 9003056024455457079316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 1153051258119880742) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1144019869408149568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 9297969756748374245422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1044949473161969744) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 1153049061244076102) (lf 7379454313395251101828)) (node (lf 11745419407) (lf 7379472327789397770256) (lf 11745419407) (lf 11745419407)) (node (lf 13624729743) (lf 9371909859828724056118) (lf 13624729743) (lf 13624729743)) (node (lf 1941737) (lf 1044909887320424456) (lf 1941737) (lf 1941737))) (node (node (lf 9731940489) (lf 900827138461597726) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 7895981169550786134046) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1130511268005314572) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 9076734909961325903884) (lf 7047159865) (lf 7047159865))) (node (node (lf 1302559) (lf 864786790463569966) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 193520556769360) (lf 140748495478820) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244303) (lf 7674737329858134196246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 1062963868517138488) (lf 10000375941)) (node (lf 11342766245) (lf 1008922875703066708) (lf 11342766245) (lf 11342766245)) (node (lf 57730333745223) (lf 7896107279136445759534) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 17181925464) (lf 15906726091) (lf 15906726091))) (node (node (lf 368653) (lf 756694357259911184) (lf 1108013059601662040) (lf 368653)) (node (lf 1417361) (lf 7084360451406527102992) (lf 1417361) (lf 1417361)) (node (lf 1712329) (lf 9371954901322555981888) (lf 1712329) (lf 1712329)) (node (lf 8389566579) (lf 9076734907762302648328) (lf 8389566579) (lf 8389566579))) (node (node (lf 3556941843) (lf 783718705078321192) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 85221681070094) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 1153012773601722382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843345) (lf 864790088998453300) (lf 1843345) (lf 1843345)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 108862053597240) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 1153012775078117412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 140753461166136) (lf 4764917767)) (node (lf 11611234443) (lf 1144031966183538774) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 7822239241346715402292) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 140754334695542) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961376916589078724614) (lf 900809545336029200) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388627) (lf 7896071233846752313360) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 9372081014206750490710) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 738667308461096972) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 1144021519011135528) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 9371846796239801221150) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130517865612050452) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 9002758786880050085908) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528357437477) (lf 864791194952532022) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926223028284) (lf 7084369473998944649260) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 891820488761327684) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 8707908128071660404772) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1153030367398641702) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 954870336271843392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571875973) (lf 8265105209906579554348) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 108859906261062) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152083120300038) (lf 3342697) (lf 1153051260133146692) (lf 9740205152083120300038)) (node (lf 1433647) (lf 6420223621556246741008) (lf 1433647) (lf 1433647)) (node (lf 7315480589) (lf 7379562420672666271798) (lf 7315480589) (lf 7315480589)) (node (lf 17114718383) (lf 8560027915313891016712) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 774708756708950046) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 6420223629252828135454) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1044920334828765192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 882782498684698636) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 1008900880973979692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 7895990182247599030312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 1130494776941264932) (lf 1827031) (lf 1827031)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1044942872669356088) (lf 2483101701)) (node (lf 22542605918217) (lf 954873077803057219) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 7822239238048180518958) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139051561) (lf 1130537660848177232) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13624254603) (lf 3506557) (lf 1098992666073038928) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9297933711458680799248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 7896107289032050409536) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248886993) (lf 7674728314962298044424) (lf 17248886993) (lf 17248886993))) (node (node (lf 1187977) (lf 963857187447791646) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855638) (lf 6641611579735509680158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 85221547114508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 1107962482066653196) (lf 2072827) (lf 2072827))) (node (node (lf 1288081174635470862) (lf 963877534318641198) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980091053) (lf 8265006128515753967656) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 1130511269750145062) (lf 17248821469) (lf 17248821469)) (node (lf 3490065) (lf 9076734915458884042774) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 140751447654456) (lf 13221666949)) (node (lf 15637749927) (lf 1135023662652096579) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874309) (lf 7896161322331974303790) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 94567664820362) (lf 878296495001272336) (lf 1108019656671527000) (lf 94567664820362)) (node (lf 1581201) (lf 8264952072126085890064) (lf 1581201) (lf 1581201)) (node (lf 15101206729) (lf 9298122893429356281928) (lf 15101206729) (lf 15101206729)) (node (lf 7852433461) (lf 140746615881736) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704687637) (lf 864783498371137576) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558569) (lf 7379517371482252951582) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007711) (lf 936833944174329870) (lf 1007711) (lf 1007711)) (node (lf 14093884496544902529086) (lf 140747018272782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 7379481350381815316524) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 8255111224) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 90165859516452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 15771984011) (lf 1144037459110920259) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 7379562419573154644020) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648386740300103782) (lf 7305541231908302716936) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9731956875) (lf 954842291477438480) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 7822320286348798918672) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130480481410842632) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 8707601870102859120652) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965446) (lf 810742501865848876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751533025017898) (lf 9371900839435329765406) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1663131) (lf 1062934734143586324) (lf 1663131) (lf 1663131)) (node (lf 17249067233) (lf 1044916484390191124) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274378863047984037892) (lf 954863182198366262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 9297978762848117375020) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 107762542116932) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 1153055656032239652) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1153035864956862502) (lf 1204359)) (node (lf 100617059377319) (lf 1008911876090232867) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 9371954890327439704108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 1130533262130511942) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 3309935) (lf 8707800060372300988486) (lf 13490004103)) (node (lf 34637770711055) (lf 7822176171160722800656) (lf 34637770711055) (lf 34637770711055)) (node (lf 7315431437) (lf 9298023804341949300790) (lf 7315431437) (lf 7315431437)) (node (lf 17248936169) (lf 7305658325498614562824) (lf 17248936169) (lf 17248936169))) (node (node (lf 1225023080250834952) (lf 810737553727979550) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098977826827436180) (lf 8264898036627138740254) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 1130537656016338952) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 891789697939456012) (lf 7986913369) (lf 7986913369))) (node (node (lf 10067542152) (lf 1135001672419401772) (lf 10067542152) (lf 10067542152)) (node (lf 532541) (lf 7084360464600666636328) (lf 532541) (lf 532541)) (node (lf 1826975) (lf 891802896575283236) (lf 1826975) (lf 1826975)) (node (lf 3383707) (lf 82469278122006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1107993268392067128) (lf 4630618117)) (node (lf 57727112241161) (lf 1008916280780783688) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 9371765740242601426990) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 138004279394392) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3408255) (lf 9003056057440805912656) (lf 1155085)) (node (lf 12953444521) (lf 7084333429808762830864) (lf 12953444521) (lf 12953444521)) (node (lf 1071978770662473870) (lf 7896161332227578953792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1153052362330144976) (lf 7674737322161552801800) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 7822203200455068467230) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 1062934733606715404) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 9003083041655174840332) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 1008913530592428078) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 7896107275837910876200) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 1130531060959739942) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 1098960780235833366) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 17180590136) (lf 1006706695)) (node (lf 15637749897) (lf 1144030866671910996) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 1130534364192292972) (lf 8389500973) (lf 8389500973))) (node (node (lf 17043571204107) (lf 810727102260609040) (lf 1153055660595642472) (lf 17043571204107)) (node (lf 3557187603) (lf 7379517363785671557136) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 6124958620587021942796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 954870334661230632) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 7822284265248361283614) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 140747891392526) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 8560226076996030562318) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 417827) (lf 1008905279020490804) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 9297942734051098345516) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 129752774836280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 140748494667812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 1153030369411907652) (lf 13355835527)) (node (lf 59926403915789) (lf 6198817656675055681552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 9298023803242437673012) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943791) (lf 1152998479547695112) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911371) (lf 963877532305375248) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 9371846788543219826704) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308436063486623764) (lf 738675560167014408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 7674593209172499939340) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546503) (lf 864785697394393132) (lf 10671546503) (lf 10671546503)) (node (lf 1548443) (lf 9371954882630858309662) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1130538756333289492) (lf 16980353237) (lf 16980353237)) (node (lf 141304224555201) (lf 1153029266679037972) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517145063557) (lf 1008906383028650038) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 91265371144230) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p34394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100c210484581e21ebc42252298ade15a429947c391521f0a913c04f02cd4896194821aa447100c029841ea4430a5c33c46178c2e480c04bc1db012d487e0a08174a43b0abc8b25203a406212290dc52d0af11f262cb85788a771f2444e853a9fcb018c420d0711fca210290cc613085546e603286168f4f1e9c8dc8676911322ac44485c0845f078c11752178c4211b490ac5f70c8d46e643c889e8133076c03180978c3246e2000c097000202627f4c3fb007210427f3cfe91fcd484e3e787daa35309d41cb483ba35220ea908c2f702cd483e01c85ec9fd31ae47f4520d83b6186c10d51b183b60ca48d88096a4170ff40ed861b043610b4192851b0e2d482642492030431185e1fe86170a3a10b2903c84910f2225431d52058c02107a8fed1fd01293f9645487a101293f567f2872f1fa9480e43c87f4a40310ac8c98890a3ff175437545ed87f617b42798410a3fb1ea4414884b085510a61fe84288a770ff442384288a7314e42b3853aa3f7138429b51f98d8a18042ef51f789ea10428f7d1ef02e9443e201910e800701840ba8003012947d601c8094a3e70ccc8f451f187fa10b40b891ef8646211a8f6c8790f4d0d36315807908790d2e1a58383069947ae0238121239146360ec918ca3d3076c8f447f18fe21ebe45187aea3d3183c036821aa3cf076c0a08329043605d43f98323913a1f2218fc32306f60c7a8f2c7350b0e0f3c3ac91e3a1fe06d28f0c597086214ca8a0c0852281477e0c1859b0a6d47762ce86870ecd45361f0914ca3b7476c63f83ab17c5476e1d0839b073a2faa8ecc5630aba0f743b546f5878216248be46ef8dea171c37751d78e6603248c0865f050e475645a87ff91421ffa8e9c6d50dae330a8e8c4bd096a02ec08651cf8c0a083a283c5070af1473636286eca17f1b1430086ec9e530324794423187b60f7c11850b787b20d1244bd0b7217e225c85850bfa16e413244bc72d217d07de4148896807b076401e827f03ed42de8e690b70e56412a8e6c72f0e52414a8e5c0b50219472605a80d48e331ce439b87808e2b1c542e78718a38f078c8e2c62d04612316462882786ee20dc413481d914e20728e1c6250ebe1c4a8e0c7130e220d0c29a51bf816a034a8dec1a501a5138e27186caa3770794137802ea34b01948d251b98656086a86bc0210bbd41c630d842b87fa10aa82ed0710e561ca482e5071a0e21cbc86b51b787fa01c421651b585d20e5a8d9c7210e3e41628d8c21b235f1fb43d051ad8b2612da8d5d1ab15b21b4c56951ab8daa1b5c58247e781261f9c8d4c8ab0f45469e3f6889090af464c42b51a587fa10ac04991a39082468645487a0a33f11942258d0ca33b379c17e8d7ca33713ec459885d914e21728ccc5df0e761b1c2bc5197986a0fb28cac3bf07d5229645987310f2f1e5c452442787fa109a8c9c8a9108146461958baaa31f07640fb47418e661d028c6c2fd0bce01040fc518b8dce1d3a8c4c1830b36070a06dc5a107c61db206bc0d7002a036a8c3c4c7023545f68be85aaa30b1ce42cc870d0ed545861df9160a3071b8c36e85dea3030eac32f8744a2ff16b48bec3ef22f722044418832a2f30f5c3b651778a5645d643387dca2e716ac27b81a8a2e3123439e859d0d1a1db41c286548ea31cdc3a787510d8a17ec2ef478980ae10723c3c0110f121e1a8b7c5ad0eb645b645d887aa2d70f843b751698bce07da3e0c3dd0ed11e463c887c08a1314142848578a2cf168c0ea516583c6188c12b822ca2c70ba41a3516187420fba82ad161209641343919054a2c34584858872721814586397872521711dbe39c876e8847100c211515f8806078402c802ea2bb0c3c18a8396a2b717dc20d51598bfa106a3dec8ab0f7945463028059083d20f643c883c8fd722ac3f347958f2a1faa05ec1a501790ab608781d485570ab4155839690db227443647d9a2a21f623cfc7d90f3e21ec2d651578e7208c4314862d0edd4556316822ea2a7078c1185151917a21ea8a7c15d02c200ba8a6c7390b3a1a5c3b6514b83c618bc11851498ee21de466647bf913a1efa40bc6c50dd51e763ce8816a28f15f41da91458e6e1d428a1c8ab10754506317822ea27f21ec431c8bd10c544f63e7887ca27722bc43e513990c622f445648678f2e219a435c83b115621aa89bc813114e1f423b4c7390ed144d61e183cd188144ce2e18712a2631f5445b512f8c4a1c4a896c8bb115944ae4579125874a4492894c34f07160ada893c1e503ce0e5a3a1c7330e85449639986d50e8544461de91108f331e643da811aa24720b43e7c8b10f9d1ede88983ea8f371e6c3db5121880e10242bc511f91e623bc017511d8a82137c27f511b89be14aa88cc2e9222f09b41d98396a22b1ccc1af86d507d61d04889c8af105930d61df83bd1869444616e8336a21f1804210510d8fca1fb645487ec910f23141f588358f3a20d23c2c785110e1702403c8a1100d200e45e8802a2171384289510983fe0982457c8b1115d441e1e083ef220b06dc881c82b220322f43ec50ff91861f8644187e0917722f445d50fd87de43ee45d88bd105543e61df90f7873e43d61f780c521e720cc0d587d58f361f52878c0c5035643be08d83f38f9e22c43d943f187e60d941f850ed873e06a2875c589078206d2874c655072215e2873c48d0969) (ReplayFast.packedGroup 6 0x1e8c3d09193114610ac21480ef0b7e4a028e2c03300be471296cc0c70001438e02c842083ef00cc305811703ee024a835d0e320d54b5e150929ea40f182c90352d58be2463c13d91c8a4d3015c934482590a62092961c5f7258512c625784b08bdf0bfc2f752c58c2a00cc08892c48bdf17bc0fc52d3888e10aa968c6130066045c8d252cf82c60c72966c2e9069149fe93f87a0a597014c93152c986522eaa963c61500c60454962c2a1012646bc10c52c388da107a960c62f0459438e35c90e2a57f010c17e81f8a57b01b4194821aa5770ba41ec8348a573157429b52b782c6442a95ac17d02951f2627087c8a56701142f892b105fa20fc3ca81f8a56313d420852af8a3e112421652ad845e08b4106911904154aae302820ca55323143ab52a78c0a082a952c14124a205d2951c28d041549260a080b300760ff4924850aa543012c103523380860fec0a091572465436e2cb8532a0d741ac86d50d3809a11ec057506ba1a61cbc835529f8c1e08fc10c515380c608fc91e42b5856a18a48a95169856a45a294ec3db069113ae27586c902954a6e1fc81d48a1701bc28552998fae06aa94bc7ff10194a562d5880f10f94a4e1748318a52318b4116528f8a1a0c6a946c2f109c508c613a85de81eb159c2b784ba81e708c4944400781ea001c079528b8a1a108a944c59f03854a1e30d83fd00d2076c0a080430f0e037c458522580da4892942c8230f994a0e2bd8510a50305b43c35207a40e10aa93fd19320e149f62cf83db03851e2e3c580f0a4f709540575279908e0c8c90f5277897602de05b80d2a4eb0bac0a552738c3e48b2938c2ef02951e2e3d7878aa4df1a8c25c526d84aa01dc8c0526b81661e1a934c50d221d499e03c804d087a170c20f526580f24502931c5f7083d36862d081c29b3f367c6d08578a4a30c8c008512987b244a2905c7831071482690285e50086224c8a18410a40b179431d48578c4e10f2265c8570995480e83891f9a40648328f8c5fd083d475e2b3856f096d4706247802ea3670de41a347f181e21fc410c51b19096462e3fb8218a3030ac48b4c629045944462ae9110a2af1efc00851498c5e10f28a0c621087944462b084b6a1e301c490550e98c5a470245ec46f240922c603791f0915708ec8d848a9875243c2453c613241122861d591d6913b078c8ab488f8e7a43a2446c40323f1222e038914091071c748d9488183b245a243cc733230121de39b918a90eb1ddc8a441fb83b207ea0fcc1d903f121ce1a89110843b076c10e421783b6085a216c3fd085908660ed82188eaf1cd43ab475d8e6a1d723acc7350eb110be1fe842e8e8b1ccc3a2475b8e6a1d6a41bc45b24a11f8e41b87e28faf20dc3eb47b9906e1ee2410c8831041217e44188809053220c42f479390521e4a3d4c8290f511e3e43c878e909321e442447cb90f21f2a429c8a110a52136450884c8ff322843fc47b591421ed2409c8a71025203e458880e901722c4405484f9162213a411c8bd1045206645e88188f1b22743c647fb91561fea135c8ab04d51e0e45487828b83223c2e04871911a1702437c88b0b81156e43b855a904b21cc2ad482390de156a410c8750ab5203e438855a86ef20941bb480d90460dda405c82106ed0b9e40782e68ff7202c173478d901a0b9a135c7fb04d500463c680108f171e2c00847838f0600423c7c78f00211e4e3c98010a41b01c4906434d880a0d328dcc451237108c60f18230a39f07848e744e38e76138a01ec5eb0079477639c91dca0e301c48385189834246228c6c24323191e262018788a2f31ce48bc5159880645628adc40322b5052e0d1814a8d971cec365427983ca09e23b3c7390ecd1dae39c876a8edb1ce43b6422d83c608b2115c1e30455083e0f0820e841b0784106420983c20822105c1e1041508a60f18228883b100c20e46558e7a19523a7c7370e9d1d3639b874c8e971cdc3a5443d880a10f217ac1e705e913b620484ec840f078410341c38342070a3a9c7370ea549861d68742883f100c20f441b8806106a8aac08122a9497e2ce9238a46f18ac91b521d80fa48728c2c3dd2309036e39c80daa29702148a551518806454292ec02f0ba208b292dc4e10a6549660bc802ea4af01dc0f18255055e08b292ac5610975481602684052409494e093810ca3ef116c8fb5251808647da927c5fd244544661ec91188fef20a43fb5225847a4892926c10d05b2472c05c924b8d660a528d3d1a70c7545560f1834322a949263c38842a48f15bc29e485b9162216a922c129021947de1fd85e523ed490e0d781d4a403448c1f4450b87fa4802283c50b0a0d49060ed82a1043110461fd84108437076c10d522583b6183c9125219876a0e5a904c1db24320a8490451c58222024a7f3c08103c60d0c8e24fd59faa3f9a91fc60d085548f601a8094a477040c01752018a3e10b28d0c60d24011eae8d087aa83ef1ea40fb863aa4731a5c8b5521b90760252297c52f243512c62588578a46f101404185310879479e03691e6a2df161c8b7523587a20d2225ec4030bee013420f44b9897215a425e48a391521eaa44dc8a31135207e45e881f06ed48ce0a0923189ea010c0ac522f8b2616ea916c6c50e2121164229218a4570ed418c51418652483228cc1e32281145628a855f0a31185e03886168843)) (q (ReplayFast.packedGroup 6 0x68c0d2880d22be4fba406c063042201fc03d88aa8fe30ac468d8033022e03bc6798dab0fe2394423282450bce46bc6e0806303ee203404951af81de356c0d281a100fa0abc9225071855e01f48c093e28fe303bc6ad87f1243a37023f8cdab093638048388391017e0dfc14a82b11a3608dc3f850718562228e9f68d1a8fe30ac468d80630066045c0778d5b01261e848c987f102524f3a3f8c46d20e23872158c0ef1ab613042bb856d24a60acc15884b48b7b068c0d293ca81df03bc68d80dd098215dc2b684b705634fbc03c804d27a211bc2e5841e81df037426085770ada12ec6ef85bd0066044c05981a327da03bc119824f04ae47146d58e510f46179c3f581f9093617bc8c682f71c0239846bb80570a1a059a077c2b100be460467c80811c3a363c1fe80ee8b7b37042de93ed238a46bc059811300be37043f88e5d1146363c9f591e927e31a8c72853eb8652377a451cdc100be228c9f691c50f42464c8388e1d27e21fb410d832527d54fc630786191ca2399491b846d27df126c70053ed88c639029f5c7a12326017c0d181a120e2387404181970a6241ac04b8dde8fe30a8430a87f0914737042dec23b1bbd03b60ed88a30fda086410b80ed0b7a05ac3c153e98b1e06da9f3cdc1047e3942929c1a5034201cc92953e58bc608fc31d53e38aee15b467c84b49aaf08e47ea4d25875a1d1267cc085258133d667c8cf50222044c6874cf599ea04546994cf999f2349408b8d56a7c306840ea52d1889a4b42455cdc11b1e38746ef8e330c3611344555157a2ae05629efc51f23454f7630d91e6a7b717249ecc5cb005d4f5e202856d0aca15cc0ce819b0a2235ac29a8d851b96373c6ea84f527ab147c52653d3880a12d29e8c1a3034a100c026802ea79f033c55753cd819e2a529e5c1e1009600ba97ec58f25f94f260c4819ea78f443410c537380aa4dca9e2c0cf154d4f0e032842ca78301949dfc24101294ef611d8094a777173433753b986562e729dbc4431c814ed62558d5aa767018404753b18b124e029d7c62304594eb620284be815702ac3228482a7570f041f648778afe0ed443b53a9819e06aa9d3c163033d4e9620484050a694e8e2fe85fb0a1d4e861f6939f903a20ba9cec73d0ca7194c2bc4193831a064c017539b8b0e1cd4407539989c214429b9c31726e54e5e33386610bbd4e5636f86e50bbd4e4e2c392e922da16aa9c8c5850b0e332a9c7c5cf0b861bc2974c3c925d14e369bd938ba27a16aa9c4d37b270f44f42d647b98b5e046c3dc8884a70b023408f53838ade15a429b5381836e0a263ec85aa850b0a241b48284a6ff22ec88083cf269e06dc33880dd097d491e2cb9247097d4df627085970862478429a91e58dee05a48f2537b875203140d553798b0e16245b35377a1063b2c223909c81f303e421d84b8a6eb0e7499c53738c06083a9b8c597087612fa9b7c07f087947568ea8878a6db1ddc9b4c68926d14d46386935098db0d7c1ac8c6ca6d70f7438b536987c21db29b3c8af25e94d961f59363a1f61d623bfc57d0efd4d8640182a2a6bf18b4115535d84c622829adc4e902954d661d89144a6af157c29b535580fa08a29a9d23722920d1a9a8c18906914d3e1e7858f0eb54d3617c881ea697123c05e53498bfe082a983c14d260d4d1e1d492e70db61f5c45c93368eff1dfc8a248c58e6a1bf416e88c50eb14d164529260a68716748bc42098bfe08229a0c8010faa06b299fd23709714cf62a585a6a677082430185ff0ea54ba62c392e8a673098c14353378cbe1d0299ac4df0a8214aa112c225216d4cce33486630bbd4c3e2c5930ea6630f0c3ac532f86ba4652996c3a70db61d0a971c58d079e1bec97192f4a6230edc988532b83fa0c62994c2e906394c9e41088b690c31edc3a1479d86121e7443053258dee05a41a553238b1e4baa990c3eb22261d1298fc1630a2506e61e3858d02de1bfc0dc8337263b20743ee53118afa4c4298dc601083d4c66115914b0d2612e298bc62904554c5645d875a89cb13940a553138fae2182988c77b26054c3e37d8758a61b07f418d530b89c214d2984c4390bbd4c1e366831ca60b084c19a4c838da61b5464153038cd645128eac8b710be169a141d1d505054c061e683cf16794bfe2a285aea5fb0f3c3ac90ff036d44ae89588bea5f7154c27d52f989c2143a97bc6d30e854bd63699260a5e744b43a152f18e621e5c46052ef9042230a976c7010eb14bae1e492e98dfa1d62970d2e109414b9e1d180cf25cb055c0d652e3a25a1d62970c8530fa54a7e3018208a4cb143c02b91f0a43701541034f9782d21bdc1a44e7b819e197c73d8ef704823c3274fc5f904113a3610482070b86004c1164e8b9f2e3a34038806f1d153a367cb8e9f00da3a327cbc06100c601947cb51a380c6114430d8095234610b223ac47524c9486637886eb05d2486215ac07d056920362f380370f461e843f587ed110207e494f83a304c6183c031929f04360b741e282a7100e20322f6c039243617b296fc035247a20ec8fb515d802a02e48ae820ca2d301f48b4429f8bce00dc307805f0f461e843f587ed110207e494f821b05ba0e8c14c829f25bb207c3fe8286a5b700d422e92b0a1c7181487152ad8c0a0164956528180aa180c18b820c8b7f181402c8422885309e41cb40ef8122) (ReplayFast.packedGroup 6 0x380415987f11a7e02cc1c8823302d203741588dc1007e017468d8087101a1e843f380ec901b00fc02e808e8723024c71983911a36203409c88a3807e01e41588e1d02d237042b68387071a15cc72085351bbe0d1428f832915c5203601f83911a3601e470e83fd056237040ed80971c02017408787f11a7e02cc0ce8e411bbe35dc28f832925490e4604b8e010722043c08887f11a7d0e4615880931c660e4435d93e687230ac40b4803f01ba02240438dc1012638cc1c883870566203454b84a9056d20360498e330fcf0a8445542b1825600fc0498e33010a01dc70e8d1b08a60ac2095c0931c6604f401f812b010a38741fe80811b1e01f46ad88a31a361f9c04b8e0100ba06843f88d3f006604448e280b3151223b454e87a304421e1c0b58ade8257228c68d87e7012e380401f80931c6637044c18d5b025601fc03d87f11c3a363c69f80331019260e6e088a31a361f9c04b8e01007e260c6c780831c3a186c15987f11a7e00cc08891a4930703746e088a3007e024c7198169010e04f44518d1b0fce025c700803f00ba024c71987f11a7e4b14455c4a91cb9228e3f381a1007e01740498e330ada15cc039807700f201d409c8d5b1b8238746c78e410a6a186c28f850b16d22be442580e723151f9e04b8e01007e01740498e33053e346c039807700f201d409c8d5b1b8238746c787f11c8206740ed861b1a7e49246bb429f825a0a7c728412d848e377a04bc12d007e024c719856d0ae604f404b8d1b00e601dc03c80751ab6370470e8d8f1c8214d430d851f0a162be442192870b7b06746bb40979bbe024c7198097048e0ac635d8e50812f00fc04b8dc1007204b402e80950f42464c720803f0102363c0428e1d0ada15cc28f850b0a6a18345df82571ca1025e01c812d007e01747208ddf056208ec9de8d8f0f461e8404191430fda464c70e920f012e1cbc7308e651ca2187c36290f0856305a40968e41056208441c3838d1bbe0d1411d832917561cbc12e8e50856304b401f8dab046e17c401c805d0026068c72080950f46450c3f58411256207e427792111aed04b6158812d1a350ac601f8079276e387201fc29f1ca21f9c700803f08b6390201fc2b11a7e0a7c72882b30fce38042de88a31ab602cc2f2803f07f60e441bf88ab1a3604449e788ed052a01541008d7715a2055c0a7841100be482a455c5bd0fce38042b282b11a7e0e441bf85730092012c72085111aee0a5427a80cf180d228e0498e33034a0684256810d095639741578e1d0c1637042228071114608fc11c8d1b009636aa2dec7e71c020acc14f8e51012638cc0d281a10b7a12ac0868e1d055e18342228dc100e2228c119823f015e346a2dec7e71c020acc1588d3f053e39440498e330722068c1bf81a51ab622ac222845f1c3a346c20284a9005e16f414a8cf291571f9c70082b3056234fc0d181a5223e044468d80af0466096c0ce8e411bbe36ac9598d768fcf0acc1588d3f053e39440498e330722068c1bf81a50806457c14a87e7005e22ac7208cf309523874227911f018a260a679cd5b03c637041c883871cba0adc15088d9136303144b848ab85661f9c14f8e51034a068c8af8dab080600bc0f18dc10472183c0498e330956387403888a3089e3902451c1a50342228a3f3c1a50346457c6d5829f1ca2013468d824507220ac41bf8295056634fc0d087e71c3a18342298065279e04446ad88a3821a0a5c157842b236237023f3c04d1a360e44158837f034a068c8af8295056634fc14f8e51012638cc2558d5b02224f3c2338e408f2b033c55442b1812638cc099829f1ca21fc470087e70062011c028804f1a3636ac6bb8245056247dc72042b18fe2380441f87950562377a3f3c29f1ca2024c71987e71c3a12a472e860b080a1fc470085e50346069406891e9005e12ac13d8dc103c2356c6d580690542011411c88aa8fcf0a7c728860d0fe238042f281a501a6035c018804700a209ec68d8dab00ca09148c787e70fc91fc602991bc8fcf464c96942b3812604f471942b18be206948c792bf04f635dc02780d0853f024c35d8e32825b117472040ef88a23902049c5770ada130415984b701261304159856d0aee12ec3518e5108c23902049c1a5034603bc69f87e700a6100c0498079005e11bc1598d5b034224ac09680d7223e02bc07382b91361024e0778d3f0fce014c20182b31ab60ac46d58cf31a3600dc08a805f235e1fc48f48dc11146024c963829f27e239728f4c1a3034a078c042802e8fcf1f9c8d7c2b30ada15dc26084b68fcf0ac46d58e010be201141598d5b01de34fc0d291af021e04bc68d845900be1fc404987e70f4609ec8a180d9009e35dc96d8e408fe308cc15982b11b5613042bb856d046e370404287f0a35f13042bb8e010566356c1588dab01de34fc2b680d7237a09ec00980471a36045422c805f0fce08cc11b8dc10fe3460425d47e78be201143f3918e85671fc415948aba78e463a159c0ef1a7e048c1588dab09820acc0398d1b00fa370411b8e1d098203bc69f8123056601cc68d82b11b5600dc03d8d8f101b4f7c72042b38aee15b40d281a1021a0acc25a47f181de34fc09180d7034a068403f82bd02190ac60778d3f051a01440d280d881df13040778d5b0fe20ac46e0824f20e10ac63f882b11a36045c0778d5b0982))) (q (q (ReplayFast.packedGroup 6 0xf6c1cb518b99e2333c1d0916f2315469602892a2a3170e841f8916107de0d8c1ac8c6707822f3c659821f16fe0ba44eb517787e245be416915d8f9e20328abc16f0b1a06d28a9c8b722931f54406511f905a446e3e7937aa22b4dec3eb88b910f143c617490d783020d22838cda30416012c244505da6f6307a732c38b052939860a681a88d0707a4142467d8cfa1a0c2ef4e5d85d24a72342c597097519fe33f86850bbd39460d2915c83ef11940fb4e4180b20342719c73522dd346e2c98d1a8677111419d439184a20e421c6c44b0719387630793e49c2b0e849904e1180c64ef2700c451278121160358844975716145d54dfd87ba4d426f7c3b32619378e23391529bbf01bc9574dd580c64b5a021c04325610b9e0ef82e68f1b077c3c647fb83be1fea135c1dd04d5373e1d493a89b1f163c6c74d77879235da6e0c3ad035536f622e920e9b670eac99b4dab874244526d3d05d0e3a1c94391905a9ad7167c6b544858c0212126d1c059254d1dfe1d8877e897b11ec25e4da1810a45226cfc059239d36761e791011176163c6c781b50dee05a429b4d9987da448c9d44d95917220d48b04d8f879e1d626c5c3ad0f9e22bc0d4930724c136161da81630dce0c726c0c21f216d35de2c592ec9ae7163c88088bb036a0cb43ac4d6b87be042c0e14d658b0e16aa6adc77922f1353e2ce83e301f61dbc99f87e69a7316142d54d379a7234dc2bc4d3f832a49f269dd1770369346e2698d07897615842dd4d03816600ec8ab4cff8b5633ce8b68758975714fc88d4a978b420f8c3b549d783020f6c1a249838d0e036a453c3a125ed20e61eb883919721ddc4c183d7107232e42ca88a693070f5c41c8cb915d615ec2be8cb51976031c1d681ab0fae22e497b48ed875a06ac455c7d711721d12453c4d30b75228e3bb85ba907701f48e3407f80fe12ea41cc3e307ae459a3cfc79f036d203606381aa80ff472c03f84b48fe30f8434487688fcf0f8c6d047c3877a098c1f48377064e0a8a2f2cc410426325a2dec07724f51046025825b00b90cee01c85e50c1a02543d187a12286464c208854127850ce619d836d0671121602b928a88e318b4117439180ee18b4956438d80e2481a159d1a704310ac61588e151c2211546f742b1856237dc2248df28563110c2208e2a853f01cc25b429380e2229a129c0450be2463a099c02321ad03b6386853c81270144049403f807e1abc07640ef80b20172076c03f0116094c07780ed026503be68380ef1a2d094e045823300ba1ad4095823300264604129412b8256345c681823d1a0d07ee0fd8cff1a0608d468342538ada15dc83884ba825b1c341a7412b825604b20fdc1fb048208ec6ca41fb9b6608dc6cc41339bb609146cc40ed848e03b2096cddb047e36ca095c247047636f2077c243048e33fa076cd170482369a049c5ff0526082a045c19b033a1abc045804b0126025c6ed8da7046a36f204bc097048608f46ca40979b3208e46d94093808e04dc025804d006208cc04b80ed1b0a35ac6ea801324da378c305804d1b9600c48fb845b1072464c3e1850b1b9e4b0428c8093055e0c9428d8d4f00ce487a076c04b04861cbc6d1409786fe0e3418c8d8b1ae6376c6d38d3b02820bf46fe85f11ae615942b985111c7a48c427a879115a61fa406281fa811708cc0d1837f0aca0e342b981a5012e35cc6ed808b0632369c11a82fd1b7a078c03b93d1005e37f42888e3d09ea275a04ec47f015d025e11981a3034a022c04b8243047236cc0f1807727a24f5c01740978aee068c2b685650ae606946c08d651b3208f46ca81e300ee4f4401785111b3a10149d28da309ea4f546cf4093a4da15dc2b692c122920abc23984ba8117012c02e4087834606949ed405d851e4d2201fc03f012638cc0438d1b08fa017472840879c82025c70e80871c02022c6d58045007e10fc2b68573013a363c29a80ed2782377a076c03f0112025c04384851c3a38040458dab0be2011421f837f0aca1e8c3d091432326483c20891b90a1639842778e650c2617d436292731cba1bac3af9144813b0a7c04b8e1d00ca021c700808b1b5617c4022803f087e06646bb92b1107648f204bc0871c02022c6d58045007e10fc0498e3308e239441228097012a02746bb808b1b56024c719803f08e2394412280871c0217c4022843f03461e8c8a187eb082207e444084ef05ee489c0678d3e812f024c04b8e32813b022c6d580931c6600fc2388e51048a39040438e01087e4b7c04bc05f2769022e0438e01007e10fc0498e3300ba394423e84711a36387401c80650116025c940823304a6025493f8dc0812f017472880931c66390404580870ae6159428885f906fe377c3938e650d8a1bac35b914481173904730872d1bbd017602e8e40810f024c71980871a7e04cc3f84087812638cc01f84791a3611dc728812d012638cc01f84791a3600cc2358e1d00ca11dc728860d087e47f202ec72f1bbd00fe01f812b00ba356c03f8073010d0176095803f00ba363c03a8083010f346c0778e1c80bb025c700803f002601740438d1b006e36ac302841e810f024c719813b00ba228c09580971c02043c04587f11a3634fc01d85bc80bb04ac04b8e01007e0e4402e810f0fe234fc0888d1b00f2097c70e8e41089e394202ec391007e02740498e33012e) (ReplayFast.packedGroup 6 0x45de8bb9321873e4c82a19c39f077e4fd2328c65104f109d613a92b2a70b13149c254318ade14d294ed29d0a6950b624694278d1a1952a11c43109014fce88080e70362155c0db516f873e45ba986d21310194a962c6910697972f2c5cc47498e9244849ca489da2421d4215ac89d056a481a8bbd17727e6043ca1182e9261a4a94a138cf1076a07540d082ab13ad501e0468118a7e71ce439b8cf0a54b4c34a1182e927e64a9439b83b52862043ca0381d4a7ef1a1c9fb540787ba06840c080db072e1f9c33d80b8a7e74c34a1182e9021e0ecc95287370cd61d3416586df0dca50b2952d177261a043c9528cf0a61b508c17491770e320e7c9f9930d280e1dc460f937b0f9e20b41f783f107820d8c5bf8bcf285f087c4eb5407873e4eb4a038b7ca61b043c98653f3a2ee0e7c17493f3285e1dc4a18cc6721f2307aa17ccf118ca30746fe83bf04c633ac1f7882b2202200c19c8b7d0302275c3f3821101ba0a8a9f9d177073e4fcc3b88c6722df0efc8b7542d83aa06840c089d707b60e5c1a4862d04e204cc11653f385d233c46328dfd077e33ac1f7882b22020ce45be868727e5508e8bb9423283e32c4659914d8ee24532a15c35928530e7c6cc5427821e1a240ea542582be0c62a11d27f28430e7c8b7541f86b250761f8941b905a1f3ca0cc39f1019505e19091510a2901fe2ce868700fd50565cc80e7163d504e0cb819ea82350040ea540f81ba503621884b8a7f74fec5fa44a5898a10342525409a3c6363a9e3cd8f1f2e06d28e3c16305d64f8a8bbd1c7058645da9dbc28103d20c7a8bbd3c7238e45dc9d693b728121f3c416940b86c60fc2a04c3a127de501e1e0916ea76f0e845c793b7163d501641683eea2ef4f048bb540383361f9c0ea46898d12036aa00c1831ad54ffe24f9032a57f1a5c95f53c7857a471a986d3e12231471e8e3930d07424ffc1e193c6a7ff319c8b0882d0f9e4172986d1c707424c346339321878645ba986d30d26414ff639e8271072d4c361df930c8363440440181b1103d4fee9918b30a4fb163c93e52a3a546047292cc17f24b14fe603980aea7eb4ed40d451c78d0e4fd48e353f78b3a1db28e3d1c711422f728e3c3a1238d4fd6990873f055a4fce1d983dd05d21ce40d092070302449c38587050fce0ae40fe8def0632056c0af8163260e172437547998f321f7a9f8d37b182d4fbe9bd8b30a7db4dec5ee53eba6f62fd29f1c17909c94c1e0839306a7b705bc2c692ed87d24b6e88181b4a55b2064401821306ae4f6a5e5cb1f06722f2a91dc37305360cd28e7c3cb036d0426084923aa38b068c1759116a37337bc8c5c319143f1b340a6889f875a4f940d44889896612b423f4677820a4b6a31ac201084f057c18f41b9a3724ab48dc91cf23160ecc16581b905d20f7415e8dfd188e331c2ce86870ede1c2c6c587db05722d8c19cc0e70796471215cc9d703024bb411641b9a372473c8c582bd05962edc0dc82b916c506e664e82cb176e0d6c2678c4701ce084c98c81b90d721abc19c41b985962edc1ad8687200a133c2ce90010c1618d40dc864920061acc8ee876d07064f8a0dcca23143e10fc33b8899113e222442482e50372331c21384311ff54c669aa9318857332741ad86870b3a288c50f83e301b6481c15c889d188e084c80286b30d72400c80085e30c92182c1d686771132222436793e7901a4f968989260a6eb4dd49e5c7ff0fa546e68dc91cf23164f2c99053e387661afc147866906360c6436281630dd54f061b193c0a7b74c141b982a2a7af1f3c0d453cb87424f2c99b930d278f0fbc41687cf26f64f1a986c2e907424c329eac3ef1b1620b29e9cd8b0fb54f46040822ca7970f7417489d7030208443f3834901ba01f4385822d015a0b2c9e39361274e4f2a9b0c3bf22c2098c9b0882aa79731649bd9131114d4f1e1d091c717b94f0e375831ca3734ef415e88a117ea0d648dc53c186b22eba9ded3ad03a94ede1e090f4a76b448c1f753ad830235aa9a8d10307dd4d2618f8da30a294cfe0b4819ea66f0efc1e08b42a6430e8493f916fa2de0fba986c3ef105a0ecc6c55307820200ba44ecfe7113a4bb603e87e6856b0ad444e808103854b7e1ac8b58a5b703fc01752d7880e4eb2969c2ed0d954b1e4ca89990bbd4b163a292c1a35e22e295fc3e1240e0ae6136810b1ad60ae48aa82b6a567123432a52b185d600ba957c5a10332070a952c68725490cbe35f864505b106c6151832f03614ab688a8c0091570eac455937aa54f0eac32f8745116e1f549d452a581b607528fbc70b23ed4a8e3cd8832a53b15bc25a528b8c561c5a118d12704620e5a943c3c1077a2d6293fc3bf24fd46e61d091b917e945de1d0917686730f2c34384cf0b3a2884512917123ba1db435f86f707ba190431e8c9d0bbe084c3818cc70b1a05bc0db931d067149fe1de8c3aa4fb039c0db527b82de06c2209c4130dd2181a924c5c70b861c5a922ce65064148c61cb912704e2177a913c40727a5355e6ab901ca4231b1c2ef520b80ee08a205cc0b904f1481e2d083e30edd1a5634a85dea3ef1c142ef51cf992631f41d091cf057a22845f451e9a4c205343668514a39f30b48e3d16f22c147162c681b6a37b0f040db51b9877a46c68b783eca317462c64a48a1874221e445088b906de46be41a83eea34f)) (q (ReplayFast.packedGroup 6 0x39480483c501ba3d34109947c9d0739ec60f481d8bf617d435f41ed99b23a0ca0340e581ba07bc80483c51e9a084c152810f011201cc0cd8119023a04342608015017602bc40e81ed01ca5254218912f0a713a0e0628c1c903b031460f40e5878a49f407287db0e021f3c9f8433d9d363a3c1218ea483db031459840e5878a49f43ed87dd0f9e20749f8816f067903860dc80e103de40241e28f4d01ca08ac311920b07f2523a072c21306b63d22070c1b901ca40241e280e081cb30ec63383c901c306e4a0a8e831e96402407380e501c207b2741c6cd05c706e47b442a58f661f3c3d8910127de49f482e41ef9876319c1e481ee84d3043c0dc80d683df319c5a193ed24264fa20f6c1d904262df4598893d16fe4fbc39983ad04c607b40f787cd103e200c17182e504d20a943c986750b8104ae0e383f51d0a04aa6a6c55d0a2104ae741810f0c0606e410580150026043418b804b07ea0c3c6d181e9075e1b347b48f4b025608b42e785cd0dd609e419383970ae6159428843278ae2158c288412b837252941a381890d8a1c4493985cd04f20c9c0958d4d1aa20e5a193c327179935360958e871a9a0e5a743c23d04763a1a741c10f0c0606e4105801500260434025805107ea07a436682291d063a163bc93f69d073e547b48f4b2012084c7a48edf0d763a0a08bc1171d0940269f58cb316b240163e683cd220249f27a6cbcd171e2c7c39983ad26f6098c0d887cc9d07084c7a682471d053d2e0738b7d27de2cc41d687d3018a098c3ff82809dbf3b7c7a581171d053e565e78baf163e5054a4b4f6998ca2f749f687d7117236ca758c6ff09be34ee2c68d3a83730b2c0dc4e7d8d1a39f2458ceb103a918d61f9811e8623472c00991be838310c429a41b9859a06e439b810f22ee070418882e903aa06844eb911721ad0c4615e82cd22ee06e40e08a21144a0ecc087866b03aa4f8418886350e9a1a9c35e935f05d64702188c2cd22ee06e43738cc10dca1b7c08781c1144228940ea93e126be0e2c18888b10ee22a5c2d0876d0c4a19ec9ca48b1835e32745db835b188e084c5108a25199e1bf4a3a931720123da480294b90e2a18ac30f81510cea146c0c18ffb20023e5431c88b0a6bf0b348bb81b91442289439b940902be056c758c1992941070608781d507b60f7c087866b076607540df81c11d621d343a986a70d7a4952758c6df0dca2edc64e835b188e084c08783850706288451281d507c606fc66786fd262e52e4063946d1d62023465c84cf29794c5e98b912f20113ac6758935f1d3551b61d9920b033a3bec1468318844b167c8904185830a0892a24c80d018e0da4a24540987660e5c1458318a37316743b6876b0d1a47da73ec69327290f4e1d986e50cda1d320dec6f702d250220d3c0c7034d06e60dc81bd07a60f7c15644718a7201dc23841bd837206f41eb83e3055906f60dc838328da0ecc0de81fd237106f608794b328ce2edca3c8cf9199e06e4a5d83db037e06f464e931726be08a49058539003a004c66387010972133c0698cb9018e023473e4493892613eaa61c6fb25f953060a694bf875a06a2a3cc2cb28ce52cc62381b9176e52ec1ed9479193952f621984b8a8f3084ca3c54bba9660ab2a5cd333296f4acc2ef54b5875a2032a59c3f5037152c62b581c2a95f1a5c15b51e3879e163c8f1934ea95b042c15b41b9857a06e2a55c3ad22b952a62228ebea94f12cc29c54a585d20d12a51c8b90e8151ce45d8d76a1af51cc174822d0c5a435aa50d3072511527e38b8761261552762ae8561097d526e35b869f09714f9e36693e6864f1bdc1748327282a2c7c38692fd179d51ce03e9472a9331bac18d4e518aea12fa5e5ce5102190c9e9e98bca85330c9c14c54978dfa4bf2a4ac4312927165c25a5457a8ae3a9a94ec597253906e616681b89d033a0474282431d0d5246316807d0459523e7448f63048e3d5aa46c6710971522e30f8712a91301cc05780150219521e27b8d02a90b16341e78d7702de478aa41c3cd261d4aa698382eb072d0a661e2832b05324aa2a40c19b069151ee13892b283730ab416581b928ef0ba40c0947713ad06e6165947528ce0b2c5db8c47193a51ec0dc547f829a067a0dcc213037251e28e0c59f260e070c25d817f238151f68058ea704823f3a0dcd46728da0bdc0878755037232e4046835b1d3551eea3383b328fa08041458a21144a51eaa3ed46714422894a3683b3033a0c6418f838b0d9a51f4732804728f551f61d6865722a61d02a3dc1a103360674944930705d6052c2b88396a8f31e041ad900aa8ef0d24316822d00fa4a22a3ac22926aa51ce0409288a8e319c43b6546f8dee1d72a36d467059a3332a35d31726be1da2a34c0772521519e1f39176a8cb13cc820546387be445aa30c59707ba1c34a26545f87ba4fdaa2cd31728b11d1624e874484d309a433982a4a8bb475c29a545ba6be452c11480810a7151668a593550971515e74c82391db151562d083e30569514e4169160a8a30e843a1544f8e1a1dbaa26c6870edd512e598927d17b9512608c823b0545511e41583f0894b304460480c70949511604680c51811510e1cf83c327e951069eb882ca87f06646b5543da42649f2a1dd123232948ee91d8756a8730e7c8d85437873e06aaa1ac163063d39961d98e650631) (q (ReplayFast.packedGroup 6 0xe940ab81a8a2af0f1c8ab53c78da60a929dbc5c30dd94dc64569124a6bf007400980d2a2a7454c892512ba2564c8a9a1c24520cd4aae02c92aaa63b05bc2c68337263a06d298bc3bd10c14bc62fa86eca2ef0d448d851378742218286bd0d718e20d7464e50d786a60d5c63e4f53a26e0c2208dc3ad023637027a6c0270032034a787c7710d111a56341882a8d1f3c1c75581111ea50aae347869483731bf497840e181c20b0c08790d703aa3d341da80e103720ba415541b9a2ee06e46008f4d0e7e038464e8f0f10ea333c9bd87cd117635dca008cc69e1f45dc64e8bb70372300406280e1021e1a2406b8ccf06b61bf478794010e294c2602b8318a4e70ed400d939524770c7402a831aa46b07fca1251cb8b1e0f3c0da51c1876a1b9c2bf87529ae70f3c6b951a9808e16f28d3c3cf27d10aae0d083d90302275c15794b10555445e11e8ea6a22b0ef41f450f58bf217d418f4f4d9e9a435e16380e0a0bb10c4804c59728b917562ea85cd0e2d0816102831e9f2b09cc9a54f6986322f2c1054f4d837245dc600911519993d2e39e91a89e931f346e741918322062c0174edf85d250ba198c3c90b1e363c19881b49d4b1f9c29884b89d371a1c25d4e8f873a0fba743c21106893a162ff831a9cf712ec25c848d261139862c783cf220222ec9e34bcb8632180c18e44a58dee14f21b4c06f085d09a6427885b0942156427d41ed85d2469a095c0c90cbe0a12070c12b01c212947308bcb076a1dc474383a9018a098c0f6826905b60ba41b490f9103e1cd46674bcb9cc2129409583b501c21d3432b8bcb1d0d39862528e848d0722ec6c744a582560ed4070877d0e9a1d3c32b855d0d062f2c252869d1ab52f2e1d480c504c64dec143d3cb050d129634180e102560ed43be874f0ac215743a686670cc2195c43b81b9183e0f3425287db038e512a252c1b9132a26643e7884f034e12940a6831d099e0bb42ef867d086612d2341c0e102560ed43be874f0aba06e45ee80c526f61f343e991010ffe071c3418c670d0e356a341c0e102560ed43be874f0e9a195c0dc8bdd137e26ec2b0855d0cce2d0c2c783cf036e03745e5868306352f2e176867d0d6a12ea458c195294904aea33812a8bd70f0c1f7432f878a22ec40c923b103d0b9606282a984c60a02095c0e1037204ac6668c4718021ccc1d5937b018a098c3e687d30ffe0a040f4831f02be056c154831b06f22884512810f11610aa616d82e9103e0f1464e412b81ca0ebc17281c7025507b61d487cd0ffa39849db412b81c206e40f6812b0752098c19782db05d20aa2197c0c504d30ea418d831d03d207bc730412b837204ac174826885530aa482e8b7f17961f32154c3a90e6a207c15442e5875e03840dc8c6527da319c3e687d7117622e497a8c5902c60c741748c3b2646071c5a140e18bd603841728e851d0e0ea4062826326f61f4c3ff82870cae45dc3b881b9021e28945108e7b115213042628cb91cfa0cba742d177188d0b962f580e103723a147438263018a0ea437286df076a06e417b810f22ee28945108ccf0e6a0f349bd87cd0fa60b9445d881f0ffe037407382db05022d8c0f4867d0632035c0ad815f0b3e2884512819903860e149a5802f2906331c9b8843b28613a1e0dc917718013a166238bdd18ce1e161cf83c321e917ae0708e8485cb0f3439a82630f9a1f4c3e787d51006207c3da87ff105a0a9c15181df02320a1c14086750ce6018c11b85eb006e07e43f287ed04360b943e18a230f093a1636681b922ee33341528c009cf7039c4c18b6296fb33e425c493b8c561c4a403c70d259903860e380e086d30f141e68cb281c303841b488071cf63a1449d893f16f93a163ba83d704c6039c1548e838796440440181b7054e160ca384e7b86d2201c37286df075e1df41fa82d303da098c39b83a9018a4dec3e687d32202200c3da87ff050e0a0432b91450aba15842b291271cf624fc58f938516d63a0c151823702313a0e06e867d099e12ea73dc0e724fa0a8c08c8237179d2f2e88093f324fa32ca403c369137626fc4038b7d8eea39f49a14807a6f61f3445d91011686319c2c783cf036a05a46c786f70dfa30ec3efc2e9246914ae37f84df0a8205bc29543698372043c3be80d706d20f5c9fb436983722f7459883cb183e49f416987db0f9e20341b487df100e1ed406381b917ba2cc41e580e70dca1cdc0878b8f02320a8ca248211042608dc7708bf51dde0fd4a52807b179520261748dfc85530ea415442e3a7e60aa63e6880c81c30b4c07042a5a7ca4dea134cc1f289643fc9fd41efa7960a02095c1b9183a307c9e9944a82371f5ca5140e1838e04ac1d780e105d20f4418c81ef0236066417494a529220d220f7c0e107a23a1208dc1b90d9a0b8c08d81ed171e2f3c58f943d26f5046e366826901c20f4417181ef02560ebc17483190d9a0b8c0f681b9033a0664a52821119f2046a0f6c3cb079a2dfa08dc2a5023612e43518487055207b20f7c1b90d9a039c5be93e527dd038607080e587ae3a12070c12b0372038406e935503de40241e28f4d042603940ce83f928f910a605c839682371304267811a817715d405d848d08510aa6338869d055239ec4048e830fc249f273dce7b1661046e08d94450239039609583af06320bb416d81b901c203740f7935507f2) (ReplayFast.packedGroup 6 0x12242df93d90e2e492436284270845052637a8148a7b35294aa7817b27b2108aaa7c019082e47daa94c7cf1b9d1e9e79290b3216a40648588ec90c92185411f806300661e9c0475523a13642c42298ec89257130c49553198b3a4c6494883dd0edd4d16242831aa55304a405d527596322d845aa86ff16ca4d145af4b19aa460d8c1ac8b189d23057c02d40bb8d7a02ea145c28b0a3102ee3bc86870b4602ec25c86b91d213f261df93a89f8b05bc1444e9780f2012c05747d98fb206d2748c1d507c6481c95787e7231218ac0cd8181246e1c5c24486c5056b16fc18f428ba8c23682144c589051206d205dc7790b4602ec0ea41ff80964fe20a5cbef271a2b720a4c3f1105a20cc457885f1a7254a205dc6b90d66167434392270ee21de41f192070216052425a856f05160b2c05d814b056a0984051819d02020c7c36286eb0b964c1c92c927482971a1c2ce9207244e0ba4385818113ae078c92b8ea3033d02ee2b7810b07c606842ce922703c207fc98382eb01760c4c0dd814a85171ce42ce8687244e0f8c08582d9051606841d9912702023a8c732948f1f8d0cf674b8eaf1d2208e4122833c9d5f3a5c123823d06793a46748823f1f893a5e74b8eaf046a090419e4eafa00208dc7574e979fb23f2411d8e969f8f06ec0cf4ea382be553a74ad2a91d2a08e41228ea29d2b3a5411f8fc6a5533fac769823720410a2e0d083b3224e0a2c10092a8aa9f056c983554d815a120a276c6010dd5062e1d9805300ae49120a4c687240e0f8c3b8859d0e7218ac25781070342168c2c084b12a861b1c21e928b09da05240c594a524ae067aaa5c3bf25815526343859d28c20f7421e870b0edd551e1c5837d064155162a2854b197d4d163699344aa8714b42585541830614d2a9fc39d07422672a9ed15715b9129e27087c9094e14d2a9dcb5d09864152958d12725620e5aa9cc85f0b5954de88983f0aa6754cc21895358a96153c57b55338a8a152c58055318b9e170c375549983c2079ca4c551f8ac212d2960c3a125825142a8cc3c1077e5462a4cc5dd0b9652623dbc8a707421eda5b6d51f16da444c747552f8a8a54a2a96c58907821e7aa95c589220d2db6a8f887916d954a65b888a716f147562c491d4aa4f3c24825849b206954961e593b0aa472c6c1ad8b54aa4316240d9551f96561534596551da6ba2ca2a8dc359164d54661de8b38aa2f0efc8b08e8f166554562a7854b19694a2e2679495251612d2982c3c52609544e442883507e154462a58ab0aa1f153c5d84b6d8a9e2db25b4c5890b0a2da42a68b70a88f0f040db9101288d54362a28b60a70316241e09380aa1715bc25f53c3863a1b149e1550983764c1c17584e4a7872f2c9e1550790be16baa82c39d07422ada951d2a307e1540e25f84bb099e48daa80ccc910f22ffaa7fc5850a4d53f65dc83ab170d512e00f801302cd221e1e18887261d1bc62ed85c90de145c62bf859d22e21d2c8a2918306f21a4c3b64b7f87860f045bf403f8aca512c01f54fb887214f2a7cc57f23061d3aa7bd29f20e5534636b94d8a23b1b5c0ab93132239087e16e821ea743180c3765211883e145217cc2f929a2324a17cc6d505f104cea6a81330bbd435e86b8baf174a0d445db4f55877a4e827a2d121242215e2099c13300520432740ce81048e3d127a1cf431eaa091474042f585ea0e5aa7ac3790e9d1b2636482f4a9e70b7498ec3c7263953c62bf9144a5cb0e94972537183d62eda8ccd19926e153be4438d76a7f7444c8ca42fba7f60bec0d64635818e18d440653f1887214e293ec3cd24f90be63698c8c84fb0e8c13e82ff05f24fc2a76d29f04121d32a75c2dd29b153a64158e8ea9cf165c6ce54e587360e745f45199874e05ca6c0c62b2331087e13183a3101506f61ec821f079e163c6c081bd068d538e1af93d2a9c30f04a10433585ba0ef488a939f0669537e8819114a9bb0edc1cb53a186a24e82a6dc6010de153661d294d8a433180490c54d99ea64f2aa6bd2130671535601380210219534e332866d23ed3a1e1b982db1d0e0a8aa68c6d719c9533e2ce85df23ee1a4c3b754cd8e1a47eaa65c6fd0d295326a648c7d06b231c2a64c35f06aa327292ac55d24a90096012801701a5531e1cd9474a98b1f3c197530d873e0fba185c6cd06150cbe1d2880c82ef0eb41e5930c82e70b74197400982ee00240b954bb8862121aa59ccb90a9a103428154b18e6e15fc27084b10a6945de1cf9176a9471f3c9e55131a79644c499654078f9e501aa4bc181251112b625692889ea7055c7a9548f808e034aa3cc2ef06910cbe39a86fd065d51d61e1947186be0fb2a36c3bd078632caa33d1011176469c9a780dd28cd4ed61de93a987524ed49d454678ce20adaa2ec1810fcd513e3628712a897195c9ac530da61a49f2a24c3dd289d45268a48800a88b18842ef50f3a1e60fbaa1ec3bf28514a5e3b8898285f70bf417d929705014fee1d193faa253087c894543186be447e88f83f0a84b098c1df82a31016084416d89d6a82b166c0ca91faa8131bdc8ef5407905a17aa9fdc7cd0fa6207c3ff837305f20a029f9c14f02a61e4a9f8c82729454fbe892912d261d3d161208f44a7db1f5c45c912485cb07ac17253eb8312165c8fd53a1a74221ca9f4c5f70a294f962cf91faa7a70fa48899124a797))))) (q (q (q (ReplayFast.packedGroup 6 0x499405d85a32a9d49968e086e70afe1ac434d84bb0ade4994a97531f994a052405d85a3263d54be2b785610a254c7e0e384cf0b3e1e048e086e70afe1a6c25d856f263d32963598ca4a93f0ea40d451098b0e1d62652c1490b3e1a9c35c86bd0976158424685a301760fe43c095690dca559c25c92d7292e44246b59401246e3294a9995152a5e527aa99c58707863f9ca9984c72ad70e7c8bf4ca596363294a97d055099254ba884c2d92ac2353c13091092abd55a61da8752aacf1224a5e88ef084554e6a9c88c299e733cc2d65565873e4fd298ad31510f555662c39330a76b0e7caac4ca5997a30349da8ca4a92f0f6ca4b556387060de418d5561a29634fc6d0555f876a1584247875324b20c5c0cf4749876a1d243a9555d8752556e2c39559878645fa0a4c6a702914ad61e18e3280fb01f495a55578ad615d425a55558f361442aa9c3ad180555461e193a8a49707840f2924aaa9f071c3c0552f89862bfc9c98adeaa4f117c84041ed834207b2a8cc66b23813a5676490b121023a54a8c551f898623caa8cc45f12b5542620485db0ba21c4c29954fda9fa422422390a4aa03111476054fd88a6117c83c549f992e4e4c65e45eb874217aa9ffc5ff0cdd4f662618afe85d713a417553bb877e3a3a9aacdcf0f9e1f5c43e88b90b5e21e4257c4c3095d052635e8148a56b4d5494892cca55f1f546e74149a55e1df41da87370b4607540d0859f244e0522957c0bb0b460fe43c0527583125292929c4c3098e2a728ffd15108361e24300831ea38f17ec8ff866ea36717d42fc831aa16b031c57a505187864b027fed13b0e853f9e1cf917c9ee74ea460d4829905220ca671d37b1669062e02c818a96e315142a58b70971b19042118480963715142a58ce291df006400d87c3876a4e543a9479b8aba547a2f2cb8517222e34a428b148827161c67f414983aa06fc7e391271d4502ee0a482d50d7a02ea1ccc39f27550c4e7f38532823b05a414440bb8b3a1a1c08e80bb0ef2168c25d84b90ade15840ea83e3240e4abc58d87e6823b052416182cb05aa1af435c80bb0ee21de434384130626494c12d82550112035c2ce922701ba08cc27787390b4607540dd819d07c6481c8e380a326320c7c98386cd0dd21b842e99127083e1c5c1cc851b11de42d42f2879b023a23841ac88e68f371ec43d987b50f36200c457883110fe1d0c2d689c11452267450285570f8517967fe9051209a40cc7b986150bc942d6a9390b1216a3e1480c8fb30c16479a477c4c3098e23ba189c14905aa02ec3bc85a3062607526a7c1e103c60982209c14905aa104a66bc6152411179622d9208884f373c540441381761de42d181d5037602b49d3414981761dc43bc8427256a1acc35c868709aa167416482cf0826353c25d85610ade2ec425c8cf9091a489c0878755026204dc0b185110a261b3437486e1083e006473d85df0c561dbc1dd81490a8a179496087a78a9e32da2f2c54f19ad052674a81490bca1e9a209c59d097615842b7848d097233e4a5e8435086207145d884130b3a489c09b81630912144c37085df03ce067c19e831924ea46cc366888d129e259caa58956a68b373c594531985d20f741a24b9587962e5295ac129084d0bae17592b4a553170c9dd528b8152121a93ac59d0e2e065c3b7802b070a52da918c39f23ab0f041f744278ef2168c21381d4a2d7013420f50f3957a455c5624d99873e1bd2669c6e90635138e1c184e2977301f498c4bb19b46144418b850e97534e8c3374b6d802a004c08644278d7a1a1c90383e30176167421384bb09724abc3f3856f0ac22c6e31585310302144c3708716884f02ec2138b1b03fe4fe40b280470ef2042c5b683b305b12db63bc83190716492c16c4b1b862602ea257c4c715f9109e21380ba89170ecc91844278d0e041c08593190b3a489c90383e30376058c18980a52a1252942ee85d3251612bca4f431382c63f1a07cc85b09f502ee05d82d5017604dc07c428ba7fe413a07cc6870b3a02ec26a92a90976123424782c9059e09e435c86b3084e12e4145857709161dc43bc90f31a9e04c407c95152a320e7c1f78b6d105620b488087cf21d605a40cf830d829a43b207ccd4f01f20cf41868bb116362e1c5dc84c323a90c361cf86f516322c5458b83bf1b3105261cf92c10dea4ea459940f98b7e353c212859d244e1ce43aa9527163203e40cf8169246e0a241dd876e81f316fc0f0810f02be056c189830d005e0e5c07c83bb029128d62a7854b146917962618bb08a4715142a58cd28293148c3d38ba9029254049a2871d2042422476984590bc943ce1ee954901065292213c0bb05aa1a1c05d84d5255212e42188435084a16743b887790152109c8b5876f240e4c641c1837907760f7435c82cf21e5148e1b5839f24ea162414485ab10f6440443188230a462ffc1d58cc88a47148c9ec5345829249d42c485ab10f621f488088af0e86327c8ab8cc8a1e712242df90f32a8a0e7c1f7882b105a4404457952f21d605a49a2819ea1e73a545d4cba9073e53f25d4c1492a022ed437f8ba88ec70e7c879442781761a1c26a92a9097252f42ce84bb091e12343b186b90592109aa80c14924ea16242d5887b10fa440443188af2a024f66293915709be32620a4c6f516320522213c435263202a4218859d244e) (ReplayFast.packedGroup 6 0x377411991f30fea47b44458d830e3a379c9b9923d1ad9222e12e80031bba08cc12d8d09051e37844458d8388ce3762445c5e31b6a361c8f987ed1122183c31d40038006222c12e8d458e4e38fa445c7250005142e2338dba800709741c78389068a096c119873b0e72000c285893b1a41142e202873d0aea0e542b5856303c2142c6df8d831b8e01843158d812b36180c6db8dc51d1636ec44587a28a17018c285862b1cb2364c91287f523da35142338e489d17117c8fa450b80c6101439e873b0e720784acd85df0c06142cad78e8b0e3556be3958e6a9d171cec2b587390ae21c4c29b450b8a1637fc72b8d29807202543d18e3f1117450c6de450b8a1637fc3f9c45d1c7d142e233845f1bf5000e12e838f07120d1412d82330a16566cad58e8b0e761ce400187131a41000e3f980031a511fce39d87390e26364a001c3290006222c9128e1a80071cec39c87f30fea0c8c8f68003012a146c01c871b1c1534a639d87390e26371a285c25b1d16097411986092b5e36fc6828d831b72114c694850b0f4134a622992d9012a34a401a828d1ad24dcc3958dc48a17464c2858dbaab5f096c745825d046656bc3128e591a42364c7118453244a1fd48f68d45a5b202543958d45006a39ac14693731afd56be12e838f07120d14318856b0ae214d439c8714ab5b119c70c4a0f9c1e111c69149fd941e1bec4fe55abab56345470c84471bf556aead58d0b08a237c2ad5c44308ba3432ad3d5a71bf6115c71655a99bb2113c6e855a788b611846fa55a59bda1c9473755a38e461cbc6f455a1ab4211142278dfaab43386422d8df0ab3f1c943918dd8ab3b11bc20f559b8e7a1cec0f084030c0a177aaccce1b1bfe111c68c4f139e2611142278f169e273c4c22d8f1e84a301dc0258251015d565e300910a8567183c1595533878654caacac54b1ac9564e1e0858922fd1e7e2c4879eab170d6488a5589ab12562c763559186522722ac7c0572b1b01340cf547da8fa08ec11a8e98ab035604851907f08aa42aa7c8c2fd05fe3e42ac5d07f08ba42aaac4d5891dae111c84855898886114475e5581ab02424422090baab031094224958092a7254c4ab835112a1561e19287ed241956161468da2a0db127483651b78c3646daac1d04908864102ac0d0870886428aa32d46520bd55fe29f8d38a6c70f0c2c593630bd55196a329072aafb1f3ca5f557b8b0e54e4998557986f20dec91b8da1068955de2bd850ea02f405c2219010aaeb164498555738ace16eaab8c58719e555b68368ff5046a40ba7f6d05f1fda090476b555387621d32885c57b221554ce1d08d65082621f444288af106a52dea28872107d9504e17492cea7c72294a28537f8d26167425a535387360d7c4435315879e4c3a96bc39b28e14b562c2927b8a8a16aa92ec3a503513d0ea5b84b89d033a047a151ff879a104a295c58d0a550cee032833a9c0300dc70048ef873e23ba8d4c3c724f53e5609791a88d2305749f1410382063e5213ac69104e941c602292d49d2b163c9bf48c587922312748c08326a51f661cf87d8923b0f3448e4cff8b0e4c542d54bc587860efc1de8c3e976b53f4a918b939d72115c7694b55875206aa0a4c6a7029124ae1bc834891df0ea4aa9474996aa35dc5b343e587ca28ec29f8a388aef080418c448584023a421f2c5430a9229320a4c14909aa02ecab686b30d720b5416482cf0b461e0438c83e5090a165c9138189038a470409484b924aa1a142bb8cf9087210c4ab4848d07760d2c8ff86e5272a23bc37b820b146a3a54495833d0b1233fc4b5448587ca168c24287808a47078c92e4485838a0ba48e083b5025212e492a8cf92ad21b9436f84850a460c640cc834b0bcb18ac3884523aace0ba418b820b033e004c0b4923726a60eec291953287cb168c3c0871907c915de2cb83b50972495434284390aee1234893874887cb47041da8129038a12e492a83e5080a55a437286df0bca165c3428e7b0aee449a2f2d14b0bca12145e2833d04160c5c00b801328251216202843320e2122496b84848bcb559c2d5887b10fa221445d87cf106a55cc58c9571172617941e58e8f1776520c5da5573910a20d443e87cf07e2373c602939317dd55c61b1835b2403373c5f747d9a40206aa242c4850631148e3ec84c30a450bae0ad82eaaadf469c880882b281555b60e68148aacf161c2c4858516f555863008422aa4b039ca92555f8b0e162454950f3a1e62a0a5cbc0e7239d2e4e5cb8b9b290a2e4aaa7c56b0aea12eaa85c5970a692da62b3950a9637020c21e47d996e22c6c5b483cf0fb216b2a9dc62f0bbd54ce2d5828910f62214a9d88bb106a3a3c5918b3529062cba0a4c1490b464a6aa5cc3c11d1d4b5e0f392d6a96f1a1421e52d787160bb4a5b524ba2aa14ca13bc2770ca905263538148978b2f145de853f177d2f162a485431789062e0c5841c994b177c13894b88293071c0a48ca50d7a12e2652c1490b3e492c65285a301761e0433592d70d721af416582bd097655842b095690ade525ca99833d24a6553c21c944f23bd553e38a9054aa670784100955eaa03161c8bf53b58b0e4ed298fceb92a023b4a925c1490b3e329405d85a3099e52f425d85610aea123424781c70766167c0d087810cd61d2447780d3249549962e1843c994b05242cf8ca5263e)) (q (ReplayFast.packedGroup 6 0x4be6e98247025e3442147cdb9051e0c9c0018bbd893e38d2193cd630d46358c1478499064e36e421280010aea15ac0018bbd1ca6370c11e8de0862f01441468317096d04be09780d6851f36e4212828f1bfe2f0c7118e029ac710946dc9556978736e46fa8bc3093a34ba5e1c001051e37fc2fc91a4851f36e46fa80010006380c24e8d2f234a180c14740038e7a1cdc2ff80028bcb01ac91f43279b720c9c2f28e031ac61a6c70745e59b720c9c6fa87f300021cdc2f28bc30cbe12745c4828d1a5d17962f28d7c977b45a425b495f8c3a555a2f2c0011b720c9c2fc8df5093a46946974327977a12646f485f90bca05346dc87f3000207844af83270e761cdc375495f829a1cf439d85630ae2145c71b8d7f09f2257c7284de9977a17946dc87f31bd2180c705860d093238dc27c92089bd32ef46dc8001234a37a2705c4991c6137a624c849f1a692ef62f28db90fe62ef471a8de91c62183490484f51c592ef66c185e5029a0c9c6dc84250fe60004705863308fe2ef427a84f91c8d382e2f2814d064e36e421287f30002126c72084f9177a257c23f8e0b00021cf439d81e1012617fc69e8e518c7a177a720c0011cc6024c6a14d7f977a13cc71645e59afe17946dc8001250238dc6e9872d1c5937a63558e3a9aff179424c849b1bd235fa711c6992aad382e2fc8001234a35026f4c055000217e48d2800100ba35026bfc49b093200049408d7f1a56350c3958d3c9aff000494080931bc2394c3958e629afb36e4212847e9ac71094aab45e59ae235b46dc84250fe600041c08737071e078419385e50c0617e45e58d7d08fe1b6a2f2c5e50e4e35fa2f2cd63084a1cf439d856b0ae237a429a91551ad217943978d748bcb187c2f24de992c22efc2ef861f08fd358e39d87390a36147c6b191551ad2480c192871b0e5e187c6ba4dc78e5237a26dccdb91b07180c6c14db99b721aec6e38e570e5a37726e3cdc71b7237a63978de69b8f1ca46dc4dc5851a035a6c0c0010aea15ac2b185710d6a360236dcbc3177a1b6c5d04db98d7a393a6c0ce43234a36026c9cde1048e34726c3c6b51ca5026611d80989b07000439d873725020c9c3754d81893e34da6bcce0f1c9e483c73647f3887e1fcc6bc91512b5535ee8cf8d1108a6384a6bccd7900e615ac3f98575096e35e403987f30d5215ac7284d798002012c21f80af027210fc3f991511a4d352e23084491c35349e6938d4b1c3211047164d4b88aa110c7094d279be237d42248dfa8fe710fc00087f31a96349c74b8d7902764544ad34d79911635e26a5c7f3111610fc6a58d79a2a237fa6a5c7f3087e119c6a54d6f9b0239226a5d1511bf5349e3f9843f22a2342a3f9c7f308ae116c22f843f1a2a000474b813b1c591fce445843f00021fcc68c8e97027638c422a8e3e911707842fc888a8d4b1a94714424f8e7a1cec202953a8003093c000493b8e761ce449d42939a22118468a428f9c121ca46fd41478f42464c8db851b0e29000e147866e80030974000814700061cf439d873903c20a4c69384050bbe180c72b8d4b0a621c426a5c7211cb1349e12e80010526566c6df825b0466386cacc8d6f0bcb1cec39c87110e26146c1928d4a8527349c000825d1b7e08cc39c8d6f0c56189470d8e5505261c54192920308a238fa149c51b1c7e11448d18293006200cc6ac85e51a7935be000825d028e35166a28e5898db31b464b835518ed35562dc8e2c9a9747e48db4d278002096c12e8d1891171cf439d84052889210602885e5851a0c5e09191c8800300040a3873b0e6e1cbc3958e470c061bac9d08317064d0e3639e8575072a15ac2b18e0b1be210146c04001828e00042f2838d0c2f1cbc3958e46871b0e3428685be871b0e343978dba871b114c03284252b3618cc12d82331a4e121c4208453006a222c6b88d6f249e185c6bc8d7f0bc618941c68d7a9a4f114cacd80591a4e00d44458d71026a0a3430b91c91afe352c31282931af5349e2298fe4911700cc01a8d268bcb051c12d872f1a290006302840304b6051c39e8575072a15ac2b181e1000234346c087251a41000600085e51c3e1acc71445e58002051c30284030e7a15d41ca856b0ac607846c085e50d6656922f2c72520d500060a380010ad618140f084030ac61cf42ba83951b021c9419dd5a31c91000611981472b3636e43928e230c4a388419d8891112a1fb48f68dd51aaa386423392d9000234c4087828d016a390219dd5ad1c39051e001825b046634246da833b1b9a222c6e8959b0c4e37943108ddd0106016420181e10bca224444a87ed23da37546a88dd908ce378c6b68147005e02d496c8d2a8bcb566c3108ddd1b061792445c88b04ba3772445c25b1a1236d403184532342179670e8de10d6637b219dc5e51ba209746ee825b1a1208cc19d8dd88bcb1cf439d81e1080a17946ee85f9288917966da800304b634242f28de90c3208cc22f91f32409179639d87390a621792001c25b046609740018d091b6a37746c380630c1e222c6f48d931b8a37346e39204a3e7018c6e3c89523da3a2a6e2c25b1a1209746ee82330e761cdc6e38de71b8a07f49d04dc78e5237626e2c56b03c2100c2b1873d0aea0e543028d811ba24dcc6b6803527be37626c9c45f08a637346e8862b2b35222e12d80031a1236d40318d8704ba) (q (ReplayFast.packedGroup 6 0x101c2cf80fb096d06ce18b84c1080a100c24081b3015213ca3f9c3c307d913ce2ed873f0b920f94375840309e61b4c2f690991c12381c35244f3803600a4069840311f2031c2f68f1d1a5a16cc27941b38982100c20281b309021cfc2e4801b0bb600a42f680a9120e1ea406980c701c21b543768f1a8f53241c07089e089e7100c78e8d2f09e51a962d984f38b6e44820d9c4f3036618c443e44f38982100c20284810b0613cc0cd93a48d434e942029509032a2522279c5870b0a160c2608405080e13e453741b3836616ac260840508061204278c545098e02a447f438d8a8a29320d9c6310fb6130420284030902101c20485972a1612dc0b480dd0366165c0548405081255041c644778f9e22bc8f494be88e7100c2028395815212021c6c4c711990c5e2398a3f072a23cc2638473147e101418b85af0b5a0e342c185890b0a28e44978a3b03064c2a1cac473147e11dc18b85ad0b120714497431788e6100c43d887d0f9e22bc18b94bf1b824984692814d0d9a145451c84f309e237ec1ca447788ee18c61d687cf115e17fe3a28dc088ef13042398a3f080a101c20487db10fa11dc51c957f1476165ca8584b702d2037407d9521125d11de2608403081217fc23b850e8bff10143cd91110d0e037407d8a47234e24ba2f6c49b093223b227cc687096913ce3e788af297e13e49304473839e11ca1f2c403081215ec1f28477943e1442239c8f3075a20343eb88b924c21b341f292f714710f9620184092aed0e56277873f0e66100c6fb85812242160c24b8822871b13bc18b83e510fa16b42c18589274a060c497433b89e613d444f43278806383470785b122410c5e45787cf08064984a5f86cd029a13dc28a8a38855f1014201846308a241da047c111011d04ee030813a853f179c31d413b806e4efa077c0b302222112042c4e11a9a4c2a01cc6e7282500d6288931b0a25000e315888c8003000c0008e2d0072566c6e987270e5e38e430f8e30800300e48a88039010a00d400092812b361fcc23c847708d604ec01c8477006a1af4077428f81c22a8209dc7391ada37746848dd12b4618b46da8de3047e04ea0a3cded01df1cbc72d4035800202149408d7100723764acd86090fe6454423c847708d6345471f8e19006a091c03291fc810b00e42df800100724aac1c0838f259d000e01c959b000618ac26086252aad0146721872f1bc1000e0018043ab3e0cea001c00300a200e4000804308f603ba001c051007200040a380850006222c077c0ef1ca5051e02884c10072566c000842522a256140778d1d1a8237840a38e5f25a2364c11d8e530c46370a0a3c61d090d04ee3d09587028d024e237915080a3130401c959b00a2222c4af4051800200e46d182bd00a213048a8959b07120e3c24380930c5a52049054093898200e48a88051090e024c2b583890e720e3c2b8819b068a04d629a8714812700e4028959b0c0a100c39d81e10cfa18c2028c039000256148a8805108de127467b4051898200e4acd808922a218f40284085898200e4acd86330086014621984868087454401cc00100721304147804319f2021409a404381260a3c44580390086024c09d80390fe601446db8e1d11221fb424e8d2f1082354c6ea8e050d4e383a028c05101270a3c4458092851f0a3c14f40038006387a09dc13b051e222c14fcdf10072000c24c8e1e827700e4260828f000204ec686804b053e027609b809c853f00e426085750ad60a7a09dc13b01270abc202873b03c2360c18b87290e46398c73580930c564cca18bc4050e7a15d41ca856b0ac607847218e470bfe1c746b742af8276000c729413b8072010c0288dfb0e5e373209ad181025f0abcaa740999b8e3762028c4990071010e24c8dfe80730a3c02880990072010c70d812f1a31010e4458d0d08fa1a8409d84731c4100e604c8051051e00e470d8317000217e41478df1234a127c69840398132222c6ff80431bba08ec6df8e3f1116000467c82af1ab2017c0f0824f0c06395c01c87f31b7a20fc3d48091021e04446e28d3c808702644458dff00a20c5c01c85e911161fcc0008ddd026a36fc0318e3f1c2217b43d18e572286180c940849f00864694773413591161fcc00081e119f2093c15786031ab2395c02f8d28813302640288135051e1a947104135813201442548de50e5e391204cc051026a2ef430583171a222f0c8a18d63062e178c14787f303c235a4123863b112222543f691ed064e3824301824f071a02646db4327893e0c9c72386031b010c9e3f98039048e20dc7088e8b00be0c9c6a188411ab90c9e00081e10c064a041934d69800237346ec8de7106e4a046b64d6380a20c5c09a8bbd1a222f0c3f986cd22861af46bc4bc38c1619242f187f30002224c44c863b1c3a091c5e18db49a231af46914bc3a44233e209ac317051e37c424f8d31026a37125dec28f025e1af47144473809619c400085750ad64fe425f412f800204ba193c24f1ad10c5e14783170d6a387a18bc88b1b0e1ad472187291b06398a097c47302723a5a028c051000638d2028c0511bea127c1468d3480a337d40288d35177a024e39e873727fd01461478e13111638c400080510416180c0498e35025e38dc6fa85630e6e15c4716850f09e62e2c32f8bc8851f36e4193828f1a6a10942ba856b062d) (ReplayFast.packedGroup 6 0x2140358259055e1ae42f442af8d7a021212cc06b08aa116c2218085080a1ae435e909c810b0abc21f802300361ab42d8806b0d6e220403582af080a100c158825920fe066c0ce8f8309ea153c0424259846610142018443089e42540cd819d04b23eb47bf93dd202d220620284032b051c6e201840925051ade2a3806a810b10142018a53010a298a356c405080656022f4c405080617a483d846120ed17a62278449210501ae1578403143e2ef4035825f0d6d16f62be825b8b2216ea09cc19b1f6501ae50f82af04be2ef450f82af080616f4222806b04b63f82035c06b04f61ab42018bbd0b7a11148458139080a006c014827f01aa3c4a035cbbd080634a42de84451eb201ac30682af143e08cc5268fe10e3622043f29193085e2ef42018445143e0abc28d85e9211e14940cd8fa88e37100c0208d108bd308cc20185e904aa403a2f4c7e50fda01ac30685d10bb6100c10c920d05420c94846871b0ebe42422dec13908061ab45de8a1f04660abc21f801b2112432c2f4825b0b7a41647f59021008a186c696918f0fca1fb495e819b1f7534b600d802904f609fc06a8f329a531af43568a1f080634a48488bbd088a3ccc24f90ca9a530abc16591ea827304e41574d279e6e14947754d11833a3df2356c6ad0d6243442018bbd088a42425dec2af143e10145de825520252ef62028a4d1fc6287c157904304be42940cd819d1f623e04912910d2319293650f825b055d287e00d8023087e0abc09b80ae8d6f1adc840844521611ade2258441211116c609c80ae855f0abc20184050b621adc3524845aa0e22da35bc6b72b111a96a7e845108ce117483d45b1855e211435b85b10d49211620184052b1116c620284030b6211de221844f1d750abe15784768d4b1014201931e8b67101420490da8b633ad422d8ec2872b101c204839488ef101420184771d723b042208ec888ef10142018845080a100c840844721350c9e2c99226824b0c5c09282b1864e101420185b108ee0ac426085b9149a110c71245b1864e10142018d27098216e450f84431c5111de2028407080610243529581072b16d42d88578864f1014203840308120c9c26095810b6e16cc69382b10af104962018405072a049423b8bbd062e344422a82af08c2097c83d4d11855e1014201907708b6097c84e4bbd862e0abc20184490886113c12f9082855f0abc2028403177911de23b83171a22115c2208459024a1014760825f2149344623b8125072a0c5c202909b088e1114764825f21612f0e22f94a889b30f04960447788060e548408405080641e40928317089611342018eb904be4222092c395062e10fc20280230036100c23b80af024a560426c8bc3210241e4225949b21112f0e2028bc30882115ca4d90a49787101484d8445293642c226cc395080a100c18b84770036008c21f9581015e049426c845508b6110ca4d909c89b310142019581087e17442e484d920ee113c323908289b31014201844908c2526c83d4477872a0c5c202840308ee13645dec95f1d6a112475b495f88aa110c75f44d99d92101426c84411d8113662018eb888ef0e5418b84050806136423b887d055e16bc422c459089a41e2157c45d055d13661ca8317075a25940468907038a073449f8a2523aa20b423bc317080618c44af82af21010e561d68403072a13645298845177a25945e181c5039a24fc51283c108ee50125e1c01b00520c5c2028403120e034c063808d1cee39fc73a84450d6e39e25decbbd09b2175c2e885c90bb62f0c43c82cb258d2f0e1ca84d914a60eb42eb85d10b92176c45b88b90faa20d4a5a8dcf120e4b1c0e281cd127e28949d5958b06be280c4f083b328252ef626c839514a60eb439f85d70ba217242ed86cd0dda498417b8163116e22e43d487d5106a0734512958b1b9e280c96388f985d20ecc9954845872a136452983ad080604e4483819d27ce145226cc4d5072a130439f801b080600a406984d90b0223e4a5a80c70f9e21146978d2d10fa44842c185ac908b130418b84050f9e1f5c43e88b90b5e349422d8443093e3c8435b8f2289b3130418b84d910fa153c2d7483f911652d226cc40308ed0f960ee81df10150e5626a84c1062e0f942a485af10fa0e54277873f0806160426c81d50342167c6fd912089b30c5c21f873f29564d5416688d687cb44c426a87a8872b103418bc3170d420f940d98a5322620cee42087a883670c5c0d98405080613641ca41b3862e0f9442281b3003600a4069883f177a0cec47c80c709ae16dc7984bbd8b6a16dc85d483f908a06cc41f833b143e29342c99120949b38ac2dc8e4a943f3554727483f803600a418b80d307ca06cc47c80c709ae34cc7988d350b6644821f2c6a1062e0f9441f4841880a100c42046a1908a1a8443e895f8f9e22bc6e0849f1a491a860d983170b5a160c2c485850b0e1a84446c405080e133c27c46a18d4229ba445c0c725c121160d984031116421c1938845062e1014203888d24c222dc42f85ad0b0611fc34f84b4911b06cc201888b111a1cb4819488d8366100c44590808157101420180aa9117133c18b4327911616e42da83269117100c8438df51be61a92422c317107f1014201883f108313441ca483f8e7e17242ed8403120e1ea40709131224a1bb452988b70a2a1f54a6044f3880a)))) (q (q (ReplayFast.packedGroup 6 0x6c1cf84f1035521060e487b8810b1bec998401b810a210400d89e081a7217442840858036021439b81b303aa06840698224810b006c04247f3813a101420385ab0b5e160c26084b48f7302ac17245e9a20222ec87585e926611c962ca87668e370e7c3f946ad87ba1db22e4c597136d0e3604e84050719006e166801a8a47161c193447394fa4ba4504438d89aa12e2162c77522f109163698db2805b515c11b82452059006e0e681c7003613040d982e5005a235c4668589140500b601682c485a3446c43e42c583660b9400d84c105a6071c1688919018a4dec3e984cf0f6a4e14497402d838e006c26081b305ca00b405582c4805b006c26081b305ca16242d6887d0f9e21ec88081cd24fa0b1c01642d1922a0b442c4938685a34dec4a642c5934a25242c49388851b091c1218e98841717242ed840312d101762a5838c805b236c9bd89728053101420186452a99008e06e87b8803706cc172847300360734146401b88e617442e480230c8e008c12f84030e36006c8428405213e11cc76682d1088e1c9200dc02308e61aac035801b005203643568f30804711cc0168023003600a410582d305ae0b1c02e80d5015e148c7ea88e512ba1ab4279420b8e3611cc2028403213e421485e84450e4a101484f8403210a11142e4802d0046006c01482c505a2148c1058d5712b91c964c3801b0052035479488f28e37027432b87250e361df435f471b8e4a11cc011801b0e360b4c16b80af11c91c9623985d10b920b4c32345d78b0e4e322cfced1046e407a239c405013a175c2e885c9080e176c25a84b90b3e11cc16381328e37261c32f8a428d5344b443c44f39dfe08e479344f1818e244a04ec09d021b06cc172409d8ce2027408684f109e61aa42c38e330b5a0d944c646a9a56a23aa279c10d013a19c439244f18d5213cc345810d013a161c3389539269e24743ad410d8d52043427984f10d1602742c386a90ce21014261892f26024d3c46187e110be06dc0da80dd02d2402496a8a3a89e32104086c09d0b0e1aa433884050046101c01484c70d16236c1e6875b1186217c278810d096e165c96a88fe89e319c404e84c70d16236c1e686a919fe0a3420284030812120450b84f0851b131ca8f409d8156027451986a9003600a435382d7059a244c4d280d5098e0324798409d8d4e02ac04e84c70986244c52386a3015224d204eca53015616b4442883510fa1f3c3548405005a008c00d840300521a7435183f1218a25e438d82bd05960a344b78523013a51f2529c0ab0d52101420384090b0616242c2894914de12dc0dd8534949b01ac52349799b9e2692392c1c7039a25e238ec7250e3a438439090668e3b1c7439590748e4b41cc872872521bd284e1df83ee93fb27f437e86ff14dd280e9c38dce931b457443e497d8b0e16244a449798b0e38cc2d68365079e21f48ae88cc926b101420184d109050bd61a8839b29be455a13cc27905e924361cf959291cb101420188e526ee11142298eb691cb1014201907717864272446c0dd098254b227cd17b07d903b605d93f68157223409280ab140603b41de83590fb2031c27c46f1aa5221f215cc77128bd02ae446839f1426151496a887b10fa221443187cf10b620d4876880d1b9e562c0a6890d0ee21bc443b83b5015619ac8a282cb057a0ae416788e485731744011822d07ba0ba48ec82b9068a1bdc0b490eb175624d2055c01b12fa235c4c682e909be0c747b486cd015613ec20689868de31dc4378897906be0fb49d583bf12323c3c4b946f1876e24fc33594f10de1243609284f989f22432512c35907e1284e880887b10562234092839f25aa562c50180ed880a10245348a090b3206240764a038ee222341f385a31306075427cc4d509f122362ce8687111a356c4f0c06b142526fe11c8f6289f31014203859d09f126661ed90f092cb10142048a16927f0edc335874c89ff0edc9814317a7964c4c27f42e585ca28941cf83172882562c1f883ef14060d8c1af83bf078225944f089bf1dbe24fa483c57f0b671df4335935885cb0b1c4df85b313c20e9418b82d305ae0b344b2890713320b9406293408b670bdc2d94a3f8efa21da516d1132755287e1d79328943b0ed418e40ab89b602aa19dc2dd06aa1bfc98e431780d60cec18b8a74867705344408a5302ae0cea50bc59b2a8125a628a88810dd90cee035833b147d220620184090f5315fc288471ba10e127c79846eb87a20d1235bd13d0b5d1ab606789868d430f0c20945e982d21bdc29c45b3839a1ea223fc35722290c9e26385ac855f1bdc2d940d3836628940358a13003600a43508a2d0afe285c2a582af11d6034c26380c7099e3c92157c06b1082284a0d9c1cf03660c9c0e884050806135c240819d0e36285c00d819b055e28742a088eb0ba2176c01480d3018e3c7c69387110b2a2232193c1b3080611fc32285c90bb60c9c2be857b0b6e1bac092896914b20d8ca3243278366135c23f8593064e1a7c2dd45b18afa16543b985ba88ff101420181b3072b133423f41b380d606cc0e88a12836701ac2d885e9072a1cdc0d98a428bd316e400d8029027a23cc06980c71a8d16c620284070b2612dc06e832700d6008c014839f039e0724497810d0d2e291c2c791068563049452142af880a102412cc5910a6902160928a2c80d7) (ReplayFast.packedGroup 6 0x93c25485fb1c8a390c3058649013222643f5803d1f2a0d0a04cc0770cf20a5c12a822c812b006c0f1873d0e7618042ef862d0085018e0f1846708a6117c7238e19036637ea027c1e31a2a347c227845b1a1a06cc685403780c218cc0a3800107260e041c7838d026a0984027829300c6025401b81f71a02345468f845b1a16180493486b124460c6467d8d1d19ee0a5404c41f780020e4c2ba83810ad6158c1c7857108ce117c6d28e471bf6180493486b124460c646b88e43052a34dc04cc2fd04fe2e0a04acdd908ce3422031c50b1a0900de000838f07021b3418d863304c20e341c480371a02345417f844f05ca343491b834519fa0ca45ce403780020e3c1c086cd06360e3423384531b4a386401b83010bde0abc3f292370fda48946c440518c2e0262027c061000204d41c68147012a1acc35e86a700a2178c1598dd91b3634246da8dd31bca371c14f80631c3a07dc9348d51112634ac6e687eb0246013c83842b380a2185c39792691c5a12646fd409580c20e343198001026a09841c7838106322e842028094853f183c14f889123261fb42f380690566086c6f2832b065217947348d91246e38821c6c00108120e346cd44098002090c11e8d96880f183c8f3413580c2066c1c4838f068a010c2b587390ae224ec09a44058e76158c39b85710dda1bbc300851088071bbc85f8510871b090c11c8db480c3051c35c80608603376417f8e46855f0e3c1c483471bb236ec1578e4885cb34840008d011a120e241c78d05068e0abe11a93b8812b000404a8d9b1b5a0c046b34095a33a0bfc1818d6c80cb3374645913119a901860a3838d1a3202540a3838d00c236fc00082611bba36a468c824107120e3c1578e5900ca48dc6c68345259101960a386bd0d4e555a030c01b000236a468c80371bba090439e873b03c601946c6806105ca04ec3d187a10fd6464c35e85ef1c62395c201824f0bbe386c304842a880718042fd8dff0932394a172cd19012b1af471884631c7d01966ee8065246e3512032c0011b52346401b8ddd04821cdc70d806505ca02543d191430fd617bc72b84031bfe17c47f481f909de0bdc377440380021cec1c08737071e49a430083190dd90b9635e82e4871b00046d48ddd028e0e041c786bd1c620fe40ce819b063235d471f82fd08060e34097c25524da04ba201ce3f1b1a15ac2b88d4b1c3614d428f8c84871b36346ee83890e6e1ce41c783451b7e0ca463a8c7318d60f0c39692c0868715d42b585630ae234dc22d8d2e85670a8403482b285270a4c23284671c590b966bd8e311a32113470d412f825e33e20d9c601049d051e0d9814684af0b0c8a541479bda051c1728e6f0e4e393a0d9c1b3028f051c72741b3871a078c12b8e29049e37b40008db10366348c12080370bea17dc7368e0f0bde1fa441e8dbd1c9d095e00d838d03c61cf439d83431cb6188c2ef825708050d0e212838d0e7615ac1c48739071e15c41a190e906910d0e1c683432b490e361928ded000236c40d98d2304820e241c78dc9068e0d1491b8e29241a0e343fa44039bda00046d881b31a4609041c0838f0bea17dc8d98e6d141e0bfc5d0438da3da380472742e58e761ce4a45420b973a0d645cf41b38366082c35d8e5a8417082c6f642b18b861c420d9cded0366396c105c72f1c9d06ce00d820b1bda00046d8873d0e760e042b18737071e15c412f81b31b9208d44ad82af1cde187c2ef85f5236617dc736850f0db50abe1c4838f0dee0d1c8c841b39f2a1abc0d9420b9c76082c70784551c9d082e71d84bd1cb6118472741b39cce38ec24e8d48824b0f043b1410da2c2440c93e40ab8e6e1df401f8396813b0e2c1be831880d707ac142405d80ba01ac79284991e2d01ae24e849f210101768598f350936422a014c54b2701006e0d982e5015606cc172805d003610144be810d0052049404e806b125e152c2f48a390f9a0ac4186820a813b0494157809c856300a40b1806b11020ac204ec38d021a4bf406e809c871b00a402e838c824b00a402e8125071b01ac4974125821a049497e80dd071a02740d9854505c9027608681b305ca006c02e897d2662230c42f809d080a16bc26084b8871b04340d982e5003600a41e18a3b0a9e104a092c5d10bb61c44014801b021a06cc172809d080a101c4fe81251476153c1c688ff099216bc43d8e95220243ac8d3927d02d203742e4912912c20d8ca89438d824a06cc172801b005228ec2a7938101ba0e32092c6fb021900a6086809d080a133c25c80dd0052530c014809d080e133ca4a801b021a0f0c0d982e5024a08962a284128053101404e84cf0972037420394950052006c086805d127255bc4b04125821a017437d8938821b293402e89490366043409284f103660b9400d809d080a101c2cb9495111a12fa092c01b00ba25241e081b305ca25f4204410d80360e7c52680a900ba25240d982e50036101420184810982564a02ec10d003604941cf82250b461ee43f9887b110a22ec41a805d14fa11ccaac947507b6060437b92cd13cd08962a2812500ba2594534405d80ba068439b857f0449102600d839f013a1014201840927ea45fc0a684c12aa901760e482e512ca01740e281c91082259427882e500363594442883510a30f0c98644f185ca29bc52f853f05ca13c489e8d3889e3)) (q (ReplayFast.packedGroup 6 0x1d8a358c3c3077e27122e0c57d228a1ad491743d583421cdc1ea44098aea039c3cc41d7a8fe4fd2096c6d90da2170208ec35707d900ae0e589dd00560e7c2e585dd0dda047438889c903ae0ef4512882b105a20cc9fa88bb115e217c0a692e925aa27a449785a10b96060c0cf851500864c2a08ec8cd005613bc0e589dd13c604b446d83c103ae1cb4204811d0d61075e0e589dd005613bc4f1812d11b616241e088c7073e075c4a687d927ea1bd4a23814100ce521a204c1e70e421cb43508dfd13d104b6463839f03ae227ca2888ad116e22e4880885f106a4b54ac589d9139204b448f83c10b1206dc875806702821022096c1e303ce0f6c0ca83448057072c1cf8891005627744f189d328a2152c45b88b92a66217c41a89e925aa24d4ac589d90b122724096891e805700ac00c816703961bcc4588a708de722442e585dd0de624641af839f14aa44944a48861116e24c41e183bd10be296c4fa92d5025a292248cc1570a963e3246bd4a7240d23360f181e713ad22c68988a4e8fe70f6c45845d18d9a2462285d3570b75072e28581cb03ce07240e787f30ba21f0c6fe89228fe7278c4a0890906be0f04a1c471186be0d644e445d18b961774376839f07de4b0441688910f9e2472285c1cb03c6235c1bc83b324ea0724491850b140a50ac4ce450b83c6072c46b837924ea072449181e1073e0fbc28592c08397072c3bb85d30bba47749b593f68a171b34416850b063d0c8634187cc83970c840e583c30bba174c38881e303ce17441af834b068e05a41bc83db11ae247c4ec930f21fe472a2e8c1cb07861fcc2e88a648fe7072c1e1839f03c21fcc430850f0d9a1b540a6831f13b11fce1e185d0839717742e9871114f2072c0f181e703c20d7c1a388cd13d1072e0f281e1039626843f987cf115e37046929125017e195c4af89e88fe70e7c41693ab0fe5072e1cf911f121e25a441693ab039625124b4c1e10f9e22bca5f9261224a0534366831f13d10c861cf81e703c225bc53c8a6b141625a41de8a2510c220ac41686cd0daa44043e789e922ae52fc4a2814d06420ecc4d0937b0396243a4b7c39f03ce07841e1896f0e3620ac41688bb0f9e22bc9878a6510c252fc6e091250d9a05344ec83210766033c4c7496f86b228144fc86fb26c525a61ac8a0a92cb1ddc4c149618b2a4db24afc3b3052925761d0931692b720b4ac5494d8b124bb2466c379119925261d0835f145a449249dd13b25a924e641a85ea91ff068447f460982de1822096c3db03c6079c0ca812c926b152c2d5492387820ef4491492f93b2299436a9450923b52fc48cc14d221524562c3875a92273d947df83031f2523fe39c83e3224d23ce4c189a091d750a446948e58d2a1c6a46dc6d5123d1bae0b486ea91af079c0f088cd8632058ca4c489383ce07848c5831a912322444f186d714a9224636a86d313a50d4e1a98fde85fb078c0f08fd51dfe3c1c7748ee505fa5642446c9090daa23721eac3d50762449a440ca05114225ea420c35107e120f6abe882c8fe707244a247e98d0e346a375c1e303ce1baa3e1c3c1078625123e0ca2f06a2282a3dcc35306ba27ba3b1c57d0ea3134c91746db9bda449a358c5d303c617740f3834506960f7438846a583c6078432282608d27254436a89668cff1acc9fb467d86f20d12330c35129e515a6330867d0eda15742b4914506fa195233ec379070a45142b086548cef06cc3e0464d8e1213c2324c35129d518ce37392b68c2f2c4437e8ae48c17038457d44778d4a2ed44af84771d6918262a08eb08be31ccc40745598942156427e45ef87824d445cb45e9898e564a2f3d009097205a433891e28bcb17d440b45df811e1daa0c6c4e9031a14da2edc7090e0601422e8d30f0b9343ec38d45758b122e5a2b5c3a12589158e218950a8a1f0e7ca20871a8a170534abe44f18b321d9a265c4cd245d12fe3b9848b876a1d3a239c5950afa1dac047876c88bf1b541af93e2862f055c18b44538d261a34028442b814a027c017408f8c4a4514326806080bf193431380508067017c019808e87e704641f981aa881322b445b91010faa06dc1c9d4bf1a0637021c7c59d091a1a3425d401b8036122a1c6c01b19490e2600d87c28703006c751434380364ac2195c01b29f10c0600d917085ff006ca69419180360642172c01b24b10ace00d94ce8557006c15542af803639f214fc01b1cf50a4e00d867c849f006ca504231803646e2084c01b021108b600d930683f3006c33b41f7803608c20d9c01b23ed064e00d9332828f006c33f413b8036064a09ac01b229d04be00d93968133006c9ca4095803646ea031c01b2305018600d875080a3006c2ef402f803600ba027c44b09961792021c04d2b3900f62c384130b560d947fe4037809a1072001c0610e7a00dc0f1803d008601440018094808b4a441a48228807b00f401b81e300c2051c00080631b4a37646fd8095049e01143d18043246e362409d804e808b00046d280451bb2090c2f387eb03f20c042fd8e4309321af471640958e7615ac39c857121d2010a031c061028e1cbc6e686b30d7a378424c8dd2809f013c68a403d80c200dc01e86cd00a100f60f1803d1bb256a46f3845b049e18046e6403d8e5e00f2027c6bd025d00f6031804f03c600046d28e4704860254ad395a10c5e) (q (ReplayFast.packedGroup 6 0x34416582cd0042174c2e585dd03ce00ac4d68957026606841f1801b039627bc1098711139a28a42e581e30bba1bb436a900683972334099c0d105960b340158957135a239c25285d90ba6172c2ee81e10266249c07381cb042627bc1ee81d50b261ddc3b68f470d4626fa0e5c2cd03c63d3c3bb81d48117078c0f094571d4e3a2435182a11db900ae25280d105960b3401081cb03aa23fc1d9802b121245bc4e0402b805623641df808a805700ac1a1835d2839129606882cd094a28bc3cc890e894b034425282cd004228a41d688e703ca07847a6880d018e1f5c47688b90cae0a541d991251399129635894210042242446c83a122c220b441987cf115e217c0e589030b0e0a662ff85ac84fb15ec26b85ba81a300842ec85d30b96078c2ee850702661a4c1fc83f507ee1a943b1890911a6232446c873307560f2c06887c1094a449c4878dc905320a8447086eb23c5034639988d3003207840138daf1bd603446a3889304fa23723b1c69307ee0fd41fc8019004e1d8c446912701a226c46a3488d83c637244978ded046a0b4c4a747638a0e17742e585d90ba604cc34983f907ea0fdc352802101ce25049ae89168d4b357c6b091268d27141c01085dd0b9617642e981330032009c0ea80d10396249c473897f135a039c9bd80c51dc61f343bb910124fa28ba283c5070d2606840108019004e2424514899d07f20fd41fb912701a203146a446938a0e071c953897e8a0f0084a9f86930a0e1d8c352888d1306243a446c0210ec61a4ca9f85070d4a43e447947638d26141c010953f1382260c35886db13891a961df86db0d4a242236dc3ef105622ecaac882d115e514438f95328d2700840e58903137643e44ca45078b46008434985068d4b131caad469387f200843c080bb24861a4c1dc88fe8d27008446489271282228448b45c18daa4b02283c5d90ba6172c2ee890314e226ec9ae92c6812f22ec880858f012e06d2252c3f907ea0fdc36d4343929e1a4caa542fda5e64c520fdc1690949022e48488dd111a0d7c89b402185fa00841fa88e701160f6c1f181c911c2243c48192e921f62892045c2fd00420fd447383bb03c623241cf808b11c20f7448783ef105602ae88088bb2396025e9928d8e81170bf401083f511ce0e7c46483bb06b20fa441588bb01164c8c487408b80420fd40ea857d06f21dcc2d886b52289008604582c305a60bf416588d3012e1cdc00c81e50042009c05583b506864f843bd85c08157239c1af88dc812f0bf4473943d11b1022e17e873703c6078446786a50a0e239c055857d06c61d8c89381fb012e022c6ed86b922891d8e17e88cf0d4a141c47380ab06c60eec98888ea8a0f1cdc1fc876281571a9417e88cf03ca079c28383f50155141e352873727c2449c28381d48d4b0bf4467801903c2009c1fb83b7076a239c46980d111ba0d740f580cf1ddd141e1ef82d91e9a1a9202acda300aa1452043c5070832021a4b7c519249525ae0a080670f051e2e03380b30f1525a6177935a914b1b544529124914716542bd864709ae228a4b1c3c11fcd257e1af84f8929b16644a6433587360cd24a9c3c5255918261e38608810b161c04249518342518a388c71112a525360c494cc872300041c8425b8af6096a4a2c57b099515a63b88568831b166c0c649318af64be201cc3b5007124be0008db084fb09fc13e42fb87520bea14cc2a1053106c61e281b0913b1cdc44e436d86da3a1a491c59729610cd61a88334853f165c14f418ba2b2062a1c6c2930719247e1cd8f5485670f74159491d803249ca118c3dd046124662cc85db0ed524362cc85df87620f5c2ef48db89c2158a2efc7750bbe0b12463d2ff116345b498a44f989f216aa448c3c1172911ce3b984728f8307940f3873907ae0e5a3dcc73729b91b661cf83c10b1224341f7811322091a960f281e1076e19ac14a4409818e102217ec2fd076e043c0f281e10cd63d3414a42fd821e006401380d105f90f560a480e086ef161c9c4436f82ae0d7c28742fd821e1cdc17e836f07f20ec41ea83f5224e15949ac86b5058e535467a436f86ee0dbc2d083e30db20bf46a787710d461db21bbc6d105590dbe36c836f05fa079c0f080c706ee0ed418d86e71a9e1a9435d84c7146a3c921bbc2c30f720ea426387b90f8228bc4e689ad26f622a439a83cd04c61f5406e837705ba525c4f747c183c6079c358950113d250a44eb87c08f7325fc3ccc6b128411b661b782fd0da2043c39b82d903aa06841ef8f0f224e0ed436c46f3878650e236cc0c7098e1b640f181e703c2275c19e87110d763c1a36cc9570db20f0c4b5436f8da2043c070899513ba03243798a2103c6079c0ea836f12c61e64a14835113ae27fa3ccc1e7077a0efc4ff942f13750dbe6e787d30ffe0e8c0f5835d05020dbca1446f38da207940f383b107ea0b4c055896285fb067417e463589c2070217ec2fd01121b4437980c70c6a047c26384c5015a28f231ac7b30f9e18d49bd89768c6b53143d942fd81121b44087819d0de6031c17e896312a20e94263863485fb0674379819b0e6e0bf41fc83b10ec70fd401f912685fb078c01081e703c20b6485b87111df63bbc11c8f0b0d5e1aec8698f0d05fa126478247118f7227341ab89c88de7079c0f0922a8db3258c4ab894b12d60e74a8046d18ef6) (ReplayFast.packedGroup 6 0x242a407c8e112591c4646a87111266163c0848a370e6a10041ff88ff104623dc3e68dcf059e262a388c8d50e6a042420083ff0e22203c471892d0b1e208c7a4480f91aa073c40788e191fe232a407c73507f610041ff858f1046203c4158859117e13ec4708d8e91ab042452288ff11a923ce1df83c1123523b647688f311ff131444548f394821c4451b48ed91ee1c4448548eb8eee1c9440e881691cf107420d801324c9238e0848a4126222612470c7210e3523761c3837f070123560e789108213073c08448d3a24a0d7ca9b410991a604240e488c9128504ee1fd83fd0862123c3259079082a04ea18bc6d7062d234e46a88d32642235408488dd11a604240e4941912c21f3ca29891a91bb07244a3488986b21eda20bc4312a164a7480484e709d21a7c444826b082e08b246cc431142d235608481c91195214e42984a291a7074408481c91251222e1fd83ff11165062467c1cf11d1233620083ff039e208c3e693111b9e2352084c109119315f43bd84ca904b209425048699b9e264241ec40107fe156c3f181b48f8348a4a4a46a587424eaa084c1090d4a20f443487c0907b1f042c7883d039e5384488483d839e1f041e08777107a2514a1088f6907b0e8496083ef09ee20f244ec6d3258121961c485130c024e623e1d1010fc220ac46193ab0e4e4cc23e0c7c10e6610041ff81cf03a223a44328a31113a1f0c2c68a1b099a10c426586870f3522760e8889d10cb1ccc20083ff0b1e208c3e688ad297e13dc93047c18f8221944a281d1113b1ddc51848658b1e219244cc3a10e6610041ff8823105622b49d588938e5a5142352c1cf03a2242ca708a2a838305a40e044d98e1a14e2084c1090d4a04240e794e1121511ae20083ff0ab61f8c3eb81b7022606aa084c46b07fa042438884d9149610c444985b72155224e26581cf11ee224c2c7877714b9224e399840107fe156c3eb9418911b0534440c0a9033d136623588810b06163c08484d90d9a2234536877712892236270910b03320702440c10910d30f041d087330f3310041ff91af0ab504263cc810910cb1ccc20083ff039e074447487c38ab61f5ca5a4109835e0fec1fe85830b1e13344a281cf03a2286c51884e10862478498590790ebe061c0be8415097204248e847998f321f060e88a148f330fec20086d309f6217445992608ec710c4855471187f61004376c6d32336229a375c9390ab5179e21885e68d2f10041fe816f0a5221a43f1915688d7100423586ff078e05bc69d446b8d2e163420083fd07fe281c39981cf03a2238c4f8846b101e2084293882d116e1a4a34bc58d08020ff434b87350df61ac629385d310c91a5e2c6840107fa0ffc34b8733101e20844168865116e14a4293816903a21bdc89286931462273c1ee92cc8d2f29ec1ee85950b1a10041fe81cf03a2242c515839f08d6149c37b876f0bde1a5c4e1446b87820fec1fe886510d21f3c2e987e3286e385c6fc81b702260444235846f1d911a960e88a2a8d270e841e094b68cef0f741c0464b8b364c2a305c59d289907e63708050838707e40e145eb81c22bc22efc0e1161d08ee8338ed9047640b22eec2e91439176e29185d9a27a0cba2e9c3ff0802203a2e5d5632949167e1e183a12a660fb4393872d25e655622b6c5870b122dda283c5af0b5a161c2c4854b16ed135e3058c86803300642ef44a580322432239c0191231114e00c867688570064215405f8032017a1c6c01908a50e2600c85da811f00640474381803211ca1a1c01907190cae00c8388860300647a242ff80320e02172c01906550ace00c8300855f006417f419180320642155c01905c90a7e00c82b285270064155428380320aba13fc019053d09ae00c8292849f00641274231803208c2084c019021108b600c822c83f300640fc41b3803206ca0f2c0191139064e00c8192828f00640a3413b803204ea09ac019026904be00c812e8133006404c40638032018a030c01900c1014600c8050805f006401741e387c20f7411541e1815205220e5c0bb130503661c3856d0ed903561ae942881a3033c9ba8dce81173c448369056805b050401d878a805751f48058fdf046e3aca013c23520590086833900b04723f7a00cc02700420b3c00c80d901aa07940e5802109aa078c00c81e1026e00b401586a309724b0c04580d081ab008409b86b903c207940f1833c81a30784068408b804204dc0f1802d02620b3c164859f04d6022c06a897084d708dc81781e7893240420f2c02105aa0b5c16482cf1296255c7e4894e839704a401041338756037e43c865f0505035673f827f1db503467ea8ef9093a3fd2016c1e303c21acc357802b805a515c7e7823f1fe5008601582c7057a03444bf82c312ae239c09980210bb2172c0f1801903c2009c33780d50cbe032477b8f3d1e021ae411c8f3a81a3034401581cb02660af401083a10d160d0c3e183ef105a22bc41581e303ca079c135946707b2037c440426b9142268206fc8bb22021a2c1a187c307421ccc14b91a71b1e4d3c19880df0c22207c325867911322284135434383c607941ef94ac83cf21e448b41cb8056034409982bd121e234c2f5882d115e21e2068c02b058e2584068413380560af416182c7004224245148967133a0d8c88f40d183aa042c0f181e507c252ba015c4a50e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e6c2e49295117e1f6c43e85ad0ece1e642ff871f269e23841e791a72396363c0b486f70f3a4ba44fd817507a200e41a487c713b60b6c3d783a5104e11ac14e80f08f3b10041ff8019273622fc38f8d8f0dee1f6c8e58169269e161c43e85ad234e0374338894e8e3f1d9c00c840107fe4e6c43e81c7039a148c46545ff8ece1c7c0e385fe8e3f00642c3840107fe4e6c43e85ad09821cd494a8821116e1f6c45f934f234e472c6c7867101ba05a437b894b0e3e24e22ffc0190b0e10041ff939b10fa16b439a8821116e17243eb8943075a17fa38fc71f24c11e663b380190b0e10041ff939b10fa16b42608735252a1f6c45f892f038e24cc3b5d34f234e472c6c786710ed51d9e00c840107fe4e6c416876710a200642c3840107fe4e6c43e85ad09821cd494a87db117e24a49a788e1234e472c6c7867114361dae06e81690dee252a3b3c1c50032161c20083ff273621f42d68927003210041ff939b105a2142384c0190b0a161c53643d787f60ffc32b866b07ad1b9e2a58a5c8d2700642a588f68d1b53fc53346618afe018c3a545c9803210041ff87350b0e156a2b4c1cd11f9140652584a313b50f5e4d180cf1b9e214c3e9428389c2539a00cc109003229dc1418a230a02163c2c5893d14c20714a0083d712091406084828314460e7c00c8a7707861cd43cc44a18b924cc2141c1cd05050f8620083ff11d90a0e084890507fe1004084801914ee1cd414188230f9a038419789de8507042400c8a770b1e25ca00cc10900320394511401982120064528828314c2128453983fb08020e7c1f0893d078215043048a0107ba128c4ef83b505d214043e68859035213ec0a686cd265114062c6840107fa440443181b51f2e149a251c401062d0f8608484a1252e29ca1ebd16f1379006608484a114e615fc00c8386871b0e7c9ed43878ee253d49fb401982121284539859d0032288c37186e713be1b741c6859d02120a0c53084a114e61dc494b8767046224f437b8660850704242508a730ee20a0a162c3c128510a0e162859902121dac278838306f20f5c1f08a23137a0a0c08484a114e61d3c2af86cb0e9a04242508a730cae03444cb866d07190a0e084838714a20b142cc876b07ae288c8c28a0109e2128453986cd0c920a0c4ef438782120b142cc876b070e0de427884a114e61ce4270857f0e9e45142bc86e30dba017c91441e58e721db406c837903ca15e43279144858b04243868a010e061c242508a7307f60ffc3498a51058a470c34683890a02277c1da83d30132265c3a683a90cae033c251929910a914061d282dd0dae0d540ab879d0a010cae16e835529a10b16084869314a21c345008599094229cc1628a23073e24641de832b0ac228943ec9429105a02fc4cb87cf279606a44ef814d0ad209c433286548ad30edc3848389013219b41019244865704242cc84a114e60b1451189190d2629443868a010e1215a41c483bd0212289441687cf2796277c195866d10c115a608484a10ad229ca3afc67b0ad11a4e084870d1402128453985990032288c1de89190afe1a4c3af83b710c350a44cb469382121c3450084a114e6166400c8a23077a24642bf84e10e1250a44cb83b70d26018c1c4866d0ea51a4e2468665111d128625081090d2626f495f92a7132d1a4e08480e514460efc349942112091a4e0e284a18212039451183ad127a0f04250858d14c2246443086d513be038448292a7059e265a250c3ff08021ccc41188ad105604240728a23075a22649d58693123212845304973838e24f2280c3fb0802055c28049718a4241f2330c6611401235e46b87e692cf130c2d64957811e14e24a7c4c112974e0c34247c188621d6c3ac86710dee1f023afc75f011d24ce2a589329283152c50a493b8876542a49cc54514cd18d60b48634925f15142a58a4a91c310041ff92ef079e2382493c4c711d1246e37b93ea8a070e6c36b850307d92466084835906be280440489de922f1a04326490f86b20d7c503880913c9242620083ff0b12242494a490d86b20d7c4fd803913b524261b586f492074fec43c48ff88020ffc2c4929491e70f8c8c447218ee2477227eca5d01f316141fd8401126a13f4412887d0e4203e2412c40107fe16ac412887b06d6208a467c93b2249209620083ff09f20dc494a40198afe0062375c59d00311ac623d90a489fb10041fe94ff227e34e2250c40107fa1ac2069c4a101a613f2084c1cf03a21bac0848825146223a441f8a2b09a616c2084c1d10dd6042450884c5119d20960e887350dd6042450881cf039223a449484c50b1e0fec20083ff018e209241fc3fb07fe20fa476d285297d20a60e389468a0720a428145d1915e1f3ca5f85d124c1238e2c891fa901f15f440748e1907a23362908d8e8e87004c20f46eb8dd61654084877726d223348c2898309a623cc2d8825b039e1d0c47688e1146e22244f948e191fe153447b48d5883e24c2466c6eb02121c463bb85950d0e47742698d070b761e6c315936e8dd7134c37587110af61dec917480f8ef616ea375c1c90212073c3a188cd0e6610041ff880f0b1e1baa466c8cd14891d0e3a18a40919b23fc488474391fe242a388c1c9021223543888743146e073c47f88f68e87073c39a810908020ffc1cf880f0b1e208c3e688ad21da506427b88cd0e86) (ReplayFast.packedGroup 6 0x3e4494800d128e006400281c11265001602f80f91252006441687cf21da20ac40c800d128e1664084839f001e002c002840107fa0ffc499854f0a961384496894d23c210c449286f7261620341de835902d2232c19b887309a202a41ba815910461ef42d287a301223afa084c05f01f224a41cf801903ae24dc0848943065a20b441987cf115e217ca1b87450b5d0cb602f81d7126e03e4494800d128e2894a30892483af017c07c8929073e00344a3801908020ff41ff85851a724a54412887b110a0dc443188350a5253fc0b486f7065a24941ee92cd28e224820e0ca25129a2492084c05f001a251c3b8805f003207042d78109098624b20e0c05f01f224a40068947230a24944428835144903e607280f882130ff43b140f980be003441440938032131c41f405f8032024c47f873300be042448580f907f5042602f8019012623fc39980f9145616242d5887b22024e342ba899f0576270a07cc0191212024e07c80190b1210041ff809303821ccc1d6855b1042174c3eb88b710fa49848b9810901ca28520e0c09300be00642a58a56812703e402f80190b12024c399837103ae299c27085990a9e29044a68a0707c207040da43fb839a28aa1f0c0f900be44044158a2507c1075e049873300be11ac00c409380be00642c4840107fe208445b81d701261b3493083fb08d7146c49c43fb87fe100400c8589104222dc0eb80930d9a49842ad883501f2017c53383fb073e0f0448783ec87f7017c1ff84010032162441088b703ae024c366926101f20f860728a2a83af00642c483ff0802156c3eb805f029a0f8492e816313c9024e00c858907fe10042ad87e301f2017c28a81d706ca0e7c1d283ad107a28ac4f28169143e281c8ab8a6709c216640cf9435012614d20ebc0190b120ffc200855b0fae208445b805f03ae34946e7880d058b267c167890a83af00642c483ff0802156c3eb81ab0ba621f424e85ac82130ffc20080190b12156c41a91d481f3017c00c8589001a10041ff8a7b0e660eb42ad88210ba61f5c45b887d0531017e08480f90032017c47f836b0b1216ac43e87cf035205341b8828902d213842bf83fb07fa385c6fc85130dc6010c0cf405f81f20424270857f03ae0b142cc846927460dfc3a786dd00be13c432681e480bf023c02f853286ff16641bc837f0eda4e7423944698b3213842bf87370e964514371837906fe11cc329876c858b04240eb88770afe00344f583d726b2451451883b706be0b144d143d7801a0f5a0ebc77108d20f0407c810903ae15fc00c8589001a153c522863313d60d7c97685970c6911a63b8800d0efa28c20ebc57f001a0e7c1d281d70eea18cc4f541d78afe18cc4e74109803211ac234810906d60e7c0eb446988d600641b883c103af128c47f4109835e0424235846909460f9c0ea80190b1214043e69101036a05a40eb45018352053408481af08d611a425183e703aa1404054933f0ad1140628080190a9628da0ebc4a3026e075a2b4c46b08d2128c00c90eb220220ac8ea45018a9e0062251c01912821dd42804469803216242d5887d0f9e06a40a68885106a0a240b4846b01f206bc084877d03aa1a4c2348a152b1651c44fb89d507ba201a234c01911fe375c00c85890b5621f442d840107f613ec36684a30f9e06a40a6846906c60d6c4e785dd13e111a600c85890b5621f40d7810903aa043c3e781a9029a05a423485ff12b111a600c85890b5621f442d840107f613ec39586cd09461f3c0d4814d110a20d443f884d01f2146c007800b000a0ff4ac5817506461e949d984690ad227cc2ee89d08ad321f43e7887b220215a2349c0190b5621f442d800d07f610045188a5d104a128c27d89eb0d9a0ed49948a0d06ae25b42ffc0a7033d11ae00c846b1c9a23fa2b4c1af003204241f390eb21da07540b4888c88d700642c485690ba621f42d683ff0802156c41a846b246217fa235c1cd08d517fe4a080188b93180420d456981f20ff471380190a9e152c2188a368a030034373801888d70064263869285671dc415940f9803216241fd840108d624bc47f85ab06d621f444287cf10b620d40d4814d0ad213f407c85011436292cac584fb0b9227ea07cc01911fe0dac2c485ab10fa1f3c0d4814d06e20a240b48885106a216c43d886308020ff434b94ff0dee03e450a89f728e20f7496689d481f300641fd840101f2128c27d89f1139e172636685dc89fb0064497800d146213f4536456980321624235892f11fe17241b8828902d216ac43d8863001a10041fe877514da1a5ca7f86f70ad1172600c892f1c9915a60068a5d141a128c3ef89ea88d700642c4846b0ad2286c1cf83c1121a0fb43ec882b105a20cc88087cf10be06dc2d6811311fa0b3c434456988d600642c485450d2e23fc1b8836b0ad245f44f8456988d600642c485450d2e23fc1b8836b25aa221441a856910fa1f3c0d4814d07fa100443d886329fe1bdc1448169220200e42e494710bfe23a419c925f135d17fe37b83fd069622046d087711c4d17261b58371003245f44e74569801a28c45069471007227aa235c57f001a00642b4846b0a8a1bac536446b8032162400688ff271a0dc423589a32762039c15d89c68ad3006400685690a8a23fc23581cd122111ae3ba8e4c801b0064007800d001610041ff87350b0e)) (q (ReplayFast.packedGroup 6 0x15d4880887b0b120c9a0d8c17718c245bc005417786620744198800b02ee25840d885e902ed06c60e4855b284105de198817703920fec32d41778362332c6228331001607240bb8b6083630eb40058331188a1ddc39994b5018e1f34269837512ca1a1c8ee83dd16c2326c07381b107c2131465b89451a3632fc475831110761b4c79f829b1e050cc619883e707a90cc62ff83d50cb20cc4005465ba842002a2b4d3ad0ad117fe2ff800b018e50dc3e787d7105a21f445c83f128a21cb426385ae8cb3196400583d522de317a196c3c3065919661ea800b28420eec1e183bf18c603b44698c2a8ca70c8c00443d587aa0b1c2ff463587fe10022ffc3d50bd30af49538bfe8bbb16b489d88788813102429145a5a4264dea123c247222d0f5600585a507a9174e1d580f88b4b071c16685a518be4d7460b45a581ca131c204852316f6318c06380e707c11026a55887c87ab002c6638c45098e0f542048b6087ab002c66384c7018e52d43e987cf0fae1ed443e88b9023e148c8928089199631ec1ea898288d7163c1e083a10ad64b041f7865b0cb220ac45d9331269e18443608679113611aa2b4c3c3077a32ba2adc3c307822dea002c00512d514a6002878a825b00140964393800a0e4a280c00527e50046002801089fb00143c944a3800a1e0a235c00510dd1006002887087ff00143c743fd800a1e1a1fdc3c1077e2d021f0d0ef1b810f5e1ee83758eee4fda1a9c5b921210cc615e88a1182d0cb61df8c6285330b74982413b873a17a2068c6d9024900b60f58352801b197c068400b80162a340e4800b151a003494b8b0b254e2acc584800d005a0a62006c00d00162a34586858703922c22006c00d1612002c0e48a8c81f34bdc89d893481270efc8bf400d812600343b88b0d012600343be8aef065a24d4580857f0b5616b41e180f915660edc335813b09862b5457c835f298e1f644158753093a22ec36e86e326620d0c391863d20c10cb60058a8d10f6221445d883525d24cc4a638ae30dee266456a40f98786002c5468fc928522b141ac93ad15c5024e07c809315662c2c006877905332bbc0058a8d07c60eb415e80ed158a2b541df94e281f32c340498ab316160eb415e8ac5079a00b457783310c625012006c00b151a03e414c800d057a2b12006c32d16160a6427f857f1602003426084c315f20dac56a93cb06e31f3c43e893486d724fc33583d30dbe09ac1a1863d0d7d00361e6832d16160a6427f857f160219ac2d6887d0f9e4f2c56a800d2ad62bba196c32d161a002c4c18a8c86630efc1d6917e865b0eb40168aef2ab600b45778631105a167a14cc00b151a2acc0168aef05322c347e4868915890a660168aef2aa22aca07cc983161900b600581c71519002e14c800b26220cb2005c0f915de0f04585802d0b122c2414c800b0eee4fdc34384d323ba0f74571924906b238543db865716021afc165861f114503e6016858901f100b6585833116120eb40058961158a0f2c0168aef26a2002c4b08ac507961ddc0db80dd0fd10cc62d1832d801606bc07281d4858b20ac43d88ad07da0aee44985aa853300b457783c127522aca016c0e50017001414c8aef005a2b14586858f079e23ec1cf956507de20ac416910111761f3c8e591a70eb606ac0a080eb01d20a7401d81c100150a66166802d158a2acc14c8fc915dd0a660168ac51566098c58683cf0e6a0ea46e787cd07ea207c0e082db1cc22b8a0e0c3cf0e6a440445d8331103d06f61d782e91b16006209dd3112a322c2449a8b008213081c94f805481f70ba40de40f983a22c22016cb0d079e00b455980f91612074407d40f98b4606bc07c40fba7522bba07cc2c703a9024e9538b0a805b001414b83cf11f60aec577839f07de20ac41691010f9e472c8d39437005a43b202fc0050daa019c892889f116e05040a987d502ea370493587c480331f6c45f8d8f23961bdc0b487de801b1dfc8e08b091602161c49a887d0f9e373c1668ab28017494490f400580be00642a2800d01f2286c002800b0126525ca0f89fa8127003400c805f0a8a002c07c8a1b000a042c8b789b4801b017c00c854f000a00341f181a101f607140c191891246192c2188a41012623c207dc01900be152c00281c511ee03e450a940122de26ca02fc005001a0f8c07c801900be182c37b81090b0a03ec5158a1b0e1a27c407689cf06aa229207dc01902121614006800507c6182c37b813b08be03ec07689da81f70064006800507c6182c37b813b08be1c3407d85af110a20d451280ed139503ee00c800d000a0f8c30586f70276117c26080930d0e03b475280fb11bd04ee1cf801902121614006805f000a0f8c3058a670e1a281cac5882d0f9e50646e782c48213003402f80f9000a0f8c30586f7003210041fe83ff252a16ac399837106d621ec51584f910c6243c346405f801a4a5c002400d800a03e40068a3100be042427e405f838215fc39b80050342003400c82990e121f2402f85a5098604ec522405f81f2003451880051116017a14cc1c1001a03e4518800500320f5c8e089eb06be20942a2854f14da29140ebc4e111b107060068a7b001a024c48881c500090426a0081c5138e45bc488405f838a2442007c7cd10f622b414c400b800a071447e400580be006408480050a8a24da002c10900be) (ReplayFast.packedGroup 6 0xcd4253403d89c2165c2d187810306477c98586f7007a131c2d790bb10f621f425588bb0f9e46241b483bb2211064e032802300120af427084a12812131c0c940658046002400182bd09c207fc0328335095a502401e43358342165c19a44ad898216bc442883509c2165c0c191df26161bdc25586a11a7e214c5e292d6894f1d4c37186dd068609ac21c84b906af06840c1892283ff068400180090b2e01940ff83358afe060c25341ff80ca13040118009057a13842cb818323be4c2c37b84ab1a7e2f140c9854f15fa0e7c63693d315a1064e2a787e880cb0684001800909c2165c0c1930b087210ec41d85970012060c985843b087213848ef80230b461e040c980230012019427091df057a1bdc165833480cb0024032866b0afe0edc3a986e30dba0d0c21c81830c950196011800909c2165c2d187810306477c9858439087601940c9cd3f0e0e04042598343032604d435f881d27d1019627091df0dee0af416588548047002433188f3020e04041ab802311e604040839461057a51544c1800900ca0b2c0ff84a18a9e2baa0ffd50f098e04d47e381ff291e3f5435c80c709e5008e4798101020e0024331802306af04d403282cb1f8e4fe4a47804d00b9008e34392070dee23cc080810701ba002494b9461057a0b2c0118357026a3f1c9fc804d0a2a1b341f8882b105a22bca288aa315ce254c564406589561c8a011c02301ba04d47e3808906be131c95140238a9e45bc61340098b46075400482bd252e008c03284310306285c2ff855f09fd0196a9a806515da2b3c57584c30d6e4f2a032d53500ca359443e87cf1052130c9da4065960e2b6c5658aff06be10340ab83bf0a05008e004806509fe157c46c802280cb008c0c185fe8047002494b80652a2a131c2d7887d0f9e0da41979515098e1a4c69f80c700450da61978c8080cb002494b82bd00ca131c2d793b510fa1f3c40393cb10a50196263854f276a2092004c5a303aa16044c180090cb214ec416887d0b0e1e0c2cf85aa8013019426785811306131c218843f035e146c8518183142e3ee429c929d09ce0024192912e80cb160437780650cd2545486c4065857a16044c184c700ca06bc28d84a121760c941ed8d3f032a0da47e08653108d0da67e084ad09564354855861306d10196263854f276a0192250c4a10a9e1a6a2c0c5a303aa168c2c0871903421e044798687240e550c0c1883c8d37128426485af10fa22143e788af106a1a6c45393cb144a31ca34dc69b144a32a234dc69b28a120f635e929c894331b41cf8c3507da20b43e788af109a320ca2840f3879a131c41e8e330a92104c85d86f70a7210ec2558f6101e60a84812433586ae0cd42c384a0866b2b6c5658ae9066a2a9242ac8550b0e4cc4461885f064d21565e28853287245bc1ae8b9a90a745bc618433584260cd2428c409198521361978c88907f43f4998483d881232ea29dc53b160d20ee2bf85790f4715fc246848f00c604d428946598f9e22bc3d18659160a4f2c56c482995ee4f2c5684827a7962b3a29dcadb22622c4a004c00900de14ea3f4c7e9104b32f4410d16f18a9201e662916f18b91fa62c3913519e5024e1cd80928fc74064194904a8cb346aca28435786ae196454c435786ba0d5c56647c7a40e1a9c54b47bd8d0e133c3cd47b9a3ae14f232dc4cf0862196a3d7c54b18851e9659f88a71689191632280ad29751a6e89283a10da6562c637434fa2d20d3a334d1d318fe1b4c63c466387c6198c334838908e61a6c90347a395da2bcc9968ace8f3b104c35083c915b91e662a58b068b3f152c2cf8aec8f27157c95c478f95ea2c4c3c5c8a7160d1e1e9c98add0b3e2b9a3c1d59516091d9e5458a87114e2a4201ec7670d422bcc01e8ace8ecf2bd4589845f15b51d8e2a58a8a8e4706ec325434f85d20d3a38fc6a123fe2afa123c24704751c269c98c328dcf08b427484b12a15070e1ef81c2807b1b5401e46cb89ce1b2a36ccb692a151b060c492ba8cf3061c33c469785de1ee234ac5972a1647942994693a72631aa346c54b16bd1a261ad93048cf305f4017465ba3a2061c94e465986a22a6a2ffc4cf082d15a616680968ab7071c04b45238f9a0cba0a9c14102ea054c0d8409782761b440ea80970016331c09d94190f9e20b40708c91252e531c676432d8a96303a092c54b22f9025e04b81250016069e26393b4824b025c09d800b034e031c092832c87f73c3c0ea4125a29a306c09290f70ad22dea196c00b02760fec94b832d1ee5069e09d800b034e0af41fd41a7a52e0af48b78c62812f04ec39b800b098e156c66593910a46176c9c4887b10fa31ec5ff910111761f3c1da880d034e0d940a692e919360ba49948bcb06321b7c1a181fd0bd22d8493e8097044e31122f4c2e912a2525c0c083db00fa275a2adc13b252e07520fac1f303ea18d21fdc3fb28410f8606e949687ab05d40d8c323002105de34a8a24827704ec0bb81b103a233220d8c00b02ee0f5409dc1770362002c675813b058e30649bd87cd220231842ba81c716f104ee0bb8ceb036230640058cc902761e14677413b801605dc0d88c1902764dec3e7882d073a131c45480dd2b161f9c0c08cac827704ec5bc43d5a8420f040e48b7883630b340d84331874a06aa0d8c2bd03610c4689e9418836305dc0d88cc88537))) (q (q (ReplayFast.packedGroup 6 0x24460678c00921f0d641c6490d83664a32485c4df0a820c5a3d4c3631749077e3d4815883bb07740ef881e9213337c9e58c90920b0d548cc49038daa0e9c17e48ff89be4c9c97b48fd840200ba354c6a9261d23ee1b1888687d70d8c1f548f782664d344564381876a0e0226ec58f0e6a13746ce479192a620ac08ec3bf02390b9e1b188f68287050c173879102b123de1e187d9019a030c38d850f1056440445d88e1a9062382478c3630f6d07be06781ef1b9d23b667c80dd291923aea6594c691d306c40b848e1a396469c6c7814101d61bf41ea44cd899a508a46fc5b9209905de37e817691b310e40284697a10642c422e8eca84db09b41ec8696919705041c948a782d2238a451c3bd09f11f1e3b8875f0f8e114e2e184528e8f1b74371829e8d031c140d9812f0f25114e34084528c4b373c5fd45b3876607b21b2c36510190d3e6e78ab084df1dc449f875f152e036c3128098840724fc2d9875f013215743408d5a832307f439c83b303da09bc1ee82e903424ff4101820103660644903834f0fcd19b61ee80ec855f19b43a38665055e4a3414f487184e621c244dcbf9277630fa44cc38b06fa0c72182c3730609224e6e78aac911f373c5ed488d9aee520c59c488b8df647fa36dc3a107861b6a403c8072b15017e89288ad2202472c02f91a685a30b442d7487f8afe4e8c23444dd89ba208a439c39d07362aa22eec4c70bb921c61ec91b48f73033c540423b923a00ba007c3ad001d06e60dc92e8811f10c41e581b7036a03740b484b90476023c3dc42879b9e033c143486f8986131c557421f879a1cd410f4869aa521daa432cb1310f22ae2431c0dd02d218a2430cc6910f22f8242cc43103f518a6268905c840b18a49e841658dd2059410241fb917644042cb8e952396363c2b781fa90ab031c9e24853818e033c55c407b89c21a1c2cb8431292a50343de90e700f50dae267836a871b0f1c1c647838ee21e0a0c5c77103151ac623786b08ad300242b44851873a5092426c3c125d921162c98d06907b037407a8d9c90770edc335875280f7123c03d4829877e0f0c1e08b46904b0efc1e18aca900f43ec97447e98ee21d7c1da87c70132157c3a68667025e0e2496944f9873e13e23b5c8bf0fb61daa29ec3cf0a7901ee218859711b601ec09a88650a651f8ea0781b68f73165c3dc453d8862165c88088bb036e06d406e8169281a475c338946f0a791f1e1da80990e9d1efe6e78c048f531efc008479d877a50a23c9c3b50dca1d323c7c39d23291e1e1d089028f074774381818a84ef124413b4723874a476a38fc8ef03551c6695980508e13165c189d14b0626542a004c2cd00111ade6d390cc8d37013421146939f1608f47b54313a2960c4a33cd2550a2d101e11e84068cd3061c49d4343868614e2331c6790ac5196e1468ed88c87190c0284659a28a1d342bf938e8807089c20146538dae2dd20ffc4e103fe4782326c7370afe1f2226cccf928b6062426c4633a7861f7a2cfc4e10f5116662cc94488aef066c82e44f1a2d22ee2253c5c72265100e387834a87a7133ca5d434389ce1c4a176c59728921c34a534049809a0124288407580ea01e49854247833e24ec09a423f8b2e542c29b84390e0e0d0a11dc4312221063e0c7896883ff100c2894027809a5582010c021004e08f41218fce83af08ec1238eb3047e402a013c0271fe5062e3af838900a21a0427840f388ce116c75b40098b4607540c5800901e6260c17640f38b4607540ff80f315da152c0c58009094e260c56e939315e903ce2d194110b4607540c589830012129c2cb81ff03ae060c079893f09fe0f4c36f855f0e2610e4a8540f3898e54540c189830aee1c248ff88510dee4fc40794577998a0194668441788563f1a0e1c59b0306070a0c5c18b0b4650420c5c0090b4602ec0c595190f01062e00481490176165c0ff818b157e2bb457a83cd0a961c7c9c98cff0dee2b7433884a7059606241a5865b19f25224923418b8b46002405d814903fe07540cd84a703ae0b2c35e94592a2a131c0c58fb30fc6105c84044ad8afe18ca20bcc99081a325a1b4c59926d107fe2d181d503fe002417685a306d207521e9c3d3127e13fc36f855f29f60d0a0ffc1ff099e07fc26085a303aa12b400495350b5e072c253887d110a22bc41a84170dee1a845128ae8882f168c00481d5094e072c2bb87870f1d07fe2d181d5001207fc20b458186c62a9220bc4170b4607540c184ad001254d41b490bb27b20f0c9c984130b021bdc72e458189862b7a20bc5a303aa060c20b85a303aa0da42c0418b883618040c545818b461e04256953503aa002425385770dee1e7457f8ae906b2130c82545778cd6060c8ef87930a72139cab484390dca0d0a29dc4312539140e1d98687017603b432684f107061c0c1a1820319a50bb625384e10766075c0b1818323be192c3158713289e0bb4a0b44ad8b4612b40ea44f38aa624d2256c2bd06d20024a0d84ad094f34fc17f84a6895b0e7c5e283ee894f0ecc17483db032a4d6c2bb824e86d3072c00443358dee1f1a0ffc1cb03af133c218940103060b2c50b905d253a14e4a4884e7037e49d4897419385fe067a032d2f50a96211201ec70d0695008e65a93cb18ed00262d181d50012075c2d181d5000600240118065032600f4335857f076e) (ReplayFast.packedGroup 6 0x7cc2b4858503d107ce1df93a9156d07a62a28fe683cf2f8487b88a907c22f120f1cfc9155104ce9bd87cf10fa16141934127905a18c48bf41238b0a0fbc8be882b0a7e22ec050cb071aee2b8204dc58f0e6a0f2c13183a31b9e1f3488088bb103e472c16d82e105be05a41a486f70eba19d433981f2811705eca3c404f81ba0db2015c1c505920b5416b82cf028a013c35c86af1d3e00ac5e68b8f174a2c7c5cc889104121ccc1d388790cbe098c456934d1fe900ae16782d5009e3a7c35186af0d721aec16482d7011605140508123046a00ac25e809b22ca55b40f3901e805700ac90e8b7c8143049c7ef824b03d62dfc159404f826e0b2416a82d7059e051402780a1179a2e3c5d28b1f1732224439983a711ee21e2050c12303d2090c1208eaf1db233e435e824104863b0c765848701421124769412383c60d746498be9026630b2027c2c905aa0b5c167808b028a049c104824b0246013c35e81d71d1a3f7a027c08b059e0b54164814505ae049c104824b0246013c746878103ad048e5bf814503d60aca027c2d505920cf467c810f1fbe013c3598e81024611cc77742b38b823072125cc0103d6078e0f18c0081b303cc06c4197802e004c0cb4209979a2e3c5db8787173104c60988209048608d481342099fde08f47e54131a0c23f6c11c900281170b5c098808a81e7082407986968413115423084631d7503d67659523089e3afa06ccb931d91028666c8c0918a2003465c408b8142051416782d5059203d435d86b901b208241b0808a81eb04f416482d5059e02840a2868701b2092c10483610566367c94f921b05720be409480f50cf10ae68349053093240f2125ccf909e212e2104cc7d0dc6049a027c04f1fa9078e6238ccd0267098c09940d981b22e3a093cc9317d230b43c38c7c81b32f3432f82ee817b2cc43c18b4e81430b3c050404f9fb2013c7e940a1849602f40a282d504121acc35782c90d3a4aa432b82ef0142078c15940a181b21db43b485670aba049c05480a123e20ae428b42b3826e0cf2125c14505aa1acc377824b07ba0aca125c1450cae0b5416482ef0d661a7406c86af0ed204dc093c2090e720cf4a359291067e00741dc8651072d02f6359869d0d5e0b2416a824b028a0b5410486af05924aa432b82ef0cfe0e140f1833d0136049c09a80bd092215bc2b08ba8857317ec8e6424b8412051415c824b0ed10bbe5e68bb7174a2e641df8daa8497092ca25929085730f748e382b3a1ae0be4839424b828a067419e8bcd171e2e949a38bc6808b01141a24145859e05140e682b8828b07340e2824b028a32745b182b3199e1bf41908dce85670acc3b883ff10ee331c66086c301ba079634381e4828b092c5b182b3075207c466783251b9e1f340a282c9188d051688091a7079e163c0da806711761cd415982f704c6207c0a283cf0b1e4c543ac81750df21fec3e242b3839a0acc15cc24b18010ace0e682b3049631f2159c1cd038a0b2415c824b05de2d8c6238263193a0e8c184865705661e84229430984c60b741e383a30676331c0c584530e6a1e32177c1c505de092c5b182b91b9e1f3445d830885df0ae42008452850f0dec33e415d85de057427241f384c60e8c14381ef234e19740f980eb01d218d2184d3151b1e246c66342b9839a0ae217ac80b10361a2215cc2b929920bd463e8c71191a0c246168369192a1bf447284e286d31d543b883690c6e182464843099f9231f217ac1c507460ae4a6482f507e233046678b63193a1b5c0ab82dd0dfa0c24341881087e30bd415c83f10cc2531c475882d2946329a330ccb30656339a17ac2b929920bd46608c9d05ba24443a942f5a9920bd41f8cb5906562dca17ac77107e220b49fb87cf06f2198417a42b9857231f47e482c918591a062a68cb88573071415c868108a606241258cc116c61b5c97381570f9a1f4445d885d269e19c43b794b28d031a0466089110e8d1e862c788c488a7092c66744018ee21d7c2298400843f087c45f478d9802244496e478383d62c7a1eac14102aa14a217ad3cb12120bd4653415182a20f52371c35f0f5108c63a791450bf608c2361c52b22ea46a2340c2cf049508fe41d86e3047d199e0a6850e8c6f32547878b4e86a30f049d440618ebe1fc49b4855d00c1092e16483510496319caa88bdc85cf07ac5d7424b86a23f2460f824b13260b9c16a8b8e89c707145a744739faa12747ed4351857211cc5fa8351038a2cc21a8c77106a22fa443b83ff1822182460b435185ba0d4419d8c1703165344608418b8ebe1dc40c54473857249fc31b41e58ee213542ce91dd01ea495425c862b03c9062e43f818b08e60e2436e84e28cc31dc426a86870f062074333874c8c6f50a416a93c088031d7c3b8866100c6199c486812e87ff1dc448b87e8849707147e48b3084930d7ca1441f18ebe1dc43e391d90e161a02048c3c329dd00161cf858f07861cd41f79407105620b4418943721da440445d87f9018603348e581b7269e363c0a08067000a19d4339829d05420ffc00887a11016070436184010f1a07c41ae824b049218dc0484753874a4b9436b8f528e8f331c88e92e484e315fc3a9874704e250b247bc26311ed1dbe268853a840b0f748b192cd040a1dba0adc15b02be00ba43fc4e110fd24761af93cb22460e6248cd43b2795)) (q (ReplayFast.packedGroup 6 0x13e4144887d00ce0d643e78150894b048c55d84a517a213c41668c2489e3048c55d807d09e11296091807d166e162425285dd185d12960918529184a01f459b858926f61f343e788bb10fa4b546158567094a30c49748d8f126a308c37b93eb1851159e03e8123166e16242bf8c29098e4cf2294c07d024613c60688b36882707342b443d582be067a1c9c3c10b1221ec43e91010f9e559487581b707aa50da091c393039a0e4c166807d02460e4c2098589254e2a9c271c3ad098e4e1c4064413a54e138a1c9c07d02460e4c20985890782049a272c3e506c9104e09184130a8a4a9c5ea84a1859e15a2209c9ab00fa048c1c985890b5621f43e788af075a498497a86cd1886104c1d9941318660f1c14483652761104e9538bd487272cec36d8b470726104c2a28b41254e140c59144138db62d1c20992d50b5e2d04260807b09862cf2209c6db168e104c1bc80ec88270e8443e8885115e20d4a28958b0d9a504c59c43938db62d1c1d0873f167e1e9407c88b90b0a20d45a0958b10122ce215dc2c501f2440487581b706ca1f3c3eb882d10fa22e415d86a486cb019c46581a88443562c0b5882d04071f3c1c9412380fa08841b28123039a039463482030a8a153c2a58c6118a64df462d4203879e2b242c4938d044a15a45ef41238b12048c0e68a3f0a8a152c2b48ac303e62f62091c1cd147e080c2c485ab10fa1f3c43d88bb08260b342c48123262a223a101c5890b5621ec880877d03e20ffc101858921e64e345ed915717a5104e2c485ab10fa1f3c43d91010a36002409183cf2726104c8d391cb0dee019c0b487df186e26a40a88bd286cb2d141b284a1168216140e68a83098e16a443e87cf26f6138e1668b22894307341ff8a8300122d1c2eb8b22844301f41108365094231242a2854f0a9631846298c5b09c64df463444e38782202461e835901a250a456482cf17bd128625084730a8a152c62b833b0072318c0bb8c38894312b43d783ff095a152c62e854b095a153c62684a1015205dc61b8189033e0534876850f0f9a1c9c34144a18b1200242508bd92aba20ac229c4c10a790d965a285450a962d042568b3e844301f4110836508a6312463083c109c6089463444e387820a240b7866d1879077e01d81de894352e45ec44539b323114229887b25a9114e88088bb22ae4c5461981f118950d9659d8b45168216141b285ab044a22145a3883503e2289459c4365877a20a40f88b38844301f4110858908a636641ff84ad0b12146c4d58c43189624d41e7939327620a2443e80670f9e0d940a882cf17a905461d48b55018206a401d815086cb00241b28abe84430bac59d8b45076a12b41ff8b3f168e20a42c393932b2a104c67f8b3910fa1bdc33882e903121f3c1a584f921da0d8c0a68b1726522f2c91a822104461b7c017812f04ee0142239c5451889114e4b18c4887e3053494943a78b123f9a1b4c1890e1e0d2c317853886cb4e345ea41cb807614a2091cacb271a2f8203ec1c500fa048c0e581c71849072e0e381cb1896161c55f84c706d2002404b85450b4e21ec43e88bb0f9e0d9498743698396312c2c38abf098e4e245ea407d838a01f215cc5cf276d01f603e812306d2071c03e82b9074e15a409192d510fa1f3c94b94b518fd0e9e15c800900fa048c0e38c8103c631ea15cc07d02460ae41b4c1c7159d0ae615c807d0246071c5f1929726ba31fa15cc1c700fa048c64082b917c50d9e9c68bea83730ecc0dc435d993e4bd464c407d839601f219dc77110ed01f60e2807c861315143d3407d8246071c03e411f8dfe2ba203ec07d15ea0f341ae83cd0306047c20993930dee266456e411f8a96128446d8aec80fb01f408f856925aa21ec43e87cf05962eec184833b19410c2637f88190d120d9c85a81aa823f01f4602937b0f9e21f43e987b5018a4b5404b818305b20c2408f85af0112152c9d38cc4861313042648645197901f61e6807d0ad21bec184407d879a01f41aec097044b1bec112433b87b651da03ec3cd05d6060c03e833b07b6525c12782ff01463f1a03ec3cd00fa0cee263833a80fb060c1ed949700fa49d219fcbef0a964e3219dc587271255c437e8bee864314fc9c64309898e55c2177caad254e2bca15cc58703e7131c9c44123838a048a0f1c545111506e60c89292834f0d640dc41238246069c0f98c31252e078a0f9c123034e0f0c15c8e8f17a207cc2b442b98246069c1f3882b106622ec42f80852ab24ba4aca80970dee308ca0a8c2883c7048c0d38abb185e0e8415c8bd103c615a215cc123034e30bc4508aba834f048c0d382b903962b2c1f382ef03e6025a177cacb095a060c561854b0d424e4c37b8e5d15790ae60d3812315921b6c0e58aca834f048c0d3424b8df655ea0d3c1a70ad2079e18892d4834f072c0d341e38a8a263469c41a783c6069c5f041e38f0a131c0f34123a2de048c1df839f07de20cc42f92d50ad2078a0f9c5450df61a82091d16f03e6048c1254209877e3f9a091c3e70012546439b820904de025c1df839f0245092e1df81cb07ce092c7f3858727522ae2125c24b0567151404b424b876a12b40c19535099e158c218853b0bfe157c4ab4209859617a20f9d16f03e60efc10485690b0a049e1d0812707dd08260f983a1077e0fbc41688af0db6072c43241f3877e) (q (ReplayFast.packedGroup 6 0x71ca0082b32802071c04b85af05de03b419fc8770d664702076c885106a21f43e7887b1176161404280ed1aee1234a05833e81db502c3df408590fa1f3c43d88bb0b0a224c04280ec891b506464c42ef910a20d443e87cf10f622ec177937b0919069e04b8545034d12365c38a251709069e2d7887d0f9e21ec45d81a726f62a949748a9a834f2e1c5c881a7170911c67dc90c90a4242ea122cc05048a331221acce31525104ea4f8bee8813146423843a7a7ae21f21b8c44d214903be7598f57209203bc78840078f56001a077c0ef20dd07e67d985252135051e37486e1028d059691d816503f10d0e43e87cf10f622ec9bd8dc117ee35dc61042ef953635dc552423fa11e14947d441e187be06847a58099063907066e08b55156d05261a1853480cb1dd443b400d801a104c032800d039601f40e6800b01ca559c14d81f3165d019600681cd00fa072c03281e101ca00241e58589053608fc55b8ab9075a003c88088bb036e06d46c78915053a05a437b81c1029108fe2cb829b01ca0f2c2c4823f1e92440445d81b51b1e05a437b91fb254e373c1b88b04847f0a6c101d2a71625078600480650efa28fc1ff812581ae0f2c2c4829b01da0494a88828923fe4e4c0b486f702931f7c55541258b12033c6e78f110f9a1f3c6b9887d003224d457040ed95721e6405dd38b1b9d01960e68065001203940a4858701762a042048b3281774a9c0f98a9080cb07343be8a3f07fe002406b806510fa1f3c2138dcf018e0e9c79c40658a0e131caaf87630b5500a61b281b4801b019404b81cb00fa078410182cf00523f240928589005213541cf83bf0176167434380ed23ba0f7492485d50cde1afc16a861f07de1c5c323882b0d8e44040db80dd24aa12ec25c848f086a11b40ad8511001a049c60c412589e23062006c3bf001a0e740928ce080530b3c7e4839f0052306c0bb86f517e6152c01c8c0e80530cec0f28c0f01ba00a2101c0971f920b3c59741e180ca072c03e8b6103c233241e585891432025c1d6800f01f2440465f81e9036a058c1848169110107862c4809703c221f43e78dcf059e2ffa0f0c097126a16ac65f830903c221da0a4cb81254e2cd2054c597011e1dac3e788af11de373c0d58c031a4a003c24b84dc811f33449538c0480cb080c03281cb00fa023c2509167015236642a7814901ee3f2460686db181505261e58589094a134411f40a9873e1a1c37a84d5079616242a780a901ee3f240938c0a81530f2c2c484a509a21f8a047c4a105360bbc1ff84ad1b3213541da85890a9612940548149011e0e7c24644a58a9e152c7e48c06891b44043e1882b27763052177c4ad07fe162411095352a221e6426793bb0a7a20aa09ec431099e15dc240406580ca12b410181cb053607ec16782ef095a0a6c0fd813d01ee4a9c2a78bfa827b12b414d81fb0b1216ac43d887d01ee0a0c3e786250f7e130c05d813c85df12b414d81fb047603dc25b85890b5621ec281828319a108ee2c48c031b9e1f3c43e85ab01ee12da0fdc00905dd07a61d681e880cb072c10181fb079616240328569047654540079101036e218c0da423b8e660f2c2c493b1051216ac43e87cf075a159c272406580ca152c9538bfc80cb162414d839307964ec414485ab01ba05a443e86290f9e22bc3128879098601945fe41fb894216240fd84a50de2300a0fdc589053613e41ff81fb2a2a152c26d8cc510d22ff20fdc3ff0796162417593b1051216ac06e816910f621f43e787bf09aa07ec314939319fe10ec21c92010ce23d0c174848d091e08ea27ccaed06e2224a1c9caad0ba62bb2101c07d039613e41c98203094200341d083bf0db645bc59a8a8110122c9ca8d958b0fb23854419849d10be16bc2a780f71655080e1c982030b520b3c294800d0ace2cb22d4c00922c220b441988af10be1d9c00684c7074e16ba1c9c20322de3f2454882cf1665080e1ff84ad04060e4c1678529877e4ea41d3439387fe12b410182cf07fe08242c38fc91669080e1df80090726161c7f387630a96080a27cc07d039613e45b285290b522d942d192a71652140c26a80f70f022d742a784c3217516a65af868d0acf4bd4459885d0da60eb403280f90bda4bea294c0092a3a2a1a27cc4ad16be0ffc9bc893510fa1f3c250934489e31b6c60d44d1873e0f2c2c4910110564eec162854b182512de2a78cba894b24d466143a78a962cb21c9ca93057743e459a423f836e218c87541e98b120a249d885ab03d221f207bc4e10b2e10c426880a909021054331848f01ee12da09ec13d217508861e583a6840743e459641e98f9e0d920e5c4a5039a048c03e8b370b12269c61283c1039630bc1d082c50db603e48808c3121d606dc03381e918564b540b6820310f907a60338c290742269c4a682211845072e0918c2500fa2cdc1e084a5021e269c1cf81e90a8a4b549c0828910fa05b43e781ab039606a20f4c123184a07a4252807d166e043c4d38c2b057630a42bf84e1072630c40bb8c23031208fa1c9c12300fa2cdc4d384a5021e0aec614818b18550aee2c48393126907a6252812303d2073461241e982462f441d4807d166e16244d383c103d20aec61741e9824601f459b83c10b1207a40918bd100fa2cdc4d38c2b09e230a40c58c311b9e0a0c3e644f1878216242a589352702) (ReplayFast.packedGroup 6 0x4942ad81c71a7e2bd460280dd018a461a092c00702461f3c43e8125074a1f340e38c4b15ea3014650826305ba0f1440f8557064d051ea00800702461f3c43e957f0ab504960e38c8082070714081807d02ae510c1f3807d27961f3c43e957f012e20b44208157073e226c69f80dd024a284c5f084c7115104964129564820707141f38103000e161429f957f10fa1f3c0eb8123a7962b6c9bd8bec8207500404b40f99aee43ec42040a1960e2b8410f80a080cb0e741f54033a27214aa006c87d110a1f3c41a8124800f00cc17b800700fa03e4006812325aa21f444287cf106a4eec9a281cd05ee001c03e80f9001a4b5443e87cf0a8a00cc2c2833e80670bdc003807d00ca03e4006812316664b5443e8885115e20d493086cd0066545c594403381f20bdc003807d001a4b54091887b103200cc0b183af143e0c7459382db0dfe1a241698b1480cb0bdc003800d0a8a040c17b80f9000e00342c2807d024616ac43e88850f9e20d40328125a7764d12081c2f7006600e407c8007001a146c03e831b05dd019617b800700fa03e40198039001a16142d5887b1176223443e87cf00ca073421a40f985ee001c006854505ee001c00685850b56221441a887d0f9e048c1e5828902da21ec9d880eb01d2040c07c803309de04949dd88ef051a527c5aa8a2703bd04961e582f711de0a340d481ab1336077a081c2f7000e00342a281cd05ee001c00685850b5621f43e781230796549401980f909de373c55b88d103d103e617b8007001a151417b8033020600e40038123079613bc00685850a364ec42d5828901d221ec43e888502de44043e7883501f24eec2098b550196056207cc033024a00e407c412582060bdc0198039000e0034091854507961614a9285ab051222140b7883502964eec5554103947e00ce17b8007001a146c03e810316e234e443e87cf0066373c17b8007001a161403e8123039a0824594410385ee001c006854502060bdc0038123024a0f2c019800d1a720a2443e888502de22bc41a93bb039a0d740a3866d044d051e4588d388207049417b800702460f2c006851b03ee34e4144887d02de22bc0d381030cda07dc11081ec8207040c117412585ee001c091800d0a3604940a381a71f9255120d3c1cd0065051e09282f7000e00343788d38824b0bdc0038123079600cc00685850a3607dc07c81f1039a3f9c0f640f985ee001c00681230796161428d81cd1fce03fa019c2f7000e00342c2851b00fa04940198b71028e0ea49c68a8b01f22a420a3c2f7000e003428d807d16e2069a019c12505ee001c00685850a36048c1e581c105d2078c19681471a720a2443e888502d21f3c41a949f2776053401983af0c650cb62d2833883c7146c0fb8d392a4a21f45589367156d07061e5851b0686051c69c828910fa05bc4578ae725ea2b820adc5450381049617b8007001a146c03e8123065a07c40928b711a7221f43e781e30869049619681f105ee001c006851b02460f2c092815b056608841128af4865b0bdc003800d0a3601f41968b711a7221ec43e88bb0f9e223421a842726f60c6c0728b28865b0bdc003800d0b0a146c09183cb065a04941598d39051222140b788352776052a0adc15b2a4904963be80e505ee001c092812286871514a92433fa71a109a196c3cb0a3607dca92828902de2aaa18dcb2f2a362c9c2a2858511450c3e9538b6485df00e45948b270a8a01949c98b34845f08bc60c4293915a22dc88087d505250b1696a8c18856f0f042c4828d058905660db81b500ce05040ac87bb094627b40b78a18855720ac41687cf05190a4e0da828da2021ccc0db81dd06c9091696a8cc881ff2fbc07f8bfe8483131c55c422f97ee03fe2a280fe844f091466841f78a8a0cb20f6cc0517fe07861e78224800f0b2400341d787863f9a0e1c365239507062c485ab10fa1ccc1d680f907ca07a20d3cb2d0ace2cca0b2c5890175056e0689544828f151409d41118b1207ca082c31b000203b2081d2f517e103fe1e38fc481df03bc32d8eb281df03bc9a18fde81df09041468ff281db0ba40c2805502b502168d9864680ab06944384007858e168c00381d480670e4c5794007838a001c01981c70b46042ca014033800e3c3c161800701da1f9c0cc8055006602142ea924907be4554a57838b06fa027444c8f6927861b140b282930c560442076c0ff020a056c7e3408585d206040c287e71f8e03fc0ad40338b4248e2003d3ad006635ac0cd9401021608cc0f081c7035e0a5c003405583060f540e1403381ae071c6b59401287e040c0cd809705561614019831f00aa02140f680ed0b5900ce0e39401012e161438a8d6b02fe50fc08581e10b461e0406b83df052e1b340778147034e027415b8519045e188c25c84c103da3fb42a18032834f071ca0086cd01de051c37086e9012e16146b5817f021607842d1878107be06840008315061e07dc08884330a3245040eb925303d904465b4949d176103be04b80850566069c07685ae80673fb4077828d21c214748574007812e16142d18781056607047b08ed70222001c01941c385d6070a0e0c5ab10fa1f3c1a181c083db0bbc2d640a5814a067a0f0c737076a0cfc1748181030a07b485b8273044e056c0f0433f8586071ca00848d067e021604b8585056616ac2638084891b))))) (q (q (q (ReplayFast.packedGroup 6 0x69c5f0935317b505b607b8017000e05b47e48b25166a4d4c597416d90524ea45914005859205b40e081711f920e7c08782d52b26130c5c48981000905c61cf8fc902e230320e0c39f034e05c45eb41a7802e20a49d441718986564a0b6c2c9002e20a41cf816d1f922cd45958587098645fa0b6cb4716462cf42c384c31405056617081f4829f0f04442883525ad052e003887b10fa44043e790eb1b9e0adc5f5413f964a4a9c5a84125a98e2cd206ac949181502e63348146809f013c0818589017203545fe8dcf254e1f343e78cc3220222ec43e85ad0982130c65a81e5198a179c8e58d8f0a4232fa06ac54b0173013c08185890b5621f43e780d5009e02e4081c017000e2d240918b5e81ab373c5fe40b98b1216ac43e87cf000e373c05c40a5919a472a027c10f009e0d4405280d5123a26241648bd905aa00145c540d5923a30544a481e5182502961cf800717ca152c37a405b9f92072a027c017009e016c052805b002e040c5968b771f920f0c59f80d505862c72081c12300b7005c003854b1699013e027805b014b048c052405b8246016a07ccdcf17fa02e69e58be2814b2cb495381e516e9023e0f28b4480b715b42d588850fae373c596404f800e2c947e482c90395005e0e3808f07c6182c37b8687252e0714027800701ae1c8c1dc814b021601f40dd80b90982005c4a6853b095e449445b88b90faa20d402d854f18da465c312405ba24a22dc3ea88a508be0d54900401787c6182c0dd8107020204d494b8017014a08b4348815d05e6492438b91cd086654bc9bf401787c6182c08581bb020e040409a8687252e168439c81a1002e0574aa4822d0f3612d402d856f0091005e92480f9239a005c90840b9800e013c0e2808f02960f8c3059297021606ec03e8107020204d406b868709de06bc0a781250ab62534270853b0e121c0c05c822d027e040c0ac90bf25e20b64119854f02da3b947958f271dfe335c78a4159800e035c28a8d9f1faa05642a7816d818e4f3a081c0d71e4a3e147d99019007601b40ed81710f8a030c1fe40b9800e013c0e2808f02960f8c30592970772042c0dd8687029e01f4092855b0a7625340838101026a1ce40d080170d920e5c05c85c502063f1a0accee506063cb20a7c007009e0714047814b252e042c0dd807d0956192c2ad81258a8a049202dc6870c161ce400b80f92a921c2c382879b096a439c028856f0832145c301805a824b16142d3887d0f9e0cbc092414b8d0e0f8c30592970b42525c47987e7249206648e6952f2a0504962c285ad110a20d443e87cf1126049442a871e820747348b5851481f317543648428811f071c04780f9038a013c0d080970b36060c270853523f618ac49d9401028e01f408184c70dee161c2d6957b2ae221f41e688af224a3122081c04f01f2071404b81a109c2166c0c1853523f618ac49d814711b61bdc04781fb0d421b6c2a78afc811f071c08180f9038a025ca00808f180a45bc5f0408f8342013c07c81c5012e13842cd81830a6a47ec315893b028e5004081937b0fae22e4047916f10c1051e27087a30c99040e0e2800702962ae207cc1c50206053c12084c7038a21bc0e3804f000e07145548aad01f2051c555414f9b9e1f3c43e92d482972b6c0e38af51b9e3f243e78acb105a4eb44208ae8828f0604a4b815d0202041c09a84168207071c0818585038a001c09981470bb64d4c556414784962f8a099c007157202845f641038b0a280a060c26305f502862ec85ac81230e7c1ac809081173edc85c851f2141013e0e2804f014204cc03e80c10116071c5fe937b0fae22e494b91251985030609980a1009e071408180c1028e45bc5ec4147a86201f2060c8f301ba146c03e81af156223d4561835f077e4eec13187d92aca20ac06580c1029e200c15382a30ce2481c2cc86f715c2247c10a88e8820704cc0e2855b0b0a01f4081927a826702840a38133038e2ff2099c1c50296071405081470266022a0a3d4010142013c0e280070ab6051c0998be5119e3c3c609414787ce001c56982b3020634e2050c0a100fa048e9e587cf10fa152c0914125877e4b5a091c4f3062d0286a0080a082070d7ca8940a1838a02842ad85852afe21f43e793cb0249028605081c507ce025c188957e81430714003800b2afe21f43e780a1038e209a050c1c5001655fc43e87cf000e21cc9e587950355013e08181c7024601f402785db01423312027c123009e071c08181c515862ac45838aed079a4eec2c3882b1fce55ac45d84c10f8254d2091d401009f013c0818123038e001c66285db18f1048e0278103038a022e0e38aec809f040c0e283e7073e025c2c2812300fa013c05083c30f0a03e45ec8bf1142606041ed882b2aca55ac94488bb029a13240809559033e301c37b808b0855028660a90f918b9013e091807d073e040c0e28ac3104a2ac458393bb04c6028439a882b103e06041ed94971006013a091c103000e048c0a3878517ca03e49d68bf0828f305487b83bd275a32aa091c103038a001c5838ad301f24eb45704103838a040c0918587028e4f2c3e687cf117621f4abf85ab0b5a1524260814b0ab6071c2638abf15d60f343e0414ba802156a0a3c123028e500403e41478b0e04960e38007012e2b3c1908be28247001c09187d30f9e1ed443e957f028e) (ReplayFast.packedGroup 6 0x161400480610a8a072c2d5887b2202082400480e5159e15d45a440558766015407682e92526061447e4103a57e0012004c0ff252e002207fc0a501ca459a004c0e5014a03fc0028009119e025a07fc00501fe02940728009012e0d7ca8992d481ff03940528009012e03940528af30bb24b5206fc569000903560f5806b0502195c1b9830b2aa5034e1cd9114819b0dec49540c385d20ed43c986e51d09018e13180628157440445d80ab234e23b49a7405b874a016a030c3b70cd61dc432c80608177146c0ba40a5859e001204fc39b265d01ee1db857f04620abc1db827080c70ea40f740618ee20182027c3c10249005e0d1826c801f072c616400d83421b9a002c007009e001400b800d018601ec0318589001e440445d84e31552449445b88af10be16b42d584c101ca03fc3b580a480c70394031407b800e2ccc55b807b17d500360278005001a005c003857f0dd6030c031858901fe0f3c04f886f26fa089405d409f809e030c002800d0afe1bac00b80630b1203fc00385ad10f60a0c04f80bb82222f9a04fc589118e03fa031c007164a2cd42ed8a8080bf44ac02f404f809e16240f9809f0186013c031800d000a02ec09d937d01ca080a04fc0c3000a003402783a900c6005c1d8857f0efa133c3a793590dba0b1c357869d025e52f421980dd090e022404f91d10b2e033406283f2819b002c05dc54502c9018e0278589001a0014061806303e605946e785450f9a002c072828315fd0296052813a80c7013c2a78164809f0014072800505a6030c02780630746005c05d86d5224a22cc45b88130faa4dec53f836103d60c1c1b980de8177030c0278063002e03345484063802e001c09f404f800a0b4c0618005001a005c06780d7009e1df4081857f0762001c99d8ef903d629fc2ed8b20809f001407280c3002e001c02780d51511013e00380170186013c2a780d300c62a4426480ba81a70014061877d01a5018e8928063116d02ee54883771701018e00b87d510be018c4b3404f96a62d2c0278a8480c7161c21a404f89920dda006c00d002e018c59680c315621624003804f17c9018e0618063001a152c05d8005000e2aa416395250395048e26393868223176c00540ff848204ca07cc53f01770e9405d4063802e0034003812316490036003800d01f2005c00280c30222018a07cc007002e0014061800d00c60d3c3e681652a6a1514005885901ca2c1a031ca8b169a176c0728b76801b00340318123002e4f1c0038b510b12152c1b34063801a001c061801701f244c4542858900c503e60918ad8819b176c5c040638ba62b62006c0ff0b1207cc07f80c300c60334002801701f214fc00592e70f9a1f3c43e80e5001903e607c80cc81ff030c0318127000a031406b877d01fd049e061800501ae1df400b80cf0ec63ce2066c0050efa005c00381030222152c066410381ae001c54280c501ff133c2638f3080c7152c0618017000e018c07f84c705a103fe5448ad101f30ea405d4063818603e400b800700c6033205dc157017503f60f583611fbd018e067815700c503e626482d081ab2d2c2ed8b6e81a7035c0678f38819b059454240c3839a001205dc589074e16aa047c3050501018e261840d0a92018c43e85a70aaa154c0694063909e216c2ac405b8b0a15144af400d8b1216ac283953508a61e62002c0cd00b6001406e800701fa00342c4808f00c6049c06a8bd50fb6473a031c0c3000a037402d80fd001a023c2c484d50afe062c200875f0ee20e1c07f91dd00c602ec315861f25160c22061c00d000a037402d80fd011e030c8d387db0f9e04943cf8dcf098607b49be8624811f162400380f90f9a1f3c880887d036e16ac1e587ae801b001407e805b002e2ca4081808f16764a9c0068b6525aa062c5b04125879e0f2c62540cd802e459a054d0bd2106127c793405b802e168c0ea839f000a0374a958005002e03f402d80a916460efc06681230b822cb4599840103160c6a066c017073e2cd4092882b0246201c9a988bb165a2c9c597891b2ab102a600b800501fa0334054801700b61dc41af93f7077650a2066c017000a03f402d8829049102a67e492a71689016e003805b164902860bd815c80f71624027c4c70141001600b85a303aa001c0278005015203342c484d503ca049c5f18c03119e44945ff88b700f6217c4b38bfa824f54a443e92a70476091206ac8af2a522f8c8928c02819b02a400280171652079418740a9800a013c00b800726f20b2426a808f018603340f684e101ee1a540548bfb087210ec0a384c30a9e38aa066c3cf0e6a0ea46e787cd0f9e440445d81dd10fa1dac8d391cb1b1e4d3c2d5847301d603a4308829d0ce6148440f81ef18f60b7c0ac40c3802e4de43df87cf10fa16b42d584c3197a03dc2a28cca811f005c9bc8b29167600342d685ab09862d7407b950c800b013c27782c9000a023c2c483c101863f2426a81e5019a053c2d684c301aa01ec09382c4819b0e7c1e08589000e25d45f5814b052649840f485ad0e8a1cb43ec40c3878216241a881e5024e2f7a047c0050592005c00381e5027e023c1df8fc90b822cca047cb23254e023a002c2c9009e005c414800501ee559c0b6839f02e23f240d38735280e43b4a1b80cd01860fbc41591011176077447041a79836151410441718396)) (q (ReplayFast.packedGroup 6 0x40e4827849b1e1904b687193090839041618b81cb079609a207cc36301c30f0c9b240db8e720644aa385b281ab15f425f40cb8afa122a014c58d005103060e48a80815708540a2822081330ba4082932880cf1b4c828402d858e0b3417d802d01ca0612016c02d07f20fdc16982d7060603141818093001e0e8c8a48303038e0bcc049800f07462034049800f074607d40f5828104ce09941b9858f079e195c17387cd0fa2440445d88132396469c03380990a0202ac18386cd0e9a0bbc0968d8f0c221d6a055c093001e0d840fa40998fa2204c049800f074607d406a865f05dd023e3e987d10ffe204c047402d838e0bcc16682fb05a607d416b83030126003c0f583f907ee026417794ed005a3fd406482d10d6a0a1405587fc813322ac17d407d81820c9404c807d01b60bdc04981f1073e075c1b18733051e0b0c18183bf0596088413194e927762274960881f105a1b3c3e78dc1297e032c0a140db81c201f607c809900fa08bc0ea82e101b6088e1d29153061503e6343809881830c6c07c807c8133030404c80f986360d6404983048133030404c80e181c20d44161916f06be003a04cc09301820d8c0f0818b05d24f840ea83db13ae3b7c111830301f208841d981fd1bde4ff494986cd0132053444f81d681f31cd49dd882b105a200c1f0885081830b84060809301f1030616182e1036e024c11782cb03960f3439a82e1040603140604399a54e080a0e1c8bf11864bf43e788af0fc24bd40e1439385d24f521c3c0050ad5091e270824686ff0d6c159437d800a38521bbc36303e50dae23d804d08410d9e317925686bb116c41b886b05bd0b96270857d0e6e164446e846910fe15e4327837f07120b94392862724b50016002933686a300143714145800a05121a1c00525bd0cfe002891085f3001417c4331800a135a147c005051d0cb60028616864f001486b4321800a51b218dc00529910c5e0029286862300149e0430f800a49fa185c00510e90c260028900860b00145724303800a2b1a17dc00517b90bce0028b4285df001463242e7800a26e2170c00515e10b7e002855085a3001461d42c5800a31c215bc00519450ace0028c9c855f001465842ab800a2c0a153c00516e50a760028ca6853700146604293800a3162146c00519c90a260028ce68507001460b4271800a331a136c00516d509a60028b62849700145474249800a3332122c005197109060028be88477001456b4231800a3232117c00518f9089e0028c92844b001464a4221800a2ad210fc00517e908560028c1c841300145984203800a30020fdc005182107de0028ba483eb00145cc41f3800a2e3a0f7c005163d07b60028bae83d300145db41e7800a2f320f2c005179d078e0028bc683c3001455041df800a2f020ebc005161d072e0028c468383001466c41b7800a333a0d3c00519e1062e0028b10830b0014633417b800a307a0b9c00519b505c60028afa82db00146284165800a30220aec3cf0b1e174445f87db1b1e06d437b88a682b7090c11e8fcc82b340ac7f8823520c5048637786ca816b02d4090948e810f00742478086829f00140e78ccc82971cec39e8050827f01e421e4133800a4a1c2e041278f6e0492015c005005504961e0839f07320aac426412382462d343698b5082471b54329411f823e1adc6d390630e4e437208fc6cd1106369c867872d20c903ce00286811981036606c80f3023e1a5c22c9088823f1194a934111800a31f436b8cc082070014600937118f902f600280bc81ff0014a7240f9800a1b8c63e8361176d03860028ad706be2bc206fc0df17921b545d140df8da61b5c5d340d18b1a1ccc47f40a5800a177a049c00501c101f600285ea80c300140708a8f0c122b9202dc35502e5013e37d811e802f00141738bf480131cdc00b8054800f0ef48bb4005800e0af4002400780b60184049800900fa176c027800703ce312a049c009014a013c03e80070221016e05280de809f013c1e680a501a1013e004807d05ee029400285690b0a013c04983bf07ce029402d85688127131c0494061838e0022027c007014a00142b48585001201f402781c7000e029485a81230661013e0e38af48013029402780611506001c0048b4680c301841e680d181fe0012030c061000a15a42c2804f000e138c5494061800a01841e680fe80c315a4027800715262e043358585000e131c8b780c70b5a2d9c43e89070efa554c3e78b770d9a4b9429f826916a610341b58b6e809f013c002856900c203440f08589000e138c63440d1853601860028569009e01840e588cf1591018602780f9000e2c4c00285690796233c0ad404f80c2040c06f804f120e0012027c007009e072c0888225000e03446254103800a01842b489072a32040c1e5834300b7001c57a805b15b504465659353157d03fe112856881f30014081856880c300142b48061053607840e5800701f23172030c0050ad203fc03081ca81ff00142b480ff02070f2c11240ff800a15a40038b072afe221441a82cb154a502c1668af480c303e456140098bb6072a003c00900c2001c07f82bd00f903b6a9e8a8680c30024030810300f901860528009000a15a42c28061022203b454284e316a103b61e080d101d9044600280610ad2161400480e5159e138c63f40ed95b2056c54240618ad2) (q (ReplayFast.packedGroup 6 0x234c0eb409f84f608ec0f0836129ee03f2047d483037d01863bd85bc80b7062438382f123f6048200fc3990491005e1d083ab0405001e003806100b6005c16680610126007c01fc3a5073e08ba00fc06100b6024c00f803f058a02e4117403f80c2001c02d80170126007c15e8327007e0acca0c82d10f9e20b404f403f85ba20343e687cf22022064416847f03964c1437b803f0e4206da01fc10f24fa1c040648268803f0c9c0fb81ed03d2034c40640178126005c0fb81f3011e00b40f98263074607b40e383c505c607ba00bc10f002e0b641fd8093014a0c9c0478203064246c200bc0930e6e1df41d882c7005a53b401f83f5002e08a4115801d003e173c2e68278802f031c08780d7002e3bb41098063043d005e00b821306b63bea00bc0170589029607f83a5045d016e030805b05a60ab202dc061000e029408781c7252e01f402d40a580c2043c00381c7001a025c94b82b3036e064ca3987cc80b70c84a1c400780c2043c02d8007014a089a02dc2d300b5001e1578007049102e6a0d847e80b7018408780a500c2016c16682af044e09340d386fd079202e416e81e7042a0e8c12782ef04c60bd2127c2c700b50936072805b83ce0abc1ad810f0492093410a824f044e0e6c23f882b00b607540f382bd055e0bbc19a828480b709241cd81a700b60af4177424f821e0292126c10f014a023a030c061049a0abc0eb824906b209241de82cf28520852126c061039a075a030c061059a091e0a28221058e035c06781c704960b4c0a28303060a07841098dcf0f9a44048ab800b06b6516c77d4061828a0c14170807d00c21dc40c5839f049901860a28247049e051427f857f055624fc36682e1060a09940308649047509960a284ff0afe0aac182826f065608ea127c2e1073e01f4182818b049b05dc116824a848f051411082e100fa1e74182422d85c2062c196822381c207d62c581bf801a002a030c33b07fe0aac03080968327024c197822e830b024c0c64183801a07520abc3ad012620349f6822e81eb03d413281f504ce3b020a3c5c7056104f62be81448257079c95381f28213089c95382408207025c37b93e48193003404b408f827a023c88f822e811f04f488f827b027a0324081808f02ae0a6c084812b255e2002095c10f04f6035c08180c9027a023c0ab829b03d20e8c03582810256195c1b982490afe0e8c0648ef3028e0c1c9578814828f1b34394874b0d723bd2047c3a3011e06b209ec13d0126043c9de8326827b09ec08782d880af015c46a41118c2a490202bc93100ae442a083c57b0f91040631f864281e716e494e40bf817e072c1e681b6817f0f0c1df818481731cd439981a681130b8415580bf02ae08ea006c1c90019003e27a835c801b003c083819d0446071c0e280b9011208bc0078107020201f400681830b3604440c6829b031e055c21580f31ee902e609e800f817202240e29401028e003c8b7823a828f02e48c483bb0112088c0e381c500fa50040c1859b034206fc0c985c109c24c2c0d386690872051a0dfc0b923120eeca4b81c52802071c0df822d05a20cac149422d873e01f41f6822d105a528c14e422d873e0fb402d882a837f02e4a4b8223038e071403e800d0306166c8fd930b0872513c33385148173525c0e38089044650040c1859b0342072c0db822f031a0acc98584390172241412441078306041c0cf413d820e0224111800d2802060c0e3859b027a061400794c7022220b4a518292827b0efc1cf8089038e071403e818303420fb441687cf115e45bc11d91252796091a088d1fb2616167c28a91cd095612cc3c0881c820f06fc0838101038e022409a8111027a0632088c1c70112071403e8101020e04d406e9401030604f40e5822f02220a6ca6c93cb0f9a200c1b64193873e06141128919051104f611181c7038a053403e94010cce50cc0c240bf80fa143c0c54089838a071c044809305c202fc69f82ff279102fea00830f0112088c0e28183065a064c0e381c50446062c04482eb00fa00340c19189070a1c6c41588bb0eae1f6433880bf0db24d2c21d9429005e121411040898446071c0e2807d001a0224a4b9189033a0e0c1bc83bb01260c74170818b065a1b3489b871b03ae20bc6c2879705561cc42a6813d02e1022604482eb038a5004080822d0856028c0e382f700fa024c198828f05c20c0ca05863910621fe4126821104261fcc1824223838a50040c181c707c61f9c17688d70446037437b829501260bac17f8303060a093c0cf839f01461e4414742958342060c0e287e705da071c1119401061e0a54173c07d28390a56182823b0b820cac123c1d712460aaa0c6c22f05660cac14d400d8306563c0c684310ac614e42af857109ce0034a4b88f3225e1b620c6c1832b1e166c0c6949711e610748fd84a7083d06360c18101031a091c14c418d8306563c11684e92a1610e40c681c7038a0724a00819d24e24d6c275837b07161c4c02182230bfa181420e8357237e0a5417381d7254e088205cc4e101710b9e187942085331e24ac6841c81a7448c0694285873604749cf82988447088c0e282e08447024c11782231305099e132844b1da5099607a81f508c2112476141f588ca118c1b840f581ea548c2338451213907c6803823902b1064624e84991dfa3bc411a8f048287) (ReplayFast.packedGroup 6 0x32c06140d581aa030a07ac381018503ae1d6836481d3052c18040e18eee1c92044cf8901123b9206cc4550011007e167801e80f71a3c03d81171dc1034e06c84890011031624e828a8187051400d40bb827a15f400d40b9873e08241e08145021e02ac1f387811292090416a81f306ee44dc1f687b70d9a20b409281fb0b0616340b1828309aa1a1ca3084e101ee18c410f82c90626144c28a800905f61e6c31c8213242e406a052c6d30daa323a027c04f001501ee08a81131ce501ae24380f50011017e0a18f0509323c1a011c48308ee002200cc40d001302e403580a5017201ac0878009197a01ec1224009804601ac05c8009017600645ae4009817201ac122800903922d72011c06b017207241224009817201ac65a80bb15d609142c78009196e16440118cbb0da6000c97a9131054a22b463b8bfb220222ec6ce927d25d615cc0708c40804701ac05c86d10489002600488bf2629002605c806b196a182402f80bb15d61f3c9bd802317f61bec97192fd1976039c0048c40814b029412240bb80d602e40e782448173074405c82d303bd02e60e880b9039a0cc40f58171018a0ea40e3826d005a0fd494d82a904c6039c3fe91011d0649f40b9407b80d601ea05cc2cd02c901ae06180bb01d22bf405c8ac1077e01ac1cf83e7113a458457b882d0ba2025c01480fc8187507c02f806b07ae02e4061882080530fbc415873303ba234c41687cf220200a495240b980d6258405c80c3818603fc06980eb0786043487b898108d503fe05d80eb155e4a9c069c0e901a503ae99080eb017603a457e83c30b8103ae05d806b01d603f60e48a8881d703ac0bb805e81d702ec56883b301d22bf41d083c3072503a6368806a81c3446402f40d381760f0ca108afc818702ec1e180c328422a22061c1c900d502ee0e7806b80d605c4a1083bd07860efc1e0805f02e605b4069826c80d7051403582cf02c9006606187550032017c37e94851b1e025c461859109c21f848e5816911c614d4253862b289e015a00cc0c30032036c456882b01760384a638bfb2622449465d40e181b620ac3e680e1155e2b44575940b153a0c3447c40e181ce4bf437b86fb012e062447140bb81763104a708ac08177006400183d901c202eca708c7700aa2fea05dc325155e02ec56840e18186036c41580e1298e2baa070c0c30a46036e2c783cf220222ec8e58759262a05a437b88e3012d030e00c858f02ca0cc40b882cd048a0e6c2f782bd02d900662c795290fb620b400c80c3066205c4a638b97005a0912061c019028a01ae95381c0803354a441687db117e00648e581690b1e0f3c98a87590dee238c0e98cb72776019462782c1177d00666e787d30ffe033ca9487db239605a445f858f079e4c543ac86f70dfa238c02f813b012e002c00c877f172e321432b8c4f00d60afc5df40bb80be0f640018055a38a015205cc173039202e465e817316de073ca708afe817307440b940a583a2073c575409f8abe55ca04dc5910a15025606387b8811f0de41bd825503360d12044c49f093a3dea03dc83906e9017e02f8c9703a20ada02fc2b700be07245ab405f87820adca1081cf15bd00e620f95970839006e049801180f600441668221048e4a9c0eb4011802201ec02f803904960c241e891850316006c11d80890442026c0164089859a01ea00dc05f002246140c5807b07a20c9428d803904960c2417481bd003200b40eb87cf031212b406187370fbe0aac37b87070e1e363c97e8051118603ac3f091cb02a20884332801b0aca4d62008c07b00be00e4125800b0112062c008823b1216240c15581d70afe0ec43a786cd05a60b3404f82208023062c04783250df61634184802d037a4c5497e801903ae230407580e90f9e21dc43382ab266a00441d482cd0441023ea4283048113039403d405f80be01ee01c81d480bf00e4125807b04760c243bc877d0316075c481805e80f701ec182803904961de43be818b037a075a008c3d105d205a41a283490c5a06a40a681550282287c008922d064602ea03dc03904960c9418480070ef20eb40c5832d2256070c9914039812a00e40698095038e0b841cf807d031607d407086f70df6025c0ca8e5d017100e60e382e106060efc01c8221012a0e7c03e83e9105620b445d87cf011e0224052807b055502961cf93cb035208ec0a681b8811f023c0c5408980fa0b840eb85c1226e52fc11d86cd029a036a01cc039012a071c170839f00fa02940c5808903ea266437b80e0814b00e415580950302071c03e82e128ba037407e80a5060503f604a80d382165172052c3bf04c61e3c415882d10061f3c15193cb04224c6411d4039812a071c1708039047602e420080a4817302e404a4039812a06041ed81c705c20e7c03e80391332529437b821101a6088c0c540d383ae02540e382e128ba042c06e9361060502560e382e1060a289441687cf000e370404a80cf044102560e382e1060a001c1de807d0f6e0aac2e0823b01a616841cf8095057a0b2c06e81bb0606078407e8790812b0ecc0e382e1060a2894415881901a60f8c39c83bd00fa068447987e7001605a40bf819902f21bfc19b82db072e0c64100809481fb1bdc37f91fb012d034e0e382e1073e01f411640b98302062c0fa823b038e0b841cf807d01124d4c08180e0814b)))) (q (q (ReplayFast.packedGroup 6 0x19c2568aa9298e20ac06d800d1501019e01f800b00c62ab4008839f00aa2ae455b815d0181015600880fd129a2adc55585d112b5007e008803f001601545588063155a007c55b950503922a040ae85d1157220b48c2958b155501560318aad003e2adc01f800b00ce2ae48c28aab077a222200fc063007e002c02a8ab1002215f45568591039216ec540807d003e2ae203ec01103922a041b7817715522aac8a380c306d21b7c0974055955a004443b8aa9039203f45408ab90126531a01fc03f00c62ab201fc03f156e54140488a8100530f0402a8028807f00fc5548011076a01f4555867715721bec1cf803281230724008407d807e2aa44878a8100fa024455c407d87c603d201fc01106be00fc55586ff05ba4c74060403f8022072454083c10b824d4c4858ab715721004558402b95362a64552912b1545007e26980e509aa490a00dc01b038e007a00dc1c7038a01f4008801b283a06da00dc03f038a006c11783a5002220343e688bb275a02fc006802a807f071403e86f3002100ce2c583c3107d0016094810f038e0014003801b0179001600d803f03aa001401980ef01a20322077c0050036004401f93bd00fa02fc8d8403380fa0654064400581ca061416481330e7e0b3c01981bb01de03940878004806703940778271053606ec134813301ca007c97a8033056504ce00383dd02660c2c9fb4133800e0f9c00f40ef81de518400340ef81de039400f8133037606f4134818d06860c5c89b41bd837a007c1598317113906f61e3888900360b3c97a88b70faa0cfc6e040ef8266006c39f82cf01dd063636980808267039400f81bb037a04cc0c641bd863608bc11883170f6d06ee07281c5030b006c00f8007017b1cfc008807d05f206144ae80bc836707c47ee417ba18a036484b4143a066412c0048eaa822f045c8408eb7029a41da08bc1430012045c84d41439d7e044476441039c56040c71e40c58b72034a00bc1cf002d017e0a180c500bd053e0a7915b026d053e2bd8182826f04dc84890bb02e23b5a09bc137210e059475e413781b20024768412b86f24a4a05dc55f0312157409585370af60a641b480bb0ac216d409b80d30bca062417486a3029e49d42e5837904ba02120a7d21d0d0904de09585b7017615ec0c4855f0aba14dc29a82e9033a4f0c1bc927506ce49b468d412b802e006a00fc017003d03be14692a703f5001600280ef02564ea410a412b800a2272077c005275203ba00fc01f05ce004200fd45f003e00440ab830a803f051400f4129838a004208cc50909d904262c89101107a469a045c08b03f2148428e8fae80e701cc03541059e2a3c9c0bf8f2481a3242c14d40998766026205bc593016e215c93b40b7816e46b205ec2c522620a7205cc09f04b1024e06d882a811b0b5c016806383a20042016c1c703a2024c16680c705ae035c94d8ef905a60b1c16682d701ae031c049802d00c6006c1fb929b1d1a081c74f92a129da2db405c808d1ce239cc11e8e7881730b5c00d82cd01ae133c03d83610211018e03181f28127039404982cd05a6074401681f303de0794802937a8127074416682d3005a024c05e83cb01ce02e411b80d104820cbc3e680e5220249f40bd40d184c60a8ca948804817300b416682d3012602f407380c702321ec43d991010f9e49f40728dcf02f502ae06c8eac810302040558b5e8103020454580b926422dda05cc08115160a9c4b0916f167d02ae0e882a68103073c153405587424bd406884df0a8222dc37687d5092a3702011c3d900a9005e1648017028a020417783bf2752008a040c2c90046197c00b81c5070d008e00b8023059e043c05582d5059207cc17d8065877e23c200bc145059e043c16b82c901ee080c00b865f10f204a445a402385aa008c16781fb028a0a340f182d705920a6c14983630f0d008e0e28022805709c498781b680470b3c16b802b028a04ac164810f00460204032820301560ddc05c837d0fb2127426a9056810302fc404810480470b3c16b814502560b240878081004602fc03280ef84060a0c0558209073e00a2032c14500ca4ea40a74065802e21e432f88b511721ffc41a806501dd020600381bb002e020443c865f116a0df4094c7ff01df072c19f93388103080c10f8283071a0822011c1370056058c167814502564d24015816305920b3c37486e10046136c094838f053d008e37482e9010206f47b480130b3a08140d9870b0cf6191c21e86ad0d7a008a040c6e907ba0ba418a81bf03820d1c9668cf901024ebc07786bd00d507063b0870b0c8e03ba0dfc2052af206cc385867b0c8e1ab419e86bd25221d0c01141bb862206ec0f441bd85d2368c947929282df05bc96d811c83770c441bf41b98b26004206ac6cd0dae1b4c56780d501ed06a60268038834f013420e80358af600d20d0c23f20f1065611788870449064e21f863a831710fc16f4181887e10b2004c45d001105fe22d8008811b02340044179898a00220b9c54d001105c622c800882db115c0044169881e00220b2c463001105462a38008829b1144004413d889e002209dc44d001104962258008824311240044117888e002208ac445001104462218008821b1104004410b88ce0022081c465001103fe230800881fb1dcc172406980d2044207bc14f15e5032e2fb836a8187) (ReplayFast.packedGroup 6 0x12ec05a8045818e0412021c12d027a05fc83b40038086000420d80030d7204da001c0030c42010c12f86468087012402184a721ea066435c809a808717d42fc956301e5000e02190f50086000400780bf00c2000c0528085013e158429985e507122264a13400380c2010c0018001008a014430f85e50c8e097418f4051817e14cc914809f0d3e524a022c061001e02fc31e81490296066c24080450a6648a42b9809f09ce046434f805111321952022c5e50569010e00180bf033202e429c861f005702940a44003800201140c4950b017214e42af856f0ae6000c0ce815f1719000e1b482eb017e4f24025842a8003000435c80d080030004083819d01a5000600186010002066c02140018006180428684e101b602ec05f819f030e05f40c4802b0002457c02c81a5006a15e421b849100a21b8402b820c8057138406d80030a1a1804007802b0dc2027421c826b0e3100ae27080030a1a067c05f818901b604cc4b7833d01a2029403080bb012a005c202802b018610540298067096201ec58c820b02ae252404340c38a1a02ec03084e103fe00d2043c0fd1775000e06181990005015e09982cb041d000e06180c909c202fc3348563026a000c043805681b7542c0cd806a801f1acc07d819b01361044357819d0286041c0308095011a005c0a2831f001e036c5698a8515b22b3c1e0889c801f03ec0ce841100c2050c083819b0d66026c0a2831f0d5e005c28d81592356053c007415980c203ec0ce8143020e066c359809b028a1abc06dc01b01b5055e1aa835f193d053e7c88ff6828b17ec40b410789c2041a0a1c0fb033601342fe84230087010c08540fb81f6050c8ac86b301a100ae0158a7e828703ec05f94bb0d561a64236879b010904ce12b82608157050c0998171015504ce7548165206903ee06986ab01f604da097c62b2a62047a096c12d210241e40929088825b04b484d8115216104b6086816d214904a65d98cbf06b6012464c4007901e001a02dc05b000d048e0d48006821755d400340b98172001a01ac035000d04260d38006820f4a0c00340b7816e001a081c8c9000d03860708006813f027c00340398072001a030c061000d015e02b80068137026c003410187ae001a07ec15d000d03ee266800681f3237c00340f58ea2001a079c375000d03be1a9800681d31c4400340e584fa001a06fc961000d034612d8006819b251400340c99262001a062c5b1000d030e88580068183346c00340bf8b22001a05ec593000d02ee2bd8006814b1ddc00340a18b2a001a04ac1c9000d024e2698006810b16ec00340738b72001a019c5b7000d00b637d80328037001c21883948023132c003c007002e0042009d1410026498a003c02d021e0754039801b02ae001a039c10f05cd018e04094d71b81016e274825880ab373c005404b8c821aac34f827701d1003e81e906320b6003c7bc4049817a134c022c0730026062405e8049017e003404280a3033a013402580470126028405d877b00b60ba418f805506f20ecc1438045238e1a2c079836700ba018c0828853012a04240b987cd018e0d3a031c0ff01b23c647ad90930226018a02dc08500e6028c0508093009601340098049017a074405f800d0b2e062402d80a481770624386803d24be1362052c6ef014a1a9c35980f30c0e51ec46c40a58dde0ee435386b305b2100c303805104fe09d492640a18d72024e0398085009a02f402380a3009202fc0068597031246142dd809b0afa02ec37b870f01a2191c2f9809329121a8c42240938d16346c06e86ef018605ec0499099093e3d02049c12325fa05cc0528ce8811f06cc0ad8158810b01cc05e81d1017e165c0c480850b76563c060408580e6062435c958f01a501ce05e81890142027c042843b253a402434f8072810b032404280bd014213a4017809f09ce024c062819d011e0152062c2e9017a027c024818900d6031429680cd0259021605e80c906d20ba4050809f009202fc0c480af033e1e24069869f010a03cc29680cc819302f4050809f0ef6028405e809f0d72028405e8049013e0624064852d0d4e4a72064c6ef023d02860c4893b019202840d281a3005d032605e8597009202fc2dd80bb0192165c2dd857d01a1036e0bc889681a31bbc06891ab02f2415c85d872f2185034686f90d901fe431a064c0bd017e07442cb85bb0092107406081891276097c05740c38dde436479c80c7235503060a780d2814302f42cb81890a6e096449d80490b6e000c297841d091e00bc0c7819d0d720312024c0bd03120284270893b0006012401781a5091e041a024c0bd0af6062427081610092067a05fc1cf017b005c046818280fb059409080d91d69001606f877b000a01f2049c69f0d5609dc0804091a08a032c818407d8f0205140ea406780ce01f4717810b1a1d01f60b280ff1a2d019e0818d1280c7002c02e865f02e62c1202ac2e900aa06249e49293039e16e4128834b00c24f0a02ac0bb0b2206240b184e10a264c2c9e488bd250500fe37d8aa4803f006454f400b802200fc0058063155a007c1cf80551562019c55c8773156e4bdc89888b9155220d44048a251555019e0088091150205dc1b78aab1552019c553877b156e365497b406781222a042c780fb0d822a5437b80f880ab00fc0058063155a00441cf80551572)) (q (ReplayFast.packedGroup 6 0x14e4007840928d20d0413992190e5e1cb4856400f8e5e4052002c00d033a048c28d819d0336003400b80030056042c065801b003a00bc01280052a16139c02d8539011a11e4215800f017202c401390231f3240842f1806f0c1a007c0c08849112a0d6c0c940278e5e406c7cd80270c26470c8144027828201bc00f8ddf1086211c436818b06b20d6c4aa815507f900967b5872f1ed90016017801d0036066c00b8003001a00aca8584e70216032c02d819d011a146c1928049050e00f423c842b017202c42df929329b600940138f6d1ece3dbc1218004804f0a1c192929329b61cbc013402f803a066c00b8003001a00aca8584e70ae615c429c810b0196016c026819d0a360e4403b840928d20d04057802f064a09cc0589219004a1cbc28d80270e5a3e3a013c0270e5a3fc2013c0270e5a3f0a012c0251f763e2c7f5802780de050401b4025804a1cac7c640258c1a007c3958fbe803f01bc00f401d803600340cd8017000600ac08580cb033a146c01280271ffe3dd47cf904320b210240a0806f0c1a0c9400e40278336005c001800d0056016c012842b0162006ca8585730216032c29c840b033a146c013809120023ddc7d08391081205040378fd9064a00de90f81d9008206c2013c19b002e000c006802b00b60094215801b2a16139c2b985710a72042c0138ffb081251a41a0827324321ca482340278336005c001800d0056009423c801b0216067428d860d006e102419280270e52414c7d18f791bbe01bc93c40378e52009c8034025803600340cd8017000600ac08580cb009210247ff8ffb027a400200dc19b002e000c006802b0216032c00d8025006e00e4090813d01f2419a01cc037004a186c038801b0336005c001800d0056042c0ce851b0302211c436818b0072146c30d80710302212444a821101961ca4013869b0b7e023c2f081928073032c7bb84f7004e418a01bc0250c3601c400d819b002e000c006802b0216032c0ce851b0062060442383230e5a1cbc01b8329243e009c7c740378056042c06580271f8500c6006819d02450096012801b001a066c00b80030056042c065872f0e5a009c85640258036066c00b8003001a00ac085840b01221ca401390468037005c001800d0056066c0ce801b004a410a015c04d00f211bc0574025809a02fc28d8025015e01d403c80cb221e429439590a6804b11bc3588fb1080e3e0200dc00d009a000c0cd819d0a361094038861b0216032c00d8f9f1f7608f401284790302003c4248fbd112a178c0c940259f3e1094085808d0092438c8878913063e082a00dc00d0336109408580cb0c3601c40ce851b003610bc1948211108e212c19187f702ea086c0a08692803700340cd84250216016c30d807103b6000c0ce851b1eea050400d81810856212c05884fd0076010478495851fad006e0659059024a412c039905e801b024c00d800f001a000c0cd80170a760054012401b801e003400b801b004b523c02e401b8006005c00a86a30035007e0a0801da3de0602006c0030336067400b800d00f200740248e97015e14640188047003e00ac7828f711f3a3f447fc814103b201b401b8f5101660ff43d687ef007240ec2548024807302cc03482a1047203c481b81130d7640ca01bc017001a000c00e801f0056066c7ce80490a323fe428d8095033a3dc401b8333207e37346e595430066410201bc06d1d2e3f440ec814100f202bc0238f050062487c3e287cb07fa1fd40598f51291212cc14b903b0c2a0872015c08d033a000c083801d0092146c0b9812906c60d645d6401f8056007406c8017001a01e400180af008e012428c8e97033a041c0cd8093001e3f5404480d909ea007c77f849f2039007e11a801f175a031c1948ee88057007400b800d00f2000c057804701260096007805e803b10c4006c00d0036066c02d800d0856542c2b9856f0abe14e405f861f08fa012c042400d8336542c2af8049001a03d429c861f017e00aa006c00d00e6006600c80ff0085006600c812101b241ea00cc053210500360cd950b0abe02fc042800d003205fc8574015802a007405740038126000a00cc11502224342006d07f01de04f484a4003833a02b40518039020e0034007819d015a028c01c808d002e0064001805d0596035a001c061020e012406c80030dde46ac01b903c8007003c00182cb01ae009200cc19d020e02b4024808d002e00648199081006f05cc570835915d9009606c80ff2126127478c4019801a02b401b80a70032097c16580d71562033c082400d84be02b401b800f00ae003402e817f00b100360568045006e05e402b800d001e0144012805984aa02b40bc82330a3640343079033033a066c7bd91e71f4d009605380d704f6523c0588025015a05e4051823302d200640bf80811eba038c07382552032076c30782190fde1fac1fe82531faa07f40b38f85028204e202bc00f015a00dc0bc804500a2029c05490831ebe0094a4780d702d20064058800d0102015c12a901a80af039c07190b1015a420c088909d04f608cc28d81db00ae3f5412987e50fda128c10b821902d618647da85312181015e0ed9083014607f482681671f0e066c7da92330652054a028c4b3016a010c0544045815a00dc05f80510089014e088909c808b02b40bc80a7291e0112028c179091e) (q (ReplayFast.packedGroup 6 0xd640808b5a8017002c00380090006000405080a501ca133c062808d198618240808c9e80130004004800d000e163400180a1014a039406f8095000a0234063801100c6310a006c00700120e840144009800e025400080a100060294072808109be133c042856101be001408780c71b821b4c2a087d10236217427d807f09323c92000c095000602340038009001a2d9c0818b65000218c445f94831676023404a92a7057a2ca2000c003011a0254004800d16ce040c5b280070df60014063810f099e004c06b80011c7237043e687d7117622e4a41800f0e910006001808d000e0014087801301ae0254004800d16ce040c5b283ad018e000438a8147057a0b2c8d2829116760f34a4193ef117e2d243e783f10359004e001808d012a00240068b6702062d9400386fb000a031c26780011a6a3cbc38a8dc1254e1f343eb8b29117622e4a41800fa24a2cec0118b48801b00240468007000a0034003800f0df60014063801301ce000c04681031892363c45f87cf057a1c7a009d4c3000d003e001808d02063342006c10f001a42d46e087cd0fae440445c833922ae312c0078ca0802337043e8885d0f9a1ccc26f86d30a82208c249811a801f4a9c9309125180a1b3404c8c80801b0eb4399858d0df60f3c48192e3262a4bf445f88c30f9e0f943f080eb03690026004800b8782001ca10800480130254003800500124c845908363283900260038005012a0e7c16582c3005a0aec5a340078002023400b8096800b005c0028007254e0b2c0054005800e001404680f700122c4c1e1930f117e1f3c16580548013001400180a5012a2a4405080e5160a18240064007800a023400380f715460e7c04a8a910b1a0f040048b1301be2b240b7800d82022b9a004c005000e023407b8aa3073e23ea003c00700121d54006803f26c5003600383a111f600260038095001202945528a9312920d8c2c683c1024d00260048007001a003c55283c1000603344788b06801f16348de80dd0006133c05080850ac23a6a006c09500062a4c53f80a101be039454180651515002604a8005000602343ed88af00122a4c05080a501ca1d9a004d1011056001c1d083c1001202942c083ec80131f6c457800700060334008878b0b1a440441587db0f9e0e8406f810100721ef437b8425001a0024876400d953e2b0c08e8ae080131f7443387db09be002427b8526800f000c04681b9000e2bd4052809501ca2a1c576858d09be00343ed80d50011003608080ec800f02340034009875a1f3c45785f10356125c3a04007800e02545434007875a06bc1e792e312064c5417e86a915da2b3c46186cd155a058c3f083b3265203b2002c1030007024c0468001000a000c0038da122a2004c9338260800f000c00d806b009a00040194003800a0004001801d002e025c05e80e9000e0024069834d027e0b2c954800d10a6415437d849d20d50036082801f01fe036478c4009802e025c23a81370d66054402e40058006000400c800d000a368400a802108ea188400780ab0c8e00240b280d90bf208d47494021802e36840698e9700421acc0c88130802b005c00680030002001400c80bd000e025c0a8800f01a6007c01380151d2e0d3409f8079007a1acc08f812f026a399415c400f88ea04dc359805c800b003400c8001002e025c001800503360544017800f09360092007c00d001e0004018400d80560004006806b009a00ce20f86010076047a015c0170056485c000915111ce02f40748095000e010408f92690a0a067c01a8b1b032e0ae409580368033000400c8033242e03a482a8041a46e051cac7841e806700640008017012e0004006806b009a066c0ce841f011604240a380a5013d003600692148033000400b80970032003c002819b011600c630f803b0c8d006600b809701d200648a086210106191c0a386b908e10066069834d20a9000e0018047002e00049af80b5016d000e0018005259601aa001c001002e4d7c21e91410b86488c06980b5008e02da000c003003200042e4915b0062029404a8017083a037c5b6871d01e61d9406040318032000c000841b0b92456c02484a7023d000e0018093003204dc019809301ea000c35c80d28003024c04680008033133c001942300821904267808d0002025400b846d084649bc01886b90031010600183d2807b031c9e6403b828e04049244039814a477201bc2e91b423a44a5240318d162db2004c031201a0024750403181b2059474e402f9e4a3c5c0868f1e804f4344848816d217500960d080250a3a147c7d5402592e23e9200fcf1702da3cca00ec00f00371ae435180198f3603d2007c0190259001608b807d022e001475c810d1d81003630f8017011a1ae435d809f21b6025c006800f2172022c850814d03363b3a007c00d0c3e003c854813b021a3b5425e908e801f003430f80d90242059483e84bd1d89003600b808d0c3e1aec35c809f21b6025c30e80e10c46003c006851d21460594763400f812e066c1a5808b02f2013a006d0ab2176149409d8fc103363b5a002c117027605c483c4003802e066c001800d0056042c29c950b00b615c42b984e70036007400280310856003c80986b1081251a41a082730e564864853400f800600340cd80170056042c018805b0856001400e801b2a16139c2b985710196) (ReplayFast.packedGroup 1 0x254001808d000e0014267800101be0314004800b168a2d941cf83bf018e50dc3e7882d07d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34394 : (runProg 6 (evenMask 217) (s34394,get4 s34394 0) p34394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h76 h80 h88 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R Z7582 u92 92),(R u1 Z3 1)⟩,⟨Z926,Z4495,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3762,(R Z7741 u108 108),(R u65 Z128 65)⟩,⟨(R Z1116 u24 24),Z4769,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),Z5607,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2818 120),Z6734,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4029,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,Z4883,Z1323,Z1323⟩,⟨(R Z2161 u46 46),Z5976,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3018,Z6966,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z544 76),Z4329,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1488 93),Z5312,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6238,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3313 u124 124),(R Z7258 u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7612 u108 108),(R u65 Z26 65)⟩,⟨Z970,Z4534,Z970,Z970⟩,⟨Z1762,Z5508,Z1762,Z1762⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3830,Z7774,(R u76 Z178 76)⟩,⟨Z1167,Z4794,Z1167,Z1167⟩,⟨(R (R u38 Z1946 38) u46 46),Z5662,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2872 120),Z6810,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z380,Z4203,Z380,Z380⟩,⟨Z1358,Z5207,Z1358,Z1358⟩,⟨Z2199,Z6024,Z2199,Z2199⟩,⟨(R u60 Z3056 60),Z7003,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4366,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5342,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),Z6368,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3351,(R Z7347 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z7696 u64 64) u92 92),(R u1 Z43 1)⟩,⟨Z1003,Z4583,Z1003,Z1003⟩,⟨Z1819,Z5532,Z1819,Z1819⟩,⟨(R u120 Z2666 120),(R Z6634 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u14 Z255 14),Z3883,Z7806,(R u14 Z255 14)⟩,⟨(R u88 Z1233 88),Z4816,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2030,Z5733,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z6849 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4246,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z5229,Z1404,Z1404⟩,⟨(R u60 Z2245 60),Z6084,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3180 u64 64),(R Z7035 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4414,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1556 29),Z5377,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3418,(R (R Z7382 u64 64) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R Z7718 u92 92),(R u1 Z90 1)⟩,⟨(R Z1039 u92 92),Z4675,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1835,Z5575,Z1835,Z1835⟩,⟨(R u120 Z2762 120),Z6678,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z303,Z4002,(R Z7842 u64 64),Z303⟩,⟨(R u29 Z1261 29),Z4842,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z5841,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,(R Z6890 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z500 76),Z4292,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u60 Z1428 60),Z5262,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),(R Z6168 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3243,(R (R Z7157 u64 64) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5430,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z6516 u92 92),Z2522,Z2522⟩,⟨Z3465,(R Z7524 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R Z7586 u92 92),(R u1 Z9 1)⟩,⟨Z931,Z4508,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6560,Z2575,Z2575⟩⟩,⟨⟨Z141,Z3767,(R Z7748 u108 108),Z141⟩,⟨(R Z1121 u24 24),Z4774,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1870 u108 108),Z5615,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2822 120),(R Z6747 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4042,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1330,Z4889,Z1330,Z1330⟩,⟨Z2179,(R Z5988 u92 92),Z2179,Z2179⟩,⟨Z3042,(R (R Z6985 u92 92) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z548 76),Z4341,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1492 93),Z5317,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R Z6268 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z7267,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7619,(R u65 Z30 65)⟩,⟨Z983,Z4546,Z983,Z983⟩,⟨(R Z1787 u39 39),Z5514,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6600 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3866,(R Z7780 u108 108),(R u76 Z185 76)⟩,⟨(R Z1173 u24 24),Z4800,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2009 103),Z5691,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6829 u92 92),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4211,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨(R u60 Z3066 60),Z7011,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4373,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5352,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6380,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3359,(R Z7355 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7704 u64 64) u92 92),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),Z4650,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1823,Z5540,Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R Z6648 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3982,(R Z7817 u64 64),(R u38 Z263 38)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4824,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2048,Z5741,Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R Z6856 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1409 u92 92),Z5236,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2253,(R Z6100 u64 64),Z2253,Z2253⟩,⟨Z3196,(R Z7096 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4422,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1566 29),Z5401,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),(R Z6448 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,Z7495,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R Z7724 u92 92),(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),Z4688,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1842,Z5586,Z1842,Z1842⟩,⟨(R u120 Z2773 120),Z6696,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z314,Z4007,Z314,Z314⟩,⟨(R u93 Z1281 93),Z4848,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5852,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,Z6924,Z2992,Z2992⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨(R u29 Z1470 29),Z5271,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6184,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3259,(R Z7216 u92 92),Z3259,Z3259⟩⟩,⟨⟨Z883,Z4466,Z883,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),Z5438,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2528 49),(R Z6528 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R Z7545 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7596 u64 64),(R u1 Z18 1)⟩,⟨Z936,Z4515,Z936,Z936⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6570,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3793,(R (R Z7753 u64 64) u108 108),(R Z163 u12 12)⟩,⟨(R u88 Z1135 88),Z4782,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1917 109),Z5638,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2829 103),(R Z6795 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z4047,Z354,Z354⟩,⟨Z1343,Z4897,Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6000,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3046 u124 124),(R (R Z6991 u64 64) u92 92),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z555,Z4347,Z555,Z555⟩,⟨(R u93 Z1496 93),Z5326,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6280,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,(R Z7291 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R Z7688 u92 92),Z35⟩,⟨Z988,Z4551,Z988,Z988⟩,⟨(R u103 Z1796 103),Z5520,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z6608,Z2626,Z2626⟩⟩,⟨⟨Z194,Z3875,(R Z7797 u108 108),Z194⟩,⟨(R u88 Z1181 88),Z4806,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2021 103),Z5700,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2880 120),(R Z6837 u92 92),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4226,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1376,Z5217,Z1376,Z1376⟩,⟨Z2235,Z6068,Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7015 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4382,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1530 93),Z5363,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),(R Z6400 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3392,(R Z7363 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R Z7708 u92 92),(R u65 Z67 65)⟩,⟨Z1018,Z4655,Z1018,Z1018⟩,⟨Z1827,Z5546,Z1827,Z1827⟩,⟨(R u113 Z2714 113),Z6654,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3989,(R (R Z7822 u64 64) u108 108),(R Z294 u78 78)⟩,⟨(R u88 Z1244 88),Z4828,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u103 Z2063 103),Z5752,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2953,(R Z6862 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z466 14),Z4262,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R Z2264 u12 12),(R Z6128 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3208,(R Z7118 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4431,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1580 93),Z5418,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R Z6500 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,(R Z7512 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R Z7730 u92 92),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨Z2787,Z6718,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),Z4011,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),Z4854,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z5868,Z2146,Z2146⟩,⟨(R Z2996 u124 124),Z6949,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4314,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1476 29),Z5292,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),(R Z6208 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3292 120),(R Z7238 u92 92),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z898,Z4471,Z898,Z898⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5447,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z7554,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7605 u108 108),(R u65 Z22 65)⟩,⟨Z959,Z4529,Z959,Z959⟩,⟨Z1758,Z5497,Z1758,Z1758⟩,⟨(R u49 Z2590 49),(R Z6576 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3820,(R Z7767 u64 64),(R Z167 u12 12)⟩,⟨Z1160,Z4786,Z1160,Z1160⟩,⟨(R u38 Z1936 38),Z5656,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2867 120),(R Z6805 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4196,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),Z5196,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2188 u108 108),Z6008,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3050 u124 124),Z6995,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4352,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6358 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R Z7325 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7692 u92 92),(R u1 Z39 1)⟩,⟨Z993,Z4564,Z993,Z993⟩,⟨(R u103 Z1808 103),Z5526,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2648 60),Z6624,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R Z7801 u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),Z4812,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2026 103),Z5712,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6841 u108 108),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4232,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨(R Z2239 u108 108),(R Z6076 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7021 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),Z4401,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1552 u78 78),Z5371,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2481 80),Z6416,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3399,(R Z7376 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R (R Z7712 u92 92) u108 108),(R u65 Z71 65)⟩,⟨Z1025,Z4668,Z1025,Z1025⟩,⟨Z1831,Z5567,Z1831,Z1831⟩,⟨(R u38 Z2742 38),Z6668,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3994,(R (R Z7831 u64 64) u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨(R u88 Z1248 88),Z4836,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2074,Z5781,Z2074,Z2074⟩,⟨Z2964,(R Z6873 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z483 u12 12),Z4271,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1420 60),Z5253,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z6148,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u64 64),(R Z7130 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5424,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7516 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7734 u108 108),(R u65 Z118 65)⟩,⟨Z1091,Z4730,Z1091,Z1091⟩,⟨Z1857,Z5601,Z1857,Z1857⟩,⟨(R (R Z2810 u39 39) u56 56),Z6725,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4024,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1309,Z4862,Z1309,Z1309⟩,⟨Z2156,Z5958,Z2156,Z2156⟩,⟨(R u60 Z3000 60),(R Z6958 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4320,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),Z5301,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6216,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3299 120),(R Z7245 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z907,Z4490,Z907,Z907⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5453,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2552 113),(R Z6543 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3512,(R Z7578 u92 92),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7583 u92 92),(R u1 Z5 1)⟩,⟨Z927,Z4496,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5462,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3763,Z7742,(R u65 Z129 65)⟩,⟨(R Z1117 u24 24),Z4770,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1867,Z5610,Z1867,Z1867⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6735,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4030,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z4884,Z1327,Z1327⟩,⟨(R Z2162 u46 46),Z5978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3037,Z6968,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z545 76),Z4330,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1489 93),Z5314,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z6244,Z2382,Z2382⟩,⟨Z3317,(R Z7264 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7613 u108 108),(R u65 Z27 65)⟩,⟨Z971,Z4535,Z971,Z971⟩,⟨(R Z1763 u102 102),Z5509,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2605 113),Z6596,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3854,(R Z7775 u64 64),(R u76 Z181 76)⟩,⟨(R Z1169 u24 24),Z4797,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5667,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6811 u108 108),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u88 Z382 88),Z4206,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1359 u92 92),Z5208,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2205,(R Z6028 u64 64),Z2205,Z2205⟩,⟨(R u60 Z3060 60),(R Z7008 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4367,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5345,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z6374 u108 108),Z2435,Z2435⟩,⟨Z3352,(R Z7350 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7698 u92 92) u108 108),(R u1 Z44 1)⟩,⟨Z1004,Z4584,Z1004,Z1004⟩,⟨Z1820,Z5535,Z1820,Z1820⟩,⟨(R u120 Z2667 120),(R Z6636 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3885,(R Z7807 u64 64),(R u38 (R u14 Z256 14) 38)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4819,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u38 Z2041 38),Z5736,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2908 49),Z6850,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4247,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7084 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z776,Z4415,Z776,Z776⟩,⟨(R u29 Z1557 29),Z5380,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,Z7385,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7720 u92 92),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z5576,Z1836,Z1836⟩,⟨(R u120 Z2764 120),Z6680,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z305,Z4003,(R Z7848 u64 64),Z305⟩,⟨(R u29 Z1266 29),Z4843,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z5842,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,(R Z6900 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z501 76),Z4294,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u60 Z1431 60),Z5263,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),Z6172,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,(R Z7162 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5432,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),(R Z6518 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R Z7532 u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3555,(R (R Z7587 u64 64) u92 92),(R u1 Z11 1)⟩,⟨Z932,Z4510,Z932,Z932⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6564,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z154,Z3769,(R Z7749 u108 108),Z154⟩,⟨(R u88 Z1122 88),Z4777,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,Z5616,Z1871,Z1871⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6766,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4043,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1332,Z4892,Z1332,Z1332⟩,⟨Z2180,Z5992,Z2180,Z2180⟩,⟨Z3043,(R Z6986 u92 92),Z3043,Z3043⟩⟩,⟨⟨Z550,Z4343,Z550,Z550⟩,⟨(R u93 Z1493 93),Z5320,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6270,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3321,(R Z7272 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7620,(R u65 Z31 65)⟩,⟨Z984,Z4547,Z984,Z984⟩,⟨(R Z1788 u39 39),Z5515,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6602 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z186,Z3868,(R (R Z7781 u64 64) u108 108),Z186⟩,⟨(R u88 Z1175 88),Z4801,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2010 103),Z5692,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2877 120),(R Z6831 u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u80 Z388 80),Z4214,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨Z2212,(R Z6060 u92 92),Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7012,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4377,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1509 29),Z5353,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6382,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3382,Z7360,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R (R Z7705 u92 92) u108 108),(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),Z4651,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨(R u49 Z2694 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3983,(R Z7818 u108 108),(R u14 Z264 14)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4825,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5742,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨Z455,Z4254,Z455,Z455⟩,⟨(R Z1410 u92 92),Z5237,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 Z2254 60),Z6104,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,Z7099,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z812 80),Z4423,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1567 29),Z5403,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z6494 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3428,Z7496,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,(R Z7725 u92 92),(R u1 Z101 1)⟩,⟨Z1065,Z4690,Z1065,Z1065⟩,⟨Z1845,Z5587,Z1845,Z1845⟩,⟨(R u120 Z2775 120),Z6704,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z317,Z4008,Z317,Z317⟩,⟨(R u93 Z1286 93),Z4849,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5855,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2993 u124 124),(R Z6925 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z524,Z4310,Z524,Z524⟩,⟨(R u29 Z1472 29),Z5272,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),(R Z6190 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,(R Z7220 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z894,Z4467,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),Z5441,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R Z7546 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7598 u108 108),(R u65 Z19 65)⟩,⟨Z941,Z4516,Z941,Z941⟩,⟨Z1752,Z5492,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z6572,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z164,Z3794,Z7754,Z164⟩,⟨Z1140,Z4783,Z1140,Z1140⟩,⟨(R u38 Z1930 38),Z5645,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u103 Z2830 103),Z6796,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,Z4048,Z357,Z357⟩,⟨Z1350,Z4903,Z1350,Z1350⟩,⟨(R Z2185 u108 108),(R Z6002 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3047 u124 124),Z6992,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z556,Z4349,Z556,Z556⟩,⟨(R u93 Z1497 93),Z5328,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6288,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3327,(R Z7313 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7689 u92 92),(R u1 Z36 1)⟩,⟨Z989,Z4552,Z989,Z989⟩,⟨(R u103 Z1797 103),Z5521,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,Z6610,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7798 u108 108),(R u1 Z195 1)⟩,⟨(R u88 Z1184 88),Z4807,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2022 103),Z5701,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z6838 u64 64) u92 92),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4227,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z6070,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7016 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4395,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R Z6406 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3393,(R Z7370 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7709 u92 92),(R u65 Z68 65)⟩,⟨Z1019,Z4656,Z1019,Z1019⟩,⟨Z1828,Z5549,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3990,(R Z7825 u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4831,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5768,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u60 Z2958 60),(R Z6863 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4266,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1415,Z5246,Z1415,Z1415⟩,⟨(R u45 Z2302 45),Z6132,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,(R Z7120 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z823 80),Z4442,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1581 93),Z5419,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6504 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,(R Z7513 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,(R (R Z7731 u64 64) u92 92),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4703,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨Z2802,(R Z6720 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R Z324 u39 39),Z4012,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1299 93),Z4857,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z5935,Z2150,Z2150⟩,⟨Z2997,(R Z6952 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z535 u12 12),Z4316,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1477 29),Z5293,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3293,(R Z7240 u92 92),Z3293,Z3293⟩⟩,⟨⟨Z900,Z4475,Z900,Z900⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5448,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,(R Z7556 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7606,(R u65 Z23 65)⟩,⟨Z960,Z4531,Z960,Z960⟩,⟨(R Z1759 u102 102),Z5498,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2591 49),Z6580,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3821,(R Z7769 u108 108),(R u76 Z172 76)⟩,⟨Z1161,Z4787,Z1161,Z1161⟩,⟨(R u38 Z1937 38),Z5657,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2868 120),(R Z6807 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4199,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),Z5197,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨Z3051,Z6998,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4361,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1501 29),Z5339,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R Z6360 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,Z7326,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7693 u92 92),(R u1 Z40 1)⟩,⟨Z997,Z4568,Z997,Z997⟩,⟨(R u103 Z1809 103),Z5527,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2651 u56 56),(R Z6628 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R Z7802 u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R u88 Z1229 88),Z4813,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2027 103),Z5715,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6842,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u88 Z398 88),Z4234,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R Z2240 u108 108),Z6078,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7022,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4402,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,Z5372,Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R Z6424 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3412,(R Z7377 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R (R Z7715 u92 92) u108 108),Z87⟩,⟨(R u88 Z1027 88),Z4670,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1832,Z5570,Z1832,Z1832⟩,⟨(R u38 Z2751 38),(R Z6672 u64 64),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3996,Z7835,(R (R Z299 u78 78) u102 102)⟩,⟨Z1254,Z4837,Z1254,Z1254⟩,⟨(R u120 Z2075 120),Z5782,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,(R Z6877 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),Z4274,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1422 60),Z5256,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6150,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R Z3235 u64 64),Z7131,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5425,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6510 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7517 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7735,(R u65 Z125 65)⟩,⟨Z1095,Z4731,Z1095,Z1095⟩,⟨Z1860,Z5602,Z1860,Z1860⟩,⟨(R u120 Z2815 120),Z6726,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4025,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1310,Z4863,Z1310,Z1310⟩,⟨(R Z2157 u46 46),Z5964,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3005 60),(R Z6960 u92 92),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4322,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1485 93),Z5302,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6220,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3304 120),Z7249,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z908,Z4491,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6544 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3519,(R Z7579 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R Z7584 u92 92),(R u1 Z7 1)⟩,⟨Z929,Z4506,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3764,Z7743,(R u65 Z130 65)⟩,⟨(R Z1118 u24 24),Z4771,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1868 u108 108),Z5611,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2820 120),(R Z6737 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z343,Z4031,Z343,Z343⟩,⟨Z1328,Z4887,Z1328,Z1328⟩,⟨Z2170,Z5980,Z2170,Z2170⟩,⟨Z3038,(R Z6982 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z546 76),Z4331,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1490 93),Z5315,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z6250 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,(R Z7265 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7617 u64 64) u108 108),(R u65 Z28 65)⟩,⟨Z979,Z4536,Z979,Z979⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6598 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3860,(R Z7776 u108 108),(R u76 Z182 76)⟩,⟨(R Z1170 u24 24),Z4798,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5671,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 Z2874 120),Z6812,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4207,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R Z7009 u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4368,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5347,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2440,(R Z6376 u108 108),Z2440,Z2440⟩,⟨Z3355,Z7353,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7699 u92 92),(R u1 Z45 1)⟩,⟨Z1005,Z4587,Z1005,Z1005⟩,⟨Z1821,Z5536,Z1821,Z1821⟩,⟨(R u120 Z2673 120),(R Z6640 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u14 Z261 14),Z3886,(R Z7811 u64 64),(R u14 Z261 14)⟩,⟨(R u88 Z1235 88),Z4820,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u38 Z2043 38),Z5737,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2921 113),Z6854,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4250,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1407 u92 92),Z5233,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2248 60),Z6096,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7089,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4418,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1564 29),Z5397,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,(R Z7490 u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7721 u92 92),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),Z4686,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,Z5579,Z1837,Z1837⟩,⟨Z2769,Z6682,Z2769,Z2769⟩⟩,⟨⟨Z306,Z4004,(R Z7852 u64 64),Z306⟩,⟨(R u29 Z1267 29),Z4844,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z5845,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,Z6909,Z2990,Z2990⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨(R u29 Z1468 29),Z5266,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6178,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3255,(R Z7181 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5436,Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z6520 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7539 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3559,Z7589,(R u1 Z14 1)⟩,⟨Z933,Z4511,Z933,Z933⟩,⟨(R u38 Z1723 38),Z5472,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2578 49),(R Z6566 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z160,Z3773,(R Z7750 u108 108),Z160⟩,⟨(R u88 Z1133 88),Z4778,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5633,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),Z6770,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z347,Z4044,Z347,Z347⟩,⟨Z1341,Z4893,Z1341,Z1341⟩,⟨Z2182,Z5996,Z2182,Z2182⟩,⟨Z3044,(R Z6987 u92 92),Z3044,Z3044⟩⟩,⟨⟨Z551,Z4344,Z551,Z551⟩,⟨(R u93 Z1494 93),Z5321,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6272,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,(R Z7275 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7622 u64 64),(R u65 Z32 65)⟩,⟨Z985,Z4548,Z985,Z985⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6604 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3873,Z7784,(R u76 Z187 76)⟩,⟨(R u88 Z1179 88),Z4802,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2013 103),Z5696,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2878 120),(R (R Z6832 u92 92) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 Z390 80),Z4215,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1370,Z5215,Z1370,Z1370⟩,⟨Z2229,Z6062,Z2229,Z2229⟩,⟨(R u60 Z3068 60),Z7013,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4378,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5356,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6392,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3384,(R Z7361 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R Z7706 u92 92),(R u65 Z65 65)⟩,⟨(R Z1014 u24 24),Z4652,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1825,Z5544,Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3984,(R Z7820 u108 108),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4826,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u103 Z2061 103),Z5745,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩,⟨⟨Z459,Z4256,Z459,Z459⟩,⟨(R Z1411 u92 92),Z5240,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u60 Z2256 60),Z6120,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3206,Z7101,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4426,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1568 29),Z5410,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R Z6496 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7498,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,(R (R Z7726 u64 64) u92 92),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨Z2778,(R Z6708 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z321,Z4009,Z321,Z321⟩,⟨(R u93 Z1287 93),Z4852,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5856,Z2133,Z2133⟩,⟨(R Z2994 u124 124),Z6946,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z525,Z4311,Z525,Z525⟩,⟨(R u29 Z1473 29),Z5275,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6192 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,Z7221,Z3261,Z3261⟩⟩,⟨⟨Z895,Z4469,Z895,Z895⟩,⟨(R (R Z1629 u16 16) u64 64),Z5442,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R (R Z7551 u64 64) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,Z7599,(R u65 Z20 65)⟩,⟨Z953,Z4527,Z953,Z953⟩,⟨Z1753,Z5493,Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R Z6574 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3799,(R Z7758 u64 64),(R Z165 u12 12)⟩,⟨Z1146,Z4784,Z1146,Z1146⟩,⟨(R u38 Z1931 38),Z5646,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2831,(R Z6799 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z360,Z4192,Z360,Z360⟩,⟨Z1351,Z5193,Z1351,Z1351⟩,⟨(R Z2186 u108 108),(R Z6004 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3048 u124 124),Z6993,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨(R u93 Z1498 93),Z5329,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6350,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R Z7321 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7690 u92 92) u108 108),(R u1 Z37 1)⟩,⟨Z991,Z4562,Z991,Z991⟩,⟨(R u103 Z1798 103),Z5522,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2643 60),Z6612,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7799 u108 108),(R u65 Z221 65)⟩,⟨Z1193,Z4808,Z1193,Z1193⟩,⟨(R u103 Z2024 103),Z5710,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6839,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u88 Z395 88),Z4228,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6072,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7017 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4399,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5367,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),(R Z6408 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3395,Z7371,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R Z7710 u92 92),(R u65 Z69 65)⟩,⟨(R u88 Z1021 88),Z4666,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1829,Z5550,Z1829,Z1829⟩,⟨Z2731,Z6660,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u102 102),Z3991,(R (R Z7829 u64 64) u108 108),(R Z296 u102 102)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4832,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5773,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u60 Z2959 60),(R Z6867 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4269,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u60 Z1417 60),Z5247,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6136,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,(R Z7122 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4443,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1582 93),Z5420,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R Z7514 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R (R Z7732 u64 64) u92 92),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z4704,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5597,Z1854,Z1854⟩,⟨Z2805,Z6721,Z2805,Z2805⟩⟩,⟨⟨(R Z325 u39 39),Z4021,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1304,Z4858,Z1304,Z1304⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨(R Z2998 u124 124),Z6953,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4317,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1479 29),Z5296,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2325 109),Z6212,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3294,(R (R Z7241 u92 92) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z901,Z4486,Z901,Z901⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5449,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z7560 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7607,(R u65 Z24 65)⟩,⟨Z962,Z4532,Z962,Z962⟩,⟨(R Z1760 u102 102),Z5501,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2602 113),Z6582,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3823,Z7770,(R u76 Z175 76)⟩,⟨Z1164,Z4789,Z1164,Z1164⟩,⟨(R u38 Z1940 38),Z5658,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6808,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4200,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1356 u92 92),Z5201,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨(R u60 Z3054 60),(R Z7000 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4362,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1502 29),Z5340,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6362,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3339,(R Z7343 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7694 u92 92),(R u1 Z41 1)⟩,⟨Z998,Z4570,Z998,Z998⟩,⟨Z1815,Z5530,Z1815,Z1815⟩,⟨(R u120 Z2660 120),(R Z6630 u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z244,Z3881,Z7803,Z244⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4814,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u103 Z2028 103),Z5716,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6847 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4235,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1386,Z5225,Z1386,Z1386⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7030 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),Z4403,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1554 29),Z5375,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3413,(R Z7378 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R (R Z7716 u92 92) u108 108),Z88⟩,⟨(R u88 Z1028 88),Z4671,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1833,Z5571,Z1833,Z1833⟩,⟨(R u38 Z2753 38),Z6674,(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨Z300,Z3998,Z7840,Z300⟩,⟨(R u29 Z1255 29),Z4838,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨Z2978,(R Z6880 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z489 76),Z4276,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1424,Z5258,Z1424,Z1424⟩,⟨(R u109 Z2313 109),Z6160,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R Z7145 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R Z6512 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R Z7519 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7739,(R u65 Z126 65)⟩,⟨Z1101,Z4732,Z1101,Z1101⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6729,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4027,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z4866,Z1321,Z1321⟩,⟨(R Z2158 u46 46),Z5968,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z3006 60),Z6961,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4324,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1486 93),Z5305,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6224,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3305 120),(R Z7250 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z920,Z4492,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3527,(R Z7580 u92 92),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7585 u92 92),(R u1 Z8 1)⟩,⟨Z930,Z4507,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5466,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6558,Z2574,Z2574⟩⟩,⟨⟨Z139,Z3765,(R Z7747 u64 64),Z139⟩,⟨(R Z1119 u24 24),Z4773,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u108 108),Z5612,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6742,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4032,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1329,Z4888,Z1329,Z1329⟩,⟨Z2171,(R Z5986 u92 92),Z2171,Z2171⟩,⟨Z3041,(R Z6984 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z547 76),Z4332,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1491 93),Z5316,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z6252 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z7266,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7618,(R u65 Z29 65)⟩,⟨Z980,Z4545,Z980,Z980⟩,⟨(R Z1786 u39 39),Z5511,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6599 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3861,(R Z7779 u108 108),(R u76 Z184 76)⟩,⟨(R Z1172 u24 24),Z4799,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2004 103),Z5688,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z6817 u64 64),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u88 Z385 88),Z4210,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1362,Z5210,Z1362,Z1362⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,⟨(R u60 Z3062 60),Z7010,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4369,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1507 29),Z5350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6378,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3357,Z7354,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7702 u92 92),(R u65 Z62 65)⟩,⟨Z1009,Z4588,Z1009,Z1009⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R Z2678 u124 124),(R Z6644 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3923,(R Z7816 u64 64),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4821,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u38 Z2045 38),Z5738,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2933 113),(R Z6855 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4251,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1408 u92 92),Z5234,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 Z2250 60),(R Z6098 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3195,(R Z7094 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4419,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1565 29),Z5398,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3425,(R Z7494 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R (R Z7722 u64 64) u92 92),(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),Z4687,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,Z5580,Z1838,Z1838⟩,⟨(R u120 Z2771 120),(R Z6688 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z308,Z4006,Z308,Z308⟩,⟨Z1278,Z4847,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5846,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,Z6911,Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4306,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1469 29),Z5267,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6180,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,Z7202,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4464,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z6524 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z7540,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3560,(R Z7590 u108 108),(R u1 Z16 1)⟩,⟨Z934,Z4512,Z934,Z934⟩,⟨(R u38 Z1725 38),Z5488,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3774,(R Z7752 u108 108),(R Z162 u12 12)⟩,⟨(R u88 Z1134 88),Z4779,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5637,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,Z6793,Z2828,Z2828⟩⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,⟨Z1342,Z4896,Z1342,Z1342⟩,⟨(R Z2183 u108 108),Z5998,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3045,(R Z6990 u92 92),Z3045,Z3045⟩⟩,⟨⟨Z554,Z4346,Z554,Z554⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),Z6274,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,Z7280,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z7626 u64 64),(R u65 Z34 65)⟩,⟨Z986,Z4550,Z986,Z986⟩,⟨(R Z1791 u39 39),Z5519,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3874,(R Z7786 u64 64),Z190⟩,⟨(R u88 Z1180 88),Z4803,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2016 103),Z5697,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6833 u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u88 Z391 88),Z4216,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1374,Z5216,Z1374,Z1374⟩,⟨Z2232,Z6064,Z2232,Z2232⟩,⟨(R u60 Z3072 60),Z7014,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z724,Z4379,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6398 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3385,Z7362,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7707 u92 92),(R u65 Z66 65)⟩,⟨(R u88 Z1016 88),Z4654,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1826,Z5545,Z1826,Z1826⟩,⟨(R u113 Z2713 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3986,(R Z7821 u108 108),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4827,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5746,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u60 Z2947 60),Z6861,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4258,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R Z6126 u92 92),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,(R Z7106 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4427,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1569 29),Z5411,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),(R Z6498 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R Z7500 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R (R Z7729 u64 64) u92 92),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5591,Z1848,Z1848⟩,⟨(R Z2785 u102 102),(R Z6712 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z322 u39 39),Z4010,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1292 93),Z4853,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5862,Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R Z6948 u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,Z4312,Z531,Z531⟩,⟨(R u29 Z1474 29),Z5276,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6204,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z7224,Z3263,Z3263⟩⟩,⟨⟨Z896,Z4470,Z896,Z896⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5443,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6534,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z7552,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R Z7604 u64 64),(R u65 Z21 65)⟩,⟨Z957,Z4528,Z957,Z957⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨(R u49 Z2589 49),(R Z6575 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3800,(R Z7762 u64 64),(R Z166 u12 12)⟩,⟨Z1148,Z4785,Z1148,Z1148⟩,⟨(R u38 Z1934 38),Z5653,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u103 Z2833 103),Z6800,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z366,Z4194,Z366,Z366⟩,⟨Z1353,Z5194,Z1353,Z1353⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R Z3049 u124 124),(R Z6994 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z564,Z4351,Z564,Z564⟩,⟨(R u93 Z1499 93),Z5334,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6352,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7691 u92 92),(R u1 Z38 1)⟩,⟨Z992,Z4563,Z992,Z992⟩,⟨Z1799,Z5525,Z1799,Z1799⟩,⟨Z2644,Z6620,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R Z7800 u108 108),(R u65 Z227 65)⟩,⟨Z1200,Z4811,Z1200,Z1200⟩,⟨(R u103 Z2025 103),Z5711,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2883 120),Z6840,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4231,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1383,Z5222,Z1383,Z1383⟩,⟨(R Z2238 u108 108),(R Z6074 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7020 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4400,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z5368,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2477 80),Z6412,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3397,Z7375,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R (R Z7711 u64 64) u92 92),(R u65 Z70 65)⟩,⟨(R u88 Z1022 88),Z4667,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1830,Z5566,Z1830,Z1830⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3992,(R Z7830 u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4833,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u120 Z2073 120),Z5777,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2962 60),(R (R Z6868 u64 64) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4270,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1418,Z5248,Z1418,Z1418⟩,⟨(R u45 Z2304 45),Z6138,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3233 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z830,Z4444,Z830,Z830⟩,⟨(R u93 Z1583 93),Z5421,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),(R (R Z6507 u92 92) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,(R (R Z7515 u92 92) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7733,(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),Z4707,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨(R (R Z2808 u39 39) u56 56),Z6722,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4023,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1307,Z4861,Z1307,Z1307⟩,⟨Z2152,Z5956,Z2152,Z2152⟩,⟨Z2999,Z6954,Z2999,Z2999⟩⟩,⟨⟨(R Z537 u12 12),Z4318,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5297,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2326 109),Z6214,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3298 120),(R Z7242 u92 92),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z906,Z4487,Z906,Z906⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5452,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2551 113),(R Z6542 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R Z7565 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7611 u64 64),(R u65 Z25 65)⟩,⟨Z967,Z4533,Z967,Z967⟩,⟨(R Z1761 u102 102),Z5502,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3824,Z7771,(R u76 Z176 76)⟩,⟨Z1165,Z4792,Z1165,Z1165⟩,⟨(R u38 Z1943 38),Z5661,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2871 120),Z6809,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4202,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1357 u92 92),Z5203,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨(R u60 Z3055 60),(R Z7002 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4363,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5341,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6366,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3341,(R (R Z7346 u92 92) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7695 u92 92),(R u1 Z42 1)⟩,⟨Z999,Z4572,Z999,Z999⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u120 Z2661 120),(R Z6632 u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z247,Z3882,Z7805,Z247⟩,⟨(R u88 Z1232 88),Z4815,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u103 Z2029 103),Z5732,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2887 120),Z6848,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1401,Z5228,Z1401,Z1401⟩,⟨Z2243,Z6082,Z2243,Z2243⟩,⟨Z3158,Z7031,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z758 80),Z4404,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),Z5376,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z6428,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3417,(R Z7380 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u1 Z89 1)⟩,⟨(R u88 Z1034 88),Z4672,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1834,Z5572,Z1834,Z1834⟩,⟨(R u38 Z2754 38),Z6676,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z302,Z3999,(R Z7841 u64 64),Z302⟩,⟨(R u29 Z1260 29),Z4839,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z5838,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z6888,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z499 76),Z4288,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 Z1426 60),Z5261,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R Z6166 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z7146,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4451,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5429,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6514 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R (R Z7521 u64 64) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7740 u64 64),(R u65 Z127 65)⟩,⟨Z1114,Z4768,Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z5606,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2817 120),(R Z6730 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z340,Z4028,Z340,Z340⟩,⟨Z1322,Z4867,Z1322,Z1322⟩,⟨(R Z2159 u46 46),Z5974,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z3009 60),Z6963,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4326,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1487 93),Z5306,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6228,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3306,(R Z7256 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z923,Z4494,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R (R Z7581 u92 92) u108 108),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34394 ok34394)
