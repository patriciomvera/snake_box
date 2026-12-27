import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (node (lf 11142328850567594852366) (lf 9298122879135705120814) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839151175) (lf 138004682637422) (lf 5839151175) (lf 5839151175)) (lf 135805189939383)) (node (node (lf 13490004101) (lf 1144031961552699459) (lf 13490004101) (lf 13490004101)) (node (lf 11511308769138242388008) (lf 963880277192015936) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 778271) (lf 1130538762373087342) (lf 778271) (lf 778271)) (lf 3187075)) (node (node (lf 10182981059645083369476) (lf 1117002666804314142) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 139652339056726) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 96767089885206) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 139649252048936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1130511268542185492) (lf 13758980235) (lf 13758980235)) (node (lf 7986896947) (lf 140753998577782) (lf 7986896947) (lf 7986896947)) (lf 3187075))) (node (node (node (lf 872488965) (lf 1144021519950659638) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 954862082686713908) (lf 12282405043) (lf 12282405043)) (node (lf 6510272597) (lf 138005084799032) (lf 6510272597) (lf 6510272597)) (lf 8121131065)) (node (node (lf 13758472331) (lf 783718697226534942) (lf 13758472331) (lf 13758472331)) (node (lf 1466523) (lf 14362001472) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (lf 3260681)) (node (node (lf 10256777044239291965446) (lf 16643981342) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412670170696942895236) (lf 137997836402696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 96768029556772) (lf 136904835899593) (lf 136904835899593)) (lf 3162439)) (node (node (lf 57728185999397) (lf 954857684640202796) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323533) (lf 1130517865746268182) (lf 130306155323533) (lf 130306155323533)) (node (lf 112434528969722038816768052) (lf 9076689904751377694788) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 95660598911006))) (node (node (node (lf 11074183301) (lf 13422362659) (lf 11074183301) (lf 11074183301)) (node (lf 846776247694688404) (lf 1135006070466150452) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 1130531063107223622) (lf 1810635) (lf 1810635)) (lf 2056435)) (node (node (lf 11879440525) (lf 954858784151683102) (lf 11879440525) (lf 11879440525)) (node (lf 1024061) (lf 9298113886230101524552) (lf 1024061) (lf 1024061)) (node (lf 7047258181) (lf 7674737322161552801800) (lf 7047258181) (lf 7047258181)) (lf 3440925)) (node (node (lf 156136825651220) (lf 7379517376979811090472) (lf 156136825651220) (lf 156136825651220)) (node (lf 5436416071) (lf 140746616168456) (lf 5436416071) (lf 5436416071)) (node (lf 68726792478797) (lf 8707800041680603316260) (lf 68726792478797) (lf 68726792478797)) (lf 3318163)) (node (node (lf 3020251147) (lf 117659287601196) (lf 3020251147) (lf 3020251147)) (node (lf 7449665551) (lf 140748495216676) (lf 7449665551) (lf 7449665551)) (node (lf 139104664330421) (lf 9076897092324469669996) (lf 139104664330421) (lf 139104664330421)) (lf 900827139132686376))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (node (lf 135252682399922) (lf 9371846809433940754486) (lf 135252682399922) (lf 135252682399922)) (node (lf 794717) (lf 140754334384208) (lf 794717) (lf 794717)) (lf 115457101795695841518534718)) (node (node (lf 936845489046913160) (lf 100059853537310) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 17114325175) (lf 117661971955796) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 140746884055052) (lf 16443547813) (lf 16443547813)) (lf 3326247)) (node (node (lf 55528894308389) (lf 7896125290236420390952) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147973) (lf 1130538755796418572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 140750776483878) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 130304812884133) (lf 954858784151830574) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852433477) (lf 17181138982) (lf 7852433477) (lf 7852433477)) (lf 113038991888536552793096246) (lf 819750793317302307)))) (node (node (node (node (lf 548871) (lf 100066497396790) (lf 548871) (lf 548871)) (node (lf 1071953480082866318) (lf 1144009971320225838) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 7986667543) (lf 135251742384246) (lf 7986667543) (lf 7986667543)) (lf 9150697582724241866934)) (node (node (lf 13490266249) (lf 1597536) (lf 13490266249) (lf 13490266249)) (node (lf 1007667) (lf 1144024264971190336) (lf 1007667) (lf 1007667)) (node (lf 1585320401457348688) (lf 140753863925876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3285391)) (node (node (lf 12147925125) (lf 116554675683358) (lf 12147925125) (lf 12147925125)) (node (lf 97926090784102505085681668) (lf 17046683744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 140749300744214) (lf 66527500738633) (lf 66527500738633)) (lf 3375425)) (node (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 1062934734143586324) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 1098987168514752568) (lf 16309182643) (lf 16309182643)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 117653516083264) (lf 1409392645) (lf 1409392645)) (node (lf 16308953267) (lf 1116991671687970868) (lf 16308953267) (lf 16308953267)) (node (lf 8120967255) (lf 17181925432) (lf 8120967255) (lf 8120967255)) (lf 141303956300009)) (node (node (lf 13758734477) (lf 11274616862) (lf 13758734477) (lf 13758734477)) (node (lf 2056347) (lf 786496) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 140746615472136) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 14429642887) (lf 1144052852273938462) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 137997836550152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 882795691481956388) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342663)) (node (node (lf 10920940896786378440740) (lf 1135001672419377196) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8117504253868195217548) (lf 1130537656955863062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905641320629) (lf 9003074065242245660740) (lf 136905641320629) (lf 136905641320629)) (lf 117660831105054))) (node (node (node (lf 1105927) (lf 1117002671837872200) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1130537660177088582) (lf 1827019) (lf 1827019)) (lf 14020088513050675216444)) (node (node (lf 1450127) (lf 1116988373152940062) (lf 1450127) (lf 1450127)) (node (lf 1564735) (lf 13422559304) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1153030365385375752) (lf 7315693605) (lf 7315693605)) (lf 3408159)) (node (node (lf 1288081174635470862) (lf 9150404808059149271080) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259986953) (lf 137998104838156) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 1153035864822644772) (lf 139104127639757) (lf 139104127639757)) (lf 3514795)) (node (node (lf 11611234443) (lf 136350985551916) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 10402332710) (lf 1712209) (lf 1712209)) (lf 9298276040563618382004) (lf 963877533915988008))) (node (node (node (lf 891795199122014343) (lf 1117009263874179139) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1107989974220161174) (lf 117659958689846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761933) (lf 1130537662458789992) (lf 761933) (lf 761933)) (lf 9445881521099734106334)) (node (node (lf 10109185075051545919507) (lf 1116992771199516702) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1441187619047702584) (lf 14227865684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 7674584203072756809742) (lf 7986815079) (lf 7986815079)) (lf 3457325)) (node (node (lf 88255274414891845003001860) (lf 9371864816135868874792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 85221680922638) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438291503) (lf 107763951239224) (lf 69826438291503) (lf 69826438291503)) (lf 3260781)) (node (node (lf 8707655931444491223180) (lf 1116988373153087534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704470319301) (lf 16845766712) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672231) (lf 11677319203)))) (node (node (node (node (lf 1335429) (lf 954870335600754742) (lf 1335429) (lf 1335429)) (node (lf 97318524526761) (lf 819754092523339828) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068487) (lf 138001863180344) (lf 135804653068487) (lf 135804653068487)) (lf 66528440393833)) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 1117004865827602496) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 1153002877594271752) (lf 827427) (lf 827427)) (lf 3350935)) (node (node (lf 954862087049461892) (lf 1144030862041055262) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747322053) (lf 139654620758136) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757368004648) (lf 1153030366324899862) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522881)) (node (node (lf 1384489) (lf 810742497369554988) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 1130538756333289492) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415221) (lf 1108015258624950328) (lf 68727329415221) (lf 68727329415221)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 136347495456832) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 9150485879449511854132) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449786155080) (lf 1062957274601717828) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 140754200477940)) (node (node (lf 2080497675) (lf 918828887084204062) (lf 2080497675) (lf 2080497675)) (node (lf 4362575917) (lf 17046683712) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 882780298319167496) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 10134659209) (lf 7822203205952626606120) (lf 10134659209) (lf 10134659209)) (node (lf 963880284776317062) (lf 1044920334828765192) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020815994978472) (lf 1098968476816965668) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178841)) (node (node (lf 128104984289417) (lf 9371846803936382615596) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898083468) (lf 90170355662884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028069) (lf 1153035867104346182) (lf 139104933028069) (lf 139104933028069)) (lf 136350381572126))) (node (node (node (lf 4764803079) (lf 1144024269602144328) (lf 4764803079) (lf 4764803079)) (node (lf 31339772698647) (lf 100062001102902) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 1130531063778312272) (lf 2056403) (lf 2056403)) (lf 9445872513900345131196)) (node (node (lf 11879424137) (lf 918833285130780702) (lf 11879424137) (lf 11879424137)) (node (lf 8523358271) (lf 9372062992111659581512) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 1153055654153191432) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 352291) (lf 7527172394363048755240) (lf 352291) (lf 352291)) (node (lf 7047028805) (lf 1130511268005314572) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 127555160834086) (lf 139104127590573) (lf 139104127590573)) (lf 3228003)) (node (node (lf 1417261) (lf 810743596881182766) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 138002668584998) (lf 14027432137) (lf 14027432137)) (lf 2023543) (lf 13087604776))) (node (node (node (lf 9740205152082650513412) (lf 117660831187030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558569) (lf 1116992771199860790) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353229) (lf 1071986464089030764) (lf 16980353229) (lf 16980353229)) (lf 9408965512754617893054)) (node (node (lf 14161436819) (lf 112155286831134) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 138552693194836) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 738671706507608084) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 99517145063557) (lf 9371900844932887904296) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249747652) (lf 1130531059349127182) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139654017663206) (lf 891820490170613828) (lf 139654017663206) (lf 139654017663206)) (lf 3195253)) (node (node (lf 1433647) (lf 9298059828740921819182) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 138001998282822) (lf 134704470204565) (lf 134704470204565)) (lf 136905775440055) (lf 819754099167117364)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 9297978767246163886132) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 138004279394360) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528440295481)) (node (node (lf 5167489029) (lf 1135043458626453624) (lf 5167489029) (lf 5167489029)) (node (lf 1564843) (lf 14227767360) (lf 1564843) (lf 1564843)) (node (lf 942147) (lf 738665108229881864) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 47830836371463) (lf 1144031961552699422) (lf 47830836371463) (lf 47830836371463)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757233557544) (lf 90163711885348) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227973)) (node (node (lf 31338833174537) (lf 7822239236948668891180) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 138000521674774) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329300533) (lf 7674737355146901635140) (lf 68727329300533) (lf 68727329300533)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 918844288233209928) (lf 13221568645) (lf 13221568645)) (node (lf 93089501971846011145191444) (lf 963869282746941492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (lf 1024123)) (node (node (lf 11745222791) (lf 1135001672419213342) (lf 11745222791) (lf 11745222791)) (node (lf 499765) (lf 7822338331533634011208) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 140746615619592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277079)) (node (node (lf 1269907) (lf 810740298346299432) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1153029267752779812) (lf 15906726091) (lf 15906726091)) (lf 3359067)) (node (node (lf 127554691563656) (lf 116559775957036) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436399631) (lf 936838890701586468) (lf 5436399631) (lf 5436399631)) (node (lf 136905641205941) (lf 9076861048134287851600) (lf 136905641205941) (lf 136905641205941)) (lf 774711505823563816))) (node (node (node (lf 4764917767) (lf 13691805772) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 1130534362313244752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 1450121) (lf 12080021534) (lf 1450121) (lf 1450121)) (node (lf 4228243487) (lf 13690994764) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 1466531) (lf 9150485872852442087464) (lf 1466531) (lf 1466531)) (node (lf 5436416009) (lf 1062934733606715404) (lf 5436416009) (lf 5436416009)) (node (lf 1067481769849749676) (lf 127550328602662) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3178857)) (node (node (lf 11068532865973856059428) (lf 7896026214343152943150) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 138004547862566) (lf 16309215443) (lf 16309215443)) (lf 69826975260727) (lf 918828892922937388))) (node (node (node (lf 1122439) (lf 1117010363385823299) (lf 1122439) (lf 1122439)) (node (lf 66524816023605) (lf 139650191573046) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338079) (lf 1108015258960576620) (lf 6510338079) (lf 6510338079)) (lf 17249059068)) (node (node (lf 5704425491) (lf 136347495432222) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 14362083414) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1153035863748902932) (lf 16040927463) (lf 16040927463)) (lf 3211577)) (node (node (lf 125906229502117) (lf 1116985074618466344) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 140754333843470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017630382) (lf 140750777352262) (lf 139654017630382) (lf 139654017630382)) (lf 3252619)) (node (node (lf 34637770711055) (lf 116559910174766) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098995421161226388) (lf 138004279984232) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135805995245751) (lf 900818892459933748))))) (node (node (node (node (node (lf 155653) (lf 1116991674574110772) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 9371909855430677545006) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151127) (lf 134152231018612) (lf 5839151127) (lf 5839151127)) (lf 9372063017957968363734)) (node (node (lf 11342520453) (lf 786467) (lf 11342520453) (lf 11342520453)) (node (lf 516157) (lf 13422362688) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 140754334629998) (lf 8523603999) (lf 8523603999)) (lf 3195139)) (node (node (lf 12147925139) (lf 13690830878) (lf 12147925139) (lf 12147925139)) (node (lf 55531042086981) (lf 9372062999808240975958) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 891795194289373206) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 8412526037914533249156) (lf 9298275998224501112872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772246155) (lf 1130512368053829652) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 891820483057057848) (lf 16577896691) (lf 16577896691)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 112155286855744) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 963869282075672628) (lf 12148170899) (lf 12148170899)) (node (lf 5839167561) (lf 138005219033144) (lf 5839167561) (lf 5839167561)) (lf 8121032761)) (node (node (lf 112711552835723) (lf 819747494782369822) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056371) (lf 1117010363385823296) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 74770549096456) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 12282159251) (lf 16912449566) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172895966150788) (lf 96767426232328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 936845490522816548) (lf 136904835899561) (lf 136904835899561)) (lf 3211591)) (node (node (lf 57727112224777) (lf 963864884029161516) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 1130531059885998102) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434676557187076642734132) (lf 1153030369411907652) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 4496818206))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675319574692) (lf 1144013269855109172) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 1062958374113345606) (lf 2056413) (lf 2056413)) (lf 2056427)) (node (node (lf 1171593) (lf 963865983540641822) (lf 1171593) (lf 1171593)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 156136825651212) (lf 7527091329569755938856) (lf 156136825651212) (lf 156136825651212)) (node (lf 44535120453641) (lf 140754333794312) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429645) (lf 8781587017975575740452) (lf 68726792429645) (lf 68726792429645)) (lf 3375457)) (node (node (lf 7181017131) (lf 9298122878036193493036) (lf 7181017131) (lf 7181017131)) (node (lf 12322848423588385046542) (lf 140754334023716) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 134705544077493) (lf 1153056760375722092) (lf 134705544077493) (lf 134705544077493)) (lf 918826693899681832))) (node (node (node (lf 10134610055) (lf 14228414548) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974220161174) (lf 112162400469046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369941) (lf 1062977065811017832) (lf 8389369941) (lf 8389369941)) (lf 141304358953199)) (node (node (lf 1204243) (lf 954863182198259742) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 9150548947436481200212) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1153030365653811212) (lf 15369543845) (lf 15369543845)) (lf 3457321)) (node (node (lf 29140078338053) (lf 112161460944936) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 140747891376140) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735147) (lf 140751447654438) (lf 8523735147) (lf 8523735147)) (lf 3342697)) (node (node (lf 130303739076749) (lf 963865983540789294) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704818709) (lf 17180876838) (lf 5704818709) (lf 5704818709)) (lf 140204444672243) (lf 95661806960675)))) (node (node (node (node (lf 548883) (lf 900819991971561526) (lf 548883) (lf 548883)) (node (lf 8781505959783715651726) (lf 136351119769646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 138005219508342) (lf 47834326425623) (lf 47834326425623)) (lf 9372063017957162926262)) (node (node (lf 13490266249) (lf 16643981379) (lf 13490266249) (lf 13490266249)) (node (lf 11585104751533025017898) (lf 954875276826345536) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843877) (lf 140754334679156) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 14295408773) (lf 14227767326) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1144050653250650208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 140747555143702) (lf 57731139051561) (lf 57731139051561)) (lf 3408193)) (node (node (lf 88859811120685952419553314) (lf 9297942734051098345516) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388872717) (lf 1130533258775068692) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 140750776483896) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 1335360) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 1135006070465888308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510256201) (lf 1130512371275055172) (lf 6510256201) (lf 6510256201)) (lf 141303956283625)) (node (node (lf 918828891447050372) (lf 1116985074618007582) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150015983770) (lf 136347495694400) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 96766150508552) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 14429905047) (lf 7527046293573482151976) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 1130511267736879112) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 891802890870915108) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391821)) (node (node (lf 97318121808009) (lf 1144008871808335916) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707800064226900869260) (lf 1130538756467507222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576213) (lf 9076861041537218084932) (lf 139104664576213) (lf 139104664576213)) (lf 1335326))) (node (node (node (lf 1006706695) (lf 1135017065582231619) (lf 1006706695) (lf 1006706695)) (node (lf 1098981675319459988) (lf 900819985864589366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (lf 14020088513050138345532)) (node (node (lf 1712271) (lf 1135002771930857502) (lf 1712271) (lf 1712271)) (node (lf 4362592311) (lf 136352864600136) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1153035862943596552) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 10551960982613777367054) (lf 9297978760649094119464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5436416069) (lf 96767426265100) (lf 5436416069) (lf 5436416069)) (node (lf 139104127639725) (lf 1153049058962374692) (lf 139104127639725) (lf 139104127639725)) (lf 3539297)) (node (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 6510223437) (lf 16844783654) (lf 6510223437) (lf 6510223437)) (lf 9150688575524852891828) (lf 11274616867))) (node (node (node (lf 1122313) (lf 1117009268907638868) (lf 1122313) (lf 1122313)) (node (lf 35737953558581) (lf 9150548930943806783542) (lf 35737953558581) (lf 35737953558581)) (node (lf 1024093) (lf 1130538761970434152) (lf 1024093) (lf 1024093)) (lf 9445881521099734106302)) (node (node (lf 10134659219) (lf 1135007169977434142) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028284) (lf 1135023662652194900) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 140747018272782) (lf 7047274567) (lf 7047274567)) (lf 3457327)) (node (node (lf 99517413531813) (lf 7896161319033439420456) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 96767426281486) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735087) (lf 127555160834104) (lf 8523735087) (lf 8523735087)) (lf 3309933)) (node (node (lf 8707709976289488486540) (lf 1135002771931004974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117112149942421) (lf 107763951951940) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672215) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 963877534855512118) (lf 1597573) (lf 1597573)) (node (lf 11879702701) (lf 7379517383576880857140) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 138001997414456) (lf 135804116066455) (lf 135804116066455)) (lf 8121147509)) (node (node (lf 3020005387) (lf 17046986878) (lf 3020005387) (lf 3020005387)) (node (lf 1548443) (lf 1135019264605519936) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 675614713446580232) (lf 942183) (lf 942183)) (lf 3416479)) (node (node (lf 1237015) (lf 14362001438) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 139654889193596) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 1153035863883120662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567)) (node (node (lf 31338833174565) (lf 98967589650476) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 140754333892628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727597867093) (lf 140753326932024) (lf 68727597867093) (lf 68727597867093)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 138546787147840) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 7822338320538517733428) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549304248285167688) (lf 1130533261996294212) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 136905708437736)) (node (node (lf 25840603750407) (lf 963864884028997662) (lf 25840603750407) (lf 25840603750407)) (node (lf 532541) (lf 1135043453861691456) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 891787497708126216) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 1237129) (lf 783718700582027304) (lf 1237129) (lf 1237129)) (node (lf 1035937878814244998) (lf 1130531058946473992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 140748494667812) (lf 1925227) (lf 1925227)) (lf 3211609)) (node (node (lf 96768365985928) (lf 7822338316140471222316) (lf 96768365985928) (lf 96768365985928)) (node (lf 7449747531) (lf 96768030367780) (lf 7449747531) (lf 7449747531)) (node (lf 139104933028053) (lf 1153049061244076102) (lf 139104933028053) (lf 139104933028053)) (lf 136352529055774))) (node (node (node (lf 1543626759) (lf 954875276826345507) (lf 1543626759) (lf 1543626759)) (node (lf 65424767508519) (lf 12214337590) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 1062963871671484496) (lf 1728667) (lf 1728667)) (lf 9445872513900345000124)) (node (node (lf 14026907785) (lf 954862082686615582) (lf 14026907785) (lf 14026907785)) (node (lf 4228309039) (lf 9372081006510169096264) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 8559955859918876213260) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 417827) (lf 7822320299542938452008) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 1130512367516958732) (lf 4899512329) (lf 4899512329)) (node (lf 139104127393965) (lf 135251742343206) (lf 139104127393965) (lf 139104127393965)) (lf 3260771)) (node (node (lf 59926403964941) (lf 98967723868206) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 127553751547942) (lf 14430150867) (lf 14430150867)) (lf 69827109511283) (lf 1116985077504344104))) (node (node (node (lf 9740205152082650513412) (lf 14362001443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023607) (lf 1144014369366736950) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510338135) (lf 1130534364192292972) (lf 6510338135) (lf 6510338135)) (lf 141304359002361)) (node (node (lf 7748434236364146507923) (lf 117653516058654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 139652204838996) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 7674584206371291693076) (lf 7986798663) (lf 7986798663)) (lf 3359031)) (node (node (lf 125906229469349) (lf 117659019165736) (lf 125906229469349) (lf 125906229469349)) (node (lf 936859236700815496) (lf 1062934733740933134) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 936856486444400708) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277173)) (node (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 114361021718608) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775308983) (lf 819754092724666420)))) (node (node (node (node (lf 1597579) (lf 1116992771199623222) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 9371765743541136310324) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 129752774836280) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121147449)) (node (node (lf 5167751181) (lf 1144050653250650179) (lf 5167751181) (lf 5167751181)) (node (lf 1564827) (lf 1117009263874179136) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 738665109437841416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3383707)) (node (node (lf 47832447049751) (lf 786462) (lf 47832447049751) (lf 47832447049751)) (node (lf 117111747289221) (lf 1130485978969063432) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 936838887815561252) (lf 136904835915977) (lf 136904835915977)) (lf 3260741)) (node (node (lf 57728185999399) (lf 100067101294636) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301381) (lf 137998776074262) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727329169461) (lf 8560181070686570725444) (lf 68727329169461) (lf 68727329169461)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 954873077803057219) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337380) (lf 117659824472116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844770111562) (lf 140750642700356) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1040507)) (node (node (lf 95667109314694) (lf 819750793317302302) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107765) (lf 112163608428616) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (lf 3326231)) (node (node (lf 1269899) (lf 98967321215016) (lf 1269899) (lf 1269899)) (node (lf 4899528773) (lf 1130537656016338952) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 7674737337554715590692) (lf 16040943819) (lf 16040943819)) (lf 3391835)) (node (node (lf 127555161366664) (lf 9150539918246993887276) (lf 127555161366664) (lf 127555161366664)) (node (lf 6376005647) (lf 1130517866685792292) (lf 6376005647) (lf 6376005647)) (node (lf 136905641074869) (lf 1153055658985029712) (lf 136905641074869) (lf 136905641074869)) (lf 783718697226534947))) (node (node (node (lf 4765048839) (lf 1135019264605519939) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 109963377180726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 1130537660848177232) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529118)) (node (node (lf 1712265) (lf 1116991671687872542) (lf 1712265) (lf 1712265)) (node (lf 8523341871) (lf 136353133035596) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 1153011673955860492) (lf 15906676933) (lf 15906676933)) (lf 3211559)) (node (node (lf 1351717) (lf 9298059825442386935848) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1130533258238197772) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930401964) (lf 17180327974) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3211625)) (node (node (lf 97318390243469) (lf 819750796135940142) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 138004682096678) (lf 14430134419) (lf 14430134419)) (lf 69826975031351) (lf 918841537910636588))) (node (node (node (lf 11342520455) (lf 1117010368419266646) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023593) (lf 9298276005921082507318) (lf 66524816023593) (lf 66524816023593)) (node (lf 8523604055) (lf 1130538762238869612) (lf 8523604055) (lf 8523604055)) (lf 17249059064)) (node (node (lf 3556941829) (lf 138546787123230) (lf 3556941829) (lf 3556941829)) (node (lf 1630403) (lf 1144031961552781398) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9076861015148939018260) (lf 16577798375) (lf 16577798375)) (lf 3277113)) (node (node (lf 125906229436549) (lf 1144006672785342504) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249731208) (lf 137998641709076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 1108015262517346412) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277175)) (node (node (lf 61027123585063) (lf 9371900848231422787630) (lf 61027123585063) (lf 61027123585063)) (node (lf 9003002017000365523092) (lf 129754184507500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323415) (lf 954862087988478004))))) (node (node (node (node (node (lf 548869) (lf 1135006070465912884) (lf 548869) (lf 548869)) (node (lf 855780697969082510) (lf 11677728814) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7986667591) (lf 138005085290612) (lf 7986667591) (lf 7986667591)) (lf 9372063017957968363702)) (node (node (lf 1384585) (lf 1335392) (lf 1384585) (lf 1384585)) (node (lf 516139) (lf 1117002666804314176) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 1130538762775740532) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 14295408787) (lf 1117004865827602462) (lf 14295408787) (lf 14295408787)) (node (lf 46734412128261) (lf 16643981408) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365787996358) (lf 96767090032662) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3522875)) (node (node (lf 8412526040113556504708) (lf 9372062974519473537064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1130517865612050452) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 1098986069003108408) (lf 16443662547) (lf 16443662547)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 116553870237760) (lf 2483101701) (lf 2483101701)) (node (lf 16308936883) (lf 98962489475124) (lf 16308936883) (lf 16308936883)) (node (lf 8120885333) (lf 17181139000) (lf 8120885333) (lf 8120885333)) (lf 141303956300021)) (node (node (lf 11610988677) (lf 92363272028190) (lf 11610988677) (lf 11610988677)) (node (lf 1400987) (lf 1135024762163740736) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 891787497707978760) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 14429642899) (lf 17046683678) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 138000521560072) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 1044931881579905060) (lf 136904835670185) (lf 136904835670185)) (lf 3260743)) (node (node (lf 57728185999369) (lf 11543248940) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 1062934734277804054) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028083) (lf 8560226106682844512324) (lf 139104933028083) (lf 139104933028083)) (lf 109964249595934))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675319574676) (lf 136351522422836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (lf 2072701)) (node (node (lf 11879440521) (lf 95663954444318) (lf 11879440521) (lf 11879440521)) (node (lf 16980091061) (lf 9150548940839411433544) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 9002902895471056437256) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 1288081172555022350) (lf 819747497601056808) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 7047028807) (lf 1130484879725854732) (lf 7047028807) (lf 7047028807)) (node (lf 68726792233005) (lf 9002947946860493013028) (lf 68726792233005) (lf 68726792233005)) (lf 3408225)) (node (node (lf 90068884478223274941366282) (lf 9371909854331165917228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879407054862) (lf 11812429862) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9298276040563618513108) (lf 918841537642201128))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (node (lf 135252212596886) (lf 116560447045686) (lf 135252212596886) (lf 135252212596886)) (node (lf 761941) (lf 1130533264412213352) (lf 761941) (lf 761941)) (lf 141304358953183)) (node (node (lf 1543675923) (lf 100062001020958) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047702584) (lf 9298122900026426048596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 9076861010750892507148) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 55528894341157) (lf 9150503887250951602216) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 140754333827084) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324271) (lf 140753058463782) (lf 69826438324271) (lf 69826438324271)) (lf 3195245)) (node (node (lf 6936768500368374268044) (lf 95663954591790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7852433429) (lf 17181925414) (lf 7852433429) (lf 7852433429)) (lf 136905775538391) (lf 954858784151683107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827140072210486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176731410574) (lf 138550143057966) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65426780905495) (lf 17181311131) (lf 65426780905495) (lf 65426780905495)) (lf 9372058511608756486326)) (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 963882476215304256) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 140753998143606) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 14295670933) (lf 1117009263874179102) (lf 14295670933) (lf 14295670933)) (node (lf 97926681115941660810297348) (lf 1144052852273938528) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 7674728322658879438870) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)) (node (node (lf 88859811084653856798556166) (lf 810742495222071340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 1130534358286712852) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007157) (lf 140751447654456) (lf 2007157) (lf 2007157)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 548928) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 1144013269854847028) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 1130517868833275972) (lf 8120967253) (lf 8120967253)) (lf 1153058410315284712)) (node (node (lf 1171471) (lf 783720896249823262) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 16643981376) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 882802293115224072) (lf 1892515) (lf 1892515)) (lf 3424531)) (node (node (lf 963870385950048390) (lf 7822194198753371848744) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118210990497927) (lf 1130512367248523272) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150634525732254580904) (lf 936838887815708708) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359055)) (node (node (lf 128104984289445) (lf 109962706092076) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132620) (lf 140747891458070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664576181) (lf 1153055658179723332) (lf 139104664576181) (lf 139104664576181)) (lf 548894))) (node (node (node (lf 1543577607) (lf 1135017070347386952) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 140750776918086) (lf 1826971) (lf 1826971)) (lf 141304224719085)) (node (node (lf 14027202703) (lf 1144009971319816222) (lf 14027202703) (lf 14027202703)) (node (lf 4362592303) (lf 138551887888456) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1153049057083326472) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 303139) (lf 92365419708456) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 138000521592844) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 9076861023945032040484) (lf 130307900154029) (lf 130307900154029)) (lf 3162467)) (node (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 138001863180326) (lf 6510223433) (lf 6510223433)) (lf 9298262528114529304756) (lf 11275624488))) (node (node (node (lf 1188972292462395396) (lf 1135023667417153620) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339772813353) (lf 9371909859828724056118) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 140753058619496) (lf 14832804045) (lf 14832804045)) (lf 9445881521099733975230)) (node (node (lf 14161191059) (lf 1144014369366392862) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028280) (lf 1144030862041153620) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 7305793436785970806798) (lf 7047274535) (lf 7047274535)) (lf 3277107)) (node (node (lf 95119098552453) (lf 116559507521576) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 138000521609230) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 135251742343224) (lf 140203773485231) (lf 140203773485231)) (lf 3285391)) (node (node (lf 8707709974640019669132) (lf 1144009971319963694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206597) (lf 138001864065092) (lf 134705007206597) (lf 134705007206597)) (lf 140204444672183) (lf 1116988373152940067)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (node (lf 11879702697) (lf 819754094670823476) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553951430) (lf 138002668585016) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528440393785)) (node (node (lf 5167489035) (lf 17046683715) (lf 5167489035) (lf 5167489035)) (node (lf 2056381) (lf 1144026463994478656) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 7305586267904576503816) (lf 843843) (lf 843843)) (lf 3482023)) (node (node (lf 30238650327059) (lf 1117010363385823262) (lf 30238650327059) (lf 30238650327059)) (node (lf 125908377215173) (lf 1130480481410842632) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 9076861016248450646038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 22542605918217) (lf 819749694476828716) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 137998775926806) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 140753461166136) (lf 68727597867061) (lf 68727597867061)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 138551552344128) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864341) (lf 112162266251316) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956272712) (lf 1130534361507938372) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 140754200477928)) (node (node (lf 3154370575) (lf 11543085086) (lf 3154370575) (lf 3154370575)) (node (lf 8389140541) (lf 1144050653250650176) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 1044909887320424456) (lf 1990851) (lf 1990851)) (lf 3162391)) (node (node (lf 1220745) (lf 7379508369780556333096) (lf 1220745) (lf 1220745)) (node (lf 8486466154191170060422) (lf 1062934733338279944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 7305793448880598712356) (lf 7449976939) (lf 7449976939)) (lf 3277145)) (node (node (lf 127555161366692) (lf 112161729380396) (lf 127555161366692) (lf 127555161366692)) (node (lf 5436432399) (lf 90170355810340) (lf 5436432399) (lf 5436432399)) (node (lf 139104933028021) (lf 9076861042636729712710) (lf 139104933028021) (lf 139104933028021)) (lf 138551552344094))) (node (node (node (lf 2617368583) (lf 954875284275494988) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508503) (lf 1116992771199598646) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 1062963869524000848) (lf 2056395) (lf 2056395)) (lf 9445872513899808129212)) (node (node (lf 1450125) (lf 963869282075574302) (lf 1450125) (lf 1450125)) (node (lf 4228309023) (lf 116561923440716) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 1153003977374351372) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 1351843) (lf 7896107275837910876200) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1130517865075179532) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 17181311014) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309923)) (node (node (lf 59926403915789) (lf 819750793988456494) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 138004279394342) (lf 16309199059) (lf 16309199059)) (lf 69827109511255) (lf 1135014319756378152))) (node (node (node (lf 1188989886728839174) (lf 14362001475) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 66524279136297) (lf 136351656640566) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 1130537662727225452) (lf 794719) (lf 794719)) (lf 141304291885304)) (node (node (lf 1220629) (lf 6442975262) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 9372062998708729348180) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 140749300727828) (lf 7986798631) (lf 7986798631)) (lf 3424567)) (node (node (lf 125905424130181) (lf 9150548923247225389096) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560226109437932765320) (lf 1130533258372415502) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877742) (lf 140750643134532) (lf 131407344877742) (lf 131407344877742)) (lf 3309941)) (node (node (lf 61026049810471) (lf 9298077843139431333934) (lf 61026049810471) (lf 61026049810471)) (node (lf 990909030104334484) (lf 138002669371472) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421719) (lf 98966985769012)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116999922186387510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691405331) (lf 900818886352961588) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553853078) (lf 138004547862584) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131113)) (node (node (lf 9887797121270128132100) (lf 1144050657881211000) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056383) (lf 1135023662652096576) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 7674584199774221926408) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 10256632915856606773254) (lf 136347495694366) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172896167502018) (lf 738675560167014408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 1044925280483065892) (lf 136904835915945) (lf 136904835915945)) (lf 3293509)) (node (node (lf 57727112241161) (lf 9297978762848117375020) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 1130511268676403222) (lf 130306155323589) (lf 130306155323589)) (node (lf 112434676557187077582389332) (lf 8781541999571487998020) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 954873085252239432) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 12080382004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 140754334285892) (lf 1827037) (lf 1827037)) (lf 2072827)) (node (node (lf 9597722761) (lf 95661806960670) (lf 9597722761) (lf 9597722761)) (node (lf 499757) (lf 7896161336625625464904) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 4093812749) (lf 9297969753449839362088) (lf 4093812749) (lf 4093812749)) (node (lf 57729259987013) (lf 1130538755527983112) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1153030367264423972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139)) (node (node (lf 1044931881915941000) (lf 9298113870836938735660) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449747471) (lf 1062939682415673380) (lf 7449747471) (lf 7449747471)) (node (lf 139104664461525) (lf 9076861061328427384936) (lf 139104664461525) (lf 139104664461525)) (lf 819747502097350696))) (node (node (node (lf 9597689991) (lf 963886874261880899) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 9150485880549023481910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 1130538760359821392) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902398014)) (node (node (lf 14027202697) (lf 1135006070465789982) (lf 14027202697) (lf 14027202697)) (node (lf 8523341855) (lf 138552156323916) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 140746883907596) (lf 15906676901) (lf 15906676901)) (lf 3260711)) (node (node (lf 29140078370853) (lf 9371846801737359360040) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028745) (lf 1130534357749841932) (lf 7047028745) (lf 7047028745)) (node (lf 9298226494919463764140) (lf 891820483057057830) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3228009)) (node (node (lf 130304007577765) (lf 100067235512366) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 138005084799014) (lf 1744981) (lf 1744981)) (lf 113039213253971786519593046) (lf 11544059948))) (node (node (node (lf 1122437) (lf 1135024762163740739) (lf 1122437) (lf 1122437)) (node (lf 11511308765289750364200) (lf 918844280247222336) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054815) (lf 140754334613612) (lf 6376054815) (lf 6376054815)) (lf 17249042680)) (node (node (lf 5704425477) (lf 139646432968734) (lf 5704425477) (lf 5704425477)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1153055654958497812) (lf 15638257863) (lf 15638257863)) (lf 3309881)) (node (node (lf 6641602578041397330052) (lf 136350717116456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 630859) (lf 96767426330644) (lf 630859) (lf 630859)) (node (lf 1990771) (lf 140753461706862) (lf 1990771) (lf 1990771)) (lf 3342711)) (node (node (lf 61026049777679) (lf 963865984212058158) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653250196) (lf 138004548419692) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310323383) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 100059853537315) (lf 155655) (lf 155655)) (node (lf 1071961176731410602) (lf 1116988373153349678) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 5839052823) (lf 135251742646390) (lf 5839052823) (lf 5839052823)) (lf 9372063017957968232630)) (node (node (lf 1646729) (lf 786499) (lf 1646729) (lf 1646729)) (node (lf 1007679) (lf 1135017065582231616) (lf 1007679) (lf 1007679)) (node (lf 17047478486) (lf 140753864188020) (lf 17047478486) (lf 17047478486)) (lf 3260675)) (node (node (lf 117110136283283) (lf 963886874261880862) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115943860034904130) (lf 16912449632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 1107982275423682582) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 30239724216359) (lf 7895990184446622285868) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 1130531059751780372) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577880275) (lf 140750642249784) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 117653516058659) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 12080119860) (lf 12282388627) (lf 12282388627)) (node (lf 6510272585) (lf 17180876856) (lf 6510272585) (lf 6510272585)) (lf 136905775554793)) (node (node (lf 13758472325) (lf 92365419511838) (lf 13758472325) (lf 13758472325)) (node (lf 2056363) (lf 1144031961552699456) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1044909887320277000) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 12282159239) (lf 1135043453861691422) (lf 12282159239) (lf 12282159239)) (node (lf 5839069255) (lf 85221278416904) (lf 5839069255) (lf 5839069255)) (node (lf 1117020816129425608) (lf 140749300858916) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293511)) (node (node (lf 10920724715757726105608) (lf 1116987273641459756) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707854109071898132676) (lf 1130534358420930582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641320661) (lf 1153035866970128452) (lf 136905641320661) (lf 136905641320661)) (lf 116561319460894))) (node (node (node (lf 7231862348606289805445) (lf 1117002666804314179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098977826827436180) (lf 138550545711156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (lf 68727329366109)) (node (node (lf 14026924169) (lf 11677319198) (lf 14026924169) (lf 14026924169)) (node (lf 16980091053) (lf 9298122893429356281928) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 9076689871766028861448) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 1288081174635470870) (lf 100066832859176) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4899528713) (lf 738675560435449868) (lf 4899528713) (lf 4899528713)) (node (lf 13429720636300764741676) (lf 9076734923155465437220) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3490145)) (node (node (lf 11745468587) (lf 11543511084) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879004368910) (lf 16845766694) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 9298276040563618513076) (lf 954870334661230632))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (node (lf 135252682399894) (lf 9150539923744552026166) (lf 135252682399894) (lf 135252682399894)) (node (lf 8389369933) (lf 1130534363923857512) (lf 8389369933) (lf 8389369933)) (lf 141304358887647)) (node (node (lf 5570207763) (lf 12214255646) (lf 5570207763) (lf 5570207763)) (node (lf 1441187619047702584) (lf 9371909876321398472788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1153055654421626892) (lf 7449944167) (lf 7449944167)) (lf 3391789)) (node (node (lf 88255274378863047984037892) (lf 9298077839840896450600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 1130485979371716622) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 1108015258624950310) (lf 7449960495) (lf 7449960495)) (lf 3244397)) (node (node (lf 8707709976289488486564) (lf 11677466670) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135043605) (lf 11812429880) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538359) (lf 95663954444323)))) (node (node (node (node (lf 1106053) (lf 954863182198366262) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 139649654702126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 17181925552) (lf 135804116164807) (lf 135804116164807)) (lf 2039929)) (node (node (lf 7453250302387237781643) (lf 16912449603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548467) (lf 13690830912) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 140754334695542) (lf 827459) (lf 827459)) (lf 3326211)) (node (node (lf 117110136283269) (lf 1135023662652096542) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115943859833552900) (lf 138555109113976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 1153029266813255702) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506497)) (node (node (lf 88859811120682653817520134) (lf 7527082324569524437036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 1130537656821645332) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329415253) (lf 140753058463800) (lf 68727329415253) (lf 68727329415253)) (lf 3539325))) (node (node (node (lf 2483200005) (lf 1597504) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412501) (lf 109963242962996) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967241) (lf 1130531062973005892) (lf 8120967241) (lf 8120967241)) (lf 1153058410315284712)) (node (node (lf 25840603750411) (lf 819749693805658142) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575925) (lf 16912449600) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 140749300629512) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 1237141) (lf 774711501327269928) (lf 1237141) (lf 1237141)) (node (lf 1035945575462789314) (lf 1130517864806744072) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129196200) (lf 1044925280483213348) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457359)) (node (node (lf 128104447385737) (lf 9150485875051465343020) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 140754333909014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706483601589) (lf 8560226107782356140102) (lf 134706483601589) (lf 134706483601589)) (lf 1597470))) (node (node (node (lf 2617319431) (lf 1144024264971190339) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 963870381587300406) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (lf 9445872513900345131228)) (node (node (lf 1155209) (lf 819754091852234782) (lf 1155209) (lf 1155209)) (node (lf 4362592287) (lf 139651399532616) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 9076861008551869251592) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 319523) (lf 11274813480) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 137998104985612) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 11811618854) (lf 139104127590605) (lf 139104127590605)) (lf 3195235)) (node (node (lf 15772016811) (lf 9298276000423524368428) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 138001997414438) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040562678857908) (lf 11274838056))) (node (node (node (lf 1188989884648439812) (lf 1144030862041055299) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 66524279136309) (lf 12214599734) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 140754334580840) (lf 16980353237) (lf 16980353237)) (lf 9445881521099197104318)) (node (node (lf 14161207443) (lf 109955995140126) (lf 14161207443) (lf 14161207443)) (node (lf 175926223011896) (lf 136353669906516) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986864231) (lf 9076861011850404134926) (lf 7986864231) (lf 7986864231)) (lf 3391797)) (node (node (lf 125905692598437) (lf 9298113868637915480104) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 1130511268139532302) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452463) (lf 17181311032) (lf 140203773452463) (lf 140203773452463)) (lf 3482023)) (node (node (lf 8707709976289488437388) (lf 109962840309806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330671253) (lf 108863463579718) (lf 121510330671253) (lf 121510330671253)) (lf 136905775440087) (lf 1135002771930857507)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 11879686313) (lf 100067638165556) (lf 11879686313) (lf 11879686313)) (node (lf 999917328870719638) (lf 127553751547960) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121147497)) (node (node (lf 3020005381) (lf 1135043456478969976) (lf 3020005381) (lf 3020005381)) (node (lf 1564851) (lf 963886874261880896) (lf 1564851) (lf 1564851)) (node (lf 876579) (lf 1153003977105915912) (lf 876579) (lf 876579)) (lf 3514795)) (node (node (lf 30238650327047) (lf 1135024762163740702) (lf 30238650327047) (lf 30238650327047)) (node (lf 117111478853765) (lf 1130481580922486792) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757367775272) (lf 96768029409316) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3195205)) (node (node (lf 57727112241189) (lf 7379517379178834346028) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 96767426347030) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528305913909) (lf 140753863868472) (lf 66528305913909) (lf 66528305913909)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 139646432993344) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956256328) (lf 1130537660042870852) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 140754200461544)) (node (node (lf 11745222795) (lf 1116987273641295902) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 1144052852273938496) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1098953083654176776) (lf 1990819) (lf 1990819)) (lf 3211543)) (node (node (lf 10067542152) (lf 7822230227550390878248) (lf 10067542152) (lf 10067542152)) (node (lf 1035945575395639430) (lf 1130533257969762312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 7674728330355460833316) (lf 16040960235) (lf 16040960235)) (lf 3342681)) (node (node (lf 1044931881915941000) (lf 9150503889449974857772) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449747527) (lf 936838892849070116) (lf 7449747527) (lf 7449747527)) (node (lf 136905641205973) (lf 1153055658313941062) (lf 136905641205973) (lf 136905641205973)) (lf 139651063988254))) (node (node (node (lf 2617434119) (lf 13691543628) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 1144014369366474806) (lf 65424633258007) (lf 65424633258007)) (node (lf 1663131) (lf 1130533262801600592) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700)) (node (node (lf 14027202701) (lf 98962489376798) (lf 14027202701) (lf 14027202701)) (node (lf 8523341879) (lf 117661435084876) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 738667308461096972) (lf 15638241445) (lf 15638241445)) (lf 3326245)) (node (node (lf 1400995) (lf 109962437656616) (lf 1400995) (lf 1400995)) (node (lf 7047094345) (lf 1130531059214909452) (lf 7047094345) (lf 7047094345)) (node (lf 1135037413930598572) (lf 107756703383590) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342691)) (node (node (lf 11068316684945203691532) (lf 7822239238048180518958) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916691) (lf 129752774836262) (lf 14295916691) (lf 14295916691)) (lf 69827109511223) (lf 783720904101576748))) (node (node (node (lf 1188989886728839172) (lf 14362894422) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 35737953542185) (lf 138550679928886) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523620447) (lf 1108015261108060268) (lf 8523620447) (lf 8523620447)) (lf 141304291885304)) (node (node (lf 3556941843) (lf 524318) (lf 3556941843) (lf 3556941843)) (node (lf 680003) (lf 9372081013107238862932) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 140747420925972) (lf 6912794663) (lf 6912794663)) (lf 3178809)) (node (node (lf 99517413499013) (lf 11275075624) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 1130537656418992142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139654017663150) (lf 936857585956028486) (lf 139654017663150) (lf 139654017663150)) (lf 3342709)) (node (node (lf 61026049810447) (lf 954858784957300782) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364884) (lf 127555161251944) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310421687) (lf 98960543318068)))) (node (node (node (node (lf 1089541) (lf 1135014320695902262) (lf 1089541) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 918833285130879028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 138004682096696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528306077753)) (node (node (lf 11610988683) (lf 1144052856904466556) (lf 11610988683) (lf 11610988683)) (node (lf 1466539) (lf 1144030862041055296) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 10256777044238822162438) (lf 139646433230878) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412634141899923931268) (lf 85221278269448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608430249) (lf 140748494520356) (lf 128108608430249) (lf 128108608430249)) (lf 3342661)) (node (node (lf 31338833158153) (lf 918828887084367916) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 1130512368188047382) (lf 114912724033677) (lf 114912724033677)) (node (lf 112434676557187077582258228) (lf 9002902928456405270596) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 94568939094046))) (node (node (node (lf 13221601413) (lf 963880284506996808) (lf 13221601413) (lf 13221601413)) (node (lf 134702322458773) (lf 1116991671688233012) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 1130517868967493702) (lf 1810643) (lf 1810643)) (lf 2089211)) (node (node (lf 1171597) (lf 900815587817930782) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 116561655005256) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 156136825323532) (lf 9371756729744811786280) (lf 156136825323532) (lf 156136825323532)) (node (lf 40136939708425) (lf 140747891343368) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8560226089090658467876) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 3154485291) (lf 9371900847131911159852) (lf 3154485291) (lf 3154485291)) (node (lf 7449698375) (lf 140748495478820) (lf 7449698375) (lf 7449698375)) (node (lf 139104664461493) (lf 9076870070726705397868) (lf 139104664461493) (lf 139104664461493)) (lf 900812295390167080))) (node (node (node (lf 10134560903) (lf 963886881576763476) (lf 10134560903) (lf 10134560903)) (node (lf 104465887019158) (lf 9298059833138968330294) (lf 104465887019158) (lf 104465887019158)) (node (lf 8389402717) (lf 140751448268880) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102)) (node (node (lf 1712305) (lf 1144013269854748702) (lf 1712305) (lf 1712305)) (node (lf 12819292335) (lf 139651667968076) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 140749300662284) (lf 16443547845) (lf 16443547845)) (lf 3309863)) (node (node (lf 29139809902597) (lf 7822338313941447966760) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912455614661) (lf 1130537656284774412) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413527748780) (lf 140750642249766) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3260777)) (node (node (lf 103915460010125) (lf 900815587818078254) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933397) (lf 138005219033126) (lf 5704933397) (lf 5704933397)) (lf 113039213253971786519461942) (lf 1116987273641295907))) (node (node (node (lf 11342520453) (lf 1135024766928781398) (lf 11342520453) (lf 11342520453)) (node (lf 11511308769138242404392) (lf 954873077803057216) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1040479) (lf 1130537662861443182) (lf 1040479) (lf 1040479)) (lf 3162371)) (node (node (lf 5704687637) (lf 13422362654) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 7674584207470803320854) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 8412526040113757855906) (lf 138549740404776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 137998641856532) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 140753864360052) (lf 7986913395) (lf 7986913395)) (lf 3449251)) (node (node (lf 11142112669538808283150) (lf 117659421818926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 130853696135278) (lf 1761367) (lf 1761367)) (lf 140204310192311) (lf 12080144436))))))
set_option maxRecDepth 524288 in
private def p27434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd430483610b0634dc66c8d4497730d8419945df9d1a1c5a21ac2fb02560cd2090c24d009a01d434f86a50d461a743c187070e821e0438b87370efa1bf435a827f04fa08b41858ef11a8e102421984350242116c23c82cf1a922ee43158d450afe17842ef84ef1ca93bc627e82fb0be63bbe31383351a8a0d8469b8cd9804e3b32185c04d00d63bc469b82f1004e0c3418585cb07ba0f8c1c88d4719e63364204803b1dde047a778c11309fa0bec1b0833507fe04dc219811f00860f74777c0e30221172e013830d1d9a0f746a284d30b953bb61b08d369dd7053c27b818e9d7f053c128818f1d7e1b62774c60f00a2186c31080751a8e351435286a309f6160c773c7070e821ca436f8d1b1dcb0bcc0a784f7031e0ca412683ff0c113a6669d80511a8e3a642794ebf8f021a7403a46839a76346c27b814f00a20bcc03a869f0d4a1a8c3c187070e821a0c39486df0652063c1ff8407049a33fc6918d3b00a20bcc06a80c919b23afc674808d001a038c09644f385e613cc20283289dc7010c09b4ee18c52352276fc22d04f93b760d28d2c9db713b412886231d623a2c76a4ed98d4a1c1c3b185129daf1d0436f4ed5897a1452769c4ff0c1a12bc2bd4ed19cfa1d62767c023025e33ca766c2f109963a161f0830c8d631a7c3c186b1025a04bc0718cf307ca008c11a8100883b0bec1b18e848837106c223841c9d970f4c20c4ec98b06137c25c4ec7826a33ca762c3e30619377e17c8dde9d87013408f800300e53b0612c8eb09d7f00940108cd89d7b13cc20683289d773a7c0288eb98ec201cc133c7410d450996132829704cd39ce0a68e729d63053c7584eb7829e094c0cd818f1d16145a75ac14f03320634759ce8f00e53ac62768057031d3abe17d832e9d5b053c0728251031e047c36e8eab8eda1ae2754c0650665092e0b8810f048f092c14782469d4f18ec23b82dd0cba3a966e581469d470da426a85268b9f17b41f645c982aa00f40be455f8b9e12842e4455b8abe127c2ad478b8f161ba63b786e89d4316542cb8a9c9d3f13ac28a4dd98c4a35223cbc4e303091c161f584588c170b7c12f4201840218ec6ec46078e0e1d8a0b3c14d005607540b345cb8b06172a254c6070952182a37ac28b0e261c1212ec25d0f2e1dfc37a4e9d87aa162a74dc7230ee31e0c3b841c982ae072400e4e998e4201d274bc253031d3a5600a84b89d270bcc02d83288ee71db43b94e9184420aaa747c5790d393a363c1869e9d1715e43ac4e8980e21c8639087810d393a1e0e382049d0b00e41904587897219042c384589d07010c1904e8189f214a273fc2f1061539f63c087209cf7111422b83a89283094c4a04e79829a059a73bc4f90a4d161632085849ceb0bc4260834d061516162c284589ce708c4261802f02d139c626083510a2939be13e86d90f021bda736c5c10ca539ae2368311075139a631f84850bfe19b2733c2d9016a0522721c2cd1c8539962de85ab0971398e15f85450c95398624482eb1cbf1d1c3a4870e9cbb18f423785b30cad396e1f281408cab11c432a4e598c7a194c32a858309b212e2342c00d0d0a1a0a19bc067066d395e31f85e30cda111c2c54e558912197c729c7910e850cde17d84130a060cda728c2e30ce10c7626a831c9c9f130c0b343ed85c219aa1f4c3e907da1162726c5e1091a1452725c2290555392623683ac9c8f16ec319469b8d360512722c22104c1390e15a82ea8e6b1b4c37c46898d121cd421946718c7e19c237dc76d0df5390617c8155008a007271fc3610dad1b0600380010d811dd63c186b08d1b1a343ba4e3d8da61d6a71dc4e3008a0c7a71cc7410e391b0608086c108651b4e3c186d29c6f0ffc2194e3586ca1b5e27e8e2e8d231a4436b408f8276023a719c76d0e6938c617d83309c5f0bec1994e298a02081a363ce290d8d38b62b0820a9c571a54365469b8d361b1a714c7930e85389e082810b0039389623683f49c470bec19b4e199c321222396c7930e591ace3b686b28ecf1de43b346c18d821ac2710c63d0ca9387e3c187169c3b1d9c3bc87188e5f37c43a246958d2a1cba373c7890dcd1a6e34d8e1b8e86122270cc7870e89385e292837a8e6710cc378c7170d831e0c39946bf8de21dfc36046938d261afc0a0466b8c7e19aa70ac7170f061d6a709c2d105b6277a708c59505761922707c4ff0ae138360e382068a6313ec293452f8a5e12742984e0b893a127c2b84e0985de1e32703c0910a7e37e2702c10f06360ff2701c7910f0938063c38df5857237d26ffc2691bfb0a7c1074dfb82ae05641554df9838e07aa6fbc63d058e154c32b4de18c7237826fac63908d616543244df38e1637c63c486be9bdf378c1734ded82d60b0c0f246ef8f121bba17ec2fd05fe11626f5c0f50b1a0fda6f4c2211bcf071c16182aa9bcb11ac0a04de38f0e1c2a6f0c46b0c91377e26f83208af31e0436c45778aee129c2bc4ddd8e120b9a3a6c79d0e230b9c34cc6990e211a06340874d093537666ec865e9bb708046ecc7990dd71dbc3754dd787a60fda3c3c7890f0d37561678dd385d605246e8c7091b9f1e4c3634dcd8292372e3cd86cd8e921b323c8c7930f211b0e16181e68d2f1e443c9870885df1a5c36142ed88ea1222141c2ef05060bb26e4c461056605026e3c479059e051a6e2c3cb15b5) (q (ReplayFast.packedGroup 6 0x13468d84ed1d7d1c162048bba8dfb1a8c3a086fd0d4a1c1c3b180150a2a3b5425d84bf1a8235142c18d490c4a19343048e4d0b8d0fbe1f787049a7f010c00a85151daa12ec25f8d411a8a160c1f88ec9064615246ec85c49a7732746968615802a188c69d80511a7e33fc30a801509d61a9438387630a2d34fe64e8d3b00a23c425ddc61904aa2eec2748d3e861b0bc41864ead829e063a74fc14f09da3bc2726c24d1dbd34fe3b1877d1c992eee38386a50d763b0a5dbc4bf0c3a3a7a35cc02300e5185676780728c0f0194711440f8a6e198c2b843338c0e1a92197c2fb00ce104c19a432180ae3ab202fc46d07ed005635c8d3f09fa017c19c82fb002a018419940159a3634b435c82fb00be0ce469f8c9d009e066477a800f00ce33fc12880151a8e13d420483530bc23ab469b8d4519e613541f88320802b3bd400a800f0c2a327469f86b909fa0bec02f833917762edc1a98d3709aa0c8418f846d065e103c20885e508b20dfc25c432f8d720bec69f805f06720cba30acc9d00be34fc30a84d506a634da30ac6b91a7e13f402f83390a4d17860cc804f09ea18542f04ef58d72017c19c86d71a7d395623b8e549a4706c42954765846a185418546ff8f061d9235ccd3b00be0d1c64e856781b2348a185c19904a639bc2e54121803202ea03ac7930dfe0a2a02fcd3f00ea017c68d8061193a019c67f8049002e34b4090830b0acd0cbe27e832e8acf09440cc814f09fa063c36c86dd0f021db434e86b900e63b0c01383ff1a6e0d8419741219a3634b40cc8cff04a2159c27a8d47024234dc01380730d461d0436f8ef51a91048627e81208acf0664128814f09fa063c36c87810d3a01cc013856680bf01d402f8d3e9d8f03941f18031020133a62c1860280bf34ec6748d1b09ee34b402f8cff04a20bcc0248ec69e03101c7804ee189a201da674cc9d1a5a34ec0248f0d00c604a40938d1b03323bbc6a38ee11a5a32740cc8ce91dde351c27d86090b063514310812f1a8a13dc6968cf3048e008c11a88db016a3ad2788c4071a363c061798f009e1f0b141204f0d99fe32746968d3b05e601242038d1b1e03066427b8f011e17094477543fd80ae13d4756407580ea327469f83fd1e130bec27e8367066517862e5857f0bc21cdc3704f078be609921fec075193a04cc78343f987f210fc1fe4eef80b63bba783ccff1a76346c696825109ee01641798ec7880e0ca4392876d0d72047c0728ec69e0b17cc20d4f0385f20c82780ce8d06513bfe14f82049dfb101c19446b58f021ad277dc03b02213be620485e09def12442458ef184a2063a358c2f9007e1ac2777c4f31d1a172a776c04f1a353ba66a38d1b0b97053c2e54ee784a6094477b8d469daf14d42a34e9981ca047a74bc4ab095a0072746ced70e4d3a1602780728e2f1c5c3c1869f00e52ee617d84d1007e0d84358c3a5063d159e69b812189aa1ac203acd3f0242159c248848b00ea3b845dc4e838bc612e271bc05109e52ee6248848b177201d66a38d1b009e01d435187410dbe063c1298d2c9773122c5dc84911a36013c03a869f0d461e0c3a087170dbe063c1268e8d1a5a104c75f8cfe97733a1474c8d3b1a5a01445dc84bb091e122c77480010d4a38dc38384af0b061ca46a28329099634dc294806b0366085c293855906222bbc2108b04977335042638d3705f23a0c27e8bb89d0734ec7418e8589f63a62741c0511a8213146a280010d4a1c1c39484f31a8e160c71bc6a51dce1a8a090c56702411d3e1b0852a8e6f1c1c3be471d8f061d3c24d468d804e0f84766859d0d1a1c722b3cd1b033234b2001c003023d10d600c80aa824334fc09085671a5a10d430784d100021a7c35286a30f061c1c3a087170e6e1b7c68d814f009e38dc6a286270b96351a71bc4fd1c6e0d8469b82f1004e3a1271bc2fb066a38dc1ee8e82886b34b421a8d4700021a8c3a086df1a36350e0a7804f0b9713d474b40778a6e1562000c075000201da21acd1b009e01d434f86a30f061d0438b86df0dfa34b477c8435009e053c27e84d104fa063c11684950b9634dc358c3610a4d10d627e84d10c4235246a284350a4e0f741b08d3705e2009c18645679a7e34ec17980511a3613dc2b38e990c4e34b46a28ebf19fe01d435286a30e0e1d0439486df06523bac1ff824d0d61206e29b85748acf159c696468389f215d22b3cd3b09ee014475f8cff1d9e13dc0a7805105e601c434f86a50d461e0c38387410e9e1ca436f8eeb031a094c0f88d4709f63b94257857d0936159c2ba8d42886b160c32685c4824334fc6a086831a3634b402784fd05f601d434f86a30f061d0438b86df024210d4128825319fe351c2098eee886b053c0c7830b89ea3b846a341218242013c03a869f0f061c5c35187410dbe3bec37e830b19fe10d41298d4708263a3221ac04f029e063c40d827d14ba13d411683611a8e172c69b430b809e01d434f87830e2e1a8c3a086df1df61a743c086b50dfa1a94383873704a209f4116830a8243013c03a869f0f061c5c35187410dbe3bec37e814f09fa0934090818f04fa33fc24a84f5045a351c77884350b963bb277dc04f0c1e186c6a48d471dea3be612682511d1a3bde2098cfe9deb053c0c7818909e207c46a186630aed3a0e1f083e51a6e3a0c6794ef39be21b22746c4fd05f6) (ReplayFast.packedGroup 6 0x26dfcdbf1af53d2626a8369073d3d1e0218dde873f00fc1cf4e3f9c7e36aa7a2c4d51e453cf61198f3c9e87134c31585269e83133c73f4f3f89fa3522795c4f100423caa79ec4cd02d13cee2678e4c9e730da42954f37821a091279ac37f0a7936fe6df8d669e6308841314dbf9b7e13c47988ce51e6a3c8479b869d0af206340fe80c919dd3cde3928ccf004201b2798c0d71e611cd639a827c9e6b1c94667804f1acd3cce0f8877e9e6336e46df80c1077a33ba797c72506b2333a796c4f1009e3cae0fe8f2980e23a3c0c64f279b561c941a98cce9a930d946a44f2589fa14aa791c361063d3c863928ccf1ace06646c84f1f8e4201ba78ec6a701393c6e018823102d13c6602b82511d593c5e27081829e2b088416f82629e2712747174f11858637e2786c0a907553c2e0868dd69e1304940794f0189ae0602019c033099e3bf4118871f0d2205a277ec3e306191c963928d7a9def101c1a083289deb138c0c147258e4a359a776c4e3030138f60ed81808e4b04cc71e8dbd1a2a1c946da8eeb80c23c22392c13519f63bd40628cef00aa13dc3b184070e4a3aac74c82511b2138f671e819b1b2139a63b184070d131a243924e3d89da38f477a80c519de015409a8cfb1dd6353401b8d910c461bf46d584e30302076c672808d005204cc68a80e51cd13bae2618eeb1a8a3642775c4ed0da61d6c77685149c7b3bd409a8cfb032206c40d58dbd1b2235342768d451c7a3baa77acef501ba36e277ac33906ae0d046de8db51de3018436b4eed8c463642775c1ab1b22353431184c30a293ba6276819d03190ec6027819d0d710eae1d5844107610c2601883089c6f38dc6fb411d81ca04723b1c0590ec53b9e2d284b89dcb073c25c4edf9c2a145a76ec3f106453b6e70a850e9d9f16ec1f94ec98c52349a762c4f909a214a275fc3891ce90c261f183089d7b12f42874bbb80ae2eea75dc6ed0d791bc637883069d6f041c0794eb5897e187c28a4df7805a37da754c4cb06193a7e01c84d5063d3a7631185169ce70f8c7084ce989f6189c6744d179a2e3482736c46d0a330fd422783a88a2f146424585169cd3053c1288bbb0336063c36d848f0d09399e04686849bbf0fc46ef4e6380c238c23c0c6190f012ede0308bb69cb713e42954e4f8702023a6ffc2df1bfd39361c58e7e9c7713442954e379c2a3812708ce05098200c43ad8e1f0619381626085129bef0e2c73a4de989b60c7a692c24d0c19345e692819b1a2d34d61a583411a6933fe359800c976f13f419a4793815e1a123c4c05b1dc91e0e2308e5a8d1b0d4c346478189da3ada3bfc04f1d691dee1a48eba8ef3066475f470589da1c12185c04f06151dbe02d8f008edb066c76d439f85f20e7a3b2c345176d178612985e08eaf013c3b2475580ae3bda3a9c2f91d911d461798ebc8e93016c785414d829a393a3a3c6391cc51d0631e8e6c8e7f11b47024169829a05a2183c2f1060d0c261788308861f0bc41874189829e0622194c2f3065106360a7818c8317053c0c546618c76198232ec63b0cb9196e31d865a8e7b18e470846498c721922325c6390c95197e31d865e8e270d4467f46cf8e261b3a362c7130d891b963a486e48e0f1d243a3468f8e0e1a3a352c7070d491a2e3a0868a8e4f1d0439346ab8e821aaa371c76f0dc503a63bf80e88d5b1e2435646878f121a1a395c7890e551bb63c986ec8de71e4c379421f8eda087a39dc76d0ef507163bc81c48d531e0c354467f8f0219fa24dc75709351ce63aa849a8e071d4c24d47018ea2126a21dc73f08751bb639c843a8dcb1cf421d46ad8e7610ea145c70305151a1e380828a843f1bb410f41c58dca0712074c6ad01d10036343800c8cff19fc006468b8d160032347c68f0019378602d8eea9bb30d1c71b4d4985f63aa23cbc1550f2d13263208e9c82cf13240b346558c7a19526a3c4811ccd35160d08e72863b0be418e40f3827203ca2c5c6410b1519a631f86688cdb18fc336466f8c7e19ba0c2c1550309060e0aa818282ff05540bf418182aa0602191c2f9064514f6321853c8ca718f432946518c7a1942327c63d0c9d0cd617d833484570564115417d82aa05f232bc63d0cad35061608de0863f0be418f432f8a060cba69fc2e11cd134de17c8e3a8e6f11c46fb439f873e0c7a2b3c29f0532098200ac56700291bf61a8873683df19ec2d98678831f13b40a786fd031d07a60f4829103dd34b61b18e2e886f3b3437884368db30d4436c433185f60ffc1984d1b80c238ba67fc0310db133ce2808e2e8d63136c3584c9d85be37a2370c7070dc12eee0cd8e9e8fa73a2c28947bd890a394239bc0311ce2385436c46bb8e6e1aea382c19b0c32172c37ece8b0a2918563b0850e802b005464e8edd193a00541ae86148db30bc42608ec48d47009c0394615993a3bb4351812f0dfa005469686230c2a327467f87051a8e1ef428186a305f61b643e984ed1a351f4e00a8bbb1a7e34da36cc01519fe1d643c086d91d3e346a3decd2d002a141c68d81b91dce1f4c2f987bc8d4734b430a8c9d0dfa33cc35c86a30e821b7c09b84131dd1185630a8c9c9a7737cc172476385e63bf237ec763025e1bf25ddc0271d7239c237ecc9d1a36013c00a84ed1a7634b43118cf30d721a8c3a086df0b96351c28186fc8ec73274696801519fe))) (q (q (ReplayFast.packedGroup 6 0x9044c747d987ea0f8c4d9479f89ee3ca2368c0bb16d506de14982a503d6115c09c844502762fec5a58f85176607540db83ad075e0be400e84ad0f3e2f143ec81911f12059c5f786d109ee016c2bc818d03e202ec05a8b6a8fb32f1425684a50f72065c79c8bf6836f2ecc0ea813902761f641c7839117e62fac17c801d094a2f1418f836b06d22c8c0db81950f713e165a58bfb05260a940f584570272111409d81551c823e2c00e83af17d6064417d8391098e00b45f78f8d107239fc044871f16461a947c24f8d867a0cfc5fb81af16453e2e09c813b1f153ca609d80bb03e23ca27c5c18102aa128c00e47db859e0ba23ecc13902761f643ed801c9f1338bc7c3c36306c206da7c2c05100e11d0623782c50e811a26202868909e53e0e04d81429f03043409b4f7f85fe0bec20b4f7d89b613641f94f7b88be36fa7bcc6431eef14ec22c4f75821e16ec1fc4f7388ee18ec23086ac9ee30f4c1fa423f847e3d9a7b7c1cd04153db62d685bf09713dae1bd837309fa388a100c2db0ad608025dbc2d7176d3da639784888893113c22484189ad335a41a98caa9b6b0a441468db49ecf13840c24f6185c608362f584850cd908261068299041128c62ff8f6094273d9c518827314253d9e13c826b14b93d962b382069ec70b8c3374ddb8d2e1972330c56b1bb61982079c3db01e53d8609582629ebb0b74241865e9eb313740c04d6781ea359a716c0ad1c593cbe26e817e9e4f17b4336423b843609bc11d4bb788ee2eda3a3c4670e8d36ae23d8daa9e4316346a04ea985a2197264ac78f192939de15d859b0c9138fe0b582230481027e052809e9c57071c10982e30415377e13b82e6813f027c00e4dcd8ba2370e08982649b83120c63c4dbf85ce378c325439386fa0e4a6dec10d07ed36e61eb80f29b6b02e41024dab8baa19720a5c481016a052a6d4c1e509ba060a6c8c2c108d614fc3254d7b87a6105a6b3c58d0489353605481ea878b38ac1e2478b8f16076268ac2dd1b9a1972681c5031d5d33ee2b5865e99df1e543c3873c99cb0a7c0f34ccf88c6164c3244c958b263502649ce030c9131ee2ed865c98f30b5c5dbc5d70cb91e4e2818d1a8e9f13840bf473583ca072c2aa4733808205f2392c1130ba2098a390c4d702fd1bd637a872100b6016464947218dea329402b8c948deb013402780511a051b66027834709ee01cc39083288d430f8c01887330619177e26b8037030110061b38bb6877713543a7438d9e7a08cc39a438789a613546d440ed81da00721a7c4f703190cce0f8824d07fe0482073c0e7019235ea145c1f10243018c090812c85033d2c36a421d9e9a14520fcc0270e2e3b320f9c0230d72177c36c411d87ce3aa2073cf2101cd03a627686231ce1039e6c8811d0e4a333c677804b01d236ac01380710d3a15e434f8e1f1ace039c68a87551cfe35ec06a80df19ca0e2c6dc40e7825e039a08ecf2701d33c840748ce503e636f47a48db91e5e04720f9c725199e0d7408ecf5903e604746de41f38d4238cc0748ce501ce010c6778dbf09f213547a48db91e5e0ee46da83611e060f7475783ff0866183c73b411d8d3a15e46b38725199e33bc02584ed023903a607380431ace33bc3928ccf01d236f40ce84ed03e6377c6e084bf06ba18747aa83330a2907ce6b38725199e03a46de84ed19de067419c8f550d3a15e4025811d9d5a36446b380e704a204bc68a40e999de03a41b4828081d3039c3928ccf023a36d41a38d6709ee0bcc26a8dbf09f233bc0468021008603d40a7804b18f20c7c1c2852b03223d5434f869d0d521a142bc8e7d013a06346f0876306520af40f981f9043a1004074828a823b13540738dbf09f2010c1b08f0307d6047422486d71d5e019c20c411d81ce135402183611e0636fc27c8c7b18ee0fbc2958eaf090a15dc10a8d7a81cf359c3928ccf19de012c67d80231b220664036869f023a387c68a80e7091613dc2768db51b7a019c71f813d80460d4c77e40e799de1c94667804b1ace33ec0118d91033201b434e85790d3e387c0c68ead1af607cc0fc824f027a36f41c38dab05e2037c6dc834f00663bf41848d4d09760e2c0d680e719ca00f40c043879af60e3467d8d670e4a333c0118cef1b220664025806d1af604f46de83871a9a1a7c3698dbf1e7a370427c8dc2870f13546df84f9035a037c29582819eba36e209ecd671b221c946678cef009633ec011819900da1a742bc8ead049e06340fc81f31af6099c3b086a10df61a7c3698d451a9a0e1c6d5804509c6037c6dc835b027a188c1408515045a123c0738184827b35ec06a8cef19f636446b38725199e0664025802300da1a742bc8ead049e06340fc81f318f2339409e80751ebd0e1e6bd8387071b037c6dc43879b221c946678cfb0046359c0cc8cef009601b434f8e1f1af637dc06a8ce4823b1a7435a85790d3e053c78c825101ca12540c487930239039e3928ccf19f6008c6b38d91033233bc025806d0d3e1aa40a78c7903a2076c672808d013a1a141c3838d027a039c37a83bb08753d7e38482ea9ea7138c7a94dc39eba3d0c6e14f5d86c20ee46da4f5b8082138411f81829eb31c940008cce9eaf138c02283229eab008402580709ea701147814f518d3a3d3e73e87629db33b640384ee983fa3ba21cfc35f073d3d363b08f4b84ce) (ReplayFast.packedGroup 6 0x24ae2358dbe90ab373c6ee477997ae2e946218c1b18a613dc1a1877890a733fc08047fb8bd610523b7c3470edd1f6620386d88f871064731407f89b600e41b5807e8d0714dc34147b98ce6194a3cfc5a50b151b460128021168d08fe020823e8d2301447448dd8822313e42b840bb80a20ca203bc07717ee2f9c05d8b23034a0d7400082670ec20442346c4eb1ce10446311811117d603a45e24111827204ec7208bb3098614542768bc4817701dc5fb8be70c462d2c0db82a505260444346815503ca2ecc5e281b50056130c0d084ed0f7e14543dc875b0eb2026c70f80bb1cfe2fbc1b18bea8d1b01dc5fb8be7036e04443468623027204ec00e82f905f62fac5f784c1026a04cc5be8b97080e1a82346c039006e00d45f58bb316fa0684019411186a2044419c835106ae1a065f58bf302ef136c03f411180722faa040c17703c901fe1ce831e80ef2d2c0db84570272111409d80770102007417c8beb00fe2fcc1d4838b05f22fac25884d1088a114c60685550c9a300c1f983e110a901fe5a5813b027201dc040801d05f22fac01682fb17de12c403f81b709a20a94149833b022207945d98559099e0e1473f871f0d4a036c5918be7063b01440cf807282230bec5f782f917d60cec01684b502220dbc591831d00a214a40c88be7178a15f4777869d180e15e473e8788863b0bec5f7836f1646014417c8beb067600b418e457d833201ca088c33b0a56149c0c881af178a2c8c02d828100e502065a58155176600ac14982a503ca12cc03b807f036e1344040819102220ce42ac83850afa39ec7c3836d17de2c8c02880bb0d3a01c22bec33902aa2ecc1b4836517d62fbc26780bb0e2a39fa088cbc502aa2ecc14982a503ca12cc268813905361114150857d0ab2155c293839d0d02194c31385b30b6a2f9c1308c070222094c5be82310fe11a065f5815517660a4c22282a108a63d0c60183f317ce090c1f082330ff515f65e2815517660a4c15281e50966134414d8445054215642ab85271cf63c0c2d98c030ca618a45f382610486301c11982530fe1020603b807f036e13440408533867214aa040c08116462d2c0aa8bb3178a0a4c15281e50a66064c5f3453388ae11143dc87bf01360db41b783a90f8502ee5e2805b09ee05545d981390af239f43b18329172e0ffc096824d17ce064c6f04081969605545d9802b178a0a4c15281e500ee01fc0db806b032a013c3dc8e3b01360ce43e183d101c239ec1b0879f17dd01fe09c813b1d2d01de0db801f00ee2fac03f819101022c8c1a980bb0a6613f427d8bc517de301c0278f1f1bb114ce5918beb06a61344295852906ca2fbc028831d80de0a061a9869f0d3a387c73e8cd91bb2300c3138c06817701dc5f5808116460d4c03f8191003e004400981b709a22d2c5f98e7b071602ec14085371d8a12e42aa860f0afa19142d28c0309961a32140cbeb05e2134422282a108a62ffc2948c0d0c5618a460183f30b16301c26583e11d9a15fc25c84ef10a61c542998680817713f405d828117dd02ee152829b027613e410380ba810306dc03b807f03220202187c4a70ab902065f5803516fa2d2c222845307c60fd41878bf31cf60e2c1a5808115710c3e268844d08a60dbc29584fd09f62fbc60384150676101455e407f80ee2fac00f81b709a20a94149807f0a6e0c745918037006a07945d98b7d0ab2133c1f18385061e1c7c3488f1b17cd0c7603f84f9036e134400880130a6e12e403b8beb06a60c7471a8bef0002160e02883530d3e1a7470f8e7d19b213cc6018583180d0c760358beb169611142298bf31cf60e2c3ec855916fa011c1fa816d07c6257a03fc07717d62d2c03f8b2306a60c745f9838b0fb22df436883088fb30d4c00f804117663cec368c71f0d4a000218ec07717d601fc5918353003e06dc1528293063a01040f28bb3099e000434f8e1f19b239fc60183850ab61934606431d836e01dc5f5807f16460d4c5ff801f09a22d2c152829b088a114c5be804707ea0f8c000869f1c3e04f4184848b070a1b440b68be7178a081c2ac877f063a129c0fe8bef1a922daa368c95306ca2fbc06583c116d501fe03b8beb088a114c01a8b7d07ea0f8c3688bff054a0a6c5e28207018e2dac0fe807f12611b4603b8beb006a2df41f18453088a0fd45a58bf31cf60e2c03f895e863b016c09d833f1e561b4203bc1b7054a0a4c022803903ca2ecc5918f2900ed0a065f983b916d501de01c8b23003e01dc14084fd09f62f145f78c070627101436c407789a20c4c1b4836117e62fbc1db807717fd0a0601c8b23008601145d9844508a60a041ce8ea3063a156c2d983f68503007c5f9835900021a7c3698c0d1e86300c79e8be6836f06dc5fd8b4b0fb22fac01c8b2305020ce41a3835d12550a0601c8b23008a2ecc794828102cd3ca60cf8be68fb32d2c5fd81b7003e131c3ec81d5176600dc0208b2316fa0d4c09e871f0d4a01bc0278bc492573ca45fb47d9888a115c18083af16962fec1c881b705260a940f5892b00821f624c7c05100dd1f665be8301088a114c3ec492b888a115c18083af16962fec1c881b7003e0a4c15281eb131e2c8c5d98391098e2f9c0cf816712561b540de8e391cfe0ce419f8f298dae2fba4c7cbb3006a2df44c7823117cd263e14982a1131d26ce026806c931f)) (q (ReplayFast.packedGroup 6 0x1c725e2c5e70be212e20dec16b03792ef631d8e54861b0cf4186428186ba0a020f1c4f703c52ee62768d48976b0ad47bd457d809e15f218ec34706390d361a68e369767139c75e4177897e05da0b4c4cd02d128c61708a3080f701ec0d949b3804626ca5d8c4831a2903a60cd80e887630d741d84ba589aa3ce202cc0591ded2e5e0278ee8971300c477e421f82a6087a0e2c15103892df615e8b46964f120c593485385ae214a340c2c50d0114c61608530869f016c1a74b73842a36d25b5c4631ced2da61a98cd8823b00c408e423789be08da5acc0451dd9177e0d785de96970db474f4797808a1e5a5a3c4691f052cd623482e91be63e0a358cd370d620792598c78f0d32390a593c2dd0cb92c8e160846b1be21e1c0a08d671a812c7e162810d0b820912429c47b18f5206e2418dcf0f22051c12a865c8fa716ec1fb4789811a00a442947519ca61972348c2df04091a162dd8dbc8d0316d43284611858633941214583856a333a298c46b0285133e2f58630886b154c32a424f8bd23a0a0ffc24f03fd103e01b81ab08ad0e8e1cb83a308b10c3601384c109d601cc3bd869f0d3a387c73e830d084a02ea1d0c02509861dea1a1c03b086a3bea140c4c119b2187476d423780863b720f9c36d1de1078e3b18e8d1e3105fe280857082ef13a4308851482d308dc0b4414d801e38ba055c7d3031901762b885eb1a050126128818e807f16cc329403380662cd45914017802e3a52019c033009205fc02e803f17de05340bb8bf306860e845ff80ab00ee078c14040ab80ba012426880ab006600fc5f7814d02fe1ac40f98bea874305dc01f8b46868700843428b4a85030144038869d077239f45b580630ea102ae0bb8bf300ba00cc01f8bef029a0124035817f06e602ac5a58021076e1a445ff8c0703c713e42078c0c81570174019803f17de0534028804909a201ac0bf813b0d0a0e9405581d103c62ecc03886910d3e301c36984fb1cf213346018627036614a20bbc05d006600fc5f7814d009205fc0bb8beb004e2fbc02880710d221a741408583180e15e473e84fb0f122f120f9c02700a201c434882810a62301a0bbc36902ed053619c833f06861a0201fc03300ba00fc1ac835317e61b445f5403f807e01945b5829b054a08145e2804f009213f40bf805d03e62d2c795814c83e700fc14d82a500ca08145e2804f009213f402e817f0d0a01cc34e8579164e053640d8bfe807f0bec0198bc5009e01240bf805d027204ec03b801d0d0a2ee40aa8beb1766133c1a980730d3e387c3698f411cf20e1458f4033801e01dc01f8beb06a6003c03b803b16fa00f45d9803f17d605fc0198be680930174024814d06721ac4598414d97ee01240a6803f007605fc5f58b7d017e2dac02581f2829b01245ac814d02fe2da402e869f1c3e0e820a6cb59009205fc09d80ab03a22dcc0a686d504ce2da6038804f009602fc5b44b7380ba04ec05581e317652d66024868500b90e861c283a1074a2fcc73a8bea8d0b04ec3424b1f83a202aa342c01f004e00945f58bb3074a078c0554049978a1a140248b1f00ee018c0bf8bef0fb22e5a3a8cb970ea2301a342c04917de2fdc3428b1f80422d2a342cb6b069205fc14d82a5040a01741e08bff0a6e1a143488c068aeb130473f435b8bfe107a024c35b00ee2c7c14d8065054a0814007817f00ba15d4368804917891b461af817680932ffc368807700922c9c36f826700e22cc65fb835517d52c9e278818d03fa2daa58fc29b00ee01941528205009205fc02e835b0aea2c745ff8beb178a2dac5fb8b4b06aa3caa58ec35f163915d629b85010ae90d6e14d807700ca0a94102806702fe01745e28b6b17ee2d2c5cb8bf300420d6c7968f5517fe1a7429b85010af23b0460385730cc6303258ec39d1a6d05fe0bf8b5916462f140cc8be6854300f45b9417f80ba2c7c0bf8b59163905fe0c8845700820a8426881dd02fe115c390803d164e129c2ab85590b6a39ec1e8852e964f13440ee817f08ae1c8401e8e3b0a5216d42ad83d11cf51c86022845685432d640c8829305422c7412281dd0e412c7e5ac8b8916622c7c0cd8b26963b2ec458e8b1f03262c9a5c4cb8917492ec65da819f03322ec25dacbc9032a2ed25d2cc17033a2f225c4c1a503322f4a5b9c4dd03c606025acc0d9166b033c03c80768ef31344792468589fe15d222bc1dd1eb10e1e30d868880bb01745fd41b789ae06b4295405d80ba037c629405d80ba2d6406a8bfa80bb2f5c02e8b35070e2dcc1e48091036e013c03280630ef106de06481b687770654038405d870e2dcc048805d018a06da1c3c091070e2cd41dc8c4300c203640db438797ae37741ac8f551d1e02340258bd7077a31c463b8ba5029e00841e48457088a02441d6829b05423d5434f8e1f0da60ee46218bfb0a0239347568eb1092a318c34280e51712306c12f8387177a06b41dd8943071630c21c3c3c908ae111404883ad1e763cf4618838700863c8a726c251183531de5eb802100963a241ac8f550d3e1a7470f83b9188631dc2bc8ead049a3a5a63bc48b09da13d46318c77065e0d847268c309d2f012c09c83b91886019c096841301ce172c60d4e8997ae37760cc8c1a9b7f120c0a44d49897a06742894cff88d60b043254b4797e60edc5f7493188d6192a374c6e90e19) (ReplayFast.packedGroup 6 0x972821ce4d028d3f9e16f8fe69fd73fac4bb5041845e1a1a81fc21b0479400e14f9002a07b0ad4325503b87122aea2c3c5030b0d3ba60df82b70d0d182e16f82dd0906182c7748260a0731b24343821904c110d61638434a06f0b1c2d28652a06b09ac42a50339ba23f1a818c2c705553fc638587871fe140be26e8554847b0ae411e8fe0a05b1cdc2a986630bf6306c732502b8bd63b2a814c53f03d1409e2ff8ecaa00f37043854fd98b120f6c1154aab9fb21942528c5d70b4528965288a25147e2852528ca51147e401a528caab04de2942812c22904c1408e108902185be3d027dec2d11f79407e0458526a03b1e7432f501b9b9e1e44716500b855e402a80cc2b305d53fde2d987369bcb37946a080f51fed405e2e8841a9c133f847048b6aa02b37cc7f04ff39be23fca3cec2c10f2a1e74388cfdb0e21404e0aa81b4a0233f6c385403f88de00fa807d00f161108f607f823ca01f15ac502500d844e098a7f4cfe90e11402e168900984f20ba251fc26b04e628fa803c27914e1400e6e787911b7e3d740569002a00b0d1c27b877ea00311c480050038ac2083a800c54f0b62193a773c4710caa194c2a4854f1dcd3ffe27e84b89ffb0a3c1314ffb8b66193a7fcc52503753fd67fa86909fef16346eb4ff5853e182a7f9c70b1f553f6e1608fda85af089c305425d85ae176c12e88528d1f03dc07d868e9fe337d45824fef89ae060a7f6c5a709913fae0ae89c69fd3373c6df4fe79b9e1e44392829f1c593c1e0958f069c4b38942278e6a9fcb16343184fe38b6e169c6184fe18572119407f81409b830b042358df10f0e3702716c2dd1c592fae16a8bea9c0f1e1439e4dc18a62381c3254cef88d633bc6e04fdf89f618327eec0451de93f6e6f887871bca08d46a04ca7856a329c17246bf8d7e285413b8a508d7f09b41388a24847b1afc11e4fd983d6079c01e8f169f5b0bfc17c83f2807700f401d82408b473eb4384459f8b4612342cf4fd785620762618c56d18613f5612280410485206e16b881b0d793f4e24182dd028d3f4616285c108de195a7e7c0ad04093f3616e881a9b7f0b746df4fcb88da0ebc22783fa9f773eec01b82409f93066c6544fc785960b927e2c4d709a6091a7e1c5610c1302b410444af895e129c3044fc187a638961888e249f7f13642ab417b82f6091a7dec74d0cbd3eee1208faf03013ee626e85568cb7158432d4fb787a611b418883f284af0b5c2418b2704ae051a3dcc2c50b6a1ee27dac6971f670ac41754fb182aa0564121472589060b746e787910e493c9e1708f269f5f090427082449b6b090c26e8db48cc311fc3304fad8f222c9a7d5c2d105d533ee16d8cfa83af06fc0eb4d518bda098a653cde31a811bae23683a68d9738dc35e41ff8d921b2c34386eb03fd06860d08d509933328c64c81a1194d3ea621e83f49f4f114422183f49f4b071c10881e68ebb1d9c3ae4fa3824e182a774c5d102263ba27d0cfa10d8a1e3c7904fa181ea3e7e1608de49f3b0f642f285a90b153e6e0998d089f3304c41224f4185ba3d0276ec2c11db93e5e110825e9eb302447ac4ee5858211ac7724f95964a3e4e5f481a517f13e460898f7e9d8b3b146544f8f985231bc0d08bc29f1b30a46378f8b834a2d0a7c4c5291d0213ec3354f8789f6181264ac2c11bca1b1464a4ea588fa0b74429811b1d493e165a1819917c93e0e16d8daa9eff03d409b4f7b9ab632a40cf8d1e9eb30bbc2984f5584423c6a7a0c1c7040a383405685611b7e372c7ae4cd985c6336279dc3e11b0d3ce6233838f0c953b16650819719991c761108ec50e393cae15a86489e53044c0a346938d261c2a38ec221193a0b7c321871c9e4b16ec791c10d048d3c7e770863699b315bc2b68cd89e3717b413042fd85fa396277ec53f0c9a07640ad82429df717045e44ef79c6e1c22778c273166b0acc59a4cfb88fe33ea776c129065a106a774cea5164d1c965938725028d10fe21f844f075d34560ac8d149d630b447584e2d9eba38b46df4ee58c9638242984edd8f0e37c423585310c96024429f8f109d8b0b0c0bc85b904853ac63c2878f1d47206c3884e9f856a39d274bc2731add3a5609a82469d1f05e42dc82469d13046c23e8e8385ca37440a341398272088c6f34e7b88d60b040a08e091a8139e673d8e7912f139ee13d827114e1387670e85469cf309cc4a24e779be60baa73acdcf1ebd39561238e5396b20fe2726c113026d38f616682cf118938ee2928f009c6f373c6a34bff97fe0a7c5914bff97fe07aa717c18704e2353a638c29f05220a946384e23853e0a441214dfb820600726eec12f048936f629286368b1708942c54ce58a4233926dac243048a01040c04c7b910a31ea6b3c2250b52395a6a4c64b17e72fcc3c747bd8bd61ef268ac223003933962dc863299b30b0c6f38dfb044a12e263dc88909712f5e236831117ae0fca5a3cdcf029117f615f84670a8a192c3c682ef168d17de2fe85f698ef388c1bc4c719bf63b941554c63859e0b2c4724c53807a3c02621cf7f097130c62b784b88bef17dc25c4c1b83963cd260bc2cb1bdd301e6a08c0381ea16341fc4bff812214c25fdc2cf02912fde2b68f3497e71a641754bef807a38f25f5c11b17cf11f40a34bd7889e0e9a5e9c10d07f12f2618883f88e3b2f14130458f8b1e)))) (q (q (ReplayFast.packedGroup 6 0x18a431384d50a4210c455f893b9e76365a21bc6290a4213544c0443189ae3c940afc6290c4e148426b84d109aa148c0ae818702be289c49d8431086e0fe407a85d104e2285c2f985ed14762924328c47b1d521e54323cdf11f3d10de31384d508624254290815f145e18a42688d8706960d4c6c98d8d194632e40698a3508da0eba218c52302be24ec51386290a42135451b84311e7628dc21b8a2e886314840af8a2f0a4624ec5138431086f09c450b85f3084628ea218c52102be32c4517415f8c52189c29084d709a21354291815d030e19444ab8a8304ee057c55f859b1b2d057e13b8d97212a0f7413b8cf1129e191c81d8d3302be3b3438d8e33086e17443079099086211dc8308ea8886f0fe407a843708e632de7b48dc8886f183c21b494f84ee364a328c6290c4e135c26a8651196e253a678cd87046634e265bc3f9196e04d48444cb787f20d4c09a9096930313ec678494f89aa18a4290852309f6253c4c08cb7128e09ac6784cb78c52148426a84fb0be632dc1198cf199ae361a65bc4d509ae34e48418353080232824c0c523129e135431386290a42135c268815d030e1744658826b128e17cc2f68973130211ec6a08e031d5132c626a8627196d194631486270a42135c26884d50a4605740c38651129e25b42cd8cb1128e09ac65bcd8506760d4c65b4cb18be6108c4b946518c52189c29084d709a21354291815d030e13ec3288cf11532166c658826d14a617cc2118aa099630cec1a98d891a3632c2678c6290c4e134426a852109ae148c0ae81870ca213ec13b8cd786760d4c66b4cb78c4e148427d8d891a3632da66bccb91a36362a328c651153209dc6c34ca3872232e46c680d319c119462cd8d85084609dc1368aa10be6294a0aec6811ff62fdc328900102ba2aa41a1ca8308562a620aecca312ae28bc55f89ad157609dc07f815d013633c41a18cd69947328c842896c9947328c13b8d311479328e69582cb1a52328c6ab8d31885628da694cd311a520f844dc8b3515a9355e7f58a3c9a5734ac532842b14dd34ae2f98c9b1a56328c51d84271479328e0ae90911fd5326e146828f065e097a0c3c52309aa135c2908aaf159a40548498af11e4a291c0c38a770be62bfc2138b06830f25fc13b8acd1aae326c0ae8ca31396061c50682131ad1355e1a98d29032a355a849cacd08562c1a658ccb107c232da80ac6270a4213542918aaf159a25fc8498af108462bfc2f98a77059609c409a8fc50566291c80a82e49a5734a419d8d2aa0770f24375834b207542268448cbea1332b3c2f58ac2a12f3dec650819319714256227844107e5424e09a83f8a12310ac4dc508fa10635840c98d8aa11b04d466846f18de210ca3a8c4770ea1422e23683f2a11334e40cf8d86a10f00546dd82331b1910de1f0843681ab037c06a83aaa10b10ac4bb50839a7a0cec69c4fe99fd20a0a840c2211e6d41fe2da906ca0fb0b8c33550798a360dc23a6c2af04f21d3279ac5491e69412e2a785bd0cad3eb615790089eeb0ae40a04efb821a3bea186c05106190e860d183a0863b009418e49a9856626a25fbc2c7209505a60e78bf6805f00bc0b442a5854a00cc29f829303d53b3e159907881db16ec7d68f751d9e03b41fc4f05857e1922729c2bd02852b960958f04958f04342dd8e531e4926a615e89a895832b94563842115812b96213842b15c941ee213842b10bd41e669d814287b7040c1ed49d593aa27b475289e2a0ef1d1424446c78d8e122283aca9d08422a92839c2b31cc10cd624e8334a0e3113c22083f6a0df0af40a0506d858a195a830d0610f351d463a88488a0d711dc7545069852e0a34121506788ee0b44730506585a22ef24b3c45f08ba259a4d4c2c11351327e1eb8c9e9f570acc0a14f97856a3eaa455c4dd0ab90f6e1ed88aa9edb04ac7cb4f0989a6135c1214eb788be116c54e4aa38bae176c5514b039ba23eca483cb03085210b44834b03921a108448a4af5844604b2573caf5085210b45734af59606108457a4dfb858a3db432b4d5985661f6a697c61f0ef534760aa81b28d3711e434d4011863e004425c4a81950210bc5514cb5814e007264fc2231d6d22ae1118f08861f127418748a5859e0baa451ca9116fa269a01ac0351bf509d613a88a5115609cc45146c78d8e051a64ccc9f1a3232d40cb81a31931346664f81a50336326265acc9b033a346264fcc9f196a064c0cf8c98996b35640ca8cb4993f34bc68e8199193d41560bc84d30c212a5e82a8aa3085a2a5a831c0631f2d41863838488a0bf378c141505d8b1a2fca82dc927085a243a5f9c2b517e63caa2c1c583056a37ba82cc479059e238624486c70291229613d827111d1228645082711175215642a814884eb229447c827511c1415e4578273116d41562148421153538b63c88dcf038e084c16f8e2ca0a70214828c51d0375413e7f08ef317d536ae5be8df31f651d36168874d1b553fee2378ffaa0530b44167891e926311bc73286528b2f0b046f887870a6224c40489028847b165c11e504d8b1a194a80fc12704c9253613b901e928b134426c862e927313842e345678ace1a4235fc6bf128a24e4135894ca09715442d88650a03f057469041b5836a407c0d95049890a3d8a0b8c171010606ca823c46f07e50b5e09182d6a08b16ec79b425d8236) (q (ReplayFast.packedGroup 6 0x3c0c02e90871b760f7430781d50266344a02ec0110c5200ac354839f03620d04090402b80220e7c3138629072a01740158c5f177e0d640d78b3e805718a4313801100560e5402e8339065e05341cf8191005e057427d860f07360d6400a81551ea634dc1ee81d5046a33e475782f900d90e6e01581f30c52189c008839500ba0ce4197814d05f20e7c0c8802f02ba13ec3078ca102aa3d4c69b83dd03aa08d46488eaf00db1794208806d09710756128827d0dee07542bc8754872b36ec1ac81f319a10176017862900220ce4197814d04a20e7c0c8815d0c1e08cc266805d1e060f7413e81d58df21bdc3b88579086d0536689835903e6325a036c37f07dd017600f838c8057004417c8339005e057431384fb0c520a5432086431916318425c8359068205547d88b43189e2f0c5f28401065e08cc2f98baf04a21fc2008c2f90672057427d86291e9200ac79f839500da0a7414a8641054e190c5bc805d097200446418155073a07b45e18be5041e31f40ea81fd0fad01b61ca802b06720cbc7a4839f032200bc31384fb0c52183c0368c87175a2f840a68b3f0362018403b414d84a200841c68c0d036e2efa036c339005601b4015833909f605321cacf490c5233747a48629005e0ce4015832f19aa2d8c3138ce716ca0e7c0c8860f04a201b400f8045071a336a036c06d02ba189c27d8f03063e0e6c1ca83ef0d0501b62088d0280573d241cf862900da06c466f806d073e06c43148d5500da0e7c0d781b10c5219440158d268ca301b41cf81b10c52189c01781910ca235fc307838d04a23e6a328c39f035e06c4764406d8de218a47a4893b0e6218a431386d5073e00bc010804f032201b401081910d3e1b4c79e8651035a1b4249dc34719c51cc61a38d608de318a406f8cae8daf39bc6f046d599a20d1c6db46d1868e35e2354c6a9068e0d646d846a999960d04664465199420d1c69e45339ef606640c98ca082cf059c6d8834b1b450fae118823319f90eee1f289368407080c6bc439f82ba13ec299439986a6368a1b7c36f197e0d2c665436f86b20d4c6d3436586760d1c65f4203867635d20b3c32506821942090c1f31af1010e0c98d54805f057427d862906ca04840178043197207cc6c583411b1a0dbc6b7404389f60d641dd402f82420ce41b286270c52365c0ae819102ce010c022803919ee34cc65c802f068e1b546c58267065e26cc685416783220ce427d820319720d641a38d8d1b160e7c3688f3f19c2364c6758021009601b434f86d302ce0faa101c1b11add048631481211972080c4c04367849a15e46f042038c520d940908cb903e6362c0ae86271b2e0db4101860f1ab613dc73441218c520484685804d06ce3384010839900dd0eee5d28d8c873318a40908d0b0732362c20386f10d390d9e31483650242342c1cc8d8b080e189c6cb815d0c1e0eec101873106cd0eee31483650242342c1cc8d8b080e01342928d5b19461ca435283bb1a6610cc6b743998c520d9403581211a160d847718f45070a01340ae84fb073236341cf86d11e7e33846c98ceb00420234037869f0d5202740ea83eb9a6606dc6b743998c5213ec313815d06ca04841b0806b1dc63d141e4893b1e06309461483eb0732253c1f743eb86ca05741b086290c4e01ac0908ee31e0613ec7a2893b07d611b46128c290dae0e8c4a7c4111d5d1b5e0ae84fb075a340c36b837f0bca005a49dc06b1dc63c0c23686839bae3aba101c3dd07ca3c0c0218cf682430d9431481211b160d8419741218c52356c1b2862909f624ec34f869d0da615e473e812119c23d246c683b919d603046b741218c5235bc65183ff06ca18a427d868303222e946c683b9076e33ac6ca82030aee17b4090468399460ffc6f0834f049a07c40908ceb07720f046c68d9506d21a0c0db8d9302ce34ca49dc051129e36347a48ce1004224ec5d2494f80a20ee467580bf19c2008403743bb804a0eea219c1db16b10d9e203843286cb18a46c386271b2e0d9c65c8b690e3e1a94013894f06ca342c026806e9937076c62943658c520d946c386271b2e0d9c65c8b690e3e1a944a7815d19360cdc1b94c9b89f60cbc6c5852b00a2009c49dc19100e10d963148d870c4e365c1b38cb916d21c7c3528027129e057427d83650a5606447428d5a86cb18a46c386271b2e0d9c4a783651b1632e40288b690e3e1a9465c802700dd0d9e4a786290c4e24ec6c38d9702ba13ec3078d6f06ce36341b7c36f1a450d9e64d84cb06ce362c21987318e621bc673e8ca31ab50d9e0d883670ef2364c1c486f0994713dc7494c9b87fe10046c58407130304cc685494f8c52361c27d833919ad19466d3833b1b61124e6c38dad1a72343c6af8251046609f221bc5a109263c62218cd8306a632ca211c0611c69061e73b8dc882bf0b4423d8ddb1f2d057629184d509a2135c29086270c5217440ae818702be091c07a84310846255c541827114b617cc2f68ac30ca22b3a211c6290c4e135c26a85230a42057c21884371d2a42244c089730846253a4c0c5f3128e32fc1a38da3065e343c1288d5e886f10dc31384d702be091c314835307c2423221bc15f0a46135c19d8437129f3c944b6443789ae057c218843704e2253c7928a64929f18a4313852109ae057c11082431936135426b908e886f3c9454c4431886e) (ReplayFast.packedGroup 6 0x112c0aa82f90886190c22a82a909c6161c609823f16fe008c3ec417786aa0d246088c130a060dba00fc1ab00022ca45e5804f17360e540d68c1903223b0436f857904ce1d6400f835d02ee308411f86b916fd007e1ca81ad000230640c881ab1652077460e835d097a2f2c5cd8ec10af21d642768512801f0e4473f4001872a06b40d58191003e10340008bd51746013c27a8d430dbe099c2ab8c2f004e01cc19c81f30cc208b400782171ece0614634849d0bc20ffc757400f801e01045c383310641198631e863f0616183c328c67718dd155e0d68bd5042e1e5c11685118c360c2a000c395003e10340c884cd00022f6425e835d0a21000620681911a861b7c13381910001144627486190a22155c02787048aaf1d8413387590d6a2e5412a84091d851336321863d03e91236321841f8c7e05fa206c1ad03562ccc5908b1b03223b042bc87590dba1cec129861909da14442468ef883eb07747dc401f872a06b4151829d04be06ac0c886410c7e007c0fa8b3316422c6c59e84ed1776140c2bc836f0c0a1d64595860f1ce107d617d864308aa0aa4225844302aa07d45ea8b9517be0134281858706de13845e68bdd081a07ea0fac1f50a0631ac5d58bbb0dbe1046133800186ba00020fdc3550d4507d602782fb0c86190431f815506de12e425d84e103ea104420f81fb0c19107e5d58c850c3e01220fdc4ed009e1904225863f08a21064302860f009214545ce8ba903f61d6a208c1f5185e07e4634440d8d3e07ee70f8b6883eb0d741a98c2e803f0e540d682a3053a097c0d58191003e0dbc20086f50c8218fc20681f516662c8459e8b2b04a21814260860f031d07d620681fb03e91036320863f17462eac5cf8b9d0406183430283ff0c1e0ca4768868c83f709440fd8749177631020fdc6410c7e1b7436f8eab04ce3b0c03983ff004e183461c41f58c8218fc5ea8bcf17be2f3430284c1004e183c3bd401f83560e540d6819109ca007c5ea8b21172a2f3c1a48f51069200020afcf4f0eb1007e0d58395035a064400f84ff18d62cf45d58c4b06922eec7a586de803f06ac37a8395035a0a8c14e825f0a0a007c1288b9f174e0f045b383b7019a2e8200fc44b08a2105c0c884e51d5a15e43ac86dd0df612740d681ab0c8618f431f84a90c1e07d40af81f10422155c00f81fb16662cdc13fc4bd0a21007e27281ab0322007c5998ed5166d007e24e84e50efe007c13e41f589ca06ac0c88c4103ea3ad46278625189107d61ae8b2c82bf18fc254819109ca3ab42bc87590dbe099c36e86fb1d5606b40d5815f03e907ee0d58191069209f40f9822d0f2d007e116801f030907d658d8ba306923ad45d786251751057e31f84a902be277419c860f0c7e29e42b5851718cd057e31f84a90c1e18f420681f51672319c1a48ec304fe297c0af8a6083eb18fc0fe81f503f619842038a6c881b101c4ec439585460a7412f81ab089611440aa81bb09ae0e5420884fd083e103459e8c2317be2eac3b78c4a881b0a74151825f17d22fc42668b9504aa1032266cb9904a610362068a6888230554151829d04be06ac0dd84d7072a190c320836f082212e2249c8211026175440e441185f60a8c14e825f032210042088525099a2ca45e58b9b1826124c60844cd8896114417d841f099a2e545e78bdf080a095440944cd85f610042258451083e13345d58eef173d133617d863f04a22084409881d0baa2cf46258c390927009c3ec44118896114417d841f05460a7412f863f101a20fc42885db18462f7c1288baa8803100459583471855100619d835316590e563218641089618fc27d8c430c1906ae0d58395067210042088793068a2fc2208c13308020e540d781910926112c228841f04060a8c14e825f067210441a28f5318262f3c5cf8c4b08460944204832114d62e0c1f88632892704cc1ca8339089611443e1443786a20d5c61644238c2e188c6114411868a0d446154401835606bc5fc4395835e06ac1ca8bf8873304cc5d14395872a06ac1cc43ef8a06104c306439f82622e0a1cecc1300b62f2a1cdcbd100b630fa1cccbc70af22fa45dd813317310e560d581af03221d645fc8e9d17d10e362808c0086df190c320815505f2138c25c4365898a0f841c48306840713ac2768bce83e73104617833f1665075626084bf186d05362768514815713b40554121859e11e4730406d8c7e336202ec52f02ba13ec29540398e1600ae6f887870f063502008c2731f8d000e01786270c52183c1cf8011000600ac01c80db1ac5015e1b28399199100e631480110056357c1a98ca88057183c3148627005e0e7c0088191067213ec0158dad1aea06c40db8365197e34e46d18025065e0e341288d0e805718a41cf801106720d4c19d802b065e33240d88202805718a41cf8353007200ac0d781ad195d00e630786290c4e00bc1cf801100060cec1a98db71b76108c668402b8c1e18a4017839f00220cec0c883e10056420c688823303a900ae3078629005e0e7c1f08353032200ac11981d5192e06c4684402b8c520ce427d8d1b1941000e0c8833907920dbc0b381af08020cbc1ff802b069636b469c84931a1e1bdc12880570d6a000c1c6402b8696357a008c629002200ac6b183411ac207cc1ac8ca8805700441cf8191067200bc0ae86270c5200ac3548039035e))) (q (q (ReplayFast.packedGroup 6 0x18e09e8c2f06de13fc633844b03120554221864308aa0aa417c8587188217bc5e2818507822dc403180eb025906161e08b71170e008c1459004827b06240d58301004e07cc0c2857d0d3e387c1848c65098e0c8409e823f170d0c26321863d03ba157411f838506122e1a0c2c1ab060207cc0c284cd18c907ce19c832f03e5061663484cb03120a5415183211bba14fc634830108aa110c2288185008200f45c383fb16ae0ebc11a83e7072228ca190c027009e06440ed8b5707221c5c73f4189809e06ac0c886410c7e12742718c2f004e062462081f309ee0c84756824d0c1a0ffc36c4189985e013c0c886430c8218fc19784130672183412683211d5a062427881f10ae6319a190c0271d6508761ff86d9078200845b880c116ad06b6066818f0c7a18fc328418f831a007c225829d054611440aa81ad09ae035c0c7851d09f6147c130821d082a18fc18783210646298452c85d5191d0c8e31f827315122a8c64743218c7e29745688ac50bb6323a187c63d0c7e19d213fca13149628741378a84843b055426b80d7068e2fc20c7c15509ae035c0d6818d003e00040d586430c820dbc25c818f1856009c20081910c8218fc13f821d0c52313a13fcbcf1896350c36f82670af9063e225829d0c7e0a8c228818f067e09fc1308c0b061e1494428880d0bb6105441f430f8c7e0c3c190861b11390c8622584510bb6175c20a887a861f0a8c14e8261089618fc2288415092509fe0c7833f0886114413f86290c4e14941f9883d07c2322a13fc6410c7e0876301812b0c09063e0c886410c7e2f3427b818f187207d4301860507fe09342008de11d1a02ea0fac6291879063e5e681911a861b7c3938dd8831b03340d58b33035a2c92074c6291685035e321864105f63ffa066c01f000206ac28381bb01ae063c5908b2b019a015458b84ed035603a40658b2e81d306ac0c8834d01822c52066c1ab019a2cb427681910c8218fc07487590af2172c7568b3d049a0fba066c1ab032203a4260833d00b61c1459e84ed0c7e1d642bc8e7d031a3ab419481f1049a0ffc7698b3907820edc58b80cd165d063e06b81ab0a0e06ec00f81910642063c0fa802709821dea0fac34909d62f340fa8c39043a0d2402884eb0c7e1d642bc8e7d031a3ab419481f1049a0ffc7698c3507820edc5b780cb185907d66a18e8b04fd063e19080d70356141c0dd801f000206440aa81f5179a013c0c78d430af21d641ae827f89da087676a84cd1865063e61586410c7e30e40c584130a060cbc25d860d067209340c741f58642007c000819109820d540fa830f043a387c3ad8515029a080c19b8bde843b064400f832103ea0d54260827f04ce1d840a6821c84ff064400f832103ea09fc10e430f86aa130427485150eb61d6470f85791a8608765b48bdc83eb0d54260819103ea13a410e41f589c20d54260864308aa1904154844b088605540fa82fb0972161c27285150ec2099c18741f586aa13040138bcf029a1d8413381f48643188c00f430f97be09fe02781fa8317190c22a82a90896110c61c8c2b05f6161a06bc01f0c46007c0d585070376062c13f80d703220c3c19084bd097e133463a432180421dea06bc0d707e20c8a187c1ab0a0e06ec190836f0c7a12f425f8b5f18ea076c1d2830e8643064400f81ab0a0e06ec0c5827f01ae0c841a48f4d02990c861a4832100422d240ed823f17ba3d343b2432186661dec0ee84bf047e2f7206bc19101ae2dec3118023099a0cca06bc623069201441b7819101ae0e541a48023170a3bbc5c884ff076e2e3206bc40d01ae0c82206c34900a20e5603982670ec2145a191c32509c6011428381ab06463d4c1e8837886672f6425e877a864300840118b4484ff062c0d5801f00022c8402d81ab06de13940c883450c463bbc59e84ff16720f0428b8b170eb215e473e8de1031a0ccc194418b86de139427182f90356141c0dd801f0322190c22a82a908960a74221863f054605541908b21165a161c2808261167a2ce430c8253099a29e459b827f0eb215e42b5818a864306ac28381bb06420e542668c44872b0c8400f81ab0a0e06ec27182f90c861154154844b088605542c384cd06632f64073804f06ba1e02190c1910642112c271815505f2110c32184550552161c1b784e506ba108c7a68ed4864306445e7833106ba2ee20fac35d0af9007e0d5819116522f2c00f8c1106de07d460984fd03760dbc27e8c1906420cc6208876086430dbc27e8c1906ba0cc20fac1f5064230620fac1ab16522f2c0c8850703ea06ea198cbb902ed07d61a486430c7a0cc45dc81f518390cc61a48f4c803f007c6098321183206ac594819106190c860d68be8803f190c320815505f6007c60c84d71ffd007e5e58155000206ac594804f003e308c27a819106aa10347024177899a307200fc2fb0322190c22a86410552112c221863f065e104c28185870672183430184bb0a460934307818f183100060d58191072a06b40008b29179630645cd804f09da007c6118177064230441988e04881b013c198c76104ce07ea190c1ab165206b460c817709da190c22a82a90896110c0aa82f909c6161c609815f0896055417c84430c86115415484e30b0e304c0d58b29035a30640bb84ed0322190431e876518420c840b581dd127230743078ed48643) (ReplayFast.packedGroup 6 0x2e3200bc035000205dc19f84eb00e63d6c199860f002e130437e8b7f01762e443128b92817703b45bd401782ee00d46088017173a078c5e6401780e613840008f5b02aa00d400b8177170204cc19283771656014435c869d1cfa0ca46ec8c3880e70cfc2758177002e0c9401a80010c82110c31e863f08a205541f981d502be01cc61b85150eb21d7c73e86fb0ec62e7418683e5170204c41bb8b2b0646376405d822d18720ffc608832904fa1274692430d986e114422183f3006a000414a82a312a60ddc0988b81069230420afc33f02ee0c342758035074a0f841f18c2116762e3c31181311ce2057c5d443a588a2110c1f98177000225b219fc177002e0c9401a80010896110c2288c2f067e0fcc63483e112a60ddc1d28131082e2e8c203896a874b3064634829505462e1c1a4c245046a24da19fc017185e05dc192803500023d6c1998fa7170e0f8c4a9833f06ed05de00b817706922ccc1cccc1903322f52199c4e106650d260bb8349165606745e64349873213ac00b832502ee0ddc7ca8b29099a031c1a4828118410d2601a800108aa110c2708f5b17de3e9c5bf83af06922d3a1ccc177072b06940cd8b2086930f8c1c88ab882ef005c01a800102ee13847ad8333067e0e541a48b7f03362dea1cac001006a005c0bb8f5b09c20ccc19f834f9822066c5e64349800200d400b81771eb61384199833f09d6183c2608edb0e250cfe3078c2f170e0f8c0998ba3080e39a424586a083eb1014360838682ef005c01a8177185e31a41cc8c190c42132c20386a1026a2e1a0bbc1771842066c5ee417783ea0cfc01a84eb0ec61c9c3b08451064a112c08984170c3a190414e863f0546097c30684ff0692066c60f8be9176605da1a4cbcd07c239a219fc133172a066c5cd41f583aa00d419f83e103ea30e219fc01708960c9422884150c3a110c1f98633067e2b8c0cd840517bd0cfe225832508a210546118c11080a0cfa19ec7cb0b1e25b2194c5790c86190431f87c112ba12e427f8bcd186a15ac1a7432392b6254c2cd8934864309840cc894083eb2f3460880ed80b61c12074cbd50ba20a741518c1904c20664129894681cf0c8c59b40c7983a069459b401b98ca13345fc4017818e039c28d81550c82190c26b84b90036005c221800100263fbc07680e90642219c1f081f518710c8619086290c4e322a190cc850c56323a074c325089611442e88405082a21da073c4d7000214a431f863d0cea13ec64780c709ae0ccc00085290c7e0f440f784fb01ce03a474083290a6a0cf4225832508a210542728320867f0f84571433d898e131461b432185e610146ec8afd160221cc39385d30e71039e228844307e6112c192841518ea30cc19080e6866f06646a143338002190431e8f5b1f4e1712194c035000230d46398c81004e131c6ec87231c3e3b345c48c7f1eb62e32063c0cb01be000426b8e5b018d03a606d80e90647133459240e9851603a459b428b8bbe034e153829501a503a626b83250002112c22184511656131c1458b3b01d214a427d83f3082a2cf4190c3e10c26101457140e9864203a459e432196762cac26b8325006a190c320844b088611440aa85d107e610541f08405157a217c184c51b09710a2e59584d7006a0004320863d1eb62c647d385c50c1e189c59e84050d4107be321863d0aa9015600084550886133464d83ae806b015401a833903de3d4c200423f8002115422183a905420e9a0f7c23f03de0004020810d1fdd08fe0f78339000214bc02a8035000207cc7ee840083e7110c22887d283df07bc02a803516660d1c62041ef80aa00d41ae83451659034e06980dd03d5063e0d58d36818f30041e08b6c80ab036c19c8001006a110c22880551fba3d4c342852f018e30fc1a28c50818f0d5c1a08c4080ab01541a5833b187d01566158341185900d619c8455088600d40c7805503de031c20780dd01a20eb469b8436818f0ce40c78055006e018417d82a708aa05540f980d3018e023c00e823f07b6398a11fc001054e0a540be818309ba07aa0f9c339006a063c02a81ef06ae2fd20f7c13d185e34dc5fc80dd035506b609e8bf88357000422a84430e4210cc1d6418f86ba04f401a8c2f08960bec0aa84430c86115415484e30b0e31ac5ea80011fba08b42888c18831b1864608418998ae1c845fa414f899a2fb20a6c2531291015601a813d067200045998b2b1fba3d4c02a850b097e142459d85bb12f9038e0cd8b2880ab055401a8b2b09c62c8422582fb0886190c22a82a90b0e2cf40008fdd045a0ce409e8b3306ae2cbc02a87690df62ca430c819b04a609f202ac36f0a022ce469b838500022d640e88b1d1dae2cda01ac351027a0ce41a98b3300c23c4c000813d06a62ccc030803705f605540c18bd5006a0d2c6284035829e08b417882a708aa031c0698b7116ae023c02a801d006a038c5c383e30f1104f60aa84d701ad03ae0138ebe819b187473840738c3a30da031ce150299007e34e82671cfa1d84651851707fe183c25440018356000400f80cd031a063c0dd8bd5035a183c0318c6b00e601140c4813d01d62e1a0c4c19118d6350c36f826703b62d5c01081891ea618fc31981ef0c69062619c857c80e7018c6178027032231ac6a186df04ce013c1a98072827b08fc31940eb8eae0c2c634822d1ecd)) (q (ReplayFast.packedGroup 6 0x55403184e11eb612e45c684e51ce5018e60f8c7f16d2188c76f404b8c3a188c610403d8062006c25e8507006a139c06d803d17da2c945f48f95004e018c2898e1f0ec2099c14087130afa0334602403d8062036c273801b007a018c70f8073003612f400b803502aa031c0d285130eb21d842bc8267009630dc270818b066e2f32025c4bd006a003c01a8027034a1c4c2be81fb009603345af80c116ed03360008f5b16f5031e0008c1118421c4c7ad8b7e80e700c400d84e701b600f40318e1f0a6a00040398b69182101ce25e863d034a25fc2c6845108860fcc3e7833c80c7139c25e80350eb6144c5dc805b834a2f2a01ec01b097a00d4594803d0eb6188c287403d9656006c25e80350002110c2288e1f0ee2003c58a81db17de1724270822d1676188c1f0859f07e600f202ccbb9178d00f61838545137100b670f861d0eb62eca00dc017003631142668bf0803704f400d86430c7e05fc01684cd186631cc27380dd166e009c01e8c33006a000402c8c751eb60ccc5c5860f0df901667668e15019900f626680dd018d00b60168bc7033a036c073402d97da00b426082fb006a190c22a82a90896110c0aa8c0117fa139c26e85150b0e185c605402d806a00043ad8e1f17fa0a845a6802d0aea0e1413e4031847e00f40188c56807b305400b8c3f027a314402d8c5b0c3a00f461684c1006a01645fa81db16aa2f44031800e80b7005c61f813d18a20bec61680010c86115432082a90896110c0aa84e11eb6161c25c8b8509ca31745e88c150336186437e403d985a005c61f813d18a2130411f803500020a54151803d16aa016c62b800f1c3e1d6c0398c5b1eb61d3c7dd8bd117722cba039c58d182a0164039405b8c8618f4455403d802e30fc09e8c51000200f40c084e10542315c11f805b00e7316c61684430c7a11441f983e112be24b42a2896e80b730540d28b2f01a22fd202cc19b17a100c60ee8bf4802f016400b805b18a200c45e8819b1829016e00b823f09ae07bc26b805900e6005c19280350002190c320815518ae016c25c84fb18ba0e6c0888b5518a6076c5fa4111898e003c38a8e7d09e5016e02c801718ae016c62c853500e6131c26b80350002004c78081d102222fbc5aa839102ef3874007411180b20c1202dc64309f218fc2b840598c8618fc02c811100b201cc0bb83890716005c11f80010c7e09f46328b5b00b6382c5f7405b80b6078a0bbc017047e0c9401a817683c70a9c14e863f040a15da0eac3b916d9016e5a68bc70062067405e8b2480b30edc00b8073047e07546338c0109ae09f463984c7006a00045f78b5d005a003c38a871f1cfa1a9402c898f1671016600080371fde00d414a863f05462f6c27b805b19460ffc279805919022e9c6748f9883ab01cc1db8017047e09f46398389064a00d4283817786e22aea05dc38b169901ce00b823f0c8618f405d8c2f09ae01cc00b8c2d02ee02ec61784d7002e30b411f86430c82055427c84b903aa2d441c7885883ab000405d8c2f09ae07520eec6430c7a13740ee855c81770d3c01840738aaa30ca018c017006208fc321863d00e630cc26e855d03ba2fb2039c0350002255c0f18031002e00d400086430c82055426b80bb00e630e427d87d1097102ee61686430c821f0425c84f902ed01ce26b80010c8619040aa80bb0002005c01884d7185a08fc1928073071e2d440eacbef17d905de1db8c3481771f44184897c80e71744225863f08a210540bb4031802e08fc00080bb065200c426b807301ea005c01a800103aa3e9c320863d0b8a17343078627045a317460a83e303e9075607a844308a20fec62d83e712d900c605d8073006203d400b823f006a0004221845103aa13841fd833f09d60c3462d83e71c210c3675f8e1506190cfe6288c6907120f9c4af41d58176005c11f800103aa0ca462841d58176005c11f800103aa0ca61c4896283ab02ec0398031002e00d4000830517de0752182c01717e9075626384eb0a261d6c70f8ebf001e2d5205dc017047e190c31e80bb205e315a05dc07301ea005c19280350002190c32081551f4e0754270833307c6254c3e380ba83ab01cc07a8fa7002e0c9401a800103aa141c1b883e312a5075603980f51f4e005c11f8325006a00040ea830307ce254c1b8827d06090756000838b12be0f9c0ea8c6882ef25a42ea896080e70004221845100e63d6c1f98176861b13ac7024303800231d41508b5e82ef05dc039801700023d6c62d83e112d9003e016800e84fb190c31e902e82ef01cc0bb838907160c0c13e430589ae00041828b5a8607010400084d706060a84182cbef17f90c0e0008b5b08ae2d3213ec38b071200047ad803503c6254c1818305026a09f45a78b5f16ae2c5430f80511d721a3213ec0011eb60a8460e8c6518ea34bc59b41e3802e0c941b84177802e08fc000817712bd075661080010f8a190c320829d0546055426b84b909f609845ee8c8504a6250a0bbc001002e08fc3e2803512a20c943218641089611440aa837109ae12e428d84fb12ca1054212896082bf00041c4838b01db2e2c1508b4480e72dfc00b8325006a000414a863d054605547d3807309c2135c7d78b8f06e20c8a039c3250c861904225845100e610545c884050c361f244aa8975017741e425c4073970a190c31f83b71c1e) (ReplayFast.packedGroup 6 0x4e00b8013164a00040078b590a7e0a9c14a801703d600c45f88001001e2d6429f82a7052a005c0f580bd03a900c6000800f16b20d8c0548d36802f004c1e4800f06de063c00b836d027a13e459683b71671005e00783c9031e005c06c8378805b112c14e863f05461144099825f082e12a200dc19b1ddd005e00783c903563d5c0008433031e004c7ee84e305f2190c22a82a90896110c0aa858706c62c8458a8b331652391c1c7842303362592009c06b0792003c1b78017002606b40168379003500b627c802798020edc5f84013801e0f24000818f002e0dbc27182f902aa009c09e84f90a36004a013c06b0c861154154844b08860de42c380e918d5005e03583c90a0e005c00dc00f006a00040c78f9512ad005e283800f00022d6400b84331f2625dc1e580a912c5005e225800f05f2055427184430c861154154806b0792141c1bc85870a7e00047ee863d0c7e0eb47ab8e470cea3e344b1838f16c9004e31f863d0cea320c1db8c4e801f009c5f6800f002e00d400d8013027a009c5fc80eb1c3e1d6c02c4027802e004c09e801b001e00d40168c2f17aa009c2638389009e39fc38f86a500e2066460c402d802e006c00780350002190c31f84bd00622f340ce8bb900e61d640f88579005a0e3c5a88bef018212745b78b970af630d2016c013027a006c035800f079208fc01a8001005900c60078017003600d40758e1f0eb62ee402d8017001e0e241e4823f0002258a00bc013027a0bec00d80350c8619040aa803118663194013801718e6140425c84e118ea2f64276819d009e01c413387611d6a307200bc03117b200c4007801718660e2c5ad8013027a319400d8027006a06747968b7501822ff2018c017001e0f2411f80010542077405d814e802f006c0358013027a003c1e4837b002604f400d800f079208fc01a800112a2005c0ee8c65033a2f6200bc013027a3e4c00d4013801e0f2411f8017002600c46224013802e30ac0098c41001e0f2400d806b06ea08fc01a8001071225440d28c128027006c00b8c2b004e01ac00783c9047e00d4321864102aa135c01e8c45098e0e2473f87190ece004c0e88ed7188e13e425c83731071004e00b8c2b001e00f462283890036009c01a84c71cfe1c542bc84d70002190c32081551e02004c25c84fb18962f3c19b8c12807b003c1e4823f04f9006e00b801b027a00f200dc017003600f659680d9002e2fc2018c1dd17e1006e00783c9047e006c018803d166e0774592403d807a012c321841f18e5012e17d800f079208fc321864102aa13740ee838d097100f600783c9047e00f461981dd17d900f6273800f006a0004260803d0a1e1d6c70f8df70e26012c1818f5b01d9012e01a84e7001e130401e850f0eb6387c08e83e1060e04d40af403d801e0f2411f860f0666187413e8c748063006c00783c9047e31940ee8bf880370bec00780350c8619040aa801b007a00c46178c670a0212e42708c6906ca1c6c3598133026a2e8c5c38c19046a3b1a018c031186a0554320864305f6140425c84e1186e00d4000844308a20fcc5e68c1103361db45ce813118220a541518b811f5e08d41dd4031806a00c45ed8133174e1db460f4031801e0e2425e82fb079208fc321864102aa140425c84e1009600c45ee404b801e0f2411f800109da012c0cd896280970554320864305f6140425c84e1006a015470f875b0096143a02ac035060e0f84063403d80360bec00780350c8619040aa8b3316722cac28084b909c22cec30e803d1d7a1d6c70f8364807b2ccc2768b20805b0dec4a8401b801e006c5998b2b09ce2c940168b15069a038c590402d801e2cac01a800117de13840168b3a8037003c1e4823f00aa138400d803d018a0ef45b7403d806a003c1e4823f00aa138400d803d09ce02ac3ad804b1d7902ae01a800f005a387c6fb80d116bd00b601683648037110c2288bed180a0e2400d4055807a00dc0078561079208fc000829d0c7e060402a81db17da38341c48adf0ad627ca02ac037000206040e884bd001e005c01a815500aa062c5a8818d071e2ecc3ae8ed680ab00dc000818103a2112c17d81550886190c22a82a90b0e139c25e800f006a0e2476b876b0dfe38e43ad8df71d7a185c5b0403d806e003c29a8035000230bc263838917f200f40c08bef03a205dc5ab403d89c231a40078c2f07120f2411f80318886114400dc3f307c22b52007c0170062006c29f803d001e015406d8b3280ab04f41458b2c801f00f40188017001e310400b8001053a0a8c60980ab00aa13ec28d8c4b179e098430d81990299015600b8c1309ae006c321864102aa12e40668bf109ae005c615800100aa2fbc3e2839116a5033600b8199179d02ae01a800100c606dc5f8406398260a7415184fb18960c845e7400f807a04f41cc8063007a04f461780310036009c263813d006a000460c8bd5009e15f40fc869f18d2387c2708f5b001e2e245f78cd280c704f45fc803d802e00f40318c2b091a30d2031c03d0062018c055801b002e00d45968bcf0406304c06686230eda1bf41cf8b9e819b066c5e740ab8c8618fc06d817f1671018e01e8031002e018c6238027003612f400b80350c8618fc5e78203009e304c3828c4b09fe3ccc2b94073833a013c0554063807a123460f81a505f600d400086430c82))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c293843100ae000c7a18da11b3e00d41a9834705f60be421385e11ab9022e1a3835d06a6366a038c5b30155005e045801705f20bec19c84ab06760d440388cc2811712c425584a3096a022c2138c7a81570be417f9046811721dc25184ab06720bec00b833b06a2330c2938cc505f20bfc04583f3087a000c20a408b894612ac19c82fb002e0cec1a88cc30a4e0f845728cb310220bec19d83511986000c6638253194901c67a18056802f0be400b8cac80431214010401781be005a035c47905aa1b1a02dc801103241a4722401f85f20bec02d806b00e2007c039834b002e0d5c6cd81b11ae101ce00b82fb05f236641a88daf036235da038c01f002e0be41a0833b068a36940d88d72802f005c17d82f900e101ae02d82fb003e01ac19c8133026a030c25584a300e60d2c1a8833b00ff14ac6d7407385f60be40b383390956128c0398d991a1a0d142038da50a5a18ac00183f9083641ec43840738672128c17d82f906820d5c6768d9b1cb60ef46ce406b80b6007c17d82f900d601c60388cbb068232f2038c34b06763302035c05b003e005e1a9801680c705440a9868680b700d41e482c108d61ebc090882e80a3085c0b581e880430bec17f87fa803f008423582f900a2007c3a282ed00690146028886680ab0bec17c852501160dda028c02108d600d423a84890e8a37c43c38f9f07ca3502027c74505d90086010884480970b44174403d811614a201ac4b10956128c25a8c7a805b21dc013c42110cd008e42f842910d500861e482fb05f2021c1b9401f9be21e1c6038f9e80370244772401785f60be41ac83471b31004e1e98fa91af5003e2e09080800f22a428689208003003c009801b00020f7400b40018036004c60a800f06de00d40008c51027a13ec00340018036004c60a800f06de00d40008c590a0213fc003cc3f07360e1c62e40018026006c5fa8013003600040108f5b170a007c0078fdd045a00d4219872116aa315c0148bb30eb61d843ba82670202001c072806f174204cc59740218036004c00f800f06de00047ee822d006a316c25f802118b2008c5d981888047004c00d8035001e0dbc0008fdd045a007c62d84bf052a0a8c122850709ca1d6c3b885a10afe31742818c3f1cd22e845fa813106f2063a010c50109fe30fc1cd804b18b9007e009801b001e0dbc60a861b0c46317427d8c50803700040078fdd09c6190431e801b1eb6007c30785c500460c3c01080308047003c00d801f00023d6c01a836b06d20d7c01e800f06d2007c307830f0059007e02780510046007c000800f1fba006c0098027052a18f431f82a30b760c441ca8979130a260c4b3847709122c8c3a2404f80a2008c00f801b0002003c7ee80351ea616ec4ac830f1f15008e000800f16b2013c00f8001001e3f74116836f09c60be401a864308aa0aa4225844302aa008c02a813d0b0e2ccc5ea830b18d501565968c4106d2018a011c01f0002003c7ee801b1eb608b41b780551ea60da45ea8b871666008c3b7819906161b5c5d186d918d609341ff84ff030a319a02ac01f0002003c7ee801b1eb60dbc272822d006a0f742dd8e6900aa0da45c38b33174607d463584ff18ce2f540cc86d717f20874126818480ab007c000803512b20c3c7c2401f8002003c1b7803500a22ca400f8c19027a13ec1b4806318460e747a983dd0d110146000800f16b2013e03f80d2803f00040078fdd003600d4594801f18260d7c5e58f53033a16ec4ac401f8002006c7ad8b7f1652007c6118dd90e521a941d88bca803f000400d8f5b16fe00d431f801e807b18fc5bf8c191652304c211801f97960ec40ce801e806330a4016c62318dd006e007801b1ea6009e1e88f56803700040078fdd052a0a8c79b40179eae06ac5fa4013807a004c0078001002e01443908054802f009c000800f1fba18fc018801b002e12a422884430d09005e007836f003617c4281802d002d00c6007803d00260004018804f0e42188c60e404f8c462fa2018c00f06de006c2f78017000200d404389588037009c01e8507001e0dbc0008fdd006a112c2288e47009e006c211897512b20cac20a401b8002003c01e801700260f2400d8055031e1c841b1803118890166160892a80ab2f1c0cd8be8803700f4009800f06de00d4000850100a21c8400d405197b2066c60e404f87fe013c00b800f06c6398a027c017009e101c20281331755013e625840902662e7a013c3c9001e3d5c0d584e3002e1074013800f09c6005c20e836f09fe0f247ab81ab007a00d400dcbf117d22f1c00d8c0a809715fc2798e9b0b4100f600b8013001e000401e836d18ca1c845fc403d8792003c0008fdd1ea6063c0868295054609142dd852f17f100860f9852e802f00845928021002e00f40d68bf0807b008400b8bf1001e138c17c80350c861154154844b088605542c38be9178e013c3c08c0a8043005c009800f09c60be4000864308aa0aa4225844302aa1c846228b37183a04f42c3833118c9005e00983c9001e0dbc0008325002e063c390802100630edc639402189f20de200bc00f06de005c5fc84f9076e300200bc017164a141c192800f06de14140098001006a18fc0288f930062007c038802117fa0a845a6401f8d3a0d9c00f4031876e2f6a00bcb25178e003c028836f09fe00d4605878117d1) (q (ReplayFast.packedGroup 6 0x94e2d98dd684a31214815424f8cf63882126c0d107d908fe2fd81da846709ac81f4083810605b40d942318b823c2a10ec4fd0c0d080e02b8d371e4907ee1668daa839f073c79a41f98bf617d402441f5856a35220f9c2b30d2606120f7cdf10f0e37920f1c0f50c8d07766e78dc683b7121433441d59be21e1c7cf8deb0c91072612a82511aa506e668382531a0106de1238b591f9506c6163903717ee38842a58048809b13fc7108537009901960328e30835b14dc2808048834716141f485cc833f0ad445241899f3e1e242984013802637ea0aec0131a29053600989308263004c816412f80263b9a073c0131861038e0098fe280db004c03640dd802631c206bc0130e39034600985f6817b004c12740bb8026389a04fc013013d01fe00981c880e3004c732404d80263962024c01309710076009801c807b12142f586688077018469640318d3209ac7e34025804a18f431f8678804b00045e18c2900762d0c0cf807f0062009463784c3007a01c4627832f175e0d74026804917c901c600083a1178500f60128c8f00e218bc6378c2900022f0c01d8b43033e2f940dc8337007a1b6c1aa86d3187a35147a38b9280e30094637807f006200ec5a1835d1595009603f8031185200045e1803b168601c46478025191608cc1858be4804b01c4647803b168630a40008bc3033e009426980bb01ae313c1898be4817701c4647803b168630a403f803100022f0c5f282530616202c118835317263d1c61e4071802601fc61480011786190c3208295054613ec038815d0c4e000c25c8c8b048608cc3fc40319852183c01880710c36323a03fc24d185200045e1803b1686067c14e82a317ca098412f832f189e378436f8267063900ee01d8c0e80e3190431f8f86807703746148001007601c47c78c6f17ca00045e184c309da188c28a875b0eb21b4c2bc8d4517762e4c0988bae80e3004c01d8c2900022f0c3218641052a110c31e82a308a206c45f281930f7e00f464784fb0972134c78484d519160fcc191403d853a0a8c2e88261128100ee630803b069630f201dcc61007606c422a844316960d04627877901a20eb201dc35718dd00d673b8142805b004c16f81c70442327409c813b054a00ec00e90630409008e14f8291048100860228b591e223bd200fc013014232d200bc3cd1575005623c82b7059e3982009c889002e008417d82ff00261ecc214842d0f521e9c242841701c604bc05d40139112005c0108015004611e44178461003e004c07a8dc91be21d1424483c90069004e4448017004202f405d8012802b222423c8017004220bc17d82ff01ce121420b81131b8e373c3848743002a00f41e481890911005600a8889002e0084417884901d6203200bc889105e0bec0a681a3005a01c40d6801510921e94216807f107a1af400b80bd01ea372200bc071021a005405d8016835f33ec6e58d46835b06b4038802d1112109c2148848835b2224038802d107e10bc43d407191121184038418988c22222038c889105e068c0a681ad079212243a18dcf0f2206244178889034605340d683c909121d0c3c8906b0e961a646e7802d00e2371c204887b0c360612038c02d00e2068a0d6c02d007901c63d985d50f5100b60168709105e066c0d1402d911220bc00f82fb03461e4483585d11b9e01c46e38113083600b4204887e80e301c4417888903461e446e7814d031101c6444801f0f6a00b6038802c83570abc6ef41a3905e222423082b30346021c3db8889105e0bec17c8373079204820d1c851105e1edc44483cd01d9068607a818683370b4480c41978d3203aa0c7c7090fb5063633d8740831719ec21a407f9b9e1e446e3807f1d51062617d8ea90ba2106c0898dc70f5d0616159804a82ff03d40a041779d8a06540d18d648193345c0648193034102f625184b505f202f2011c023085a108443d4167a036386a0a7c2a7029d03266a781971ad501de06480bf00ed057e1678fb2829f00040f3414d88ee11e43db4035806a00f617d82f906e612ac25182fb05f200f41b8413d859e406208ec26b055e40cc5f540ed88c20472013c45f01d90086010801f10ee22440388026823b0acc09041118ce610d2076c2b50241039e24282fb05fe039a075c273050503a61e5848881cf04ac1ad40e3803e1ed206fc221018d034e6f187da819b11c43dc40c78b6a0b1412240c584420b846a840c1857637bc5b540bd87f2171c05dc2f905fe11bc1fa40ab82d6091a045c0ad028901fe089901680e709dc141405b85c23d5202ac1131b8d004e41a801310da10b444c842110fe008444f82d108ee18ec17d8ae5103e005442680550faa09c422d82f905663f1c384870b0f2237c432f8dc907be0f8c37683bf1b05004e17c80131132015e2dd8bd280270bec17c842910fe0434009812b02261ed440f82b31b8e37440084035802a211200bc01f1099005600a834100e602ac01a82f90672005c0458d72802b02ac0398057002e0ce425584a305f60be401a8d830a56149c7a181af0c52367c00a8d5d1b4208cc129805a80e70ce425584a305f60cec1a8834b015601cc03f40ab81b6005a045c4ab0946348a02bc01701b60bec17c8166806b0bec17c80351b360d5c6cc4035868a0d046d2401585f60be469a8014802f0be417d801701160ce425584a3068e) (ReplayFast.packedGroup 6 0xec5a043d990ea10a4443419b910e0bdc17a8f730e16066c443847708c20bdc17a8f730e8a1224364879507121e8a1e0c42d10dd01c623780710c9d0efe07a8f74845308a43cf43bb8bde179402443b981ea094a1bbc2f705ea0dda1dbc2690452039a14dc46f0ca6193c147854f0a9203440c884c901cd09be1598e88847b0f642c541558c7e19bc14d828d02aa116429c8e208437086c137823c8763184c32443af8d76047a1d6c3d11c490e661cc806e86bb0d7438443a78cc601321d2c831085a20921d0c31107a242541d4439f8b2a0bea1cec881084221ba1cdc39b10f210b442e439b88521084434439984ce18521cac829084220921c3c3870cbd0e363398836866b154c39b83f11e190186030833508390e2e0898ffc87133d741c3c3bd1b7d0dde7cf846b1d750dd605d801d06360fd21b8cdf504f2417a1b6c3171ee10a2e1108a3080370c44145858d17ae425429f801b1cd50dae2c6864b0a7e2f5a1b4c2b50fb50d9e7e98147059e20da1b2cdcf0d9a1c243cd87db0c363aa21a0c699033d0cfe07a831d810e04da01dc5030075083e171828f052209a4331820e8333363c66681991ac90bf616f8207053e182a164c2f505ee1ab2153c2df1ec90a2e2368e7b1a8203d43c68f590a310a1623685b3212a0fcc37583d50a9201220c9c1930b9509f61088690839714740b586c3054e18440e585a90091097e16882b508be0ba430d8621192641aa126c42d1221074e14281d30069090e1668e6083f30ac483341e3852e37f20dac2e3042638320d8c4d90a720122021c043067d06b602183408323010c1264187808606b20acc04303f10136021804c82af010c0d8402d808600b200fc043003d004e0218012829b010c0a64131808604c2097c043025d039e02180e681c7010c07140d78086035a068c04301a1055602182fc817b010c05e40bb808602ea04fc043013d0326021875280e3010c03840498086012200ec01d0087010c0c3815702b20554064882b036a0a340c8827b04860b1412f82610c52225c3d882cf03c5097e0c38191105609c440b419182ae061c0c8827c848706d4146882b02ae061c0aa80c90086056413d827704be0a2c40141b5808620ac0ab818702aa03240c884ad094a0564294827d0c5609dc12187fc8087061c0ab8042830f055c0da87cc82af129425b84ad096631ec164882b08ea0acc230831d0fd60b3473081870796055c42b431d859220ac1098187059e1eaa0c3c461056611d40c3836b05d6398407a88570e160f241e68df11086050c0488e25063a218a164c4a506e212b4164852b110a223441587ab059e0da401342c9910a0dc43e6836d0592223441580d908be11d415a815506ce3464141870b0e1e00e46f8870710c60504074848901ea215c1e68bc910850b2625984ad094a12dc63d882b06ea12b41b884a50f9a0d9429482c90a56223415a847508be39841b4c3cb06ee215a164c2c905960da440b437788be0ad41758bf3030e00e42c680f51792218a1bac3710f9a20ac44682b5095a129444982d1110a19e422f818705d60d948338bf301ea00e429583cb0b1a218c5e4885686e308543f5888d10561eac1b7cef71c850db625684a50a5219f41b2429b8536113433741578152055a1b5cdab0fb90da60ac8f1a86cf05543158c98832b14cc6ad8d33032a32e21b2c15501b205da1b1c2bf0e8e15143c5417782ee3b1468f819d1a950d763c88dcf09060d740a3435f9b9e1e447e9835d9b9a2c9a0b7c16f1f4901065ac804107f10d6e238865686af0394029867e800718c4001863686ab134c268864e86a70b4423b901c86a33a7c6e3434f9d3e3ca21a6c2df04263a1a1a5c4850bd619cc171866c868b12141a2434984d607ca00bc3cb002d0d1e14b8efe868b04ac8134157858e055a129c46f04a5003e162800e852b11c482540dd853203720a7c295029d0b4e2a68c1a83ff0b4c0ff42fd8c7a0bf2098c13108690a9e268905481bb0a9c06e4341890a39440e781f8867f12140fc866c867b19cc01f433b9fce1c2219cc2c70aa6353219bc63d20610cce17182aa866302fc0f2432f860a1f6a12ec21b04b90ca62348ece863b3f846e487fd01ea0c720f6c2cf206a2faa0abc15702aa07b2192c2b301fe061a191c2b3030d0c8632a86570c5619ea18fc4791ba9097e12f87f504e21fc218ec15902aa3c3a0f6c55303d90c4e159846902810c3e2cc859109350c3615982cf061700e417541e382aa11ac15982eb03c62fca184c2b31ce9078e2c6870b03c6091a183c70b1f2d09060868240860b1c24181cdcf0f220a8a17fc26b05f70ad460b864881a70ad413c80d30e790be673a814685db117c79542bb85660a82151cdbf1f863d72150c47908c20ba476787090e1e02446e787070292122405683c901c10a760a480ad01c1096623b865e8373117c5f941b5895a12940aa81b9036907263848fb28373404c0e486291a3a04cc0dc41c9a026149468e8191026a04cc0e441b984ca06e440b41c98392189c6b78d091aaa360467a840907f907260aa82470c62055401780030ff20fac69341b9853a07240dc8d04839309640e48d4e853b35b40e48d068087055469380431add0a2e314826085030c7c1fa427d895a12940aa80c91a42353c2958195010e32aa136c26b0505097e13682771011))) (q (q (ReplayFast.packedGroup 6 0x39c0d644019f6e3e847e043fd883210540948cf287e32a7c7f08a2c871b1d143a5869907190fbe3648dcf0e120e321d7ca9f145a382455b40a3875e028c00e43ed9b8a1222199c63f038e0cca1f5c47911c10fa6036820687cf0f9c5148ab30b362a6a1f3cea11456164c51043e585a21d0c751874a87c7163433c8630875f0ebc00e41a5834a06621f0c5b50e6d0f664fc842d14150e0e047844907060eea1e2c51b0a4201221e0c31921150ebe03f8e4e842304ac78a407b842205ac03d434186821e3a1b0c12906c10cde1138336874b2bcc2158ace873b0f4c236868486c3049400e42b78ba2196c104403f858e00fa12bcbf7017908e614b9002806b0acc01a4165817a41f20b1c2b70f223d742778dcf0bb23f3412b81150472058c0b2836082af19cc5fb8157206e039c2f4907c823f047c1cdceab00190e662a8854b00910e562d180ea80631d2c1578030871b0ad47ed87da86ef0ae40a1405d8c62017431b436b8a7e10fa1b3c31b07f10d8616482f285eb37c45ff41c5838a0bd20d2c1a51f910bc62d0877305e10d663208e4a86af0b441678918800b00141ab430f800a0c3a0c4c00503110cfe002868e801b001400642f7800a19fa17ac0050e010bce002873885e3001438142c9800a1a2a156c5611f790a4e1e4801a85130dac324426788ee0f2c1be8d47016a15ac1e2404d858a14fc326804c84b73bdc175423f8e16067a106c2b5015a2d1c0edc7090f0a0ba40cdc62105d9064e1678b031a8d061e5be872f01d105f616e863b1b9e1e4412b8074808305f43a7804082ab0884305413d856a31e434b8010804f120c16e82af05d61c243c8865f1b9e36fc1de802680c3001415c82eb0e1637c42358bf303ea14c47cf8535011a1a3c187404d8492056c7eb403d88d20b74194881b1f5500ee002859500a637d473d878d01ca03ec177811f0a62399c35b400b88da007c18d851880131af43a187850a623ce424440058f5a221c23c846105ee0bd400480050c720b0421d86e50d8a1e346a0878310c900260048639000b00144474009800a221c23c846105ee0bd4372878d001600242c68d41111d002e443847908c20bd417b843b0d8a001407a83771eea04344024009800a002415982c1106500261fc82f505ee221c23084790dca1e3400280090a7e33fc005885b0622017c42583d3084e21f2005c88708c211e4164874501d10026443846108f20bd417b843b0d8a050c048907105921d1424483c90dca1e340028e49001233fc074885a8013221c230847905ea0bdc21d86c502860b243a28489071e208c17a82f7110e118423c843b0d322292002c061000a0f4c23780090016121401d8f7d007a194c2d5804d03b608fc0aa404d809a061c20a403d890a0a34149866f1ef2010a01dc48507a611bc31e864f1c4216f4146829300863ddc33740098336225441682cf00c20014004803d0076373c384900900220d1409e403b910e118401e8061090a0b3c00283d308de371c0898ecb1af617fc0c990090e1637c40a080f507ea00ec09b419387a611bc4438461027a03ac3858df1028203d41fb85c10ffd04f623782310fe500f6339888a8017066c44a400985660ae423782310fed0016002800b00120acc09e400b800a0b3c09e4009800a0184443847908c204f40058087007a12241e48009041a044c2098dc706f2373c31487090326222a106c88708c200140058087041a3dfc0a0420d80120184002813d033637c43858193111617ac44a4193910e183c2168011041a17fc4074009800a04f403083ff110e11e423082f705ea064c35e8df11b9e1bb4385814705d2044c004825a8327221c230814101ea001400580871c9a064a005c00b0336221c427883b0ce610b4423425b827a096c06c8c0884b7221c0d081368327001409e88871b8e373c38488a48017066c443842b085e21bc33988688013066c24c800b0012125430d8255075e177209ec19b110e0e341d2403d8e8a37c43a18dcf110e371c6e48113067d0016443847908c2001417a82f708761a6409e882c800b0bcc62682f1187601844438009000a1254247803d074a083469f825b10d210ac0c9884684b70bcc62682f118760a2414388870012001424a848f085e10b441d880f010e0d840758273168231b438486171db21bcc0ce825a841b066c44383c1113500f61798c4d05e230ec0cd88870012001424a848f0c1e00f4437842b109e064e043836116820e64636403d8c1e0bcc62682f118760ffc0cd849900121254106803d0bd60a342808c8d025e17745f18f570efa2f043708193184d018644382ad072a221c15683e1073a0f642308121110e0e6c1b3867305e230ec1798c4d00c22d04004800506b201bc133876105e631341788c3b092a123c2878c6d09fa0d847574061810e01821f0c39d110e11e423082f705ea10ec34c88a5110e0ab41ca439d910e0ab4159839486cf066c1ce8886855b0ab41ec888a855b221c23c819b08c20bdc17a83e108761b3c36282ad106e22041b38dc9084e044c07a831d109d0ab62d9846f110e1184339833d1ff60a34156814101ea0fe41fb84db088e19b4337853701790f861ec888710ea109c0cd88950b660f74322849905e20024002848f05e619cc19e8ffb18763134644828f051a136c2ce8e570eee061c352866b00de) (ReplayFast.packedGroup 6 0x2ac44181608157085c23482b3160e28145988ff31e5640f42988f9f0b1a14fc1c8809101ea02ac6de81e9147a34dc11a8d86815f02bc4418977140a10cc58240af890611a44418b07140a2c14069813d015e28f45378ae9058605ac1108240806b11a401a4019955200fc00c8179123601ee159897705a236ac4e3821300f629bc13883051f8d01ee03d821301ae063c13b8a3c80f7084c582807b04f6063c53741799106246c0b0ca05001a25da037c2b309990036159848305a218ec1758ff30e121c2c38684c30626373c3c886e3012a02647e981491eba2c9c0728053000a15a42b281f703fa0b24006869d0d0e05f42c082f3043e058413b81a9034e142c0374019807e02140bc8215037a020c48d8a6f090611a4159807b003228f413581f31f22126a03dc48303662c1200cc5b500f604240558019011506f610a82d1138e246c04d848308d2394c35e8dcf1fa6052408980ad1fea00f453741b3872a09cc1564179807e246c0d78a0482af13644e3406d8ce6055a009c2c7038e079c1718179040e15bc2b6806d088a004a0d5c6730451069610b80850349020e10982d7010609f20d2c1cb037905d62f6901f010a08542b382d7036612a415380b702ea007203bc2cf00ed020e05c80b701060072084c213038e0d62045c1030212007201fcaa9007e11a40b68b09123612041948a05011629bc17182130c7e2c1c0d5826f147a0b0c09c84d504e225dc03d81a484df0acc1358e09093609bc574811304a22be20d5c213160a113406984d5058628f2045c91b160e0b8c10982cf0c7e12f451e84bb160a17b40d58fdb0d92022a194c36f160d06ae1718213059e0acc17487091b9e05240568e8682db271c2fe8b06807f00fc55440bf822602b420c86631c5500fe01f8b0880ef0b1c10981c7069a035c05680bf017202dc03b8a430292079419b8dcf003a1c240b681ab12f500fe274891b065219cc01f825715d228f47f086bd1b9e351c50281b51ec229bc8278af88653246c240863d160a135c17181b5089a29bc10981c7059e0b1c15982e90652126c26f870b0122044c57c8df11bf207ac24283e90a9628f40ac8fe11d962ba226bcb0512360b3c1598a051a8e1b246e78df10e12130c189809101ea135c4bb84311f5a28f212bc6730d0216d42a582570c61055e1718157087a3d8c336856d04ad113610981c7144a39e409c835980f611320dac213038e0b8c163834d017e02e403b81eb06b2039c0da44eb81ce3d8a274c9c712360b3c6d542299e4e17b42e78447087a15bc2b68229009216c44a2864e89cf09e442a4431842e05ac21844e39be63562270c9db140e231426fc27304dd054e3ed82e9059a23120a8c15102a601d226cca0503f62aa21e3c40b078d08060df820089af09ec17344d5a00e0da20c7ce2d031d0e562eb86091761075616081d4815f0b0464a8ccf01fa1e146e787911b7e02bc1ca443384f61352011c16b1bda10cc7d0802289ab11a41688329013202540c281f30e12373c3c883959f060e52032c0651d5d13367f082771a750cbe15a826b065d132e528900a8993084c6fc44c7842a1a42261c4691f550e567e98dbf164e039405985d7023d08262eb839480cb01941044337838e0b7c19b42098a020822260c37b09fa0dca25fc0e5031112f6109802c8977165413c8ca6891f1204794445588be40f21fdcef311450ec6237853f0c9a0e4c18083fa856f2df44c5417582ea039a154c3cb08a90a460e684ba848b0a7c1488244809b06fc0264265842a0adc2b341d385a2072415a8eb102fa074c67f40d781ae0aa4016425f856a0b4412f81db0e161e443c383b120d509862478010807737d43c28dcf1fa600ec6df408b84ca0984089808b068d12ee16f8e90897302dc20ac0b9003905be10a80891ff1010e17184851ec615b4021866d0bea15bc0e38213058e0fa41cc816f15550fa616382e30426071c1f48445006614fc3618657040e05e42d680e687d30b8c10981c7082a1b0c0bc83e880130b0422e8008896f406c70343f596b21ccc1fa44b58ad60f345de44b388ea12c639784aa82f7248c3a388b4821f170c087817a834b05ac04f8051034a10ca1b6c46f06d912b623a84aa84df0b5413743a188da0e82255c45d01d1095e339825689530b7c81244a5858638fa1b3c10b06cd104616784108453179c114427d838e09f2251c2df1c89068e26f81a283df0b040f7449b859e3a0a01cc2c1007100b6161802c89330b3416788c8892b0b3416882cf1199124e16682cf118d123e34b8bb6891b0f2c1e68a7c89170f2c547445796fa26aa22ac2d90839114e10b843288a30b347d94197832e1d2a226c09f1bd9112e7ce85b900910bd63c38d9105e9112669b86b103cd110e236831907e9104e2098136887f0de41b984d51d0110de30082648863008c6f641a589b210da0cec635086218da0ccc199034a32e40ce8d5a8557114c155402b80561b2221dc125026d10de39a81e8886705ac7118dec850316dc140443189c20eea0f5c1eb09ba0792155c4511fb20aaa212c6cb1fc1108e2158ad2883f2ab42168a98882f0b0420b441d816a0faa20bc02b0f2908c62378230882b12142a5855100da056472841a185660682208c2d1059623b2207c471002510362c98bf2878711d41be83cb0785101e07a8fc0880b)) (q (ReplayFast.packedGroup 6 0xf211cc5b5058a0d6c2a785490471090e167842113f63a944eb82418342037a11fc2cf1406261c0af80ed047b079c3844239859e3e741dd8633009213f420d8113046b0c246e342338b6a19cc26789ff084227e2115c8cd092a230c45d8fb510a508a60fa8148844f373c02a831c83ef0f3424441c18382117c463847903ee1fb44f482cf056a3a7c6e3814903fa087e0fa821b9be208fa0fec2b5061507de0e088c708f2117c3f489e7059e0ad40cdc1db085a373c6e3814903ea37c4362870b0f1e066c1b441f580a612fc0a041e788f2373c0ebc791070d07060e081cb941610a44ff41c39cbe057a0e0ca0d04620f620ddc0a901c105fe15e817e836f162411541b38a6233fc048836a835b2a0421484271509040e54c8aa102062aba0d3c7871be20b042988f9f0c96024407a853f036d064615b89f4820f0b0c08440ef993e041c077805e83170ecc12c4153879a41da074c47501d22b5a026c6e70099052e1e8801a827b0ac40eb4023842e008a01ac2b308c200d40fa838f1cc104c61598461048504262dd9045210218dc31882251fbd040e23681ee81c712143de85eb01c606ca07ec2d90295035623683748033006455440b185c217b403bc1232019006651e801900a22c1a030ce6b06220dfc1d58fbf0741006600c8215055e38f4175870b1fb601da00cc01901620182060c2df0e4902c600c90290161018681482af05d61c243c88dcf0e1618e40318b0912363fa47e98b271eba014c277806081630abc0584019855e030417580191fe10306167891a8033006415782eb0e12373c2f6891b0902370c0a340198032084c35f8077855e01da00cc6bf00320144060867d01aa355c69940c18d7e246c63182af05ce1c246e780c118c62ba407e848f04a103f648d8af901a3047453740b1a0220baa03bca050206246a037c63d097901460288077003202c406882c70aa639741f080d1058e02a42a984c901fa06bc4f289d1126601bc4fb40fd91ea229c46b890900df0b4403740b181a21cdc2d885a5058e02a42a984c90cb215dc1698049042e414a03bc0510cb203440c5801880a32aa403b80d1058e014400c83e10152154c39b84351cba13242c6867315da247c09e8a4280a301dc00c891b0566034416380a90aa613240588a71140e040c51f80511cf102c615980d1086a19ec16380a90aa613241c28c6303a204c43f389db09c2120413980eb02a6126c384870b0226373c6f88149016204244fb84651f56050407e80051e390426242810882630acc06882c70152154c264813100a239e4081413181a20b1c054855309920642084c1311d9501de0d380d1058e00641f08553086a3974339891f1486120403b8108834f069c15980d1161624740da82cf04b6281a0d3c0191236034421a860f0cf606d450280d1086a183c33d81b50aa602a4159819100a2040c13d897683230acc08182791479063e1e883351c4903e61758465057a1c243858dcf1be236fc7e98fab0282014c04b809301f105f61628efc82f301f46f44163816e3dba0b0c227020a36e2064c12b0756032413140d181a22aa208fc3d3023e12140d684050bea16ac0d9415587a22f5a06ac7971e5e0352044c08907a20382068c91b02aa29bc0688b0902c22b6423889c702c628f40c78ea50a92153c57c817904e609c458289770b6a0eec7ce86330a3a01220bcc16115b2271c23880d102aa29bc5848163147a063c16281e705623f1c3848791164e175c58285b50395058e2658b0504d6097457c84830562220c7e3849b0e121c2c08b879102fa37c43778b27038607047f0816307722ba20aac1e701a22c2448d81551236058456c81e701a22c2451e817904ee09e44bb8b05042a414c0428215037611c430582fd051e15c42a4832082f30b441ae8d5881a3079c4e382b102c22b640688a6f123611c40fb82cb1ab204bc58287090e16373c6f88beb15f206a40d38a3d04362ba2068c91b02c22b640f38481059e04bc58289c7056205e451e827905ca1c243858dcf1be205240a38fe1015a044c57480d103fa01c6038829b0a92153c2d580e7032107f633386651bfd07de1358273147a1ee458241e79236271c50282cd039238dc502404d843201320c7c2c520fe093a0bcc471031e41b40bc84a2831f0b1417185bf031d034617180d1051e083c134817900e10346171829501a20edc72841698ba20842038c169053601c42de856f0321073e3399001067a16cc7fd828f051a395c2a480bd009219ac27c862c83971e446e782a3042a08e46da41bd823a29ca0d9cfb707f906a60d485490a9e10140ac85ad047906a6238906d02d2103c2df856f0359069e24283d3035203d40a08439028e044c0d341a987a611c41fb84430b5610120d3cecb0bea101408fc5bd078103e607c811e831f3914068c471074e073c0684165845e3ba2097c2e30ce640040b2812f051e063c07381cf0091063e33985a51cad0596253856f02c905e62a4854f01a105b62a7840e82c30e1400c4157837e11443748fd682a7040c4fe413d84663f8436589da821328242128aec82073bdc0a940ab86760ba200cc01915b101ee15982cf04b500fe10a8ff480332aa448d803f003202ac0b681c704262c1c03d902314de00f40488ded065e28f2057c10902061292055c03f0cb2006433c8157015e) (ReplayFast.packedGroup 6 0x2afc5328113010e022c09b418782fe027c216842116222bf404d815f14e9026e23082cf056211e404d417f9532118423c8011083e10842158aa1150605a40b6c187151d05a67ce85b5058a05b41ad854907760f14319415f85be3db204fc0110182027c167815f15de10a4570828b035229947788ad482bf118400880c108f210b42108afd03522b6c5be8df10e8a0fb2060c2e30ce616d43dc812f048210f478f866e813f118417184790022107c33985b50f7204bc1208d67087a122c337848901ce1d1426e8df102fe091a008c011116a027c00880c1061a26e2060c0111349027e00889ca80733e742f587bd0ade15b4073844b1f8a18ca008c011124600444858011013e10b42108921018223cc01c83571f65030613e803904ba23da04fc90b022e1084215891304de23fa008c461018200440b48af108420af423c8aaf15fe2c4c167827d14ee0f9404f8488818300440b4815f15320b3c0e48af303a60304532415f884210ac0af822105be09f45508b01059e1c940e4415f807200ac20b85fd02be19e45478a831562294c1e88b271eba36fc7e98255077a36320b4c16915e210842158acd04de2bfa0b4c169059e07246e78dc702260314148819115c22fac53242918bd61ef4137841b0ade346c10cc1a1026d05a654c842108562a0c1378aa08023004410c82910536107c16781c916221e440e98b2702d229d214dc42d1532097c579401180220a461488aef08422bf2148c42d08522b82008c28b0432004453a8109885a2992008c2bd08f208b416a841f0392373c0a38149002206445774011802210b438588610211030611080c084fb17cc108426f9f3a17ac3de8ce501cd09a621084291375099e3c38f21034d098e2c68e54847b25c4216898483032b9c483842108523a94533408b84423e8c045813b052100de123803703023c0411e8632826b115c54a4069826a01a4045424f8c7e0b8c09c82c3042602a412782a50665093e10980a904b20204127801c84bb10447d9425b89820dec29484d309a22f5a12cc1cd016e0e04050808e84af0f44735424f81723bfa0b6c49d093e05b2121c2c5067909063398680832b06647808194847f0af423081408103084c0e382c3010108f6250849d0c1908e62118af6845306bc56f4219961e10b457841a58ad624920bec2b308f20b3422881c90e1600e46e78df10452371a074c45d0551013616182f50e8900d66a3802b858200aa006c0e9009601345508913059a11e40be8ad708ba003401a8afe801b21cc2da82b303f6270412b8b011fe600340a189730122114a0bec17d06de2bfa0bec2cd058a16d423883e1019a0d6c32989c1160206fc15884510c761c2438580750dce08640be416b8796258a026c04b01d201340b581a5059a08d6159832301da0bac07a8017044f089c384422b9b9e015602a8136834b240c166845d079611d4839404d809603a40b5807b02d60134491839d034a242a026c2b3059a0b142da847107c203341ad8653116a24947d98323037e18ec38580f5009a1a1a0b5c8f708f208ac547816b155e38dc004416b951e16d40b58267156108ae47b822b1a8e2abc16084610d9237c43c381030f061922115c0cd043706bc55841a58072390a0cdc7850f1a373c17781471f223e7a0b5c673099d03a6025816b08f20b640d28aa115fa21cc23082b301d2066c57f40e988c22bf4216842f15c22b0c0078efb14d203ac387870701d10696025816b034a01ec10d421f959a3f0456e421b80960b645578aad08be10b454c842f150610040fec48b083906960b5804b00f62ab42168231153105ae489804b02d619f447b82cd1242248c230825f124a34fc473827301d6329c2c1870b0e1e16344858df10e0e0f4c7cf80f500be0626256890282d708c408bc921085a242a08ac3cd11fd04266f881f4813f08f47d9404b8046274a01ec4b116f9008e0e0803d0456086c4f38495004607f416186450cf2012c78389dc8047086c507803d038208ac10d89e700461254322867903fa0ad475882ed08aa163429f86310c6e06942e8802f1d4e2ec41388fcd022a045c3dd86bd0311012e08489f88047086c0e0803d0456279c24a82b50586117c30787a1119a11dc01188c1021a3c942dd904520e23a3c0b59081053e089445d88a1176a0bec0258fbd0a7e14d426287090ac214f43c8804920d613942ec82f080470ad420b8039084210ac835804b118622fc2e883db1dda027c0118f071141086e0e0803d118e279c16782b508f2117c11c830d04361f8474f8dc7043e052210dc03d118e279c10d823513fd086e0e0803d118e279c18682cf08f23a7c6e381490226045408b82510fca086c0c44239859e03140898350846b0b3c119ce9f17d508ae0e0803d118e11e44f382cf04563c9402b8b59010a0d3c7c0422b918e27e44f382cf1312064601c8fb2807b070401e8a0d04ae231c4f382cf0322283c12089dd1d4a27fa0c8c47904ae0f8478382b3141e27cc4ee83e5095500f60e0803d021a3c9402b85bb16b202147c081130456232c4f58dc70d9237c40c88bc9073a27c42138a008457015c7928b59010a3e0408982c5067a08c4007822b13aa0b3c11a422b917a08ac456403d8382231c01e8a0c81370f9424481e71ebd00f64f38233048608fc11c8f07131227cc4ee8a0f0136)))) (q (q (ReplayFast.packedGroup 6 0x56c29f8113028e1b2437381d8807b064c01e8a4c806f08b4008800d084200dc00789b8806f08b4008800d084e012401b80cd01823bec4cb8ea5136100de1168011001a108402489a5006e090c4dc4037809216d41168011001a11cc1ff803709120f240608ac7163e025c1018085044604b4292806706f103061ff817f02d10126116801100920374006404988c208b4008800d0852030401182d900920ffc06380e70c720afc07280ce81cf10a40c98ab281cb1144384815102f9033e0d685fd02962a42063c22d0022003421384290182008c16c8049021a0f7423980c7135e16345e482a9136d031e4e782c100aa3502060c22d0022008c024800d0b823f4429f80c1018e055c0ad8f22818f10a400783ff035a295477d83fb17d5030611680110182003202fc4510dd204f2024c22d002200341ff8907045a0044011800d07fe01240c98a96809308b40088269001900460088049158e3c940b9810d0b7641c4122805f0236025c0b880e5025a03bc10185251b7a391c33c855b017a178c073853c80bf2b1c086800f0462031c04b80e515e90126008804908c2033c0ae805f02e2057c0a98927122a17f4239890504ce1d142138489052624020a9c05f02be012404d41338852245a02fc04900be026c490405f82ba033c2308049002204341e9805f124e17f4482846d1f82075423a81531201017e0678133009219f40b1827511ce033c099867d00220f4c0ae82b30092043416580eb04c22cd4385878702f6017c481417b8b1a170c2d78d41048e24a20b1c2151d2e239a0aec0cf02660044024810d117222dc0b1815f02b9058e23a82b308c2415c457817b1f8e0bec1e9870f0b1a017c38384ab1161033e008800f04623f443a085c1058a11bc0868163019d05ee45b815d885222ca099c04911ed037621489208093004423c80490b762b1c04b8133042a05c4089905101ca03746e38dcf0e86046c09680ef08c2080c2448525079231da08dc5bb021a08c41ce8039040619e46de40dd88c200440248ac701ca025c0b885bb01ba04b4077847904960406245848881cb085408685bb048a02e45b98205052e411206ecac7012e044c23c80dd03ce122206ec39d0915025e0428f8080ab1e143c68dcf05de0952024c011045a0154024809701ba003c07282b307ba0844587842915fd039623082b3059e11e4116810d07ba39542c680e50c92067c0ee878481cb270c21489ce81bb025c1678049045a00441ee80dd056603947d9870b1be2082c53b8b0f09be2bfa072c097045a004406e82b3059e015423c83dd08c2272c12e8dc70292067c1678479045607d40ed87de81bb012402a8011021a11bc16285c10e823f44067c67b05c60fe41fb8b5909b6111c1ea824901ce19c4257855903c6096439f80b902b9025e024801108f2025c0078461019e122413e81ad0792006c24540cf8022015404b800f134a11843a28787155e3c142c68747034e2a3a04bc049002211e41128461012e092c244827d079206b42fe801b152210a45464097802201241128479012e12240d68efb0915025e3a28df10e86373c23c83dd045a0af40a18141012e024c0bd8149028e014c07281010d5e0bdc403811b104d012602a822d002204341ee82310092073415980cf01ba08460cf820b88be0b3c23c81c903bb08ac0ee419f821a1b143c7826305d903761678b0f1b5610bc10f40cf85660b3c230825d1b8e272c23c82cf07ba067c061c7090e1637c4115404987b6043411082df1f4604ac10884371caa04dc2fc85c3019e01f406c80c301ba012400e820b0a76023a0e6c22d002208c423083d308f204341ee89a5155e0afc0e687850f1a373c1778a5305aa09560a3822b9b9e18e40a4815103e9073678287470b1a017c547405580220434042825502c605c41488055059e3ecc115870880ab0b3c12e805482e3085411082d71f4605c400e80b7039a131a148c46108f208941258489079206b409b811304fa0a243c28dcf028e0b54527842914a90a2615f874705122a3a13ecaa508522aca125c7431b9e294c5f58aa0844b269c21489a282c7085408685c10e822c7c1258f23048a19ec14b8225044605cc073820502c6105212ac08500220434118815f026e044c12a82cf1b8e373c0e4825c84df29dc0758b0e84bb373c3848e9f139e03ac4ce4255802208c40f3867d07a611e408684610912269455782bf04aa017c24542558b1a170c2d786490f0a373c0a38fd305aa295c123c48509d5079e23c87431b9e371c0a3817b85aa294a060c4291391027e0bd89028117295c01ecea508422a7a008c03d116a004404f80c1011505fe2108ea5133105a64df8421138900de16784790e861d146e78df1028e372408980f5026e021401b40f9934210844d1408b8022027c045803d134a27344cd82b3059e079a04fc03d139210b44dc403d807a004404f80c1011603e40bf8169030f242c210891282d310440b48dab120505a60b488fe82ff10ac48540f9807a23da04fc03d022d026e2148912807b05fc04f8011030e022c01e8a6501362bca01ec08b08f2108401e809b01f1022e162863d0116037a07cc2cf0562205407c41e79ebe06a623c846107ca122416781e6807b0e945808169007a2b7a0c3c17f0562027c23c8011058a18f40c38aef15e60d9421782091b8e) (q (ReplayFast.packedGroup 6 0x1dc23089a502da11841ee825901422a8407d8a83085e2ab41e684890e8a37c408183b9047d02862148427155a2a0c01b814b155d016e5be8a8e808f09642f6817500b601f418d804706cd024e093813680e323dc005c077018e002c23080711312024c4e680a1055226d2050c46101422704030809f135902862148427139226b40e7814b1395024e0d7898880e301dc063800b001e01c405081930125028605380b1014201840c989fe816310bc0c9846108f2012c50583cd039e12241c68a0c814f109c1ff80a10296064c0e581cf141902860c989ee80e301c404981fb0451024e4f984b316f901c623680710126029c07d831107a202841c083a8814f01c4033842f014d024e4ff8a3b01262c02053c1930096282c4ff8a0f1e0e033c4ee40718852109c033814b0326282c01b8a0c80cf2b3c0d789ee80c3021c1e8831106e618fc1e984851f8203ec1968105009304ec024400b818e002c00a403f8936044c10c403d9b8a03b200ac2cf0469002e063847900ee003c230800b132600544e5814b071a07dc4d64015801e264c12c803f139a046c06789c1133603ec78389ad085e2722005c259018e01dc0808015007e002c0308aff029600f2030c2e308da0f4c242834501c619f4824866d0ada056418c844307e603d42c6823f1cf637c4385826e807b2b0c2308479027a2bfa005c259020210a408e800b02960f440308b0f14ee029c2f6805a80170474213846104b211e4566803d14b60e342f680b10912016c80f83c90216002a01fc461059e073c08f8027010e0c441e884c106e60dec7b58067007e01c457e82791d9e02440d08e2480e310a408e8a74807f073c038803f041e0a542944027807a2bf42178ac2802b0964013812b002a052c07d8afe827b0e340fb412b804e096408082b308da0b3c00a808706220f4401b80fb09820dec33d8afd06aa14a413c8215054100560138259020211b4007801515862b3c1e980cf14b604ac7838161007e19ec06a89570a5e0fd403c8176802b09640808461079a0052096c1a104a5009e12c810108c20b3c21484270236009c043831102960f44030837b161e02442928ecf04ee25fa013cacf004e2b3208dc42907fe0964236811b010e0c441e8803709820dcc1bd8f6b0cf62c441aa8067019e14a401f8a748237109c2148461059e2b3c56580cf0b66296c1b3805b0ba241ac3a88ea717621e541da84031ee504062308479001e070c2448101147603ec1e68a2e820310a42138a45145e052c01b8a4681c70f4c07140fb810e0c441e88fc106e60cb405d40c780ee003c06388d9116a124c46382af08c236ac175832312061c2c07a80df124618e40b28bf281bf037c4898fc104a603e647f80ef885e2482063c077001e236445a80c701cf240c5be8df101cb1d140c440c788c211b40728923029623fc213891307a610bc0ea89210f2a038c06340e581be244c230811f124a03944908279085e07cc20388fe81cb094c78380f50692239a06fc429084e248401b88fe81bb0d14489409f85b202d41e683ea812f351c4f14077812e01dc54c800f11ee289c21289e6812f01dc06e8a9908c2003c04b8df10e8a23dc23c8100812f025c04f40dd80ee2a6403b846111ee11e40078a27083e3f8470486bd1be22abc6e78745025e122455882dd03ad02ce1f78d468127033c31d82b308c20b3c23c84511fe61c2419181431b9e1e440a880fb01ee024c6e381490cba1024059839b1d31033e159826d03521c2203bc077019e037c06e89b881bf01dc06780dd059e2c0c1678dc7022603b419183cd01ea0c7455f40dd859e0c92067c00f1326003c0678a37059e10842168a3b148a064c025834b0322291a067c00f146e0acc230800f0046292203bc00f11b2242c7f0842d085637c438588b500ee01cc45488ff02de2482011c02320cd0336249832301fe242a063c70b04da11d403988a9124a099447340c1812e268404fcfe11319025e5be823f151603fc50f407788a2231a02fc00f11b1016e80f82df00ee0072023c74f008d00f6214803c809311b422c838101a900f62138aca806f16cc043815506220f44260854f0509008e16884770c760acc22d832305d60f7c38486ed0f22062a008c8531541003e230800f045a00440068421121608b4008800d084e00f40118037037e003c0248473021a16ec792907102b6016c16682b108a239840ab805f0e160f2429f80910f0e392404f405b91f623bc1b18bc911e100f61168011001a00dc007804907fe008c0c38f251fa2056c29f815711ed00de45a800f88c200dc1168011001a1084213800f00460b64024847307fe26a401e8ac7012e044c0a386c91b9e1e1c384874308a2122455783c905122a0a01ec05b007a2a6202dc2d920ea2b042288323010e1c2407a8dcf208500f62288df3041500de024803700b6003c11680110092003421384210cf226e42dd8ac71b7a26b201bc00f045a004401182d9009200342398037158e2694159809702260be201bc42107fe03e44de82331331003e230822d002200340118049006e108421380c1007a003c06f80f520de37c43858451153103062da82c5048619cc06687b9048218dc21e8ee10cde0a5c8348fd51c7629fc0fd8ab8807b00dc15e822d002200340118049084206fc16c8473007a3c945638fd1012e) (ReplayFast.packedGroup 6 0x3c0298aad0096003c0038461001602d40138d4701d2416458786c915b60f246f885531fc23c341888aee80a7003c505404b801e248201dc2b90e8a1c443a5400f801e00ec029804b00f6289a04cc0e1015a374a026c42d11a500ee07c800f80760264003800f085a0ae400580df042e013404f8a98809b0b64003808708c202c402681fc813f02d404f40df885a021c01f8a9901be10a407183d100c2006c55240e388f2118408d848b1c3237d206fc00b01be02a40c740df810e00fc0714099800e00ec0438099085a27e401d89e7000e021c00582170162005204cc9e7007f0b3c04c403b800e231c47b842d121611841668fad0e1637c47ba80f50e1e1c1c13c8ecf01220eb40c4400f81be003c0258429020a06bc524400f81be003c01f8ab101be003c214803f0cf6002c0078461007610d4092c48b177a15ac4f3403f857211e4003808704f200fa06fc0df01f32364214800c81bf03e447b80df0976248a06fc0df01f3125447e82db1179037e33d800b086a118406f8475091612243a1879111fa197c2b588bc81bf3eb43878707031100ee0d787e3007627aa04cc2790575015646e825f11bd014e2148104800f001c56580070132014c07c88ff024a2a0c23c846105660b3c566842d01be01546e78d411b8e1884271822a824b23fc54182b900160b8c0e382131f9e027a07cc053000e026447f84790016071c1098461036a004c19c801709121d2c34c827f1ab22a0a04fc479059e139a04cc0071596001c04c8429020a28ba04cc00713de2a0c07c804d85b20ae423c8279016a2152013c2b305b211e46a380b50d923f6c42a4007800e027c2178475004e2ab404c800b08ea084c2308a45161e01340fb409988c204f45874027885e001c01380a50016027c02982e3038e084c230833901323f3c1f540278016027c02981b50cfa34fc01340a585aa0b3c52a400780a6002c04f842f079a11d4109846109121d1400388db00260492003c053013e10bc005847508c20f34244874b0d3223e4109842b04da243447481b5010602941a2867d0a5e001c19380651b65048651380eb142d03be5478a53153208ec23783b12099027e077842f08c2027c50540a5922a0d144864053814a2b3c0528acb0cf60294090800b08c22a0c47f82b304c2097c1688a5b159a01bc0294121814a2b3c0528acb014a384c33d800b024210a40828053885221045418a2f0076014c56684351575048647f80a5814a048209dc47708c2059a052c0a5085e002c23b8461155a248415981f70e860f947168a74826b23dc12f8922825f01bc46c40a5814a04862178b10814b10bc5568461124202941e6812081ef37d45574099879e2b6a029c20908c210a415984770c7609e48058ecf03e6126c42a8709012a026407b80531d3205441cd41218572118409041298016071c80d8e2d051a37045598a7b056606a2092c9271dba236a053c9291dba237a052c0a7009500ce74f829c802718fc10982e3010204e400984b90a7e0d1c0198de6809318fc24283d304a20494094804901a9003e167800e81030294040412b87fe0032091c22d0381047e02589d0822f07440054105845a0032078c0f1036d037e15a81da81bb120c1b240c188c6103201dccef007502de043831101f60dcc10e837a81630f44188825a81173bac20d407781162a9a02fceb70c92166c54c405b945210a45114047953a10b4559401f944210b4514400f85ba0b644f6400b88c2017c00580ad001e11d406e801f09160fac244869b050e0b7416a87430e8a04143968df10182016c4cf899506fa0f0c1a286ad0816268a00fc0b100be003c5138aaf1c122a6406f805f001e289c0588aaf1c122a6403b80dd08ea118400580ad07d6122416a82d90e8a294c4f38787019a02dc05c8df5003e02ec0238aac816301dc06e805f08ea002c056800f134a289c08f83c9079a2a0c04380b1022e2a62058c42d1fc22ab435e812f0161047e15e846107d6122416a82d90e8a294c4f38df10356050c0a08fe1155a024407a8a99075a10bc541411786220dcc1bd80610439039e0258fe113c1037e1e483cd00362a0a03bc0dd00be11d4230800b015a003c4d28a2715620b7403b83eb1ca608fc7f083cd012203d454c83ad1505037647b805f8566002c056831f00be039c45a407380e60a0a066c12302c101ce6f88fdb1fc2243a02fc8b500e6017c06e82b3019a045c0e7811f0e1637c46e480f501bd047e14182eb04f2126208bc2b30926231c4918fb3064606fc31c81b920821c2a06ec461001e12547d983230e161c3c07a8df10e0e3eac04888d901fe04aa039c8b508c2003c46c8135001e047c46c826d00e62484473842901ba045a039c00f11b2118403981358e161c3c6f887071b923eac7f080f5012204ae23a8127091101ce00788d904da01cc47381751151047e230800f11b22494168811f1f661c2c6f88dc91f563f8407a8091024f0f3448583ad11fd01de35e8df100ee41da08fc46103f1046e54982a913d5042e4f5809f150d041609a84b31529040e0d789de820327b404f8a88814f0b6c25a40779b9e1e441c44071895a2342005c00b00e2029c03b89e701c703a45474077814e01c4005807713ce02842308aa1019e018404f8a82819f086c4f340c78e8602c66e78d4713cd029e03884790016))) (q (q (ReplayFast.packedGroup 6 0x23dc005800904260032004c8f7001200c401d800b038e0ce449180a9007a021c1e880e1001e061c46c808107b612e201ec4750016118408a84890e8a370416188d90e961a6403987448077002c0e38339124611840a58115009e00862368259015237c43c38dc10b2e07540f083d7036600845b98e408063002c0048001006200ec0c487451b820b0c4858e0911b100ee01d80e50c8a002c0e38df10f0e37042cb8dc91a82077c0f080f50b1a0fe48388315004214946de86330cf202f4331853c8077039401bc00b1be21e1c2cb801b1b9100c601889230002002c03682b30312242c3a2874b1be21a647f0812f0822239c1748271115202bc46c40318062248c000800b058e397429f846f0b66021c0e3846103121d143a58df10e561a647d58dc9012203d40f283f907ee011418083d7097208141a680e1052e239c1e4904504da0e4c4684031800200c4485842b11fd00c600b800b038e1184491802708ea03d465b4027858e16cc22483f88037350469b8c028013002447b84750016000400681110027231c0988115001e248c46c814b0256061a007c9231c12052c485400d88ea118446382cd12060f2c839400991ee11d400580090152000423082b3092a231c0d2892520ca3ef432f87951be2003c6e488d9001a03d42108126801f118446381a5124a41941e4800f0aee0b4c0548353124609ac13b8339006e154c39b88e711520a7c14c818720a60322007c11520c9002647b8461118e069449290650796240a003c2b30e9600ec34c826d05d209dc4a540018036004c005800f000e0004004838507a2093c0134009802637140098aad01da00c2000c01b0026002c0078213000e021c004838501520f4412c806101c202e40138081000200741ed818115f9009e0138a448013004c018803d0036004c01884790016003c1098a9115662ad400484ad02521d1200fc2cf04ee0aea00dc01b0016003c0e382130672004c01880a508f211846e28489155a00c43a18dcf08f2051c08987451be2001c0438f7f1b91006e005800f038e084c19c8013006211840da82df069a3714056813b20b22ad2009c03108f2002c007821308c2004c00f803f00360b0c127848b09121d146e08aae8037004c021803f0062001c557842d008e0f4400d8a98808f11e4230848b09121d143a587870d3237d40904043807e003c00580130062084c00380010cfa010c1e880610abe0f9c6bf4043944e118423c848b09121d143c380f6807f00c4005800f0426001c04382cf057609cc13d803f008e001c04380310016003c109804a807f001c04380310016003c10982cf057609ec01f801308f2020c000834d041a24f200fc013003e010c558803108c2007c009804314a60b54005800f0426001c04385d717621d4405683c90376122a021c0310016003c1098007010e1184167803f057609cc13d8043008f02bc4a340439432097c50d401f802600c4005800f038e084c003808705be020c000801f008602c4245847908c2122409d8745145a380455b4043875e010c2168a208087118425b8046803f1184167803f057609ec49f825f1279004e018800b001e071c1098461058e0ce400f82e3002606d4026848b00a6284402d82d500d6121402182ab017e0faa029c03108c211e4007800b003e084c0e38339009a122c24487450e561bbc6f881b500260b1c15c842d06ee3dd404880f5054a0794264833302b603c4077404d8016003c00f81b5000e084c0098031010e012e167803f057609cc50b401f8016003c0e382130672007c018847908c2012c24584890e861e445298bb71561012e00380870062002c0078213059e0aec139801f0096042200fc04b009a00c423c800b001e084c0038087010601bc1a680ad003e0acc16782bb029209ec06e823c8097013400582c70062003c003846f031a19ec710854b029a012c5248a270412285a026c00b001e084c0188007010e10b401f8a99000e021c005800f042600c401f81c706720b1c237867b1c42194c2a5858d029a012c15c847908c2122c24487451be21bbc0a1809103ca056c11d8a528097071c109808705be020c1a68e29019610fc1034031924223dc018800b001e084c0258053009a0b0c000805501d61c2c6e0905a80ab10b447140018586071c109802d00020cc41a640538062002c00781c704260ce402981b5002601c40cb88ce80a7012c018800b001e04bc15988e704c20932025c0310016003c0e38213000e012c02a863f05c6014c03d8081027212e4102407b91ba233c0a580eb1cbe01c2029c05500160d14029842911a90156005821308c20154161805300f603ac476825f11d501ee384870b0f2237040538bb711d5014e04080cd09720d32025c0310016003c025801311b1012e33d874111b100c647b846104f210b402580530cfa01ec018890f073e238a030c213010e02a412c80b1016e0222018c04b00a619f403d800701360184018407b9a7e0dc409940538096118409a89248097002c00781c704260ce402581b50063239c0188188809719ec00582c7085a09e415c822d001e071c109800708c2249448582d10e9a09840f9846f1d9e244c47380f51c4202441b680831b51009e56d8b0f00363824577400f804e048c082804b001e001c00580e915b610840548aef021a0eb2013c00f148a) (ReplayFast.packedGroup 6 0x40a42fe891b05660024055400780021e74754865f09de18e423482b3118a24cc3f382770ac63b3c1748ca709360254385830f0232001a006c0010bfa006451c88d713220034810811e802b000423482b300a2021400a801b14862bec48f81ed14e5006e000902908fe005c3ce8ea90ba20f8c0008d4105fe066c4724017800228e446b8ea5142900560008b09000240a400c847f00221e7432f8ea90ac21744153900e801300047ed82770d9224bc1a680ad00110036233863908fa0df467d87950f321e6c35686950d9a0032009c001160a00040058b0706e200460008a3c801f0b3c23582b31ab2030c24d400d88f603f42b580b5078d002e0008050801312045fd40079be20ae47ba8063067d0016020894c800300340058007038e084c0028009000202a419c800f010e0f4407080ad0022093c5578a991c12289a008caaf156236fc0158a9880030034005800704260014004847908c2122c24487450f0e000455782c11b820b0c02f8a26800300040078087001211e42308005091612243a28df1001a002c00381c704260b1c036801107e2020406b8a5300ee01ac7ce83db022612e409b80f5027e02440f584c907060e6419580688023002423c8461000a122c24487430016001c1098302801f00141a1800d8002002c00680110152003a008c00d010e0004005800704260014004847908c2004424584890e8a37c43c38dc10b2e3e7c6a082c301ea16341fc8ff91fb900460028aaf001211e42308005091612243a2872b1be2001c000800b058e01b472e85b30a7e004454a83930602015c1fc83bf14590046000800b058e3974003800908f2118424487430f22373c00681c70426001416e8751027638b47e985d1052e294c0898fed0022106c1958398801b002c0038213000a002423c8461001a004c010874500621222009c00b000e071c109800d06720014557400d8016001c1098005001211e4230848d09121d146f887870026002423c8461000a123424487451be20004005800704262abc10181c708c2009c07a8f75144d001e0068007000a00240008015155e279c01a8a98802b002c08880ce801b002c00380a90002003c0008009000e0014230800d0202012400280a115410036230800b1fee042c23684790cb2040c33c800d14a63a940fb87430e8a373c0f78096801b000c2c68d4106be1e12003c005000e122c002800908f2118424487430e8a373c6f8800c800f001c0028009000211840058015002e046c2458001010e0014004847908c2002c24487430e8a373c6f887871f3e14c46a080f50122163483883f9062e2ac400d8a5300d62fac0898251012d006e06681370126044c00e807f028a02b40474017858e0cf45584015800a002423082dd0249004e2cb801b1f3d00366a380e6800f002423c8461000a12340638488800b002416780010016001c00a80a90222001412780ed00261b246f88dc91d3e03d41e4800d1c4a2bc407f8a4680270b8c0e38213059e11e47e78148801b0f345664005801600040038009002a04441c282cf056611e4230811706460bac384870b1b9e37c46e381491f5600a4046809d0d4e001403186391a8e1fba003c009059e0acc23c800b000e003410981c7007602a419c867901da0f2400980870131004e005821301da0f2400080a90026005c042805d0b1a0d046a04017859e11e401940138016084c0e3833901da000412c80a9056611e400b82c301023c440f281eb0a9a2b041b0819d0776022c00940178016084c0e382b308f2000411c8013010a01f402e8f1703ca0a347a0401387920b3c04c400d8012003416782b306460bac07a8226801b002401e80ec800f0024000800b003e0f4c01f8213038e001c054839d04b20ce433c80fb01da0f24006808500f201f402e80d501763c5c1b080f3051e0792006c25907a6038405c80d5017610ea003c03f003e000400480070792008c33c8013002e36f404285251c2e08dc1bc84130c69001e23c8461091200340034023859e04b4000401f8012008c243800b007602a401f821304b20a9433c80370792007c04380b701c1007e243800b0152084c15280370792000408382590046019400f808501061aa45678ac31d4a296a00fc025001602a415280370792000402e85b700861aa400f8a2e808702a4152846d00f201f405d81831cda07a41cb81a2803f1aa400f8956807f002c01d80a900120b3c0768323007e03d41d6403f801200f61e68066806f002c0548385059e0acc23c8461022e416424480ad0e861d146e78df11b8e3eac6e48113011a03d4014809d026e0c7435386ab00f201f406d8025000a1dac0518e6d092e124403183d70746151c62a40078016071c1098001059e11e42309059091202b43a187451b9e37c46e38fab1b92044c04880f5026e0c74042807900fa080c01b803d011e00740668007148d00f62278441050241c201dc0150011008e000800b058e39742a980148027005c04382cf0016084c15d800102d6007c13883cb14c6035c51a400d801600041638e5d0aa616cc3a187451b9e37c46e38dc9022603d41fc8137063a05e2004c00b0012084c00688f700160004011811108ea004a011c2b3001602a42308475092a41cc4928323004603d40934031879a2a0a007c08707a20c441d08257075613042d381b0801b)) (q (ReplayFast.packedGroup 5 0x8417182cb004e00c400f82bf0032002c1728013002a19f42c1819503323e24087801a801b0084001803103e2007c0038017000a0b2c01981c88007001c00b80050596002c0078003002200340008027056a00841758013800e005c384870b1b9e37c45f58f9f004603d401c400f800a001c00b80150cfa3a5a006c005001a00840018011001e00d40038017003a009c15a86391f3e14c407a80910862007c0df8029016a07fa007c005004e008415a8007002e0b2c17280330e11003600e8007002e38bc0044003800a08b4013800108d6000c01080d31c12005400d82510226001c00b826b004e0ad401640018026000400e800b0cf2009c00282b50042001c00b820908d63ac400a81d319fe003400f853f1f9a00c40a787090055000600080b50041000600081f10026002c33c857708fe08046be8031003d00060f88000800f009c0108005059e003c00884bb000e3c1c00a400f800a009c1108021059e00bc012800f00263f4c59381130ba23cc41468b23060d009601387950f220092017c02f004d003e002802704420a2c0108023059e003c062811317ce00be3648dcf004b2c8c0e482c3003d003e01380210516008c23e8005045a005401283dd001e09ec0048171005d00d635e80339b9e00a2018c2130042009c002802f86de0072006c46b05a20614653870b0b1a1e1c0068636804b0084167800b00360304012402d8902126a015c02b002202bc016800904e2005a015c26d04ee005c04180088053351c00e402780160092000c001201d00660008018804b0004583402380022be2010c0011235007e00089c6803b0004502401b80022ba200bc00114dd00560008b0480270004584400d805e3f947954009800225da003c00100062aa2002c0011551000e0008051160e0004001801315f2246c0008a3d023a29bc002800108fa28f415a80190bda0b84003817512ee09dc24d838b09a9001e0008a3d01662812002c001147a034400089c7147a0ad431c80190bda0b840038009140a05d4002897680130b3c6a381bf2071001e0008006800700040288003001229045868aeb055e3fcc7f040098002000c003ca3d1c122ba2001c00100a22c1c0009029000e004c0288ad90cf211ac0a58ac920ba000a003c0010026014458380012052005400386bf0012290c57d81bd123d002631c8469056611fc2fe80170f3a3b3c0f982e91f7a01646538ea9012a08bc38484ef0ad6150c2a0859100ea05440e24007800240a40038a4315f6247c000897b04ee0df423e863908d20acc174849b0e12100c3764007800240a400c847f001a1e7432f856b0012001c4fe40098002) (ReplayFast.packedGroup 0 0x101b2000a000c005000e005c001800d003a085400482710002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27434 : (runProg 6 (evenMask 217) (s27434,get4 s27434 0) p27434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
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
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4456 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1172 u24 24),Z5575,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2191 44),(R Z6480 u24 24),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3045⟩,⟨⟨(R u72 Z180 72),Z4691,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1439 u12 12),(R Z5711 u96 96),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6696,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3318⟩,⟨⟨(R Z483 u12 12),(R Z5274 u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,(R (R Z5859 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z7320 u24 24) u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨Z932,(R (R Z5414 u56 56) u120 120),Z932,Z932⟩,⟨(R u109 Z1906 109),Z6196,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2908 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z5601 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2243 44),(R Z6524 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u72 Z277 72),(R Z5194 u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1494 93),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z6805 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3355⟩,⟨⟨(R Z537 u12 12),(R (R (R Z5307 u56 56) u79 79) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1762,(R Z5980 u83 83),Z1762,Z1762⟩,⟨Z2668,(R (R Z7501 u24 24) u92 92),Z2668,Z2668⟩,Z3642⟩,⟨⟨Z1004,(R Z5457 u96 96),Z1004,Z1004⟩,⟨Z1966,Z6264,Z1966,Z1966⟩,⟨Z2970,Z7739,Z2970,Z2970⟩,(R Z4197 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4573 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1354 u92 92),(R Z5645 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z382 72),(R Z5228 u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5772,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2525 49),Z6848,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3454⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5353,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u44 Z1823 44),(R Z6027 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2742,Z7541,Z2742,Z2742⟩,Z3756⟩,⟨⟨(R u29 Z1050 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z1996 39),(R Z6399 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2991,Z7846,Z2991,Z2991⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4657 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1408 u83 83) u92 92),Z5671,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6628 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3237⟩,⟨⟨(R u72 Z402 72),(R (R Z5247 u79 79) u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u93 Z1592 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩,⟨⟨Z898,Z5384,Z898,Z898⟩,⟨Z1847,Z6096,Z1847,Z1847⟩,⟨Z2787,(R (R Z7604 u64 64) u83 83),Z2787,Z2787⟩,Z3799⟩,⟨⟨Z1139,(R Z5535 u96 96),Z1139,Z1139⟩,⟨(R u44 Z2150 44),(R (R Z6446 u64 64) u83 83),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3023,Z4373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4470 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1197 u83 83),(R Z5580 u112 112),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u44 Z2199 44),(R Z6487 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3049⟩,⟨⟨(R u72 Z186 72),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1479 29),(R Z5716 u96 96),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6707 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3324⟩,⟨⟨(R u76 Z499 76),(R (R Z5293 u79 79) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1734,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1734,Z1734⟩,⟨Z2642,(R (R Z7342 u24 24) u64 64),Z2642,Z2642⟩,Z3614⟩,⟨⟨Z957,(R (R Z5427 u56 56) u120 120),Z957,Z957⟩,⟨Z1936,Z6214,Z1936,Z1936⟩,⟨(R u113 Z2939 113),(R Z7702 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4531 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1293 93),(R Z5605 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2248 44),(R (R Z6532 u64 64) u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3083⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z6817 u64 64) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u76 Z547 76),(R Z5312 u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1789,(R Z5988 u92 92),Z1789,Z1789⟩,⟨(R Z2676 u120 120),(R Z7512 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3651⟩,⟨⟨(R Z1011 u24 24),(R Z5462 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1972,Z6284,Z1972,Z1972⟩,⟨Z2976,Z7760,Z2976,Z2976⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨Z88,Z4580,Z88,Z88⟩,⟨Z1358,(R (R Z5649 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6592,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5232 u79 79),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1553,(R (R (R Z5779 u56 56) u112 112) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2529 49),(R Z6855 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3462⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5360,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1828,(R Z6052 u83 83),Z1828,Z1828⟩,⟨Z2768,(R Z7545 u64 64),Z2768,Z2768⟩,Z3763⟩,⟨⟨(R u93 Z1076 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,(R (R Z6406 u83 83) u92 92),Z2030,Z2030⟩,Z2995,Z4292⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4663,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1412 u83 83),(R (R Z5694 u56 56) u120 120),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6664,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3258⟩,⟨⟨(R Z429 u13 13),(R Z5255 u79 79),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5843 u56 56) u112 112) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),Z7087,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3531⟩,⟨⟨Z907,Z5389,Z907,Z907⟩,⟨Z1856,(R Z6118 u83 83),Z1856,Z1856⟩,⟨Z2805,(R (R Z7633 u24 24) u92 92),Z2805,Z2805⟩,Z3814⟩,⟨⟨Z1144,(R Z5539 u96 96),Z1144,Z1144⟩,⟨Z2170,(R (R Z6452 u24 24) u92 92),Z2170,Z2170⟩,Z3030,(R (R Z4405 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1228,(R Z5587 u96 96),Z1228,Z1228⟩,⟨Z2232,(R Z6496 u92 92),Z2232,Z2232⟩,Z3054⟩,⟨⟨Z247,(R (R Z4716 u56 56) u120 120),Z247,Z247⟩,⟨(R u93 Z1486 93),(R Z5722 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),(R Z6763 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3328⟩,⟨⟨(R Z510 u78 78),(R Z5297 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1749,(R (R Z5870 u56 56) u120 120),Z1749,Z1749⟩,⟨(R Z2650 u56 56),(R Z7369 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3619⟩,⟨⟨Z989,(R Z5438 u112 112),Z989,Z989⟩,⟨Z1943,Z6228,Z1943,Z1943⟩,⟨Z2953,(R Z7725 u92 92),Z2953,Z2953⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4543 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,Z5614,Z1321,Z1321⟩,⟨(R u44 Z2263 44),Z6550,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u39 Z315 39),(R Z5213 u79 79),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1502 29),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R Z6829 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩,⟨⟨(R u76 Z593 76),Z5333,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1813 u103 103),Z6006,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2680 u120 120),(R Z7519 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3725⟩,⟨⟨Z1034,Z5472,Z1034,Z1034⟩,⟨Z1976,(R Z6350 u83 83),Z1976,Z1976⟩,⟨Z2983,(R Z7775 u64 64),Z2983,Z2983⟩,(R Z4242 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4588,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1368,(R (R Z5658 u96 96) u112 112),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6608,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3206⟩,⟨⟨(R u72 Z391 72),(R Z5238 u79 79),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1557 29),Z5787,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R Z6882 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5373,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1832 44),Z6064,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2778,(R (R Z7572 u24 24) u83 83),Z2778,Z2778⟩,Z3769⟩,⟨⟨Z1095,(R Z5516 u112 112),Z1095,Z1095⟩,⟨(R u72 Z2069 72),(R Z6420 u83 83),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2999,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4676 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1418,(R Z5699 u112 112),Z1418,Z1418⟩,⟨(R u109 Z2363 109),Z6674,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3263⟩,⟨⟨(R u65 Z452 65),(R (R Z5259 u79 79) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5848 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7204 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩,⟨⟨Z923,Z5402,Z923,Z923⟩,⟨(R Z1865 u108 108),Z6148,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7643 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3843⟩,⟨⟨Z1148,Z5549,Z1148,Z1148⟩,⟨Z2182,(R Z6460 u24 24),Z2182,Z2182⟩,Z3034,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4500 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,Z5596,Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R Z6512 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3061⟩,⟨⟨(R u14 Z265 14),Z4724,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2502 49),(R Z6793 u83 83),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3339⟩,⟨⟨Z530,(R Z5302 u79 79),Z530,Z530⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R Z2654 u56 56),(R (R Z7490 u83 83) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3635⟩,⟨⟨Z997,Z5447,Z997,Z997⟩,⟨Z1957,(R Z6248 u24 24),Z1957,Z1957⟩,⟨Z2964,Z7733,Z2964,Z2964⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4556,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1328,(R Z5638 u112 112),Z1328,Z1328⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z332 72),(R Z5220 u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5754,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2521 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5347 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z7530 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3733⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R (R Z5490 u56 56) u120 120),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨(R u39 Z1984 39),Z6371,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2987,Z7810,Z2987,Z2987⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4608 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨(R u109 Z2328 109),Z6616,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6951,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5379,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1836 44),Z6082,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2783 u120 120),(R (R Z7582 u83 83) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3793⟩,⟨⟨(R Z1117 u24 24),Z5526,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2121 109),(R Z6432 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3012,Z4334⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4683,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1426,(R (R Z5704 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u45 Z2386 45),Z6683,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u14 Z466 14),(R (R Z5265 u79 79) u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7271 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3582⟩,⟨⟨Z927,(R Z5409 u112 112),Z927,Z927⟩,⟨(R Z1869 u108 108),(R Z6168 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7659 u24 24) u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3854⟩,⟨⟨Z1165,(R (R Z5568 u56 56) u120 120),Z1165,Z1165⟩,⟨(R Z2186 u108 108),(R Z6472 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3041,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4458,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,Z5576,Z1184,Z1184⟩,⟨(R u44 Z2193 44),(R Z6482 u24 24),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3046⟩,⟨⟨(R u76 Z181 76),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1468 29),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),(R Z6700 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3319⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1729,Z5861,Z1729,Z1729⟩,⟨(R u113 Z2615 113),(R Z7323 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3593⟩,⟨⟨Z933,Z5415,Z933,Z933⟩,⟨(R u109 Z1917 109),Z6200,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2921 113),(R Z7688 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4519 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),(R Z5602 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2244 44),(R Z6528 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z283,(R Z5196 u79 79),Z283,Z283⟩,⟨(R u93 Z1495 93),(R Z5740 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R (R Z6807 u83 83) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1763,(R Z5982 u24 24),Z1763,Z1763⟩,⟨Z2669,(R Z7504 u24 24),Z2669,Z2669⟩,Z3644⟩,⟨⟨Z1005,(R Z5458 u96 96),Z1005,Z1005⟩,⟨Z1967,Z6272,Z1967,Z1967⟩,⟨Z2972,(R Z7740 u64 64),Z2972,Z2972⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4574 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1355 u92 92),(R Z5646 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5229 u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3456⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5354,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1825,(R Z6028 u64 64),Z1825,Z1825⟩,⟨Z2751,Z7542,Z2751,Z2751⟩,Z3758⟩,⟨⟨(R u29 Z1051 29),Z5497,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 Z1999 39),(R Z6400 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2992,(R Z7848 u64 64),Z2992,Z2992⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4658 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1409 u92 92),(R (R Z5676 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2335 45),Z6654,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3242⟩,⟨⟨Z406,(R Z5251 u79 79),Z406,Z406⟩,⟨(R u93 Z1594 93),Z5840,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z7008 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3512⟩,⟨⟨Z900,(R (R Z5386 u56 56) u120 120),Z900,Z900⟩,⟨Z1848,(R Z6098 u64 64),Z1848,Z1848⟩,⟨(R u39 Z2801 39),(R (R Z7611 u64 64) u83 83),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3800⟩,⟨⟨Z1140,(R Z5536 u96 96),Z1140,Z1140⟩,⟨(R u44 Z2151 44),(R (R Z6447 u64 64) u83 83),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3026,(R Z4377 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4474,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1198,(R (R Z5581 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2204,(R Z6488 u24 24),Z2204,Z2204⟩,Z3050⟩,⟨⟨(R u76 Z187 76),(R (R Z4711 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5718 u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2490 49),(R Z6708 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1735,(R Z5867 u112 112),Z1735,Z1735⟩,⟨Z2644,(R (R Z7352 u64 64) u92 92),Z2644,Z2644⟩,Z3615⟩,⟨⟨Z958,Z5429,Z958,Z958⟩,⟨Z1937,Z6216,Z1937,Z1937⟩,⟨Z2942,(R (R Z7704 u64 64) u92 92),Z2942,Z2942⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4538 u56 56) u96 96) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,(R Z5606 u96 96),Z1304,Z1304⟩,⟨(R u44 Z2253 44),Z6536,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3089⟩,⟨⟨(R Z298 u78 78),(R Z5205 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z5744 u96 96) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R Z6818 u24 24) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3378⟩,⟨⟨(R u76 Z548 76),Z5318,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1799,Z5992,Z1799,Z1799⟩,⟨(R Z2677 u120 120),(R Z7513 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3672⟩,⟨⟨Z1027,(R Z5463 u96 96),Z1027,Z1027⟩,⟨Z1973,Z6288,Z1973,Z1973⟩,⟨Z2978,Z7761,Z2978,Z2978⟩,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4583,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1359 u92 92),(R Z5653 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5233 u79 79),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5783 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),(R Z6862 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨(R Z750 u13 13),Z5361,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u44 Z1829 44),(R Z6054 u24 24),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2769,(R Z7556 u64 64),Z2769,Z2769⟩,Z3764⟩,⟨⟨(R u93 Z1077 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2032 39),(R (R Z6408 u83 83) u92 92),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2996,(R (R Z4297 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨Z1414,Z5695,Z1414,Z1414⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6668,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3259⟩,⟨⟨(R u65 Z434 65),(R Z5256 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5845 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3540⟩,⟨⟨Z920,Z5397,Z920,Z920⟩,⟨Z1857,(R Z6122 u24 24),Z1857,Z1857⟩,⟨(R u39 Z2807 39),(R (R Z7637 u24 24) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3816⟩,⟨⟨Z1145,(R Z5540 u96 96),Z1145,Z1145⟩,⟨Z2171,(R Z6454 u24 24),Z2171,Z2171⟩,Z3031,(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4492,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1230 72),Z5588,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2235,(R Z6500 u92 92),Z2235,Z2235⟩,(R u44 Z3055 44)⟩,⟨⟨(R u14 Z255 14),(R (R Z4718 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1487 93),(R Z5723 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),(R Z6766 u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3331⟩,⟨⟨Z512,(R (R (R Z5299 u56 56) u79 79) u120 120),Z512,Z512⟩,⟨Z1751,(R (R Z5871 u56 56) u120 120),Z1751,Z1751⟩,⟨(R Z2651 u56 56),(R Z7376 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3620⟩,⟨⟨Z991,(R (R Z5439 u56 56) u120 120),Z991,Z991⟩,⟨Z1945,(R Z6232 u64 64),Z1945,Z1945⟩,⟨Z2958,(R (R Z7726 u64 64) u92 92),Z2958,Z2958⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4547 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,Z5618,Z1322,Z1322⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6552,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z317,(R Z5216 u79 79),Z317,Z317⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5750 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2517 113),(R Z6830 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5335 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1814 u103 103),Z6008,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,(R (R Z7521 u64 64) u92 92),Z2681,Z2681⟩,Z3726⟩,⟨⟨(R (R Z1036 u83 83) u92 92),Z5474,(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨(R u39 Z1980 39),(R Z6354 u24 24),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2984,(R Z7786 u64 64),Z2984,Z2984⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4593,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1369,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z6610,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3207⟩,⟨⟨(R u72 Z392 72),(R Z5240 u79 79),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1564 29),Z5788,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6911,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5375,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1833 44),Z6068,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2780,(R (R Z7576 u24 24) u83 83),Z2780,Z2780⟩,Z3771⟩,⟨⟨Z1105,(R (R Z5517 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u109 Z2110 109),(R Z6426 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3000,Z4302⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4677 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1420,(R Z5701 u112 112),Z1420,Z1420⟩,⟨(R u45 Z2383 45),Z6676,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3291⟩,⟨⟨Z455,(R (R Z5262 u79 79) u96 96),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5849 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z7207,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3572⟩,⟨⟨Z924,(R (R Z5404 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1866 u108 108),Z6150,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2835 u120 120),(R Z7644 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3847⟩,⟨⟨Z1160,(R (R Z5555 u56 56) u120 120),Z1160,Z1160⟩,⟨(R Z2183 u108 108),(R Z6462 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3035,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),Z5597,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2239 u108 108),(R Z6514 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u14 Z267 14),Z4727,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1491 93),(R Z5735 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z6795 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3341⟩,⟨⟨Z531,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),Z531,Z531⟩,⟨Z1756,Z5968,Z1756,Z1756⟩,⟨Z2662,(R Z7493 u83 83),Z2662,Z2662⟩,Z3637⟩,⟨⟨Z998,(R (R Z5450 u56 56) u120 120),Z998,Z998⟩,⟨Z1961,(R Z6252 u92 92),Z1961,Z1961⟩,⟨Z2965,Z7735,Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1329,(R (R Z5639 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6567 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5223 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1507 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6839,Z2522,Z2522⟩,Z3430⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5348 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1820 44),Z6020,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2719 113),Z7531,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩,⟨⟨(R (R Z1040 u83 83) u92 92),Z5491,(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨(R u39 Z1986 39),Z6372,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2988,(R Z7816 u64 64),Z2988,Z2988⟩,Z4257⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4615,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,(R (R Z5668 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 Z2330 45),Z6620,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5244 u79 79),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5811 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),(R Z6958 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨(R Z2784 u120 120),(R (R (R Z7587 u64 64) u83 83) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3794⟩,⟨⟨Z1133,(R Z5527 u112 112),Z1133,Z1133⟩,⟨(R u109 Z2122 109),(R Z6436 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3018,Z4336⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4684,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1431,Z5705,Z1431,Z1431⟩,⟨(R u45 Z2394 45),Z6684,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u14 Z476 14),(R (R Z5266 u79 79) u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5856 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7285,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3585⟩,⟨⟨Z929,(R Z5411 u112 112),Z929,Z929⟩,⟨(R Z1870 u108 108),(R Z6184 u83 83),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2839 u103 103),(R Z7680 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3855⟩,⟨⟨Z1166,Z5571,Z1166,Z1166⟩,⟨Z2187,(R Z6474 u24 24),Z2187,Z2187⟩,Z3042,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4463,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1195 u83 83),(R (R (R Z5577 u56 56) u112 112) u120 120),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u44 Z2197 44),(R Z6484 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3047⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u29 Z1474 29),(R Z5714 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),Z6704,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨(R u76 Z489 76),(R Z5282 u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1730,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1730,Z1730⟩,⟨(R Z2626 u83 83),(R (R Z7332 u24 24) u92 92),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3596⟩,⟨⟨Z934,Z5416,Z934,Z934⟩,⟨Z1924,Z6204,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z7694 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4527 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1287 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2245 44),(R (R Z6530 u64 64) u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3079⟩,⟨⟨(R u72 Z285 72),(R (R Z5197 u79 79) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1496 93),(R Z5741 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z6809 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1765,(R Z5984 u24 24),Z1765,Z1765⟩,⟨Z2674,(R Z7506 u24 24),Z2674,Z2674⟩,Z3647⟩,⟨⟨Z1009,(R (R (R Z5460 u56 56) u96 96) u120 120),Z1009,Z1009⟩,⟨Z1969,Z6274,Z1969,Z1969⟩,⟨Z2973,Z7742,Z2973,Z2973⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4576 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1356 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3158⟩,⟨⟨(R u72 Z385 72),(R (R Z5230 u79 79) u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1533 93),Z5776,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),Z6853,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3458⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5358 u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u44 Z1826 44),Z6036,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2754,Z7543,Z2754,Z2754⟩,Z3759⟩,⟨⟨Z1065,Z5498,Z1065,Z1065⟩,⟨(R u39 Z2001 39),(R (R Z6402 u24 24) u83 83),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2993,Z4280⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4659 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1410 u83 83) u92 92),(R (R Z5689 u56 56) u120 120),(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6656,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3243⟩,⟨⟨(R u1 Z408 1),(R (R Z5253 u79 79) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5841,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2575,Z7029,Z2575,Z2575⟩,Z3521⟩,⟨⟨Z901,Z5387,Z901,Z901⟩,⟨Z1850,(R Z6100 u64 64),Z1850,Z1850⟩,⟨Z2802,(R (R Z7622 u64 64) u83 83),Z2802,Z2802⟩,Z3811⟩,⟨⟨Z1142,(R (R Z5537 u96 96) u112 112),Z1142,Z1142⟩,⟨(R u44 Z2152 44),(R (R Z6448 u64 64) u83 83),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3028,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4476,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1199 u83 83),(R (R Z5582 u56 56) u120 120),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2209,(R (R Z6490 u24 24) u64 64),Z2209,Z2209⟩,Z3051⟩,⟨⟨(R u1 Z195 1),(R (R Z4714 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),(R Z5719 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),(R Z6711 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3326⟩,⟨⟨(R u76 Z501 76),(R Z5295 u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1736,(R Z5868 u112 112),Z1736,Z1736⟩,⟨Z2648,Z7354,Z2648,Z2648⟩,Z3617⟩,⟨⟨Z959,(R Z5432 u96 96),Z959,Z959⟩,⟨Z1939,Z6220,Z1939,Z1939⟩,⟨Z2946,(R (R Z7711 u64 64) u92 92),Z2946,Z2946⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4539 u56 56) u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R Z5607 u96 96),Z1307,Z1307⟩,⟨(R u44 Z2254 44),Z6540,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z300,(R Z5208 u79 79),Z300,Z300⟩,⟨Z1500,(R (R (R Z5747 u56 56) u96 96) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R Z6819 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3405⟩,⟨⟨(R Z564 u79 79),Z5320,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1800,Z5996,Z1800,Z1800⟩,⟨Z2678,(R Z7514 u92 92),Z2678,Z2678⟩,Z3680⟩,⟨⟨Z1028,(R (R Z5469 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1974,(R Z6290 u64 64),Z1974,Z1974⟩,⟨Z2979,(R Z7767 u64 64),Z2979,Z2979⟩,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4584,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,(R Z5656 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z6599 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3195⟩,⟨⟨(R u72 Z389 72),(R Z5234 u79 79),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u29 Z1555 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),(R Z6873 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5368 u96 96) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,(R Z6056 u24 24),Z1830,Z1830⟩,⟨Z2770,Z7559,Z2770,Z2770⟩,Z3765⟩,⟨⟨(R u93 Z1082 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2035 39),(R Z6412 u83 83),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2997,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4668,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1415,Z5697,Z1415,Z1415⟩,⟨(R u109 Z2360 109),(R Z6671 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3260⟩,⟨⟨(R u65 Z441 65),(R Z5257 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5846 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z7128,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3559⟩,⟨⟨Z921,(R (R Z5399 u56 56) u120 120),Z921,Z921⟩,⟨Z1860,(R Z6124 u24 24),Z1860,Z1860⟩,⟨Z2828,(R (R Z7641 u24 24) u92 92),Z2828,Z2828⟩,Z3823⟩,⟨⟨Z1146,(R Z5541 u96 96),Z1146,Z1146⟩,⟨Z2179,(R Z6456 u24 24),Z2179,Z2179⟩,Z3032,Z4409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4497 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z1233 72),(R Z5593 u112 112),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2236 u108 108),(R Z6504 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3056⟩,⟨⟨(R u14 Z256 14),(R (R Z4719 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1488 93),(R Z5724 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),Z6770,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3335⟩,⟨⟨Z524,(R Z5300 u79 79),Z524,Z524⟩,⟨Z1752,Z5956,Z1752,Z1752⟩,⟨Z2652,Z7390,Z2652,Z2652⟩,Z3632⟩,⟨⟨Z992,(R Z5443 u96 96),Z992,Z992⟩,⟨Z1951,(R Z6244 u83 83),Z1951,Z1951⟩,⟨Z2959,(R (R Z7729 u64 64) u92 92),Z2959,Z2959⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4548 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1323,(R (R Z5621 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6556,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1504 29),(R Z5751 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R Z6833 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5342,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z7522,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3729⟩,⟨⟨(R (R Z1037 u83 83) u92 92),(R (R Z5477 u56 56) u120 120),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨(R u39 Z1981 39),(R Z6358 u92 92),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2985,Z7789,Z2985,Z2985⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1370,(R Z5660 u96 96),Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6611,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3208⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5241 u79 79),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R Z6931 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5376,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨(R Z2781 u120 120),(R (R (R Z7577 u24 24) u64 64) u83 83),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3773⟩,⟨⟨Z1114,(R Z5521 u96 96),Z1114,Z1114⟩,⟨(R u109 Z2115 109),(R Z6428 u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3005,Z4308⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4679 u56 56) u120 120),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1422,(R (R Z5702 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6680,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z459,(R (R (R Z5263 u79 79) u96 96) u112 112),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5851,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3575⟩,⟨⟨Z925,Z5405,Z925,Z925⟩,⟨Z1867,Z6152,Z1867,Z1867⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7651 u24 24) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3848⟩,⟨⟨Z1161,Z5557,Z1161,Z1161⟩,⟨(R Z2184 u108 108),(R Z6464 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3037,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4504,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1266 29),(R Z5598 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2240 u108 108),(R Z6516 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z270 u8 8),Z4728,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1492 93),(R Z5736 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z6798,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3351⟩,⟨⟨(R Z533 u12 12),(R (R Z5304 u79 79) u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨Z2663,(R Z7495 u83 83),Z2663,Z2663⟩,Z3639⟩,⟨⟨Z999,Z5452,Z999,Z999⟩,⟨Z1962,Z6256,Z1962,Z1962⟩,⟨Z2967,Z7737,Z2967,Z2967⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2313 109),(R Z6568 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z380 72),(R (R Z5224 u79 79) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5768,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),Z6840,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3451⟩,⟨⟨(R u14 Z688 14),Z5350,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1821,Z6024,Z1821,Z1821⟩,⟨Z2731,(R Z7538 u64 64),Z2731,Z2731⟩,Z3739⟩,⟨⟨(R Z1041 u92 92),Z5492,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u39 Z1987 39),Z6382,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2989,Z7835,Z2989,Z2989⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1383,Z5669,Z1383,Z1383⟩,⟨(R u45 Z2331 45),Z6624,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z398 72),(R Z5245 u79 79),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u29 Z1569 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),(R (R Z6970 u64 64) u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3503⟩,⟨⟨Z894,Z5381,Z894,Z894⟩,⟨(R u44 Z1838 44),Z6088,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2785,(R Z7588 u83 83),Z2785,Z2785⟩,Z3795⟩,⟨⟨Z1134,(R (R Z5528 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2136,(R Z6440 u83 83),Z2136,Z2136⟩,Z3020,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4687,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1437 u12 12),(R Z5708 u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2395 45),(R Z6688 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u14 Z477 14),(R (R Z5267 u79 79) u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5857 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7291 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3586⟩,⟨⟨Z930,(R (R Z5412 u56 56) u120 120),Z930,Z930⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6186 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2893,(R (R Z7684 u24 24) u64 64),Z2893,Z2893⟩,Z3857⟩,⟨⟨Z1167,(R Z5572 u112 112),Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R Z6476 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3043,(R (R Z4454 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4469 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1196 u83 83),(R Z5578 u112 112),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u44 Z2198 44),(R Z6486 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3048⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u29 Z1476 29),(R Z5715 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6706 u64 64),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3323⟩,⟨⟨Z495,(R Z5292 u79 79),Z495,Z495⟩,⟨Z1733,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1733,Z1733⟩,⟨Z2628,(R Z7341 u24 24),Z2628,Z2628⟩,Z3613⟩,⟨⟨Z941,Z5425,Z941,Z941⟩,⟨Z1928,Z6212,Z1928,Z1928⟩,⟨(R u113 Z2933 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4529 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2247 44),(R (R Z6531 u64 64) u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3080⟩,⟨⟨(R u72 Z286 72),(R (R Z5203 u79 79) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1497 93),(R Z5742 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z6812 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨(R u76 Z546 76),(R Z5310 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u39 Z1770 39),(R Z5986 u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2675 u120 120),(R (R Z7511 u24 24) u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3649⟩,⟨⟨(R Z1010 u24 24),(R Z5461 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1971,Z6280,Z1971,Z1971⟩,⟨Z2975,(R Z7747 u64 64),Z2975,Z2975⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨Z87,Z4579,Z87,Z87⟩,⟨(R Z1357 u92 92),(R (R Z5648 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3175⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1535 93),Z5777,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z6854,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5359 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u44 Z1827 44),Z6046,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2757 u56 56),Z7544,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3762⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2003 39),(R (R Z6404 u24 24) u83 83),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2994,Z4288⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4660 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1411 u83 83) u92 92),Z5690,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u45 Z2337 45),Z6660,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3245⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5842,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7035 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3528⟩,⟨⟨Z906,Z5388,Z906,Z906⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨(R u39 Z2803 39),(R Z7625 u83 83),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3813⟩,⟨⟨Z1143,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1143,Z1143⟩,⟨Z2156,(R (R Z6450 u24 24) u92 92),Z2156,Z2156⟩,Z3029,(R Z4401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4487,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1200 u83 83),(R (R Z5583 u56 56) u120 120),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2229,(R (R Z6492 u24 24) u64 64),Z2229,Z2229⟩,Z3052⟩,⟨⟨Z244,(R (R Z4715 u56 56) u120 120),Z244,Z244⟩,⟨(R u93 Z1485 93),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R Z6712 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3327⟩,⟨⟨Z505,(R Z5296 u79 79),Z505,Z505⟩,⟨Z1737,(R (R Z5869 u56 56) u120 120),Z1737,Z1737⟩,⟨(R Z2649 u56 56),(R Z7361 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3618⟩,⟨⟨Z960,Z5434,Z960,Z960⟩,⟨Z1940,Z6224,Z1940,Z1940⟩,⟨Z2952,(R (R Z7722 u64 64) u92 92),Z2952,Z2952⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1317,(R (R Z5613 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u44 Z2259 44),Z6548,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R Z3100 u92 92)⟩,⟨⟨Z314,(R Z5210 u79 79),Z314,Z314⟩,⟨(R u29 Z1501 29),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5322 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1812 u103 103),Z6000,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2679 u120 120),(R Z7516 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3684⟩,⟨⟨Z1031,Z5470,Z1031,Z1031⟩,⟨Z1975,(R Z6292 u64 64),Z1975,Z1975⟩,⟨Z2982,Z7770,Z2982,Z2982⟩,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4587,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,(R Z5657 u96 96),Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3205⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5235 u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6876,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,(R Z6060 u92 92),Z1831,Z1831⟩,⟨Z2777,(R (R (R Z7567 u24 24) u83 83) u92 92),Z2777,Z2777⟩,Z3767⟩,⟨⟨(R u93 Z1083 93),Z5506,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,(R Z6416 u83 83),Z2041,Z2041⟩,Z2998,(R (R Z4299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4671,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1417,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2361 109),(R Z6672 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3261⟩,⟨⟨(R u65 Z447 65),(R (R Z5258 u79 79) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5847 u56 56) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),Z7165,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3564⟩,⟨⟨Z922,Z5401,Z922,Z922⟩,⟨Z1863,Z6132,Z1863,Z1863⟩,⟨Z2831,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2831,Z2831⟩,Z3830⟩,⟨⟨Z1147,(R (R Z5547 u56 56) u120 120),Z1147,Z1147⟩,⟨Z2180,(R Z6458 u24 24),Z2180,Z2180⟩,Z3033,Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4498 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z1239 72),(R (R Z5594 u56 56) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2237 u108 108),(R Z6510 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u14 Z264 14),Z4722,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1489 93),(R Z5732 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2501 49),(R Z6778 u64 64),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3337⟩,⟨⟨Z529,(R Z5301 u79 79),Z529,Z529⟩,⟨Z1753,Z5960,Z1753,Z1753⟩,⟨(R Z2653 u56 56),(R (R Z7489 u24 24) u83 83),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3633⟩,⟨⟨Z993,Z5444,Z993,Z993⟩,⟨Z1956,(R Z6246 u24 24),Z1956,Z1956⟩,⟨Z2962,(R (R Z7731 u64 64) u92 92),Z2962,Z2962⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4551 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R (R Z5634 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6560,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u72 Z329 72),(R Z5219 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1505 29),(R Z5752 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z6836 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3424⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5345,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1817 u103 103),Z6012,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),Z7523,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3732⟩,⟨⟨(R Z1038 u83 83),Z5478,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u39 Z1983 39),Z6370,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2986,(R Z7795 u64 64),Z2986,Z2986⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4606 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,(R Z5662 u96 96),Z1376,Z1376⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩,⟨⟨(R u72 Z395 72),(R (R Z5242 u79 79) u112 112),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1566 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),(R Z6948 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5378 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1835 44),Z6080,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2782 u120 120),(R (R Z7578 u83 83) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3774⟩,⟨⟨(R Z1116 u24 24),Z5525,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2116 109),(R Z6430 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3006,Z4314⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4680 u56 56) u120 120),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1424,(R (R Z5703 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2385 45),Z6682,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u14 Z465 14),(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5852,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7247 u64 64) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3581⟩,⟨⟨Z926,(R (R (R Z5408 u56 56) u112 112) u120 120),Z926,Z926⟩,⟨(R Z1868 u108 108),Z6160,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7652 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3849⟩,⟨⟨Z1164,(R Z5567 u112 112),Z1164,Z1164⟩,⟨(R Z2185 u108 108),(R Z6470 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3038,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4508,Z35,Z35⟩,⟨Z1278,(R Z5599 u96 96),Z1278,Z1278⟩,⟨Z2241,(R Z6520 u92 92),Z2241,Z2241⟩,Z3067⟩,⟨⟨(R u72 Z276 72),Z4732,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1493 93),(R Z5737 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩,⟨⟨(R Z536 u12 12),(R (R Z5306 u79 79) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1761,(R Z5978 u83 83),Z1761,Z1761⟩,⟨Z2664,(R (R Z7500 u64 64) u83 83),Z2664,Z2664⟩,Z3641⟩,⟨⟨Z1003,(R Z5455 u96 96),Z1003,Z1003⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨Z2969,Z7738,Z2969,Z2969⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R Z5644 u112 112),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z6572,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5225 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z6847 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5351,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1822,(R Z6026 u64 64),Z1822,Z1822⟩,⟨Z2734,Z7540,Z2734,Z2734⟩,Z3741⟩,⟨⟨(R u29 Z1044 29),Z5493,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1989 39),(R Z6398 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2990,Z7844,Z2990,Z2990⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5670,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u45 Z2332 45),(R Z6626 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z5246 u79 79),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3505⟩,⟨⟨Z897,Z5383,Z897,Z897⟩,⟨Z1845,Z6092,Z1845,Z1845⟩,⟨(R Z2786 u120 120),(R (R Z7596 u64 64) u83 83),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3797⟩,⟨⟨Z1138,(R Z5532 u96 96),Z1138,Z1138⟩,⟨(R u44 Z2140 44),(R Z6444 u83 83),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3022,Z4357⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4688,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1438 u12 12),(R Z5710 u96 96),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6692,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3317⟩,⟨⟨(R u14 Z478 14),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5858 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z7312,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨Z931,(R (R Z5413 u56 56) u120 120),Z931,Z931⟩,⟨(R u109 Z1905 109),(R Z6192 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩,⟨⟨(R Z1169 u24 24),(R (R Z5573 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R Z6478 u24 24),Z2189,Z2189⟩,Z3044,(R (R Z4455 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27434 ok27434)
