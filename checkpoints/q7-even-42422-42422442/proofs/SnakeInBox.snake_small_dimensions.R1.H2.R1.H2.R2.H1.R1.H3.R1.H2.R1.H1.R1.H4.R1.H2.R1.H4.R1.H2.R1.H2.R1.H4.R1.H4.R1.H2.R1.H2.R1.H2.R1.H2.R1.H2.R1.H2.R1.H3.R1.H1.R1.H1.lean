import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 108863999754296) (lf 57349)) (node (lf 972878684850667656) (lf 900819991971561526) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 855787295240175770) (lf 7084324430306089467934) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810589) (lf 1071941933532561430) (lf 1810589) (lf 1810589))) (node (node (lf 1122313) (lf 3195245) (lf 1062939679261229092) (lf 1122313)) (node (lf 100617059377319) (lf 963853892805378072) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 13423149128) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1071975468972752984) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 810731500307120152) (lf 7969930297422576746566) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 963880281084444744) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 7379562419573154644020) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990771) (lf 7674737322161552801800) (lf 1990771) (lf 1990771))) (node (node (lf 10268876933) (lf 98967322124340) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 9298122867041077215256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181819070) (lf 8781587005880947834894) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1335431) (lf 3350935) (lf 114362497499206) (lf 1335431)) (node (lf 846763051944411276) (lf 12885450816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 98966650126366) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 747687708499165220) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 92919001325701) (lf 3375485) (lf 1153055656032239652) (lf 92919001325701)) (node (lf 101716168335497) (lf 810734804009386014) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 7527091331768779194412) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 8781289765007005958152) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 1134996726496591896) (lf 1153040265822011472) (lf 10671497359)) (node (lf 167130062766124) (lf 6420178589958019465240) (lf 167130062766124) (lf 167130062766124)) (node (lf 16040730767) (lf 7379562420672666271798) (lf 16040730767) (lf 16040730767)) (node (lf 16443662517) (lf 8781623031379431981064) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301523) (lf 810742501865848876) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 11275567132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972895731106496662) (lf 698136016963354636) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 8707800032884510294036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 130856380121176) (lf 2483200005)) (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 7896125284738862252062) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 94567664025635) (lf 8781713119864653971494) (lf 11476770955)) (node (lf 11745468587) (lf 138549740568700) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 138550008840236) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 9127362568) (lf 15906726059) (lf 15906726059))) (node (node (lf 114358941237388) (lf 963877533110681628) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864371) (lf 7527046284777389129752) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432081) (lf 7527172407557188288576) (lf 14027432081) (lf 14027432081)) (node (lf 7986913385) (lf 7674674273965792755724) (lf 7986913385) (lf 7986913385))) (node (node (lf 6715326495144419672198) (lf 1135001675037114412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 9297942725255005323292) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384969) (lf 140747891376140) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 8560027923010472411158) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 125906229469349) (lf 15033172035) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 1135001675372658732) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 135250333057092) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 123154966773827) (lf 936857579513495620) (lf 112710479093899)) (node (lf 130303739125901) (lf 1135002773273673774) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258696) (lf 109962840309806) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135037413930598572) (lf 7305658325498614562824) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29139004497941) (lf 900809546275553310) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 7896026202248525037592) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352149) (lf 117661166649416) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050675216444) (lf 6789140487533087719438) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10330573028832560988180) (lf 1135014320159031342) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1007677) (lf 7527172387765978988572) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 127554355527716) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 129754720993336) (lf 90119)) (node (lf 253979) (lf 12214255651) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 6715398556030482104350) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 12349038648) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205143286557491204) (lf 3244399) (lf 7969885242734605287460) (lf 9740205143286557491204)) (node (lf 127005875314855) (lf 92369446895644) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 16912810108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 1071986464089030764) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 864774695835664408) (lf 9002947965552190685254) (lf 25840603750407)) (node (lf 61026049777679) (lf 1135019265948090444) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 105565196386356) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 8781541966586139164680) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 109962438402120) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669491) (lf 6420178592157042720796) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511405016791359471638) (lf 891797947497889800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248821441) (lf 90169885884436) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3506497) (lf 134153707094086) (lf 1597579)) (node (lf 8117414155484147122316) (lf 1135012667535679552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 8264961087021922041886) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214430691536) (lf 972867689868099620) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110511187435657) (lf 3473789) (lf 891803990382641190) (lf 110511187435657)) (node (lf 128105521160357) (lf 918821195066474526) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 7527136367765052981292) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 6124985639985762959368) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 92369916755996) (lf 9076870059731589120088) (lf 11745222795)) (node (lf 3691421747) (lf 7895918115857467949080) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 105565330604086) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 9003083039456151584776) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985504407) (lf 900827139401121836) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 7084324429206577840156) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 738675560435449868) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 101165136543766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 130857453863016) (lf 10000343173)) (node (lf 1368227) (lf 1135019267223158860) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 117658348077086) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 101165472186424) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 107214061830190) (lf 1044936275599589432) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 864785696119324716) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 7084369475098456277038) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 13087506460) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 6715398552731947221016) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 7896125303430559924288) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986815033) (lf 7305586271203111387150) (lf 7986815033) (lf 7986815033))) (node (node (lf 7896026205551489900678) (lf 878307492130979886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107875993) (lf 9297969746852769595420) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 747682759824424974) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 828744799372115990) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 8560036937906308562980) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 16912449603) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 963865989043896366) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1044943975603830854) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 1597584) (lf 140750776483908) (lf 112709673787525)) (node (lf 130304812884109) (lf 12080775220) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 112161863598126) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 963857187447791646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 7379562404179991855128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449493) (lf 117661435084876) (lf 16443449493) (lf 16443449493)) (node (lf 141304224653533) (lf 8781388847497343172622) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715094462613) (lf 864790088998453300) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 9298077833243826683932) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 936833944576983060) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 135250937036836) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 13959299140) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 1135007169977540662) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 8264925058224903012382) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 13959913552) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 92918464454791) (lf 3277173) (lf 9076689887159191650340) (lf 92918464454791)) (node (lf 6715398561535624495238) (lf 864776900026302492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 6715425585324827770924) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 8707493781512778776584) (lf 16040927463) (lf 16040927463))) (node (node (lf 1215997190170861574) (lf 963853888912908312) (lf 9076770970644182138950) (lf 1215997190170861574)) (node (lf 131404458746023) (lf 16912613500) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 7896125296833490157620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019665060905138) (lf 7969930263337716285448) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 30238650343447) (lf 117660831776854) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8264852999531353325596) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1044920334828765192) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3195205) (lf 127557308317776) (lf 1089541)) (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 7896071241543333707806) (lf 4362592311) (lf 4362592311)) (node (lf 140752589619408) (lf 1098968479434702884) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7379382255801213173892) (lf 98966985793588) (lf 7969885243834116915238) (lf 7379382255801213173892)) (node (lf 1044936279962468516) (lf 95668787085358) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 7896107278036934131756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 8781316786604770230280) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6420178585566483398790) (lf 810737553593761820) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 783718704340123672) (lf 12282405043) (lf 12282405043)) (node (lf 130855843971214) (lf 109963377180726) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986798647) (lf 9395798028) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 94568469331996) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401673) (lf 891797947766325260) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 129752439291926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 134156257230956) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 14362001443) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 783720904437121068) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 140749837656120) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888517) (lf 105562780491840) (lf 7674737348549831868472) (lf 24740957888517)) (node (lf 59926403964941) (lf 1135001673762045996) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 100067235512366) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 17180983304) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 95667712540696) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 8265105220901695832128) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852466233) (lf 108861181181966) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346069) (lf 918829992434565166) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288604825) (lf 100066027552796) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905540248) (lf 936833944174329870) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3424537) (lf 936831191234412566) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 1153012775078117412) (lf 13355786375)) (node (lf 1368103) (lf 92369178460184) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 918833291304992820) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 140750777180230) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 878287699444989976) (lf 1071971067906097220) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 918834389206007862) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 9298122879135705120814) (lf 59928551710733) (lf 59928551710733)) (node (lf 201218077802542) (lf 7674674271766769500168) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 10268876947) (lf 10603749406) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 105563317338136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854691476) (lf 123159664394326) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1153060609204125884) (lf 7674593210272011567118) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 101715094446217) (lf 1008905279020490804) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 138548935098396) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 10403102742) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 114360350015526) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 15972810820) (lf 1335429)) (node (lf 10478164998020038606868) (lf 963875879145463872) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7379508364282998194206) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 15973179502) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3424633) (lf 8781623046772594769956) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 1134992877669023772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 7896017206044386557996) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 6124958618387998687240) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 10200834072) (lf 1153056757825585222) (lf 87420906365063)) (node (lf 1071952929991475342) (lf 7526974227183351070744) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040730827) (lf 117659824472116) (lf 16040730827) (lf 16040730827)) (node (lf 8389566517) (lf 9002947931467330224136) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836371475) (lf 138549740724348) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 819747501627588636) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1098963530357309448) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 17181081620) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 135253889826896) (lf 4630585349)) (node (lf 104464276209814) (lf 963882476215304259) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228309023) (lf 7527172388865490616350) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 891803996086911014) (lf 843843) (lf 843843))) (node (node (lf 7379454317793767399556) (lf 86871082819614) (lf 1153035864956862502) (lf 7379454317793767399556)) (node (lf 1400875) (lf 112161461502028) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 9298077842039919706156) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 8781325793804024987656) (lf 1925227) (lf 1925227))) (node (node (lf 114908697043081) (lf 864776894858919964) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953267) (lf 918826693161484312) (lf 16308953267) (lf 16308953267)) (node (lf 184723389907016) (lf 8265105215404137693238) (lf 184723389907016) (lf 184723389907016)) (node (lf 16577781975) (lf 129751768203276) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488007) (lf 11544059948) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 7527055294175667142684) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 1062934733606715404) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 17181818990) (lf 1543577607)) (node (lf 99517413531813) (lf 1135024762163740739) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 900814494748966956) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 127553751547972) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 112159850332195) (lf 9076734934150581715000) (lf 86321394720907)) (node (lf 59926403915789) (lf 900815592649981998) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 7896071250339426730030) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 8781388844198808289288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 810737553727979550) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 8264952076524132401176) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728659) (lf 138551351017536) (lf 1728659) (lf 1728659)) (node (lf 1693417238545760312) (lf 130851414065166) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759285257) (lf 11678277678) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845361676440) (lf 7896071240443822080028) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810643) (lf 1071941932995690510) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 11006410788) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 819738704729260056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953832472922519257092) (lf 12215189558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547813) (lf 1071971070926241872) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 774708756306296856) (lf 1062968266563715140) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 918839886764146752) (lf 3154468903) (lf 3154468903)) (node (lf 59928551661581) (lf 7379517383576880857140) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958119) (lf 1044909887320522760) (lf 1958119) (lf 1958119))) (node (node (lf 86321931657349) (lf 1135014319085289502) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 112160387203096) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 17249001663) (lf 7969885230639977381902) (lf 17249001663) (lf 17249001663))) (node (node (lf 828746454143238280) (lf 1135006073083625524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 918826693564137502) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 891797948437413910) (lf 16980386013) (lf 16980386013)) (node (lf 3227943) (lf 130853024677926) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 114361557975096) (lf 90117)) (node (lf 972878684850651272) (lf 900827140072210486) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 7895981169550786134046) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 11007123492) (lf 16980353229) (lf 16980353229))) (node (node (lf 1188963496369373188) (lf 3244397) (lf 1098968476817063972) (lf 1188963496369373188)) (node (lf 96218610196615) (lf 10201727000) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504451858498) (lf 13691584588) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 1062977065811017832) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582788) (lf 878300893584719896) (lf 8560226107782356140102) (lf 7527046286980976582788)) (node (lf 7449600047) (lf 13422952520) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 7527136372163099492404) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 7969885227341442498568) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147957909) (lf 98967321337908) (lf 12147957909) (lf 12147957909)) (node (lf 93696104703966975552176150) (lf 123155503644696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 747682759421771784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730430) (lf 1153035863346249742) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1597575) (lf 3375425) (lf 118760544075846) (lf 1597575)) (node (lf 990878240020267148) (lf 13087801408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 9297969747952281223198) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 828752501791981604) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370117) (lf 3391869) (lf 828753595465138214) (lf 110511187370117)) (node (lf 128105521160359) (lf 819742003264143390) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 100067101294636) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9002650693891923230728) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 1134990677303123992) (lf 9003074071839315427408) (lf 11745239183)) (node (lf 20401471532) (lf 6715326495137909162008) (lf 20401471532) (lf 20401471532)) (node (lf 16040681671) (lf 7527136373262611120182) (lf 16040681671) (lf 16040681671)) (node (lf 16980549861) (lf 1153040260990173192) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 6420241642551826022428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270019068054) (lf 698139315498287116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3449251) (lf 1153051256911921172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 135254426697816) (lf 4630683653)) (node (lf 352291) (lf 13691543628) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 112160789856286) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1071947981182058534) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 94568939913260) (lf 891813885987291192) (lf 13624254603)) (node (lf 11611234443) (lf 783720902826508332) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 7084360467899201519662) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 108860778528776) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237384) (lf 1008892084880957468) (lf 114358941237384) (lf 114358941237384)) (node (lf 29140480991253) (lf 94568200896536) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 7896107289032050409536) (lf 15101206729) (lf 15101206729)) (node (lf 7986913369) (lf 8707691942095406694412) (lf 7986913369) (lf 7986913369))) (node (node (lf 7895918115861830975622) (lf 1135014320024813612) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 7084360458003596869660) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 698140415144149006) (lf 14564384921) (lf 14564384921)) (node (lf 3195157) (lf 8781388851895389683734) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 747687702660694052) (lf 4764852231)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 819750800967778350) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258149) (lf 17181139012) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 123158389719136) (lf 1044943972181000260) (lf 112711552835723)) (node (lf 103915460010125) (lf 864790094165835828) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874766045320) (lf 9298059828740921819182) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1067481769849749676) (lf 7674593206973476683784) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004465157) (lf 900827138461597726) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460773) (lf 8264961083723387158552) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443400341) (lf 9298122893429356281928) (lf 16443400341) (lf 16443400341)) (node (lf 14020088513050138345532) (lf 738668408778031118) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10330573028832560988168) (lf 819754099167117364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516147) (lf 109961632350236) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 828747553519894548) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 129753378816036) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 135252279214136) (lf 155655)) (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 7084333437505344225310) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1269828) (lf 6510338079) (lf 6510338079))) (node (node (lf 1188989885655097350) (lf 3285391) (lf 8560181053094384680996) (lf 1188989885655097350)) (node (lf 127004935774343) (lf 774704907478728732) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 7084333445201925619756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1099008061853302892) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879698046982) (lf 900809545872900120) (lf 9076734941847163109446) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 14362476630) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 9298023803242437673012) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 109964250382408) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 7084261378811794538524) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 891787501265010696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224555201) (lf 101165002326036) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3522881) (lf 135253218738246) (lf 1335443)) (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 100066161770526) (lf 16980091037) (lf 16980091037)) (node (lf 123709823844560) (lf 1044925283906158628) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 110512261177481) (lf 3506557) (lf 936839987327434790) (lf 110512261177481)) (node (lf 128104447385737) (lf 10604380190) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 7305577260705321746440) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 774708756574732316) (lf 10671480967) (lf 10671480967)) (node (lf 3691405331) (lf 8264852997332330070040) (lf 3691405331) (lf 3691405331)) (node (lf 130855844004038) (lf 9298023804341949300790) (lf 130855844004038) (lf 130855844004038)) (node (lf 1135041812513980596) (lf 9076870015751124008968) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171548823) (lf 918828892922937388) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 7379472334386467536924) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 747682759690207244) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 135255500439656) (lf 11074084997)) (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 9298122870339612098590) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 891813891691561016) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 98965710725172) (lf 1062950674377506872) (lf 1155085)) (node (lf 8633859947400709554314) (lf 900814493138354220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 7527091332868290822190) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 129751499767816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3422740499) (lf 1134992876326379548) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 7084333434206809341976) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 8265060184905422045248) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986683961) (lf 90169483231246) (lf 7986683961) (lf 7986683961))) (node (node (lf 1253401) (lf 900815587817930787) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 7084369465202851627036) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272217) (lf 828747553117241358) (lf 15101272217) (lf 15101272217)) (node (lf 3277079) (lf 7674674279463350894614) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8781397866791225835556) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 11678318638) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1062958374113345606) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293082253) (lf 138549405024380) (lf 972891874627551300) (lf 95118293082253)) (node (lf 846771849111306380) (lf 1135006071808557108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 9298077843139431333934) (lf 1925323) (lf 1925323)) (node (lf 201218077835366) (lf 1153012773199069192) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 10182836931263069331460) (lf 963877533244899358) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857885867424759956) (lf 7527136356769936703512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482261) (lf 9298122895628379537484) (lf 16443482261) (lf 16443482261)) (node (lf 139104664527037) (lf 9002749776382260445198) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094462601) (lf 963869287243235380) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 117658213859356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 972862741596012564) (lf 8389402717) (lf 8389402717)) (node (lf 3195173) (lf 17181212708) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 14496235588) (lf 1106053)) (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 53332555800657) (lf 14496784472) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110510650499207) (lf 3252619) (lf 1153030367264423972) (lf 110510650499207)) (node (lf 8486322024707362447522) (lf 900805697045331996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 7084360466799689891884) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 5460875831733246869512) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 963877532842246168) (lf 1153040265150922822) (lf 87420906365067)) (node (lf 131403384938639) (lf 5829873772398985314328) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 112162266251316) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 123158389915744) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 86871887822876) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1044909888595886088) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 129752305074196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3227973) (lf 129756331606096) (lf 872488965)) (node (lf 10551960982613777399822) (lf 1008916274136809539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1107975678689460260) (lf 843877) (lf 843877))) (node (node (lf 7379454313395251101828) (lf 123158389325859) (lf 1153030367398641702) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 100066833596470) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852101) (lf 109962706092076) (lf 48933703852101) (lf 48933703852101)) (node (lf 1049465172316979368) (lf 6124994647185017716744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 878300893853155356) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 810740302104395800) (lf 12148170899) (lf 12148170899)) (node (lf 130855441318030) (lf 7896125297933001785398) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1008900880973979692) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 9297933718055750565916) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 936833944040112140) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 135249997512726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 738671712145571973) (lf 3408215) (lf 135255768875116) (lf 738671712145571973)) (node (lf 10773348923200854310916) (lf 14362632278) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 810742502201393196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 108862053597252) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 107215269789760) (lf 7969885253729721565240) (lf 42333143932933)) (node (lf 3020201997) (lf 810743600102408238) (lf 3020201997) (lf 3020201997)) (node (lf 128107668971721) (lf 9297978763947629002798) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 774706001822973982) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9297942723055982067736) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 7047159865) (lf 114358739402766) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301641) (lf 918841538044854318) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 9297978754052024352796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 972862741193359374) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 8707800033984021921814) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 828752495953510436) (lf 10134610055)) (node (lf 30239724199943) (lf 774702708455473176) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 12080971828) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 972891879123910736) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 711652308504789016) (lf 1098992666072973380) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 12214992950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 123156980039726) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958123) (lf 8560117987306438590472) (lf 1958123) (lf 1958123))) (node (node (lf 99516339626131) (lf 13087522846) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7896107267041817853976) (lf 1499191) (lf 1499191)) (node (lf 134154915823764) (lf 138552827412566) (lf 134154915823764) (lf 134154915823764)) (node (lf 1153060608667254972) (lf 7969822180245194080270) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 119307280490633) (lf 1008913530995081268) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 783718704742776862) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 738675561106538518) (lf 8389369885) (lf 8389369885)) (node (lf 3326245) (lf 118758396592166) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 16375513156) (lf 1597573)) (node (lf 10478164998020038606860) (lf 1008911876090257472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 7527082316872943042590) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 16375832692) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3449251) (lf 9002983975657512042532) (lf 84122371432581)) (node (lf 101716168335525) (lf 92369581113374) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 98967589650476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 7305550239107557474312) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 10939990040) (lf 8707836094666878156880) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 7895909108658213191704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027415695) (lf 9298122882434240004148) (lf 14027415695) (lf 14027415695)) (node (lf 13724936101522781798452) (lf 9076734907762302648328) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47830836371463) (lf 138549740404803) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 864783497901375516) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1098953084124430344) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 17181573200) (lf 1409392645)) (node (lf 104464276209806) (lf 963882483530252364) (lf 104464276209806) (lf 104464276209806)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 936839992360697894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 107212988088350) (lf 8707836071577133973542) (lf 1138699)) (node (lf 3154485291) (lf 117659019640918) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 117659287601196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 90169080578056) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 900827138327379996) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 11275534360) (lf 16308920467) (lf 16308920467)) (node (lf 184724396580936) (lf 117659958689846) (lf 184724396580936) (lf 184724396580936)) (node (lf 16577781943) (lf 135249326424076) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532423) (lf 11543273516) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 7895990175650529263644) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 1071941932861472780) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 738672806824542230) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 135256305746036) (lf 2617319431)) (node (lf 95119098552453) (lf 1135024766928781398) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 918828893258481708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 129752774836292) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 112163273441356) (lf 8707836081472738623544) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 918829991159496750) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874766045382) (lf 8265006131814288850990) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 130307497500845) (lf 9002749773083725561864) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15944596496403) (lf 819744752982736926) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859493557) (lf 98966247473176) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 7896125307828606435400) (lf 16309215443) (lf 16309215443)) (node (lf 1024123) (lf 135249460641806) (lf 1024123) (lf 1024123))) (node (node (lf 48929945329673) (lf 11677491246) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 8265006121918684200988) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1098963530759962638) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 108862657576996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 9076626836764408348708) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 864774701003046936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 1135012670488936512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1107999867945271376) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 878296495538143256) (lf 140751984590916) (lf 7526974222789667537028)) (node (lf 3154468879) (lf 12886081600) (lf 3154468879) (lf 3154468879)) (node (lf 59929625468941) (lf 7527091336166825705524) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 1062924286098440200) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 94569275613228) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 9298077831044803428376) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 698136016694919176) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248936127) (lf 8707754993589701623822) (lf 17248936127) (lf 17248936127))) (node (node (lf 972861642219094152) (lf 1135006070465912884) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 11275583518) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 936833944711200790) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 135251071254566) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 118759604551736) (lf 155653)) (node (lf 1269787) (lf 963870381587324982) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 94568603549726) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 11141341222) (lf 14832738461) (lf 14832738461))) (node (node (lf 9740205143286557491204) (lf 3309933) (lf 1107975676206022692) (lf 9740205143286557491204)) (node (lf 127005338443943) (lf 1134990678645768216) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 14362673238) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 1071984265065775208) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 819738698689306648) (lf 8707800060372300988486) (lf 1171471)) (node (lf 7449468943) (lf 1135017066924834888) (lf 7449468943) (lf 7449468943)) (node (lf 130306960662733) (lf 7896071253637961613364) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852679219) (lf 8560181037701221892104) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 100066832965686) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 138548666662936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 828747552714588168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249050849) (lf 9002983963562884136974) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3408193) (lf 127556637229126) (lf 1204363)) (node (lf 990895282651873428) (lf 1135012667535654947) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 7379517371482252951582) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474257) (lf 90170355908644) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110512261111941) (lf 3416479) (lf 7674674288259443916838) (lf 110512261111941)) (node (lf 128104447402121) (lf 864777999537930270) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 9297978762848117375020) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9076437670186895654920) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 1135014318682636312) (lf 8781713147352444665944) (lf 96217938911371)) (node (lf 20401618990) (lf 7084261376612771282968) (lf 20401618990) (lf 20401618990)) (node (lf 13624729743) (lf 7896071254737473241142) (lf 13624729743) (lf 13624729743)) (node (lf 139104664461493) (lf 9003074032256896827400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 864785690750451747) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 6641602571436743295004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 698140415009931276) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3514795) (lf 1153055654958497812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 17181638744) (lf 4630814725)) (node (lf 417827) (lf 13690830915) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 9298077834343338311710) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1098969578946330662) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 107213927612460) (lf 936849882932084792) (lf 11476787339)) (node (lf 15772000427) (lf 810742500590780460) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 7527082325669036064814) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 114358336749576) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358941221000) (lf 10940022812) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339638464533) (lf 9297933715856727310360) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027399313) (lf 109964048269376) (lf 14027399313) (lf 14027399313)) (node (lf 7986913337) (lf 6051207674188580175886) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900690) (lf 810743601377476654) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719529) (lf 7527082315773431414812) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509721) (lf 10403037198) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277077) (lf 9076536757075279380502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 864786797241565230) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 936857584546742342) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 1335440) (lf 1062958370958917700) (lf 86321394720901)) (node (lf 130304812884133) (lf 900818891184865332) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 7896125293534955274286) (lf 1679563) (lf 1679563)) (node (lf 1135037413930401964) (lf 7969741112153366380552) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83417800140907063963435012) (lf 918821190502998046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 100065759117336) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482329) (lf 138551887888456) (lf 16443482329) (lf 16443482329)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330573028832560971784) (lf 819754092724666420) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516123) (lf 7896125283639350624284) (lf 516123) (lf 516123)) (node (lf 120960373571738) (lf 85222083821588) (lf 120960373571738) (lf 120960373571738)) (node (lf 3440927) (lf 130852890460196) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3195187) (lf 17181376568) (lf 548871)) (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 7527055295275178770462) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1007684) (lf 6376054815) (lf 6376054815))) (node (node (lf 1188989885655097348) (lf 3342703) (lf 8781541981979301953572) (lf 1188989885655097348)) (node (lf 100617059360903) (lf 810733704497758236) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 7527055302971760164908) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 1099009161364930670) (lf 7986798631) (lf 7986798631))) (node (node (lf 1215988393071165446) (lf 900803493190197272) (lf 8707836089169320017990) (lf 1215988393071165446)) (node (lf 131403384971431) (lf 15033565280) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298815690) (lf 7527172400960118521908) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577880243) (lf 9076689871766028861448) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 112161461657676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7526983236581629083676) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 936833943771676680) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304157438144) (lf 9932668948) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597587) (lf 3547567) (lf 17181491270) (lf 1597587)) (node (lf 10551816850382935736334) (lf 918844288233209928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9298023808193998979228) (lf 7379562407478526738462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589652184) (lf 1062939682415673380) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110512261243017) (lf 3539325) (lf 972868784883269670) (lf 110512261243017)) (node (lf 128105521160329) (lf 1134993977180651550) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745223) (lf 105564659515436) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 7674512142180183867400) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 7717969971) (lf 86871619387416) (lf 7717969971) (lf 7717969971)) (node (lf 114362766901390) (lf 7527172402059630149686) (lf 114362766901390) (lf 114362766901390)) (node (lf 2023543) (lf 6051207673089068548108) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 918841537910636588) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 7527046286976412385308) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 828747552983023628) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 114359276273686) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 17181769832) (lf 10000375941)) (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 123155906297886) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 936849887965347896) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 100065222246435) (lf 1071957873766465592) (lf 24740957888523)) (node (lf 1417261) (lf 918828891647868972) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 7896026214343152943150) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 130851011411976) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 7379481339386699038744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 112163071557696) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852597337) (lf 91268994875406) (lf 7852597337) (lf 7852597337))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 7527091322972686172188) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564270233) (lf 85221681168398) (lf 14564270233) (lf 14564270233)) (node (lf 3375385) (lf 9002839852772854530070) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 9002758795676143108132) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 702645114417414168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 864790095776448564) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479126669) (lf 138548129792067) (lf 1044949469739221060) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 864791193677463606) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 8265105211006091182126) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 828737102790721544) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 86321931657363) (lf 1008893184392585246) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 7896071238244798824472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184308434) (lf 123158993305676) (lf 134155184308434) (lf 134155184308434)) (node (lf 1153060609204256988) (lf 9076536752677232869390) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 119307280507017) (lf 963869282075697204) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 9298122869240100470812) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1044920335634071572) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 11140628518) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 15570108484) (lf 1138821)) (node (lf 10478020865789331144716) (lf 918839882200670272) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 15570526312) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3375481) (lf 8560262117887677497380) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 918820095554846748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 7379508371979579588652) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 5534662808028219293704) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 1008889885857701912) (lf 1153051260267364422) (lf 96216999387275)) (node (lf 855780147877691534) (lf 6346382606463792283672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472298815628) (lf 9298077846437966217268) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8389566579) (lf 8707800026287440527368) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832447000599) (lf 1376419) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 9297870667660967264284) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 1062934733338279944) (lf 135804250415255) (lf 135804250415255)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 130855843250256) (lf 1409359877)) (node (lf 855771350710796430) (lf 13423370312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 105563719991326) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 140748495478820) (lf 876645) (lf 876645))) (node (node (lf 7379454317793297612932) (lf 107212585435160) (lf 7969930279830390702118) (lf 7379454317793297612932)) (node (lf 1044936279962468488) (lf 105564391735360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 9298059827641410191404) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541313192) (lf 7305586267904576503816) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114908697059469) (lf 878301993364799516) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308936883) (lf 864783497632940056) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 112162400469046) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 114358605185036) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 1008913530458210348) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 6641611578635998052380) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 972862741059141644) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 17181098006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3424599) (lf 17181802604) (lf 1105927)) (node (lf 10773348927598900822020) (lf 14362001475) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197744825) (lf 819749701456150572) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 114359611818052) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 109962102702152) (lf 8560181064089500958776) (lf 42334217805837)) (node (lf 7315234853) (lf 819750799357165614) (lf 7315234853) (lf 7315234853)) (node (lf 119311039013001) (lf 7379562416274619760686) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307900154029) (lf 7305649318299359805448) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 783713201077731358) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 6715425574329711493144) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761491) (lf 9298122889031309770816) (lf 1761491) (lf 1761491)) (node (lf 1693418338862694456) (lf 127552879132686) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346057) (lf 963877534318641198) (lf 48929945346057) (lf 48929945346057)) (node (lf 833265998702641304) (lf 7379562406379015110684) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761939) (lf 1044920335231418382) (lf 761939) (lf 761939)) (node (lf 3522841) (lf 91270471270436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 56628540203047) (lf 783709907710230552) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336097181701) (lf 864791195288076342) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443613413) (lf 1044949473161969744) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 92369177829400) (lf 1107999865461932100) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 1135007171320184886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 138550143057966) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 891787497708224520) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 1134996726899245086) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796951) (lf 109961363914776) (lf 31339772796951) (lf 31339772796951)) (node (lf 134155184259220) (lf 138553498501216) (lf 134155184259220) (lf 134155184259220)) (node (lf 1139544861982818492) (lf 936826793187901454) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 119309428007061) (lf 12080930868) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 819747501761806366) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 747682760361295894) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 127554489745446) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 16509747268) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 12885426211) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 7896017198347805163550) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 16510050422) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3187075) (lf 9076770951952484466724) (lf 92918464454789)) (node (lf 92919941079177) (lf 774706006990356510) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9297969755648862617644) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7969633025762309292040) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 10201096216) (lf 8781623070961850581072) (lf 9731956871)) (node (lf 1071961176664227982) (lf 85772107743256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730823) (lf 123157382692916) (lf 16040730823) (lf 16040730823)) (node (lf 16980549875) (lf 1153035862943596552) (lf 16980549875) (lf 16980549875))) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 900812294920405020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1107970729612066824) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 936830091722784788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 127557845188696) (lf 2483134469)) (node (lf 1335331) (lf 1008918477656555596) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 109961766567966) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 972868789379727398) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 11275624592) (lf 9002983976757023670310) (lf 1006739467)) (node (lf 7181033515) (lf 123156577779808) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 91268592222216) (lf 16040960235) (lf 16040960235))) (node (node (lf 936828446616682632) (lf 918820090991370268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 6420241640352802766872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 123157516910646) (lf 14027432137) (lf 14027432137)) (node (lf 16577650871) (lf 9002749775282748817420) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 8264925057125391384604) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 1098963530625744908) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 7305649325995941199894) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 17181868148) (lf 4764803079)) (node (lf 125905692598437) (lf 15033172003) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 963864889532268588) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 130852286480452) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 117657408553027) (lf 8781623057767711047736) (lf 112709673787531)) (node (lf 95119232770189) (lf 963865987433283630) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819656) (lf 105564793733166) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127393965) (lf 1153011673687425032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465171) (lf 878301993499017246) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 7084369463003828371480) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 112163608428616) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 17181032462) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846101) (lf 13087653934) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 105563585773596) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1107970730014720014) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 114360215797796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 891802890871013412) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 900803498022076440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940559313576148996) (lf 918844286421270600) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 140751448268880) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 878297595049787416) (lf 140753326932036) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1135012668878323776) (lf 4228243495) (lf 4228243495)) (node (lf 100344237589254090412032012) (lf 100067638165556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 1098953083654275080) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537345173) (lf 107213927809068) (lf 10537345173) (lf 10537345173)) (node (lf 93694038668630720082395158) (lf 8265105198911463276568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 698140414741495816) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181884654) (lf 1153030365788028942) (lf 17181884654) (lf 17181884654))) (node (node (lf 972878684850667668) (lf 864791188308672547) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 6420241643651337650206) (lf 1466523) (lf 1466523)) (node (lf 1810637) (lf 972862741730230294) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 17181229094) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 127555697705016) (lf 548869)) (node (lf 237595) (lf 1008906378532118582) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 6641611579735509680158) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 12349300792) (lf 16980353181) (lf 16980353181))) (node (node (lf 1188989884648439812) (lf 3162479) (lf 140748494766116) (lf 1188989884648439812)) (node (lf 100616656707719) (lf 711654512695427100) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 15033761888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 1108013062084804712) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750411) (lf 819738699561877528) (lf 8781587036667273412678) (lf 25840603750411)) (node (lf 25841409253391) (lf 13691387980) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 8265006135112823734324) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577896691) (lf 8707754990291166740488) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 109962437656611) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 6346391615862070296604) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 85221278515208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050817) (lf 9076770939857856561166) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3440961) (lf 129755660517446) (lf 1335435)) (node (lf 990895282651873420) (lf 1135012670153392192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 7527091324072197799966) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 891802896575283236) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 92919001391241) (lf 3441021) (lf 7969822193439333613606) (lf 92919001391241)) (node (lf 101716168319113) (lf 900806796556959774) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852103) (lf 7379562415175108132908) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 6051198663690790535176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480971) (lf 878288799225069596) (lf 9003074076237361938520) (lf 10671480971)) (node (lf 1466419) (lf 7379409281792660979736) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 8265006136212335362102) (lf 16040681615) (lf 16040681615)) (node (lf 16980549813) (lf 1153051256106614792) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421443301511) (lf 900814494413422636) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 6715389547731715719196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 10403020812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 90170020102166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 129757942218856) (lf 9463472261)) (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1107976778201088038) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 95668451541038) (lf 972878680487919672) (lf 13624270987)) (node (lf 11745452171) (lf 819749699845537836) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 98967723868206) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071986469458493610) (lf 118756383326216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 6641611576436974796824) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206673) (lf 9298059838636526469184) (lf 15101206673) (lf 15101206673)) (node (lf 7986815065) (lf 675618013994729486) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026202252887867526) (lf 878301994572759086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 98966515908636) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441666201) (lf 738675560569667598) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 7969741127546529169444) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 16912769148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 900815594260594734) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 972886381565771846) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 1179715) (lf 1098987168514752580) (lf 95117487743109)) (node (lf 130303739076749) (lf 918833289694380084) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8265060175009817395246) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 8707610875103090622472) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182836931263069331474) (lf 918841536971112478) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 6936804533563976614036) (lf 9297978751853001097240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836757) (lf 8265105227498765598796) (lf 14832836757) (lf 14832836757)) (node (lf 141304224719085) (lf 7969732108252646506510) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84122774184073) (lf 864790095440904244) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007679) (lf 112160655638556) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 891797948303196180) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 134151425392676) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 13288128580) (lf 548883)) (node (lf 1269907) (lf 1135007172595253302) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 13288824902) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3482023) (lf 9002902910864219226148) (lf 84122371432583)) (node (lf 127005875364007) (lf 819740903752515612) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 95669054717996) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1108016360619688046) (lf 6912794663) (lf 6912794663))) (node (node (lf 1215997189164187654) (lf 918841536568459288) (lf 8781623065464292442182) (lf 1215997189164187654)) (node (lf 131403384971407) (lf 1135030261064368224) (lf 131403384971407) (lf 131403384971407)) (node (lf 990906280989769868) (lf 109963242962996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16309182643) (lf 1153030365385375752) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 112163273637964) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7895918118056491204636) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 972862740790706184) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 114359142055956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 118761215164496) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 963880277192015939) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 7527136360068471586846) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1071946881670430756) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 140748628983846) (lf 6198790635083801870468)) (node (lf 828755251310133384) (lf 94569275457580) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166964745) (lf 9298023798844391161900) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542568) (lf 8707529810309797806088) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745353871) (lf 878297595318222876) (lf 11745353871) (lf 11745353871)) (node (lf 92487031301390908245950482) (lf 9297870665461944008728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855844003982) (lf 7896107283534492270646) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986896951) (lf 90169349013516) (lf 7986896951) (lf 7986896951))) (node (node (lf 118207768879239) (lf 963864884029186092) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 7895981168451274506268) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 85221546950668) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 127553416003606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 130857722298476) (lf 11074117765)) (node (lf 1351717) (lf 1008923970718318659) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 138549069316126) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 100065222352950) (lf 140749836943416) (lf 42333143932939)) (node (lf 3020251173) (lf 11543904300) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125705) (lf 8264961095818015064110) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429720636300764741676) (lf 135249057988616) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 107213659291678) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7527055291976643887128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085524113) (lf 9298077853035035983936) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852597305) (lf 9530015758) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301653) (lf 900827139535339566) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 7896026204447548293148) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622395033) (lf 891797947900542990) (lf 123709622395033) (lf 123709622395033)) (node (lf 3408153) (lf 9076626829067826954262) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 9076545771971115532324) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 711652313672171544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 900818892795478068) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 138551552508028) (lf 1062963868517138500) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 900819990696493110) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 117659421818926) (lf 1679437) (lf 1679437)) (node (lf 201218077835310) (lf 7305739390291907379208) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 99516071190675) (lf 10940039198) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8265006119719660945432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960776290452) (lf 138552156323916) (lf 120960776290452) (lf 120960776290452)) (node (lf 1153060609204256956) (lf 1153011674090078222) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 119309428007063) (lf 1008905283517022260) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 123155772080156) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1071941933398343700) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 108862791794726) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 15838576708) (lf 1204357)) (node (lf 10478164980977407000588) (lf 963875879145439267) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 7084360459103108497438) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 15838961772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3408249) (lf 8707836070477622345764) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 10470162460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430036103) (lf 7527082324569524437036) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 6051171642093026263048) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 1008913529116033048) (lf 1153052359779008582) (lf 9731956875)) (node (lf 1071961176664260774) (lf 6715317487938654404632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027415751) (lf 8265105214304626065460) (lf 14027415751) (lf 14027415751)) (node (lf 8389566565) (lf 8781587002582412951560) (lf 8389566565) (lf 8389566565))) (node (node (lf 30238650327059) (lf 1597608) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 774711505353801756) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1071941932593037320) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227907) (lf 135249863294996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 134154378182736) (lf 2483101701)) (node (lf 87421510402190) (lf 1135017070347386952) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228309039) (lf 9298023791147809767454) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 91269867536422) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399558) (lf 107212853870620) (lf 8781587019075087368230) (lf 7379454317793767399558)) (node (lf 1044936279962452104) (lf 109962438246472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 112161729380396) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108407095464) (lf 7969669054559328321544) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 114908697059465) (lf 864780749122306076) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 900812294651969560) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9298077847537477845046) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880247) (lf 127552744914956) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145171) (lf 11543085091) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 7084333436405832597532) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 1044920335097200652) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 6125057705276382412822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 135255903092846) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 14362894422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 864785697729937452) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 118757658394692) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 109964250185800) (lf 8707800052675719594040) (lf 9887797121270128132100)) (node (lf 7315234829) (lf 864786795630952494) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 7527136368864564609070) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 7969732104954111623176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 878297595452440606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7084360455804573614104) (lf 103916265447589) (lf 103916265447589)) (node (lf 1990867) (lf 123158187999296) (lf 1990867) (lf 1990867)) (node (lf 1693418338057388088) (lf 129751902421006) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846103) (lf 11677319203) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495894168) (lf 7527136358968959959068) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 104576584825608356753915930) (lf 1062934733740933134) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375389) (lf 101166076067876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 7969822192339821985828) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 810731505474502680) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512800755778) (lf 900819992307105846) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 1062963871671484496) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 107213659242520) (lf 140751447654468) (lf 112711552966797)) (node (lf 1433647) (lf 900825488254632000) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 7084369478396991160372) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 936823494653018120) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 1134993975838007326) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 7896125281440327368728) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184308372) (lf 85221278965768) (lf 134155184308372) (lf 134155184308372)) (node (lf 17249001711) (lf 140747018371086) (lf 17249001711) (lf 17249001711))) (node (node (lf 119309428007049) (lf 12080144436) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 900812295054622750) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 85222218039318) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 129753513033766) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 2097220) (lf 1204359)) (node (lf 103914386137229) (lf 12886237248) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 8264952079822667284510) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 2097307) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110510650499205) (lf 3219847) (lf 1153040262869221412) (lf 110510650499205)) (node (lf 128104447402149) (lf 783713206245113886) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 7084369473998944649260) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8707502788712033533960) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 13087473688) (lf 9076770976141740277840) (lf 96217938927759)) (node (lf 4362461229) (lf 9297861658262689251352) (lf 4362461229) (lf 4362461229)) (node (lf 14027382927) (lf 138550545711156) (lf 14027382927) (lf 14027382927)) (node (lf 139104664576181) (lf 8707836055084459556872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517546404981246148614) (lf 878297596391964716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 918826693429919772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068102) (lf 140747891343368) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 129756868477016) (lf 4630618117)) (node (lf 303139) (lf 1008918473160097859) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 9298059819944828796958) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 13087604880) (lf 9076770953051996094502) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 1376400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 123156845821996) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 918841536836894748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 138550679928886) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 828739301813977100) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 1135001672419213347) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 95667980976156) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 1107970729880502284) (lf 15101272279) (lf 15101272279)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 17181884534) (lf 1543626759)) (node (lf 99517145063557) (lf 15033720928) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 11544100908) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 134150821412932) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 117660831580246) (lf 9002983986652628320312) (lf 95118293049483)) (node (lf 130303739125925) (lf 11678122030) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 9298023799943902789678) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598604) (lf 747672309497905160) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 15944596496389) (lf 864777994370547742) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025317) (lf 7379517368183718068248) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449555) (lf 9298077857433082495048) (lf 16443449555) (lf 16443449555)) (node (lf 14020088513050675347516) (lf 6125057700878335901710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 48932092846089) (lf 1135002774548742190) (lf 48932092846089) (lf 48932092846089)) (node (lf 499739) (lf 9298023790048298139676) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 10403086356) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 118758262374436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 972867685371641892) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 918817896531591192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 963880282695057480) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 1044953871208480856) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582794) (lf 810737553325326360) (lf 140753461166148) (lf 7527046286980976582794)) (node (lf 3154436111) (lf 918844284810657864) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939107644646129676) (lf 9297978767246163886132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958063) (lf 140746615717896) (lf 1958063) (lf 1958063))) (node (node (lf 99516071190661) (lf 95668787241006) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 117657945423896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 10402988040) (lf 65426915254295) (lf 65426915254295)) (node (lf 17181884606) (lf 7969930266636251168782) (lf 17181884606) (lf 17181884606))) (node (node (lf 7969822186296669536392) (lf 864791188510081078) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 2072797) (lf 1044920335768289302) (lf 2072797) (lf 2072797)) (node (lf 3326247) (lf 12348588088) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p38691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49561f983ff05d5494e124869d0cb149468a787aaa49f0a8434e806f0529493604387eb8fd6492e44f87ac9013224c40452498d4e09ec923d14f10ed201644e8804a48b4894425524388d2121c920c087247f20ec44e87aaa47b0b0418a523b80d614b291cc6ff026214b291bc6590e16179291ac60f0f1948c634886aea45f159490d42e98cea1d9c36f82e92441228e11f919904ad1e8645187a110ce1862916c40908a5226645387550f471e8c44c447b88ce11ea241c469090548a63f49225913a20ea2e7c5dd0bc6143a281c23f04a50d5603680b085d30d5433a87670dbe1b8407780f505ce140c071850b05c20ba42e7855f8abe17922e7c77b0eee083c91286490caa195c01785cf0d5e48a4915c06b00e214b2914d229245a48ac91780730a5948be2f083fd074e169c917522b80ee48aa916c49109bd173e3bd8777245248b404a82af05660f3c1e886b70b9e1e32916c721245a0ac415784d90d6d48b62f083fd245a0acc0369231074e1e241e9522980ea48a2918c06d00e202642d385d0a45b15a415186b7055a13342e485c10f1a0f14916475f8eb610443af522d841e08340e28e1d1bbe37c47028d7f1c1e0dec0e6858116c148961fe872b0ad20d9c916922507960f043c685bf0b9248c4919c6910d5948c6107820d038a48be1068e111c1638546f884b51ac230f40ce8d30a45b172c1e6878ca44b0ff43bd8777244a0efc3c685bf245a0e9c124869d0cb2008c37f8294a45b083c106838d038601cc915c315244d48963bb86f92449489e7028dc505fe2b7a912d227041e08349128659004202bc0e08ddf1afe37c40e6891aa44b083c106802303824892914c07d0a59489e124869d0cb2008c14b52259c3a37c4702837b15e50d5633a87670dbe1b8489c87770ef60d5410783f30bba17842f1862b0a1e1e3407a8459244a1cac324856f031a0f443578708a44b0fcc22c85e10bba488e1b0856e8e13387470987471c290d563bd86750ece1b8436f92230a06142c17082e90c561794200878d0e1211641aa872aa44719d43b386df244317f490d521f88ce198425a847aa43b1ee43f6521b89ca143a90cc3450cc6010412a52178582031409852158e4e1dc2081c44f0f0103fe07f80150205454e2239152a42717f428752118e7a1dfa907c20908720644118520d8e461c7432c520b882a1b343b1520990d621b44144239841a08e2903c4430f121dfc34c841f0bf21dcc35e8462a40b1e24901c4430f0148062c391ff90aa1f923cac6030ee5118e3b887730e0e19d432c4461848e012c33c835f054e09b205cc46307da118205bc0b9002602da3c9c0110f2a1e4a280c0c30a0203f28fec1e510d21f4644d87d0a3f711343c151f984920e341518296a3ef198c12951d588de47528fac51d1eb147ce2aa85a2a3e3164424d51ef818a0c2c09851ed8d3e1c1c1c8873ea3d70ce420051e988de132434a849aa3cf0cc41cf51e58aaa17928f1c5fd0bc91f0e44f87c2a3c321dc443c89d110d166628b85990bc9477e6ec85e4a3bb476c43c483790c620da8edc89f0fd54766383873ea3af0cfc1e951d58b26131c24d47f38b221cfa3cfc79f0fe5032610880c8a3a717dc272853f0a1d474612d802ea387147c28e831a8f4f1f9c30d87a710dd1f868e187e0a39f19dc37151cd85321a743508782a397092414c51c982a607028e3c14d03811f762fd87dca38b109c11251c3915e21928e0c18702ea00ba8dfc171030200ba8dec25b05d546ee327872aa3730b0418d42258c0208928dbc5fd0add46d61e8917a84770834097823aa337082c8cd51b38dfe1e028d8c2490d460a628d7c41d08bd46b62aa8574a35720cc3dcc8930f7146a620f845ea34f082c3038228906b05a441a87c591161f12441c8931105469644f8830a3471a8c14b51a1801a000433286cf08f6220c449883290a322bc428519f8fb2219a8ced14710cd215e436885690ab1e8c42a518f8416463a8cdc605083a089a8ccc83710c61fc28cbc6030a25465620d9172a273181489c518f8c0e463a8c9c2c122d14646418889f10f1463e2158226a31b1c642088760a3171af437051898f4620641c0518785820c5a8c2c6930d59460e16086db04ba0bb235bc6710e56192435646b58d6a18f435b51818f4a22aa8bfc0cb0d9245ca8bed14722dd45ee20d8458a2df103c8b7517987a211628bbc3cd227945d6125824d080145ce16082f0a2e310a436e8774a2ab1d6c8aa516f8eb617cc38c8760a2db10c48ab516ba2b6114a400c8250fb322943ec42bf8f22200415f516984b21084175516782aa08e2408c8a51021235e23884730bc9235646b88d5005d45961a89160a2c70cc48b0c2c1084210028afc2070be608628aec15903c1456e8a38824a2b3108c0bd91328f531ea44288586a2af0ca41c051558be61d828a9c20d035208e28a8c7e9229f22743fa482b8f4e20aa438c79110e218ea8a6c14d005d452e106823aa29315542b85147914a228a8a2c823228722bc3f0514181960bc289fc3cb227b106422c513b88420bb289cc20b01ee1f7621382268f4b1e943ee51378856181c112c20b02fa089289ac64f0c8e083411c81ab03521cfa899c20b044944c610385ed08120862897c2090c1610d4118461f815a080a30ec61f0ba61872896c6c707fe1792895c4eb0a55) (ReplayFast.packedGroup 6 0x81c10b447788ce11da23cc46708f111fe233847e90bf0eac8b64231841208c2117c209045d09fe120827e84ef090413b448988d2122213dc24104f509e6120827890bb1d6c8c647618eb61d82245c46909151d8e3ad8762905b12e49a247e7905a1f9a3efc82d0fbd1f5641687d4901b21b4406482190da21aa3e9c86d0fa51e76410879c8f6720843d9479b90c61e6a420c86310811eee43187ba908f223c42348139136204a3ccc8a50f310fae45283ea903b22bc40e4815915e2052427c893109d0cbe44f832e8f6f227c3db478f913a1e3a31dc8750c75216e439863a8baf21842eb481d90b6175a406c85f0bad1e6642e85d687d720741f5432f901a0cba008c79900211e5e3cb80108f1f1e3c008479b8f3600423cec79d00214a4e1059292a5c3018c97053538b7e49ca94fc1f7253d4b2e03492ca874b11bc1d242538cce094a92ec06924b94d4621f917aa3ab01ec8ea51ef80ea47ba3eec20b0fb9055e10781568597092c165429584920a52149c2490525088610582208447082c1114229841608a2137c24704dd09b6123826c84d3091c134426b848e09aa148c2490521126e237849a867b093419e4267848e099a11bc20d046d08d61068234a2ab105c8aa531f8d3e4c7a8fcc07923f148462249210a36301f48d851718c0645c29a7c06300d23d7a9a6c5550b3d4d2e0d0802ea693044c017522f8cea48ba17ac4ed0bc90bbe17783f105e94d1e25c932ea68b010c997524f899e11bc2c883a4a2c7176c2964311888a458a0a9c153038d0a5e150806f0492493c34e830d06220a5a9a1c06f05424b5a3ffc8210ffd0a5e14b9341870e100299fc4e50a21492612083012491491e92386a6a5774aec353533d8bbe169a99dc249071e1a84149533989ca14aa96bc24925ad4cde3b3872aa66b1a841c791d888fb119c23e52cd88ce1984966427d848209f2978c2410d064bc214cc07904920e6c14c53338d02121a31ac6350d4d468e12491a2a66300d40ed8088825304a401752b984824ae2997c4670cc211f28d1c38d23454cb634192c8a657030c2f253298cc219f435352d78d424b5a43fc7b310fe1a9a993c87f0f654c9637f91faa64720c4044531583e24c52990d25101054a8e03d92a28ac315842f2531f88de01ec2ce849a8f9701943e5531d8c021792440c89f11014c6e27285e48f7b22743de488991262222975c2d70cca13e497553198fea0c8a989c68f00d209041809312900b0904402531783e64c5602480b4a6271aec13d888d8dda1ffc410888ca62302ec087530f85ae13e406b530d824602da40dc8af10360faa28ac5fd0a294b2612092c8a61719bc04653098c66121a983c7b31042210c242c46909094c160f9804901614c0e221913ea6031cfc1b992c580d24b1496552ff8492468a2bbc1e7016915ce2b985d90aed4b1696287fea5fb19c491852fb8d26476297cc68f00d211a41da85b525964af424452f7890e4bd608787bf107d201613d83250feb20143fa52b58d1e01a495a52f38086051c23e819f105e1f1e44e87c6a5e30ddc13e52ef8bbe167a1acc35906a61002976c4e50a5d0de61208378a5d71aec36752e98e1a1002951c69508de133495152e78c96193401752e588d20dec95892cb257b4af442052e38b2e17928f8c46f0d2613348f852e18d0e121a1ccc05d090d0e561ca839908014b7e3199242a5bb092414b52db8482016c1bcc68d06f1023635e86e28117022c000808ca5b30c0437652d7871e0a5a96ac68f24854b4e23392cca5a3048c0a1524b8fb21f8a418d24b10614b3e01c92b6a59b00e423e52cb84821a3c13e51f98d2e47e2964c2ff04f54b1e2bc873ea58b2084421925ca587113c11c52c18aaa169a95fd1a510794ad695a87fea57b218c3fe47918f2220ba95dd22510ed4ae6180827aa56f119c334847ca56b20844218486a567170c8f947fb86f61fea958c68b0b021222957c0890f63218c3d852ad83da01b405a43a58d3e01c424d43a387460fd41d252ab808e04cc93e52a98ce21aca90cc23f24311fee12087faa45f1d9c91786dea54f110c8bb52a58ff21efe44987bea547164c24d52a1802e004c0e0488b8026070a3fdc68300ca09f23e5c241028e073c1bb827d033e1fec44587caa53f0ab426c80b6a53b151c315437184be062c1b6c37107de0db294dc48d0b3d468e03e91a2a53305f43008570a52f152437351b3889a46ca0e4c40b080a101c64e41c58392007c0e2505da0ba3fac1a58f98a52b139429646e78bea172431546e58dce18fc3724803911e200a949c60104454a4605f80f8a51f1c1c395528d824e00ba945c6e90a554a26222839ca50f195c0175285829a070a113c20b044d21fe410887ea5071e4443b4253847e00f416c8252844f1804113528183120daa93fc0bf026149f605f80fca2cf08348b385e4a4f705d4938527984920a663508298a4ef17dc3155275887e46e2939c5f50c55207e1f5882d103d206644d8818a4e31804899526f85da0bd416180fa8477112c11d526d8416089a935c0bf01f549a6108820b01f5499e12582c3005d490e02e9242a4cb44fc1e8818c86f30de413e5263887e116241dc7ab0f231e4441d8486a4c3155c388525f8042196292ec68f090f11a4243525b88d201a4244525980b601a478548919116224292bc3310801)) (q (ReplayFast.packedGroup 6 0x3d1424e805f1f723f0483690649f830e9424e8683265a1ff48a7884110ee49747e05063a1263ef63bb85309f7312742678fb920ce418c3a3906f20e21ddc835867d060a1bc48f093829f731a0c7de86830e8e1d34996914f10ee4e0c35390852106421c32d865d0d3e4764383908107824cda7a2c2b1074a12747a28fb91ebe3d94341934f1ec64a0c9c14fb9874a0ac47a2849d272a3ee4832806320db1a04243922510ee4e0c8314a818b7616b45404fb9815a0184341906d06e63ee2836c683093a09f4962914f10ee3f069c1907c9f73071411592a49f6f01849ae90909e8b12742678fb71f723d147b387470e9a3db48f68f6a9f6f3edc83387470e9a41bc8f6906c9f731a0c7dc8fbd9f7641fa7dcc6830e8e1d347dc8fbb8cc21a9c43b914f26593ee67dd908523da420a7cdd2bb090d34be43b8b73a44a497243dc7f70ffa4694420925d20fa4d147cd47918d0609f48a7863590ee4e0a1d2cf4b0c6a01bc1d293a10c6a01bc1d293971fba21ec1d2937b0c6a1e44037916d05422dcc7ed4c3b82ee055a5b9cfdd16e64dac7eb81d71fbd2dce5b9857d26d63f7a612c03f26e91e46037916d184a02d40238790984b3f04037916d1f7a1a040318487107e213c15092f91f7118d67a58fd50c6a0e9443d937b1f4e497442187ff0d1e018c6978237184a0dcc61d4d2f96e64e940ce8c3b85fe09fa31ac63526fe3f6a612cc25187606446974c25832a064c61246359e9618d49bd936ea74b08dc59353a3966e31fc0c98bf68c6b21ec9bd80712702126c33d86351faa017c7f08fe51fb23f0e330889e8c6b3f047db8fc300c20c2413d87f9229e222443b86350dd94e861529397816a011c0a080b68f2f1e5c0875389910e1bc29afc6830d1e422a796c2ff26bd0e967a59389074a4dec796804710f64e849cb81f7271a3f6c9ca8fd726ca3f529d0cfdb00c64e7e7f08681090e48949cec87727063f629cdc41d22654e6602192b6a72f029c35a4fb99f7e3ee43a98fc0a7130e949bd887b27114e567db806126ba3ef29c4d3891ac14de62238234a6cb0ddc96243a580e20e94457937903ee4d947eb5393818603ea9c8caef033a2c029c7c33302ad4de603888af26f14e2e3e187c8a6f73f749bd938b1fb94e36152806f01653f16579819d16153cbe19b81569e5b3cbc7ee8f2d10f607dc9c68fc51fb213d48b1921b02822bfa9aac63308f53f1603883a5115e45b41d18fc51fae4d547ea538da6f64e2e7ed849f1fb14dee03888af26f51e5e3df87969e5b3cb47a55357a57e122283dc56f0bbe143a796cfdd20f64d5c9c647919e5a3f047de8fbb0d02018c01f879126e941ee7ee907b26ae4e2a9bbc84f106541ee43d8071074a45b483d535586ee31dc0538aee9f8b3f047dc87491f8941ee9aa81f120f54d567d38fdf00be3f847c48fd91e5e3f5441681470076119c05e824126a94d5e9ab8071115e4dda9c6d37f2717050443d8b0127133f6c7ef857d1f4d4e1e7f087531fad4de61d29378a6ff01c445744e989d203229bece270bc94d8e8d28478a61313d423d51f7a61211ea43dc87b00da47dc4579362a6ab1e3c41751f7a6aa21ee036887b002e47da9aad35526c721ec02481ed26d14d5643d801700da47dc98f81eb03da41ee9b1907aa5cb46449c15245a7061984021918d90f241e68d2847c90f74b94036937d00da21ec45792e51fba0a9415690611ec241d4030935d093e41ca834c5ad0b762dca43dd2e500da3f748c681ed255a4dfc43d906905423d8483c935520e941a67ee85d10c1e41a47b28f5f248a4972834c53b1096453c9129387211649748345387a65a41949a79332a65b018499653858d0609ea43dcfdd093619ec2e8860f0a76213c43d8fd91fc24e0e33086a6a7031a6c24d537f9fba4dee7f084b51fb14636972806d26f646349be5245a48a14ea8c6cfdd231a3f5c150936ea6fb02d40f58fd6a6f74c7c9bccfe11fbe1d1c7f453779fc212fc7ef52a580c20bfc13d92a5022141ee83b907b0e8e41e29bac4f5243d4b9603692e5016a4ab40f39363115e4da68b193670add4b9603692e526d20a94457936ea6e700ec9b8c4f508f14dbe7a58fdb1faa4db6031935ca6b74d6c92e5369a5ca3f749b181ed26d24dae7a58fe11fb64d56031868126a94da698f93659fc21d247f453639fbe1d4c7f052e580da4d8c0f692e5029a47da972c06d26ca4d8c0f692e4a6cf177c29652e5915e14c434891f702aa4b929b2cfdd00da0ea4158916d1fc212a47ed5363875201b47ee9363115e4d5a9b1c2b122da46329b0c0d9005d4d7e08792a504f546368c69089095242529aed25d0d1e0bfc9adc8430ffe09ea9acc69d05294d5e9ab9089093e41fa9abc4b3094e41f29aac487107e213c97cc53b0c1e1742979c04308f94b9635685d10ce217d42ba52b18bea18ba924c3730389482e227914aa40f1f1400851f78386071c8e6c4472295463625f84a7211545b6351849a915f1a5424d48a583a24bca44fc6832491227632e86a6913716f497c42e98d7a0ba2449c2492399223e02b932c90eb016c964487380d24b92436c469256121ae11f91f690c71d6c9054861a40e481210cc207043108b6104822c8467082411947658eb61d92128c23f04a1095e11f825684ab08fc12a421b840e086a10ec207043908561038214842f) (q (ReplayFast.packedGroup 6 0x452aa1ac5cb0bea18b2a19c3d1017150c63c48443235d50be2df862ca85b012c05a542b90ba326aa14c67904d1509e45387a30eb15096075926ca8470bac16286dea84319d4395941f8c9e1b7aa0ec43d077e44f2a0dcc0501aa2e4aa0cc2810629505e33982689f8f17ec9364eb59f8e3ad403480671d653ad67e38ee100ca3ad27e3c05900b601747e354158cda4daaa09c1e725095046025826aa81f4dfc26881b101694dfe268937ea81b015c041540b83b24da4a04c7eb01154536039914ca80f1a3c13d5405a49a4daaa01c63304f5500603a906ca7ff00dc92693dea7fb1a0c33186a68e831d043d653fb8d224fe633986b0a7ef00e40ef9323a6464ada9fac6730d5d4fce01c93a0a0cb01d483253f1832e1e4a9f7c7ab229e223a9f3c03527cd4fb6335834b01061fac12a53b580a24ed283ec66d20f94fae33882a324614fa624e86aca7cf12ec23e53e580f20e3496e53e380a219e41b2826ca7c3198483c53df8cc64daa9eec66120f2021a9edc43d22ed4f661f5882508a54f5e4048322a7ab1a0425880370cc64f1a9e9c2cb08011b1636282caa7a300e404453cf8cc619f495f936aa79b00cc9e5c057010d4f2614d91a2a78f21fc04353c58b1a179284fd09f04a94f0e277847aa783077c04553bf8cfa3e6a9dec66d08f6140c27782cd24f94eee1698322a1230a7c84853b98a4a179295cc68925714ede29c884f0f5d4ed6154867306ba09b29d7c68910e91bc61a393ae8ddf19c435646378dde18dc37853b389de4ec6336847aa75f19ac12a53ad868a31ba984c66d26114eae34393a98066490a9d3c4e70d8d4e9619883a0a74341e4044539f89a61ad29cec695099a1aca83cd0790f594e5e3518294a72b015c970923f010947861ab91e0a71301bc05a538789521a9a3dac7b501ad4dee4278538a6ef07b41aa537589ea31f28c8c47b23221a9a9b7c06126b14dae01e82d30a054da6021834504a94ab626c804b05564ab29afc06506ee09f29acc0bd1e594d3e33c826ca6930cc422283a0a68b10848b953438ce6134499bc6950d654c060c19148a5f706940ab52f985fe319a978c06d03d602d2972c2ab009601bc84852bfa3b621e435352bb808a19b423e8345254b20e43cf8254a50701143369078a4930b4c84a51f79a5e1a9a8f6c4b92129201603082ff0d0620128f0c2e304cd46ae2ac8156a13f1fbc3e28168a133012c17750958cda140c8cc847ca1231a5c339908da5ba0a54136831104d52c065808a7d03262a9a845d079107942160258266a10701c426880b2a10346349c1507f808a198c3538879234a476c23d850309de0b34955507d808a11f27ddc6831f75418e1c691b120c64bfa83ac78d08aa1e0a838c68f00d20c049ad4479808611e2837c6a302460a52836c31320d71a748e55067829a4d24942506586264d62831c281025e07127f2d2e5184915862b385609faf0f1c22c411182223d2a29dc5bb0a753f0621e845a909700fc27a884a9f6f18643cc8866909714e4426884b234a48948fb4f8980c64b8418292f49edf0cc41b34f61867249823a0d1a508f50e96164865886b7177c297411182220e941ad8f6105424d0c7f4874109b21a5c7ef87431fce1efe33886ae8e83018c24e93431fd21a2c243883d234a3f843df87411fbe3f9c7ec86610ad211f40218f889ec30d6c0318481074a3f5c7b784d91fbe1d2c7b04f6f893a4e7a7b6c5e30a593d1695f92e0957b191c36f435b82220e9424e8abd1ede3edc33086a51e8a389c26d8f6d03ee0a849a190910e82423c8498531052e0d6c22b83d89edb41d43a4909121261ddc7b6908c818303041654f6d8cfa0c1437891e10d4d2af655e8f6d1fb53ede7db908b09b242227dbc4cf09a242527a2cf4507491efe3df8fe09f4f309427a8fb69edb0e942688fe0957b044435287bfa70e1d1c9a18fe88d5334bc9c146358882117a13fc5bb0b5a2dfa088cf4b1faa3db431a83a5093a2af47ec806324ba210c3ff868f05fe09fc1b9883f0f7e04440878003107a469495b8fa706f63f92088c6a902213efe33280bd007e0b5c06b91ab08f53db67ea83a51f822af27a2c4cf1fbd2af61d2849d1fc21a0c996914f273921ee220914a8d5308ac924827e8c6b3f541d2863503ee07c435484d126d11e463488f6a8d5318d40fb8fdf1eda3f6231ac3a50d52127431a84d909a23d1231ac061093a4d7403080a9093a2af47b786350f22133c0f9935f211621ec96447918f223efa55ecabb0b5a2af2830c60527353d867b08fea9fcb3fa497d8fe69f8313447ed4fbd89e6487a3c8d09520ee0ddc3c84fb9a43e3ede9bb85389edf41fc267907c8c6b12740f681eb212a419c83b868300c21d2484f909d0eee4264184827b229e18d483f4f6d9faa3f843418747270e3fa47f581f10eee3e247f2882d06124e244174abd8b5249cc55e4f619ec214c27b5c66f0d5d3da622484009ecf17e43b64f638fb244c27b0c7771fd13d7e03292f090e720743eb46a9874a127443984d909a21aa41568f5f20c2419c3a5906f1f7a41c27afcf451ec23d9c7b287510e963dac7b6870726013d160308f4526ba42227a2d36d20ea1d2c8318fb690e73f841d2849d1e8a3ee47af80651ec63d944398f6d1f7a3dba7b1c49d099e3d9c7b187470cc23db47b7889f0eee3da27dcc3a50562) (ReplayFast.packedGroup 6 0x1aec0258d79111a36ac14f8db70cfa548a446c3010d12016c446827a925f0fcc1ff82f1041e0fe410889a92a4e091c1278e8b005e26f449782d72a5236ec6d5831706022772497c46f0bba178c28983ff04160fe46dc8e891cb639ac6ca83171c820c044e980d5125d3656343803f053a0a7c6ca8e83094a54ce02e9531810e4c9c9c149bd87e60ffc17889bcaa4f0fcc1ff82f11c5a26f29aec46f0a6526f61078211137938b671695271b7138b616982d71c59375e6eb830505fe390a6ebc5e30bba17846e4830123bd26ae108820d0a8204c24d4c3f307fe0bc42f1820f07f2177410889a91bae54c418a9533048e3a2c017851308de26ac6d58da11b5e36c4030935d094612946db82ab1af126ae16b89ab133d54ce1fc83f307fe0bc44d49531062a375c2f185dd2a660b5c4cf8513135726ac27c95359c6e0bfc6e655339b5636846d482ff05aa267a4dec9bd2a653a2e10782111d1554c66eb83f307fe0bc42f185dd0a421444290953105ae54d2a98c5212a6236a416a95359cee26aaa99c9b9005d54c6290820f0422091c0178e77148d54be92880869d1709ac1238643005d26b621a84529357083c10889ab135a00ba73bce7709ee13cc6d74e779b6613e472a4dd787e60ffc17889a9041e0844745802f1cb60fcc1ff82f11c82091c7168db905a6178c2ee94150a261fa44d5914f09ea39dc6eb851d1cd5375e34780691bad3a2e1f983ff05e226a47208db90bc6177423785131cb639ac01f868f00d23a2c71682d30cda26b428184f50fd239dc8a78dd7a59214846eb4e8b9c8211bc735868f1cb600fc321826b04de3a2c74182ab1b2a12949214e8b9c8211bc73580690d1e396c25186611d1654bc4208486aa5f01a43478211041a1ff443e932d04f64e1c6eb82f71cee54ae09b81309d17396c2378e6b09461a947208069007e365415a835f010e3a2c3d691a5256d26a61078211049200bc23786432a5636e472d8e6b007e26a4716826b053a0a7c6ca8e83097a54b634092429353396c01f82d313523a0c72d866d05a600fc2378e6b12fa0a946ca84a52a5926a6462846f1cd6396c251886b135225f43f880ab0f62365402e8086aa5754aca94552d80ba5012a95c2d5137954a6321846f2a520b5c4de55299b5e36c46d4866504d60a7414f8d791b6e00e425e86812101267e1078211133e2674017552785aa36a2a92c211041e36bc33e82492a4600bc23786431b6209ac251829d073235e2a91cdaf009601446bc8da3097a4912a90c193045d48562ff8425242909a61af8268aa3f035410d551d85020f2415a551b83060f3c0ff55198cea15b2a8bc5eb22d61d8aa8ac819104d1b0e36185e4aa27092c1248314aa23180406385e4aa1f17b4a23550da31e0134a6b550b836a06ec01755098aaa17042b7436586ca53a2a83c2c70635541638f87250cb1540e22381bd0471540622381a9046953fe0d58238a9fb111c0dc8234a9f7467c30c54f981e608a2a7bc5df0b45538e119933d8fc21862881c5c329c543b699e85329e2743b478984a5220553d608e84970a6153ce0488142a9e310ac3b854ef8b1e1792a50c6072941535e30394d6a9db03b4a7354eb8a82486aa74c67904dd537630394dc863b1bfc18cc31d07ee0c62a73c17d252552e621194b8a9cb0a041d154c18e7a530267cc3b9076633e2a71c17d0add53862268780a9bf17ec8ac54dd82f6535aa6dc0ed231d53662fc87850c5d535e2159132a89f17eca2754d581da088aa51c71929462284453881b10260b3aa64c4430f125322a69c6a1052553462f5885ca99f110c22c5179887e45e2a66c53f0c55532e20e8224a99310641e6845ca98f01d414854c58bf25152a61d31f22da0e7aa60c1b1074152fe22194bd8f0e1172a5dc4ed019152e60bd8220a8af0564a2b54b7887e45da94ec5fb25390d861b0872aa96b0a0c14683d4a96717e43c59454a963106422e54af8f12512aa56c89922a952ae3c4862e843b528c8c0821ca85f17d4a175271883a49c2280c5010ac152a62a08140a94f0fc41f683ef05020c5c3bb839ea94b0ca41d7834ca33703b48cd54a38d9a17bc3b254a188561dca431c5ef10c5527e272850c859f0fa4167834ca92313b4a48549d851a4a2242dc79b10b53f5e21e8fd6a937048c18a5499878a1162a38c42701d608840b68179011e029c9339470a8f317e4214878508921dcc3bf87810da651e293bc54d24ed524e0739492a92f0b0409186ff089a0c6aa4ac6970d59524e06d802ea923045c064548f84b20abaa46c33106d5522e399885ea9130a1c1ce54878f0a18b2a42c18f03f5520e194946ca90309c41bf546d882251b2a3fc8190fc951f634e8292a8f701d418d5473884e51caa3cc69908c551de2fc944ea8eb451c3b054738bf65092a38c0eb04420bc4175817928df19dc136546d869e204c4538760a8d7110c20d94698f0e117aa33c4170be61b243b1546582f60daaa31c25928be51863b382eca8bf09641b4545d8aaa1682a2dc0eb231d516624a8658a8af1c4c1b554558a8e18baa29c18306d551462fa944f8b964a72a26c075005d512e2a392b0a85b0a9ca165437889650daa24c5ad0c39511e0b08218a88b451c42e544386de0fec176544188861e2422f543f831244caa1ec6cd17e150ee21f845ea87306541c05437823e)))) (q (q (ReplayFast.packedGroup 6 0x1ab26f1c66f0d592d063f5808284a7502412949d389ea2b32191c3231c2d24be02c81cd01051a16024856e89f702f406b432387e60ffc178892f064613ec3428e0b0bba178c28982d713a5202e70784a31c291a1601885e307e617741fe8d79009601242898daf1c5a36a43428db70d2239044058e7710fe136495480a1055a2d046d683670776325a43fc5dd0bc215ba405c69109ae1bba342c66510d61fc48ed883710f23ef46d9851d1b62128c34086a689f7369c191892f00620fcc1ff82f109f61a146f1880b0cba14846ea465d80ba19742588681278d202e43f8e59094a202a43fc65d09621a0443f93cc9bc7147416b85e30bba144c4e98e529353130c2948e688d0b178c2ee851105ae02041f983ff05e239dc0a28acc89f70c8c497803109f6199c34289a900ba50142528c53895639524d4c5e30bba144416b808107e60ffc1788c53027e14a44d44c539cee2b32342c4fb0cce4dac3f887b1064624bc018851d0d0a50149e6805d0a42373a342c3f30d0a199c9b587e9229e0b5c1ff82f1135212942578e571cbe0174629939f054638dc34792c90a423732629c3f3049e0ff41b495231c9126a6333936b0fe220dc01889a91ca51d0673384bb1ca51a16333936b0fda1ee416b80310d0a035c0049405093a19c49194685806213e433886670d2239dc356849d0992501402e8e5289f70c8c34882d7125e00c41f983ff05e2178c2ee85e109f61a1462980510ce6097c15485131c821d0473b86ad09a615ba3a0c691192e1bbc24e8e831bc237946f1805b0cca0eec3a080829d07082c5d685dd0bc205845a085cd0add39062ee85e10ae9314e16b803107e60ffc17885dd1c42016c62987751c62390404085e30bba144c65c871900a6062c64b4c538ce2390434886ad1c4a127433287af88f61b3e41880868d0b0b5c74144fb864624bc1f983ff05e213ec34286cf0ce648c2367c691052a0bdc96e83a905ae0fcc1fe86cf0f5e4bf4404836906420ee4629468589f60c8c16b892f00620fcc1ff82f1053e1a14a0086cf0f5e1484294884f1fba389c27b84ab0a711a166e380bd0d0a1eb43db80d71c8313e4712468580ae00c40438685281913ee27d829f0546388a27dc3230d220b5c9fa84fa901713e47df44fba0ca020471192d71c6613ec9cf93eb1c521d0c71844fb87e60ffc17885e30bba144409f8fdd09ee2b32191c4fb125e202c1f983ff05e20bdc1914deb8096380a191c0311c820c8c6bc804b1b5e38b46d486651bd5201e8ed880686470b5c19188071102476c97582531b0e012c7124e418bc617746dd8d9705ae144c72e84f91107316c04e8acc901713ec17b892f0062202c71688830cce37ae281888da7ae1fb2405c3ff07f213ec18b831b125e0fcc17885e30bba144c02882f7006208344468deb2342390416b8323100e202c44087b125d6020c6f281cb039a07646fb8e49261f0e349504e419b5e129472051a1810e1eb43d587af234a4894404832305ae36bc6d1866527ce4adc23d8db51b7a39dca928db7053e1a5c26992a89bd736ec72e82d709f2316c12f82810536325c65083af1c9d2236004888d1bd6022c3d687af234a1edc40491a11b764c3c72e51a180b201748d0832305ae36bc6d18db10cca4f9c351847b1b6a475473b4deb80b20174107820d039654a48d081c3038237ac1c68de703b2392a6f5c05923424f24a95859303b2077c6f551a18d7636948d08df6aa571aec6d68e4923430b5c27c91a0aa53016402e8def1cda38040ec93c91c9d223602e80091c82223472e8e6d096e549e28f8e789c8336bc6d884b70a3e36ca446c2d70646201c44087b725d6035c729851f1ced220e7168da91c5e0c8c403888125d6389227dc88d09f6380a367c0310bc617742f086cf010e022c02e805903be4df46f992a31c511b3e71680310bc617742f0849d0d0a50340418dc700ba01649be8df30a3e45b40d885111fba13dc5a0468583be074c7148df3254638942528e2689f739046bf868507e60ffc178888d1c321aec716866704a61fb444186cf09f6202472d8e4106460c0c73b8acf0276083460285450a3e151c7078cb3197e12bc744c60b29c51a1672083f307fe0bc4497888d1c3238b42ee85e30bc244b40188da91af2199c28187e9229e3a0c3428dab0e03016c95c46858d7636a433380310a061fb444186cf23b621e43f887b10fd208fc00c801b07e60ff47448db70d2e0a8c6d68daf1cee119c34288710e0219643388dbd06d2548e1a38c9a8d0b1a143438dbf1b6247c428f8db51b42077ca064e898cfa1a9c25e8dae9d070fcc1ff82f118bd39067208da69cd70844106952a9c8317742f1892f0a260fcc1ff82f1111a386435d8e2d04220834720866704a61fb4441880925d61b3c73b8e5b2a56373272dc30506453906108820d1c4a13e46468c5b060a02740988dc69b73056c3cd49a989f211fa446c88d1c31227634b8294911b24bc02583f307fe0bc435d889d135235e44468dab052a19ec34b95231b6d274e27c8cb693530b5c62f489d80a2012c01889a905ae274c6c38de5113a38dc6cac3010d12016c19187f504f5227614d829f1c9239640ec867d1b2a2274993808a9b2b0fe41fe849d0962130c2628e531caa395c8d8916d0d4647542c883a093a713e433292eb110a26f641b847e9353) (q (ReplayFast.packedGroup 6 0xc5c34489ab26de35ea438c0611e590afe8e183230cde35e410286e50dc2191c108820f0ca6194401782bf0a7a1ac4108820f064619bc37086530ca200bc327829f00a6062c395432da43a035a15fcd87065a13bc15f82a31ced0afe438829f057d21c66cc8669007e36049b589bd0fe10cb66c38d990cd2365c1ff83f90bba17846c18317135635ec03088711b0636049b59151257108166c38d970cde0ffc1fc820504f20c5c33782791b060c046cf8767048e17742f0832d10e301442ba432d841e08444ee802e857f0fcc1fe94171d1601441b542798d2e3802102cd970cde36049ea93c909de1b8c35c82051b024f5416982bf04f2367a15fc5e105464b5c9f2939f1b3a35f42d18d8f0afe317213ccd850ece366471687511b1d08166c0866d05a608fc2338d971aee0ffc102820b07f208346c1831706021a24a0a8bfd18a22e8c3f487ed055e033c8a7887110120ea419082bf04f20cb421a840927b14f566c0867b0d2e1a546c18d89060201a4a0a915104f54f26a0a866d007e1fc441b93e908f5470e19191c327aa4f223a0c741095e129472b53e1806e00cc6d453d58cde0234348853d0d594f261b08e14a64f14a46ea51c386c2470c70a52f7817a4bda8e1c69106460fcc1ff82eb0cee084410782470d5e1ab412d802f20db15144744e01853e1aba427c49d109e12949198e68909f12749198e5886c30d844278e0117c314745f084bd09621d1a700cc6b06c1213e1b0884f18d731ac6c684b51b0d36fe0a2813098d712f42618e54909f0d844278c6b097a12c46d78e531c32147c7128dcd05a64f7c4038e5a98d7213c1b08d791b2e360416993df0fda202472d8d7b0a3e2f866c484a31b0d213e1b083ff07f2213c6bc8d971b0e128c6c4851f1af60c6c1828211041e091c237802f041631ac56f8bbf04b6323c06a854119d1213e108820f048e12f42588daf1ca611bc017851f098f01446f280331cba0ffc10583f90636373405e8057060a276c6358bbf13ae097c663815d02c21e4c1c6c7ad01050d861b08d7f109e2f840198dbf071a54b4836438d9b7e35fc1b0884f071a2f84108820f048e11bc017805107fe0fe428f91c3264e1eac3d8914f0f8e21f474084c72792376402b888f1c861a8c8b691d50af238029e4d32919c20c146e64e019bb237bc700888f028e0734721819f06e6472a740ce812652395a99ac05700b2374c8ea8dc2a64f00cc04593cd010e072c6e9805925ce370a836c0331f3739b472993290cc246326dfcd7f06c2213c5f080331b7e1d1c33085210a3a373c83c93cc9b7f35fc1b0884f27aa2f866da8daf17c236fc6dd4be19b5e00e4330867d26522f8443b8db1244a0e626dfc0390a3a54b46d8438d909e35fc1b08dbf00663e6c1c6906d2a4638a2836c3f307fe0bac105851d098e4cd45f18cb301aa15046ae4f9b8d0201749e480870f6221f49c18e249b7f36d46d48663006e2f846d8868100ba3e6a5f0c51d1b7619f4353932727d5213e6bf83610646213c6df8db4909f35fc8368be10bc61774108820f20da143c1918677048e11bc01793e10d7a1b8c12d884f157d4f862f185dd20da143c6bf83610d4a4f849fa8e5709c6502627a8d5ca7eb35fc8368211041e091c237802f00a2178c2ee850f0646082ca048de52a521eb48d293f52a5654cc0a28abeaa6719dc12d86e30c8e17342e1849aaa572cec5bc8b1d04b603545a153f5839607349fa55298066022c49781cb2a4b4b9c6fb53e19ce6502472a506d9afe0d849ea838d1c064f84a91438d8d4a178c2ee85e126fa4ffc9e7805b00ae01647368e391b9e37e4832906d071a0ada686ce53279238925f0c0330d4a178c2ee850f09be2f84a968e5297c300cc5f08e650d0254ca5f0c247041e082c1088c2509ea3f9441c8a2d18fa2f8434087b3005e097c04580511a1a05846f35523a7fe4f3c02b8e810a52374a9fad2e727e9502623780332a4621e443e91a50f625024612808b125e072c9738dfaaa474ca47d38e78a813083c1088247005e01446f48c251bc94fd66fd8c251bed4f869ef93ff279e1fc402b80590f62022c0e592e71c0214a46e14dbfa7c236fc6d4803727d61eb48d28daf1b5200dc331847ca7d7022c04381cb00b24faa6dfd3e108de083c10882470cee00bc6d7803100a2368c6df808b125e072c9f5d2e71b4936fe3d687b1234a21f495b9329270636f46dd867f0d061af46df8dab0e0e494a9f0cdb10d0201746d780392a614f56019952ca79301749ea50818cc2420299ac51f098e0ffc1f983f907fa0c6c55b8ad91bae1a8c8e5916d23aa16441d0829b078a0bac57b831f15954b362f1852a9f1301a444f4e71817a3e22427c529027d14ee2c8933486c314ec1b047478a3a394a1b0c5a906461d4c3a687470bba17847248e5f1cc60d84730453b8b520c8c3a9874d0e8e14ec2ee85e11b0a36646cf8d9d06c319d4383876706c215ba29dd2cd234a21e49c193e1259a469443c93291066213c3a386810a7639b4737ce6f0eee39c229dd3c90a76022a9f0c03927c14f5e02e8488a7934f246d98e79279a14a46e853c98a3a147c6dd93cd1bb14d8e35e9252a5fb15140a252e7841e08342c981c2a50f098c17551a1841e084432a92869f7f077c0444e83841e08449734e778a7a1ac2720c08726c61eb2716c66f09a6) (ReplayFast.packedGroup 6 0x14b498582eb109e212c63884f51ca64b5471b4c719b624b546d54c5b967235e427a8d8696730c8c1b08205098e363c33785e30bba2ce46bc8d8918b636042878d87007e127c96686bd0dbe14b46cf87671b3219a423d882f244a49746c1884b853e4192004c49f007e14e4425884d00121edc06b4c5b898e08142f1852b07e60ffc12782eb06460d8410284c71b6a363a5cfc66f24652ce61918361040a131c6c7866f167212742558b9f246639b25cfc5e325152ce62638b391b6201746bb8daf010e1eb48d292df08f52ce61b08205098e363c19185e307fe0fcc2ee80331672093c43f82eb0a1e394c98593ab1cb92ce61028361098e363c19185e307fe0fcc2ee85e116720bac9be93ab1b792ce66c88033040a0d842638d8f0bc617742878dc11ca62ce414f8e3900b6390259cc211041e091c1058c5b18fa2e7c4c784dd005e01441318de718e205842e68b389b8300cc02e92411b8137ce72e8df31b99370602e820500660d842638d8f010e1eb48d28e23053e3702711c5e3040a177428784c7157204fc2f1925d090e18cc295847b1be7419471b4dc1a4ba121c9aa8e369b7f1a5c3574d91840a0c8c1b084c71b22363a6dece2f1b6b173c9854d91859a178c2ee850f261614aa6c7cdb71b2239d47348033095601746c78e411cb1363e27a8e589b0b4b7ca0244c786c2131c70a487f896e4872263cdbf040a0c8c1ff83f30cde131c35e8791053e0bac2e786e2898f36fc26382a325ae4c9a263c3230cde36fc35193e9040a361443f84cd0bc617742878dbf098e37047288d8f0116077c7094d8f9cfa1eb48ed8e6309ea5054641829f1c69131e6c2887f099a178c10285dd0a1e0844107846f1b7e09240178031064617842638dad1b5e36d49e087ad234a4adc6de87672842062c2b744c79b0a21fc26683230cde36fc3518205098e39547268e7327821eb48ed94151c023f72263c2051b0a21fc26685e30bba143c108820f08de36fc124802f00621a8c1918d8f1c924f5404587ad23b637cc14f84c720de2afa6f9c3ff07e60bac71286e50de21d9c72f4d8f87fe0fcc27a8d8f19060a7c1758e2905a632da6c7c4f5064619bc1ff83f30d5e0a7c1758cb70dca0b4c3b38e230ea238c26c2c87f099a178c10285dd0a1e0c8c3378dbf0d460ffc1f98d851b1e367c3a886af1b320a7c3b382eb0dc921fe2f182050bba143c43f8d791b1a50246c3487f840a178c2978dbf10fe0a7c924487f840a36fc8b683ff07e60bac6f992a31b4e4edc9e4887f27ab39240ef8e56a793388c0ef8e28a76f022c3d691db1c1650547014df38bc614bc9db8da705a637ca9dbc3f907fa2b2c09191b10e7a0e826f9cfdd1c4637cc71281d309ea4edc045532787f21e0a924d3971cef048c55b4dbf840a39dc34a846f0bc6083c2ee85e1042236fc9248247005e143c0289327099a15ba924c3231cee36fc35e82050cde178c1ff83f30bba0bac8e1c50f0dc536fe6df8d83040a0ffc1fc83171b2e0c046c68d790bc617742878d8709ea33a26dfc2051cee0c8c337846f0bc60ffc10783f30bba08446df8dab00b6470c2878d77010e1eac8a792b9249236ea9ddc08724a24ae28e1cdbf040a36cc25b8dae9b7f470c2378e770d2a127410285e307fe0fe42ee8211041a143c99383171b7e14ba9b9d3bb1c494c8602d932125714c9e191866f07fe083c1f982110d7a1b8c35882eb04b6091c01751c3840a39dc191866f08de178c1ff820f07e61774108850f2386492635e86e305d6091c017825b0f21470e019846f041e08448e18247005e0144924805b010e1eb43d591a5229e4ae473c8e5d26e637ba924d1c30422083c2378247005e01440198e3b1c6e378427a93b7011624bc0ed8df5254638f28e1c033238638ec71b8e21243b50548cc9308a38700cc02d80870f5a1eac8ed914f257238bca0a8e5c9cef08141b08db71b2239d471f8e591cee3a1402d803309ea12dc04387ad0f5646948a7847b0c6621d49934e7780b600cc95c87fd0f62021c25b8e5898bb04ec558487f806649221ccc20f041601441ae81f5031908161b08e1523860c8c1ff820f07e60fe4108866f040a0bac12383991af2365c43f8e771b121abc12d829f005e360c18b830127d239c44e78c5d1af521fe741825b00a24e7c43f43998732470c2f1921d0d2a14ca90ec39907fe470c1f9820505d60c8c3378e77137946ee6d58e431c7239c46e44e77848e083c108846f099200bc12d86b087330fcc1ff820505d60c8c3378399093a1ad412d8d9d9d061ab26bbc033007236ba1ccc51f2386382c707803900ba49041cc49ab8d2e35da1ccce190a3e383c3438398840b470c19182050a7a19bc1ff83f91356525418b4d7d9c16129470749aba3860c8c102853d0cde26ac4de86950d592ff656f8afb057f0c7c5674279a3761b82102c5dd040a178415f84d30ad90816108820f064619bc37186510ca600bc01886470dca08148e183ff07f21d9c15f849d09a613245fe8c5d062e09e46bb8d7d243a367473b521d9c5e389c796c687248539de043808b00ba077c7334d9d9b821eb48ed94151cc535f66d68e4b1c92388c02e866d280935de15186ae98bb0844106854502612ff615f84c9238626f62f18532857f0c8c33786e30c8e1ab2102d1c31b2e35e419183ff07f2081437282bf1b06))) (q (ReplayFast.packedGroup 6 0xbc23782050386220c2f183ff07e60fe416682eb053a23dc3fa8e531c6e1a04034884b1c6e14849ac8dcc91ef11bc71f8e690d1e01a447b852126b2375247bc46f0bc60ffc1fc884a8feb11bc1ff83f911ee0c5c7358dd7139e128c71c8dcf1cda4cb43fa8e5a91ef11bc2908a35094638e46e7868326dd22f619183ff07e6091c32984c69107070c10283ff07e60fe4441824704920bac4bd88bd05a623dc7358521062d23de1248dab07f2544c6d082ff12fd22f61058929048e36a406a898d0a8222f2441c3f307fe08144c5804b05d600c447b8883038637ac6d38e0b05a64f7c3f687f1101220dc9a38e1309aa3164405851d0a3e386472d8dc49317083c1088997005d253e4058e0a925b128473f48f79c2a220e0e182050646178c1ff83f90cde135c35886910d2e1a54425c3171cd614ca0e1c205064624b45168883038639d415287908387081449682491106395410782110d4a274c425804b005e11bc73284a308de083c106894f117e262c05484db11ee17040e18991032637ea425c883145a274c10283230d7a178c2ee850f07fe0fcc2f082eb134e212c02486e30cea15d24e9c205125a09244418323145a1af42f185dd0a1e0ffc10783f304220a8414e82eb134e274c01786430dc5274e7ee8e4d07e60ff4024809d1bd20d9c1a28ac49107178c2ee8205125a092428783ff041e0fcc10583fd0422369c44182a505420a741758a8908de00bc024809d014a02841b38a9313a612d44c78de5151629cc0b08ac493a7396471582d313a52a265448e591c5639a427a803f05a619b4281849f18e3466423d4a898bc617742f08c7d151230947f288390d021e7c9ef937c9513394c712868127be198c95f4883910631c45448c7d895212d47294a8998e2220c4968a2d0d3a0a5417b8da70dd209c45448e531be61a0403192f695130844107892d04922a240178a2d20ca369c2f185dd0a1e13d40a088da9513220c2f185dd040a143c6d383ff07e6012c1758fa7151131c6441892d0bc6177410282490a1e369c1ff820f07e60844237802f00960bac6388a89184a20e43cf93df1c052a26025820b131e2a2462c4c71896a263c62f4883864624b42f185dd040a09242878a2d0f2241946d383ff041e0fcc1088e5909ea3db4237802f00960bac71582d311052bfe017846f0a5928b6102892d145a2bfc150829d18e231f46d48db71b7636bc0228663096a46349944c7d840a24b45168aff05420a7463883f307fe0bac2f185dd0a1e14ac14e82490bc6083c1058211041a11bc017809d014a2a4c297813105ee36644e984b518f931c66d98e551cf239d47268fdd279e12e42518e731cca493c3a48e7a95ff28b4102892d0492083c1088c7115fe36cc73a92cd08de4e5c01782f700963f7444693de95ff081449682490bc6083c1088aff0096363a57fc205125a28b463885e30bba092428783ff07e60fe41758d9100924b349cb82f706362bfc6cc812313a5366672c8e2526e6201c9ef4aff9b6e36bc25a8afe9b23178c10782111b1f00bc6c2c46f0a5531c61668d8518e2269a6c2c04b1d1531c64c78c71096a35e66db8c7d85a638aa638c249131e083c1088361167211bc017803100922bfc16984f51f7238aa57fcdb71b76368c33e9244945b178c102892d064619bc152869718e214aa4d3cdb305a63f724c7ca2d1b5d002627a8008925b08141ff83f307f2263c1758aff125a0c5c4d34c7189a21aca4d3c9a7157335e46d349a79b02267a496c92d1c22263c4d38c7d15712ce62f185dd0bc236c4169937c95ff24b44d3898f1c222ce463e8afe96732ae457fce050602386255cc5e30bba17842948db126fa39a49ef87f1106e3094729492d87e60ffc4c782eb1c220c8c55c892d1bae36d44ce89d127be1fc441b8c252a6927466ea82ff1c7d267671082ff1b8d24b655c83f907fe0c541f9898f05d6082c57f899d125a03542e789d095ff384455c83f907fe0c544d383f3131e0bac10283230bc6083c2ee82110a1e2bfc59c802f18e236041698e25096a38aa6c0cac3013a3142638c5e318b52bfe55c83f907fe0c544d383f3131e0bac10285e3041e082c2ee82110a1e2ce457f802e98b74c2c2974aff95122a4c04e8c6695730ffc1f9898f05d6384419185e30bba36ac6d0852f0a1e36bc55c930b1f7636da55cc5e30bba143c6d7930b096a36da4d3cc5b09020fcc1ff898f05d6384410283230bc6177463892cd18fa143c4d384a9155f127c72c49a78416269c5448a93013a4dd47054a9395fe2a4c06a8aca9513029404f8a891572035455749a7841e084401789a71c060b4c42580ab1185269e4d38d7985a6380a63ec32307e60ffc4c782eb1b6931c66d585cf1b5e1a3c24f90711b764c2c3548db698b70fcc1ff898f05d60c8c2f185dd0c8619448e14a2d85a638924c7ce110422083c2f185dd0a1e091c102804b005e2ce46d38211041e091c025802f1c1613d424f88db145a02ac4c74b3988de383a4bec247009600ba427c3ff07f2084410681310a520c5a425c20f042225ec4be802e898f0bac371436189024b32102c205109e36342638e6500ba35dc6d983611b1e178c295852d16724b5471d884b1b0a3f7259cc205098e0d846c78323093a2e7a427c32306c208142638d8f0cde178c1ff83f3167213bc62d8d770a56) (q (ReplayFast.packedGroup 6 0x23543db84ef01d220ec8d28c511a1923560278013059a039c41d91db10d6380a41dc83b107a4ccc707483b8422083402e805b00ae38e46e7831302611ede027804d041a1edc3d680870116017402d80590396394c6f38e271c7237e4330940b261e392a3dbce1723b6197c6f28e250cc60954371834b0cea397a32fd1a5265d043606b810d2a5a3e6a1ccc2cd02010d962848e54821b385c0008031007200d472e8e531a1a379417383651cbe197c9df40d7811a01541cc80d700ea04346bc87b71b5600cc04387b110fa27423dbc08d01ae01d408683991af21edc6bb808d00aa021c3d5914f270a0c0434192431cd91ede04680551b6e38fc74280332775043606b8521011a035c03a8399021a1edc7348db71c7e00cc96a47b78732035c086808d00aa1edc3fe87b11aee021a3dbc39901ae04343db86811aee490a3dbc39901ae023403980751c7237e43fd8e6e821b235473a84b11cc9035e1cc808d00aa008c70b8b390cee20ec7348dcf1b6202f40198c5d279a1eb43d587b7229e1ef49968e3900f237e4086810f05ee0c1473686bd0d3a494c06b82870d7a01542f185e10a5a371c6d986df0b4e150429e93909b8f1af401080231b7b0fcc2ee886d85261ddc231429387f20ff42f087110ece1dfa06bce170cee023401186bd24a61a74010801307fa1784136826b05260b3406b84ef0e6e1b7ca8287109077023402a886d09621a049d486810962368441d8dbc98a3198423d486d811a01546db8dd50066314404387ab229e21b46ff80791c7e3706347887490db385c6ea8db7011a31447388e850d7a015401980870f561ef491280bd167219dc1cc8021004602041f985dd031e21b403f8e870d3a494c3bb84631b671af42f186df0a5a14f439b87350a824e440864b398732023402a93e11af2021c3d691db1b6639a459c886b1c4d36ce9f083991af254b4046805527c20e646bc80870f5a476c7158db7282a39626bccc511cd2317625e8e5298a312c42528e5893a7371c9708e2e931f1cf42d34399811a020403e807707320acc4c7813f157d263e040808d00fa0e6415983f900ee0ffc18a80550a3a263c71f8e211b56274c71b498f811a01544c78e851c5e36ec72e89d3897a4ffa4c7d3e124aa023402a92b90ffa1ec40438dc1061231444c784bd1af10e66046807700fa01ec02a808118ba0ad44e9851d073236cc6ec8dd51b923f0c6e64db39b7a1eac3d8914f10fa274444793af1d09274671f8e43265238da1cccd771b82274425e84c51c6e37dc1cc888f1bca1ff43d8892e93a337046bb8db71bfe38fc4e88e59017a12ec6d94dc19baa12f46e649d38102023403e8c5d056a01dc03d805513a637046ea84c31ba137060408c6b1b6e37fc71f89d11cea00cc05e84c11b67042c73f87ab073224bc6f649d380ee01ec03e80551b6636dc6ff8dd51c7e27444e94db380ee178c6e0852e939f37446fd8db31c7636f401980bd05fe273a6e0c0211c2e1af433b80230d36196403b807b00fa01546e08dc91b8636843418033010e1eac3d8914f10fa1fec3538ddd0cbe1c1c6ed4dc180fa36f43d5914f265a38126ded3cd1b4d3176046807700fa020462e89d11bae36f403b84910a3a04fc55b4dbd9bae130c28e8db59c760bfc6e84c5d87f2023403b83ff00fa0c540408c5c9b33013c6cc4daf87fe0fe499d947b25ad36a639e83a69b47013409e4aaf955e39d26cfc1e7015d366633b82e704d5364628492689b1f04cc0464aaf955e39a26c0c013008e0232638c72706dd1fd610782110fe931660358f6c9573178c9154a938bc648ac0464a8990624cc2516c66b0696427a4e9c033279a02f44e7c10b0f5526a6154939c934f0bfc0e98377281a494413b4997a2a2140a4c8c3ff07e6082c10880fb01fe013c1764487894a121a4c6c139008e02ca4c5c20f0422092403e802e92fb19b4022924d0a0524b62f1820b0bba143407f4639841e08444be410b84821ef48a7827b04ee042c31c81970f1d23de17f8ada91ab12ac4d448c598d654c472a48c39cf24ae471d48bd8be6105c3b1489ba28a114a262c4bd098a395a441c07d272d16ce2d981931bf9131e2f1852e840b0c0498c92b88387481c0b4408d840a220c04680ab014a0ffc10783f30422070c017824705d62ae446141c38386081404684cb09aa220c05680ab093a0ffc1f9820b116a22dc6d38e0f1c26131c17588bd01aa2312263c29d054e381444d8e06811b08140e18883041e0844046824700960a74155802f08de083c10884c7129e2352263c3ff07f204dc6e28315129e381417f8ce0811b382c10281c3110602346d388f709de0ffc1fc803f1c060b4ca0a87ed0f7213ec26348f789de22f67018e0b101701143368c712829131e6e28e6b0a42147c18b82a510150c8e22c8bfc811b070c19183f307fe0814263804b05d622f4046888307f2369c70c892d06360c5c28f82a5129e23da496c04b1c060b4c7358dc5060a360247bce151b4e380c9e78e18917b0c8c33a83f307fe0814263804b05d6070c441809d0bba1b942a887850ee1212e45e884b094612e473348bd9ca639642568e56909724b473444c7841e084426387f58c86191401744c78646081444183ff041e0fcc10888bd005e19443fa82ab098d1fd6108820f117a00bc32883230dc6369c108820f117a) (ReplayFast.packedGroup 6 0xff41d48377134e0e746e684f515e11ede02a80231cca262c03d8077139d0d863f5805d098a385c10582110f6e27441b085091b2204d408082cd05ce021c3d5922513a625f46e692e11cb90d864e8836096730a7c6cc43138422083418980750261274626287b700ba021c3d691db234a082c10892430c661a2c4e8810109de11ec73087771cc5274670b82cd05ce140c70148c58416084407d86dd01f120ee011925e8f6f385c06b866f011a008c01087b70d7a1a4432c883b111f1af46de483b9c2e035c240888f0f6e20ec33786bd0dbe14842e7483b811a0084337869100461af432c85e30a5a14f46e386de8f6f017404387ab244a453c70b80d70cde1edc41d8697248618cc3438dbb280a38044e9488f9c2e035c5cf805d010e1eac8a7866f0f6e525441dc4812376375ca0347b780ba021c3d5914f011a01d470c92b91c091d0623d91990a050e6627783988a770bdc49744c580260234027804d0062035c70b83ff07f213143db86970a761d0441d831b052a0a8c447805d13a22ce40ec8be1011223143d5922513a52f8672e93951b992ce6009808d009a00c47968dee93a33cb472748c58cfe076495787f0911f394c6f38e270e8e392a41dc20b00260234262853b1c2e035c3db87411076178c295850901fe0b3402780311c064254705483b8bc604d429547418d2e1d04716883a8a77385c06b87b70d2e004c29d808c8f6f1edc2628013011a385c06b89d11c6e38e425280311e5a390a3dbc4c50026035c70b827100b6223c3a088c50f6e375c59c87ab229e4ae413d868f1cd92ce60188086918b004c4e8808c911f09c42628013011a385c06b888f118a2746348853a925f1a3c9ad48c58062016c04387ab229e489495c925d1cd921b600985e310d9223e00985e3107621b671686910f6e14ca41dc83b094a12dc732483b98a6394a3dbc3ff07f20c5c0468211041a4b3409a81308a77006400d866f07e6177435e865910da1b7c07a86e0898b385c06b84c50a751d1e336940a8cff19b49b4453b8bc21774009808d009a15ba262c695099a378a1c7c6950cde0d9626486ac821b1a546f140d78102385c1ff820b07f2035c086849d1c2a12c426184bd18d613141b28e53071e004c018804d009e2f846f28e251cba147c18d86631b9a015c1828bbf0a76020c99087ad0f5638dc8ed87c70d4645b48d8825523aa15e41b9815d033e37da29dc1cb039a54921c7c46f1c2e082c108898b1b22040471b8135059a0b9c3418dcd1c4a21d401b915110d50d76123804f005d04360868e14864b46949e18100821b035c0408e17021a11bc1ae8325021a0e3c29d84810e8e395229dc0d7021a0e3c237853b13160134027892e8a77035c0868325071e14ec71b867f00b6021c6eb87b68a77015403e8077010e38dc9f78dcc871f0c9408680d71c2e082c108853b071e004c02a80771076142428e8101059a0b9c043897d133a1eda41dc83b1c750e3e29d8325021a0e3c28e8e3b00b61474294883b9ba254bc447438f8a761984192810d01ae19fc6eb838f00ae021c3dbc7ab0f62453c43e938513a10e3e6e4838f00b6227a33fc081020a213c1c781350cfa38ec02d88c48a77035c086846f131601343308325231a14ec6f493290a3a37ba29dc10d0cc20c9483c8661231a1a8c043808b00ae076c29d852926520e3a29dc057266a37421c7c5e30bba1784a9391de864b043406b883b0f6e004c026804f16723144294892f0cc2463499493831c5e37bc33f940b1d1e393c1c7927905ee14ec419883910121ecc3cf83250116095422881cb23ad14ee99492b7105a3a3429d8e80925f08347128de50cc6397433e86a710f221f48ed87b12432022c4978e4903964c3c6fb4c51809e01342378e1718ba38946f28dcd0cc6015c04387ad0f62476c43e82550d4e0d2c33f867d1cbe39846288e5c98bb013c29a846f0102385c1058d0d243e13bc0a180ff059a35e43d687b123b621f44359329270619fc95b8c5c9af3021c02b8dc49a1b083441c91a50f6621e4043808b2706015c02c81cb0cfe370c6ee839b254131767178e331c62314635e87070cea494a59cc0d70f6e0134009883b021a2ce4043808b00b601640e58de11bea4b9c0ed8e3c9673035c3db804f003220ec08687b110fa2ce462887b110fa1eb48d2846f1c2e38dc4e886bd0d364adc9c18e450cfe19d472387070cb131463d8887d27f92ce67128e210cc21a0c35347b790760434237820f0422262c3db84ef1672314404387ad0f5646948a7921f1c4a38dc123888f005e01dc6e64c51841e084402a805b005e091c7104b3990761edc086846f13162ce427787ad0f62469443e921f27fa38da3dbc10d08de262c41d80d70416084408082cd0f6e21ac3f887b11673021c46ac05b1c091ede70b82110416040417382cd08de262c710805b0d0608140438e2f0f561ec48a7887d111e4e0c3db483b821a11bc06b80811c2e0d760188039006e00d44c5835c8f6f14a46e6435d9c4a379433b8d9905ce09bc1ae82b4821b035c08687b70fd700e470547b790761edca968e170416084473285091b2204d40808dcf059a0b9c02b8e27010e1fac435483b8f6e20ec3d6808700ba383a41dce170bc6082c2ee85e1042246948ed8e0b243e13bc08082cd05ce21aca96937c8f6f385c35e8013009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfa461d2090c3522fe0d48447073921b61fd83ef109f0964176484b862e0c6c05f944c8fd717cc10d47b780ea49e231cc6390a5d1e56302926c8e831b743ca46cf8f4e08ca31cd27f00ee14aa2f1c04f05ce09ba1c2c0390cc24e8434080390cc216d49ab847c87070e141f183828b67016c9c244c5899626321ccc5fd09ca47921b0c06d029a079c0e3435d841e08441ae43238696095213dd24704f5025629e929480ab015404a8d7e812f0f441574095812a025c06bc06b1b1d025e70b80d7012e0c8c0388110864736041078211011a1314191846f131600bc7088e0b07f20ffc18a84b31ba638f417f89d886470c8c7338e650966394a191c3231cae129c72a43238942127c73941119c16384c2508e0e812f02546c080d71c2e178c1078211012e0234262811115fe37141fc82492a26273417f8e04822336042f1820f042202ac57f83f90492544c4bf8e0505fe371204bc3ff07f217841068071012601bc0368091011e0c542d08c67274616ca04acd811c2e083c1088097011a131404a8249005e11bc31c82a5117d02566c082110416025c04680f9059a385c93484ef1186025424e820d022249fc42782f70f6e131c3a04111812e02346c08e17118608441ff820f07f20c54088899d118e23240174111812a12746c08097011a0844107839908de23940174097812a035c2f0807100de026404b806b00da16841fc83ff062a08345588a7115362aec0c985b2812b035c088808d07f201bc1ff806b062a0d8419180710bc201b42d0820d109616cc55b8095160116ce6fa82ff1b850d8603885e100da16841068ad915622b7454f80950b6629d2191c111011a385c5cf807106c104466c080d71c2e178426288c306463a0c038806f00d601b42d081110732212c34889bc8733084410580f9059a49a427784c710d90c8e70b8d810422082c07c92690db6230c46284c501ae0c8c1cc91a1016602c431c846f13160ac41e7872b1c3638543a68e128c7349a470b8211041603e416684ef1186035c42587eb1c563964263c66d0d9d0e666c08e17098a2ae2191cd8124d2385c108820b01f21b6c35643138cda011426340d781ae11bc1cc8d8100e2133c4c587f51d0618e419186ad06250c8e1cc80d700e2133c2378d8113160844107802f0c72023470b84c51d06126c2c9924f07fa0fe41d383230bc604cc2978b9f1c29235607786de864702346c086a5062604cc7058e11041a0c8c05384b512c22804485888f832237c2191c3f907fe0c544c4897f096a36d2189c0b1016607dc15840d780aa35fc1918d8101ae0c4c447853b011a385c2f1852d0246230c3f5488f841a178c108852d1b1e04c229dcc7d1cca128c72a431398b2035e6c0831301ae385c1ff83f9098a0234037806b062a14ec0358dc48a7701bc4a78e0525f20bfc0488ad88647035c70a431381ae178c24e839909aa36041918e69111e14ec71f852d0bc6363c189852a8a77223c108820d00d24db46ea8d8f0a7604c2447c06f00d638fc9b68dd48647223c19188d49187082c10888c28647024c191808c91ab385c10582111526230e17380f8911f2a4c24e85e3064648ec3f5486d9ca638dc9b68dcc8fd7082c10880fb09de03e4166820f0fd623a401747eb841a09247b6927f05ee1edc33186cf0e83394c3a08e368f6f178c2ee85e126fa38843a0c069125d1b3e02287408647178c19144c7a56e0d2c9524323826614b206bc05501ae13646bf40d79c2e19bca4a8e17173e0ffc1fc831701ae0e640358dd7098e0c8c36780910d691b3e1ff83f315862ac415582ea86470fcc1fc82cd0d6a02441568322898f385c06b801307324b34262c1391b210e6602a8d7e86cb0114336850281af015470b808d06ca011c43680d686cb385c3378d9c86c3178c035853281af36246c68d971b0e360c24f907080ab015406b8d7c821b01dc42740d780aa127470b810d01ad015670b80d70cde01541b0869506c9015602a836186c2383a02ac055098a11bc4c587eb098e2354705846f13160844107802f048e0e6401c80870f56453c95c85290f6d0e661cc8e36898f11bc262898b098e016c02b8dc8898f11bc262898b0422083c3f5802f048e468402a84c70d9e373471b8e25006e021c3d58e63229e1ddc964868d1cc11b3e123846f098a262c01c80870f5a1eac8d2914f07321b3c27793b108f62674a0146cf898a11bc4c580d71c2e091c1cc8039010e1eac8a786950cde082c1088101059a1ab44be848d133a09ec13b868d06e61cfc71943998416084471086cf073225f23f5c0d71c2e1a5433784910d59131e3db84c71caa230c01c952e8f6f082c1088e2f1cba00dc4be8087059a1eb408091a52765131e1058211098e0b3408084ef0d9e4ae49bd87f88d9f388471b80370d9e4ec2263c2051c4225f471b40559c2e035c2f1808d0b9e015403b84c724aa316a02ac361011a173c02a80210046385c06b866f1b6200cc04387ab229e3db403a8e39257239b435e86910dbe223c32c44c7898a0d8404687b70b9e015401180d701020ffc1fc898b00f601dc18a813f1aee021c3d684c70fd636ac6d28da1134e36b23f5c3fd07f20e7410687eb1c6e37d46e4846709ea02f446c8aa927e22bc23f5c9cf0fd637dc47b8dc2898f385c1548791098d273e7248dcb11ef13d447b47eb87f2) (ReplayFast.packedGroup 6 0xc341cf46f78dee37e29b4c1b9036600ba9aec12f139e37966f292d780f20c526f2d2d706351b162728de4818b0314362535b8c0e082ca5092cd0d7a040a9acc73328714d5e2ae85e4a6ab1c9c72c534b8fca4d1e3e881e0a66b01ec94a4a418a5e14c42759458947b28f4520802ea6670d9c33c836aa333111c8cc4ddd86623772997c15929ad26d61b4867713694c9e15882b700de472a8c4c3dd23114c86366905490b709d4139885aa63301cc0e0530fa2b645528c6c33123194c262798d7ca5f31064a6752898fbe4a2297bc18f03c1491e34892468b37166c6fe48019002114a973c551207524be306892ea57f1bcc95f52df891a168296bc6fd25ba0c52967c1ad29394b3646281030d323ee2964c7810efe1bcc39b52bf8df2541295bc4210e4a1b643b752af882e457a34fc6ff264a1a8434f52a589463c0294cc33107394a361e08e509c73105c71c528b89265172900c0cb24014a264568764a50308e4039914aa4bf39e411a52558bb614ca90fc421243d494e3f18230a49b1394299524980da0702923c6930f05491690b927f05e1490e19383eaa4771234295522b808e02c290fc2650ce20da290ec0150261481e40a87d69c870b147214fc384723f0c8a552018f4a1faa8f6c42104c606141b35079a0f2478603681c69cfb105c73e51df876a2dba8ebc04705d5470e18d83150d3a46ee03792dca34301bc93c506b80de41aa8ccc1b9291138fe2268e3e9b9f18146e7518d837a0e828b6c191070137ee3008dfaa2cf17bc27b8762a2cb01e48765103a6ce168284fc4310762114a71cd15f22aa056471c50958f1a4032728c44f1ca141e6199814d06cd41c61fd836ea0df102c3b050698e7a1e0a7f2c25905dd38fe37d86f51c7d3f0e0d08e789f7f0fdc3c146c789d61bcc3634fbb87860cc45004fb991ae118a7d3d3250d3e1a8418b416b8bfe10940b54f9b8e5a4c92700c7271c013a3e393917082d71c9c3ba4167891a14c2002c16b000a059a746c5d90bbe144a745c24d1c813a1e27c90c49d0b46043f54e478dfe391a73ed1470fb210842f98a930fd61d8c1fd80cb1cf93a0e16284009d031b244364e7f834e4d2a71ec06b016503de07b8e3c9cfb1b241784d9d8e26367273dc1a1235539e6095928c9ceb170c2aa92989ce717cc3b14129825a04a2738c20f06664582735c5f3082e39ac10c4e6f8b520802736c78d118939ae8c091549cd3060c1b34e678c02235a732c0790529398e0b98185005d2d8e1de83b316c539861fd83169cbf1c4c3aa4e5d886a0ef444d88d89cb3108c9404e5783060db2729c6bd05d9394644980752295393e0ca81e096fb032c3f543a587f60fc41ff83a496572df40ce8b2a9c9b0fec1f883689c9705bc0174e4988e24d7269cc23922ce071a614cb631a72064c6144711866a1c424dac36906d6014413549b1936226d432c47d38fa620a252fca5f14c61962723c44d025e46e2721c4eb0d8d3906199802e9c7f10848b09175066a19626e8c5fd1ba215b271ec605045138ee6cc836e9c731c4c1b747378e761cda385c5fd0a191a7e18b8e370635165e8fd85e50d3e1c2c2cb873e9c6b44cc71a926c874b45d41d28400999f10cc6674e3780ea4b7271ac04d01f938ce12c82b2999f10c46674e31889a46e2717c335080138b60ce822c9c57190431e873e85e70bcc1b74d8588e236126ffc4211bfd38a603c88929c4b226c9074e23910e1baa710c06f0521386e160842100aa45941754e15818a0b2a700c5cd0ae537fe176835186a210026fec44f0f0537ee0c482289bf31bec32c47378e6e196255cc601157137de2ab856c9beb0b149d34df38a7a14526f7c43122d537b641584529bd705646f4c7130ae5379e30682329bcb14f49094de18dea4e9a6eec447080137660c781fc9baf0ef42294c5d884631726eac19d1ba718341184dd18bbe14326e7c421031203dc1144dcd8662363a179c3fb05e5372e193836a9b93108c8994dc784b20ada6e2c2c105d9370e4e694709b7b01049f64be1973e2f821c2c4a30709269e02d89a69b77082ca884db78816545a206c05b1f7d0b3e20682ce9b6b01148f64db38d024e1a6d8c4b51fc92abe25a8fba864719ac191453b8a762aba43fc03710fd121e02e84869b5b1124a604dab8aaa440a6d2c11b29e5368630695209b3b108ca324d91881e511a6c7c42128bd363601e93089b13011484a4d878b6e41a26c0c06125910cbe122832e95ff104c57f47eb882e1faa262c071098935f602293b09af301a4a034d7780f64b9a134c67904d1343620f94be98fb12ec9674c6b80da504a633c42728493176300943e98b717e4a434c59809e47822f1c6770bc5314e30394f098a301f48b64be1820623148a986990e7d2e7e22094fe9603113437d8285230d2bfe2f8951e95bb17c422988012a3d2b662f6840f0b7618648cf950e958749b4a8680fc957344cc93680bf23812ac60c382289527105c2f987d9228e0864a2b9154940310940c1872706d5274e140928893a3139429f852e939f112c0978234939b03aca5c49bd8c1616b40ce8587225e175499e499d8f1a46ca4c5c191225d26263c6810292ff18242f6861892c306f49bc492fa40208c2485c3f707da0bb247bc4230449070e05e803b03852366306819304612326090914a918f1114a0c48c5889e)) (q (ReplayFast.packedGroup 6 0x91cac9559d8c0e1dd2657c417195d37ee2118dfaab3716dcacd4c3b8ab230eaacdc5bb14f937761068ddc95bb104c56e55999cc644caacbca9310cd5656204821aab27092c17655398846398c7459538ab231b2402a558f8b6e24eaac6c6710ce60da2566cacd15f1562e21295050ee91436301850cab135174ac3c2990b3d56160c7955cab0710ecaae552b889e54ac11c461f879e060c30f52fb8ab24beaab8c2c105d555ae123956a8f4f182c3d3822eaa57113c6fe94ff22a655c4a95558184be014a9cad3950201350e2db8d42aaff16dc6b1557d98022bfc5c540e981d200baabdc3312af311241ce4c3b866630eaa08c67728214bee19992faa67b182c99e822eaaef17ac2f685e917d155d62f585e91611159600a80130261157e2b2855eaae737f4227931f047155c632b864d0e7d55be1f687829d0f3a1c86b556d8156050a725c04d1c9555ae12482aea8871084a21556980920dbaab3c3a908a555964c8808caac71024203840b17655586038804b0165557e3f08230aabb182c99e823086af1cdc3c1435186ae0d427b4c3311ed1556e2dd85b7166d55662ca8238953b2a74552555787f60fc41b7555582de05fc0945553866605bc0ab45c78356171c2d04acd95b60c7c5665551a34a4b4aaa7c5eb0bd23112aa6c5eb20dd552e2f585e91a9d39068ba8e410801552618282ff1ff1551e305881c8f2b03b43ca5545a28e218a54eca9d063e2a7aaa1c60b086a1b3aaa0c7e104650dfe218837eaa7f226c119553d88763a22a9dc3b317fd1f2e34487caaa7308a401785d902ad538e305843529c554de2ef8532aa6b208430e55338b761d5aa98c3b314f154be3048582aa5b0ed4576552b83563f0c32a864b0e7d08b621d8209045954a6090920aaa4f10ec46c4307860e321a9c1d38310b95496178805128dd548e1ea80b8a8b301e42d046fd8bfe48343b8428f851e1bf418c4307888646bc18383a901710c1e1838d1c9ce7105c3ec91470fd639cc0659458860f2c34a4d943308861dfc8d9872d060d457e2da819326962362183cbef189a2e0c679843b2a4634f4194916d102e1f64408915f083e0c1aa91cb832422116c6b8841f11b2492c8af53a38e324e8aa90c60118cd526e22088c8860f103c0b08d91069e179c3898770845b450c40a881b045a0c1c1be4c298502526a595cb2b1851462e337918aa93b110ca4e551f88861dfaa38c6790e5536ae3008daaa3df47bc1ca5319878a0f2c19e483ba8e220ec32c521d80d648740584c4780f2472a012c02526312cae6238b2aaa2f19bc15855158c0215ba9adc44f041610ac8ba935aaa2703c40bc822096df0f4c8064b5996de2d62a88c5c725bd0096012801f026148de46b9236907720ec0148130a9e3147490154e585620abc05686aca9830f3c12f80a1055d52fe386833ca97b0ca49d7c439275d52c60968318a94317fc2b642238c0a05e411153e983464fa2a4ec3cb29614fc60c893f081ef109c07b4ab18c02109c0788ab0a933110411c5495880a0d3a111c0f3044549f620587629587463ca868ac324fa541aa44c60123c9521e3968754a2db0ca41d6916c8ecb10443b253278c7a19dc9935387a70e14baa40c3ad069d03de0be80f6a70b35d49c28cbe8e8310a43a0547f865210c49d9951506fd513612d944c8c3f173430f547b885210028bec40f22f951c60138021026151b622494570de61e0aa32c6d30db21cda966c44f041a45d49668772a813110ca04540b8886502aa2fc3ad07014b3636992cca8b31b241774e4f8b6a393aa2bc6590e6e1be43c1544d81ea0baa387c70f0aba0cf2a23c3ab276550fe1408445230d50e62f9941886770cec200542587fa49824e7c18f139d457e2078d7522be2e0aa10c43d293150661db88011b21505e12382490561504e02380faa817106ca4c515f82c2457aa04c41b08bd4ea62f993a8a80f16a497b54038e7a4c929ffc19303c10b46168881a96df0ee41dd8b6ea0d31124834445b887a0f1422d4b599a0e0ef45ac53fd883e52f26fcc281118e0c641fd8df8a7eb04140c793eda7da231a730c22f031e53944e987771cc14fc621c881522860df411693ef84e2041418a53ed87f6274a9a3d3470fb545f68be882527d70ee422953bb882e4eea9f4c33713a50c3e2ac85570679031618780c4a7cb0f1405c53e18e5a52023cec15d02c61e7213cc67504f14f660d8873d25654f5619b8400a79b22848b753c98fbe22b442e53c38ce60bba9dfc1b125654ea69d4916ea7771f648a3915f069245529dbc825276710c4229517f882e17cc3ec914722fd375621c8dd4a2ff1fac8bf8762a763114c389930ea75f0674306838128fe08c29d5c6710e554ea645587a51b214e8e2f9946ca51317cc20b92890fd54d3e027934ea74311cc2b653978e4e26d29cac04f009a0d9a9c8c7872365123e26e84e3091e1aba9c3c533091a15428efc6bf0a6526d621289b50ee92d8e5b1938684d709ac025836696c72d8c8ef4355a5420d5289ec44d22794e1e5b18d26a70b1b346b653838baa161a097c12f139e139437f93250a5e493429e931ea6fb0b1c07084e88387105c8af81c30fd54dee2469102988f06540c88c468c9f193c323873ea6f319d437053758d421cfa6fcc7771bf14dce1258249062d4dbe27591e484d70d9c999826a9bf3) (q (ReplayFast.packedGroup 6 0x1ee406581390fd61f6441a47b98c223ccc25190711be6127481884a1207a12947648f51200e1d74011801b1e6e00fc7ed87b9260a4ddc0588f911f5e072c0a38833106b219c30e88e290674eec41a8fe08f7318446f98f3309463cdc3ae86510c861ee416682d70dc2411a3dcc6111e66128c8388df3094a3b2481881371eaa1d7479b8fdb007e12840168023003600a427d87b910663f84433861d0a8228f27f0d14722aa19a423f4fdb8ca2190c27784f90dbe411a7a8c023003607dc05880b5027204dc15382a11e6e3d547f08ff505a657f2799c61120e237cc24e846f0046006c8109025097a198425c8ec3204656b480081f7016202d409c8137054e0a847998f511fb63fbc996915126d556b6308846f1be6409425c9023129e11c42af861108de37ccb059024a54b454437850718c2241c423792a5201e12a480a52a5893e12d481250719be61842836c46f203e127c8164df3893a192c32186ac94af12f495249b18b521862289c6510c96190c0168023003619540148513147a295c45587a5255e2bfc0ac89b114bf108412c907122d1295e328864b0c86195445e88630d923f944d8451388e211cc2fe85750a2605643649617255d28eead68afe87d7090c12283ea92cf58447088a472075184651a86110b92577246dc41906620efc549461194be184451a896711b628ec30e85a90a7a583251dc96711b628d443387d9228e1fac45e80cb0d9237ca4b3d06d12ce219c3ec91470fd613e445e49678c2228d42f9861d0c36182c304846f08e6295c4b385c712e5259e2dd891e921f1514b0d48db8c2228d42f98967146a219443391432bfe584c2e685c1121e28ec46d846f0a8a588a836c611202241b451a496788de11cc30e861b289216ec3058a3b121e171c4b3561da022407c3128e0b11ad18463088a34948f188c46b46118c22291c2e48a5eac3711bc238961c948f18442d485f3148e5884433961aac3b04842964a478c2217cc52388672c39589620c845e948f1f648a38535148d588eb119162948f1fac45e80cb0d9214545235623820a04846d08966ac3b16a4b0dc5c12c461862308c6110a6a11bc26d84dd0c96190c35780ab2bba238a52fc6510c96190c32a8a5ea47713dc80b46118c22586cb0e4611ac46184429a847308de167c238923b0eee4112b11c60914ad5876b0e85f30c3214d423784dd0b5a16ec48980a911bd58762f9961d0c31588620b961f8fb2451c8b387eaac3b57fc3f1853508de137423884730b4214b40c78105045e16ec29a846f08e214b4b0e80a902422cb2b0ec46f08e622d42e388baac37219caffc7d9228e57fab0cc4f509e63a12b0bd1811179577623985f52bba15bcb0ac71302b239aaaeec4732bb9584e23987d9228e4abc8aa81590e2615d2b08c6271c3e188446b560f81963a1674288bcac1b11c423985fd0ada1c2c28787130d92032c94455ffa2aa37ac95755518cc24d0625e955087170e2c9a046e38d7a1b0418d46478c7a191c371531580de4c52afdc059006e074c0444fab80b657b4418857c90174e641a488348aff13d4405457d8cca57fa25fc4bf207a40bc25490228af715ec7d5857f205515ee2be857b1f651d2e81c874b2005199e33395faac171d3c81444bf897e40c42569020897f12fc2539024ac1314d4298516b882e45ac45e560783ee02d26cfc06d1b3d57fe01f95fe86c30dcc2bc8360ac0b017401a81d90111580e34886b0ac03469433084bd25a55546af495510f5957fe27c847aa7a312f49e855fd8d1e36048a88364abf70b54281427b80c20bfc13d55f980de012c14e80b2abef2c443668b06abeb107411055f38d221a74159427b8d0609ea6d1c0491b450d5e2228356abe30ecc9d955ef8322483c1d6934aa3c713948f148a38072199423e466b8cda228a12bc0410cd6095a0b2c1cf028e010c0b2534f86be4d3a2bbc06d009215daaf6c033010d57ae01b8086abd3016c043525b8d1e496aaf3c2ab1b315796912848aabc70d1c87955e1808a095aaefc5fd0a2557762fa856cabb7107411355d98bbe176c2b655d7960614dc58348a3914611faaeac5bb0c39574e0c884392ab945262fa85bf22910bce210825905e55746957924b04611e2e20f878b08bd514e19883c328a5573e44c906e9faf106c7eb55cd8bda2a5aa9ad53508a5572e10683988e831e1c3a05535aa6a20a29d3c6d1274d572636b87230ee9571e20293eaab8b1e1c90855c38c1216b430c55c1881e0862adfc075113938060c18e00870b01741c24caf881232ba716c4391c594fa61e493e89cf705c473d4de185923782191c041064526ae33889aaaa1f103ca8755bd87fe015436483f305e1528e01b8fdca77b1054a515373808a4ef2425d3731095042e02f810aa8c71084a31506780e6419a452c467114926f639989bca98701eca6148018812200219dc20f067556ee2c990d4ab730fe41cc55b7882a1d82adac5eb0bda2532ad9c413043532be2098caeab6300740098100ab5f2bfc64f48019002086a97dc16f25f556b68c08862ab5710d446c528580f24a12ad4c7d90fd6032c21082f107f62a4aad3ca930fd60fec8a0522d886a48b2ad2c8631591435603d849a9ddf557c30d4ab5956a0ef45384eed9dda128c77750c9a192129486a55a388260862ad0c4250ee9567e27c8f34ab27) (ReplayFast.packedGroup 6 0x446088961112af11946c248e9888e08e229dc4191f81131e4c9950e84db09b417644a785aa131a232c4a714c6255c29a84650b5211bc238853b0bda23a4296952902b604144ea844314d627763c391a893ab25cca718a228e1313d42798f388a7723a44ab85350a76252423887088a77129c53189570a6a11942d4846f08e21bfc2969529232e04144b9953d13b9129e253894908ca17244ab85350a76255c29a815b29b228da29dc64b0c8611bc2fa86ad0a76235a4e4c5ff0f19271e29f94d892cf11c4aef49579cce255a4b1c41b2881238e160844d0ca2190c016801b0caa106c47182f105d6100436486df27fa4c6470d826c92af23a44ab8a63129211942d486ff13ba258c2a2815b14d6192c32186ad146a1194237894f11f9258e4a485ed08de11c4296961b020a4f7c4b9495792ce119249dd0112b3e40ca489c0a90285243e0ac80cb042d23f623884730ac2157c7aa48df88260b5c10d40ad88de02b2384c6052185184630093a08a1b107422c4465895a192c32184650a1a1ab4308926911ae24ec301815b146d1436232853d0a19184670f87770e111436232850d0c2240ba286c64b0c8611bc29a850d09ba136c35780ab288a22cc93486030b0325240ad8a6a8a1b14d4256847124d224ec0ad8a370c061434ac888d688cb12b42328a350a6a192c321846f09ba136c35780ab121e5112232c4650b021484308c11114c612b423785ad20761ddc3088913146202b605684dc8b0312b42378471241614b42c089630a8a22ea2c0c11114c6465c232847108de14b425685810b5a237a2c0c6ff2416160421d811114c6182c23784730b42063c77745818222298c237847312ae16b42dd89d511fa25e42d089c7031e144a232c11114c61bfc2378e13205e408c46b85212416187482288650eee450c3089043299a255c4ea84650b0227843c389c8a99b0444531861d10ca450c4b9811114c612b4305843b0462160446fca310a8a237a056c64b0c8611bc26d80ad0d5d4516ad5914513592726305912f046210ec4e45487924a056c47851978bce465c10588d6a88b14d491c490f921e23a24f9c9f3203d4f7e305843b2a82185a52dc15b14b54eee0ad88eea47311bc0118471005248e4295536589623bda3f0c5af0fc256aa904c435131f4824229497988de11cc0d8898e924f25e44935289a88a219a3f0c7e10c2d49a6105860511ad25e60ad8978a47b05840f051978bda17a449f50c9a41e1f84aea49138b7616b44894ef38d4a1d62776ceed21923bca861c0ed0a1d399e1058e66a0e303b46fd506d9b721e32826c787060d411e3c39214a07b456c4d642298c0a03b41144fef88e654527f0c42b04513f061df8fc09fb703ac6fd4a478832291a7d7c44f29fd3e4630294d49f1b10941b54eed9dda12c425e90c29eab17fc2ba4f518e26521a764c4a51d913cde19483af0e664eba799c5410a19383e23886dd01de465a705c0a9040537e62398df38bfe15ba6dcc20b0c0e235a6d3c86d1b1d291e19883bf06d528ae205909e93e711bc8168df3094641324c9d19f0c39245e47889410326249a47dca2b08de16ec2d6892514b636aca2e81ab036225340c789791426102489791452be10446088864b0c8623ec35649038bee533247dc54324e522ce23884731165238e011801b24d20232253c20b094d044662d84ad022211bc2a184da916708342f24111822228da3dcc2d30f725052335c43f247912b633588e3095a22cc24e864b0c861ab480a48e3916611bc80748b38cd6128425c846f1be64092316c5fb0c5920d6169928890670b541b2480785aa57f2335c66b1be640f2335c66b0946404a3dcc80706411e6e2248df88cd711bc8114631808a19aa308c46f08e6167a2a4c5211e41144e30584391ddd12fe9b2900a88cb18040ad89488223056c08885fb129104460ad875d0222119425f85130a92172425f862a8a93044449d85fb148e18aa289c11108ca11c423986310b9224ec2fd85e4897f150c088875d02b6119449d84a78bf6235a232c6510c86006c014820b1c1624ec373854f0a9203ec49f86df1b4e13e470b411188de04420adc46f0c22056c088c465094e0444707849f12cd129e253847108e6144c25f86230bc912fe2378df3097d144e23884730c4a1792253c46508de40b483684a112ce4112232d61d08de407c8078e0b094e291c809415b8c22127423790711be61ee48079011202a12c42568ec1202620cc289861d10ce1f648a392af22aa22f4389815b03ee1d3c7ff415b8d9200ec0ac80cb08de403c2328023003602c405a81371e9e0b5c03180bd1e6e20d43cd815d02b6240c17988fa906b090411f8f328a2720cc3dc846f201e18448388df3202a12c47609011093a1194011801b1166238c09b8f4f00c602f44c980b5122e3cdc2898f8d007636e2289c01b0046184424e87b908de403c6f9901509623b042569013106a238c4c980b513e620cc06585690a253cde3fe87f1265a4f7c799cfed053a3f624c9c0a7132520d63dc846f201e18446f99015095a404c2588ec104261d7419f8f331f1a058441a891703ee3ffa799c02d003607cc0c64835867e190c32a83490e56406a419c7b908de403c30890711be6405425684b11d8240443f58f310fb204e441a47b98c2241c46f98f33094a128425190311d92)))) (q (q (ReplayFast.packedGroup 6 0x47048a1886513a947068618c2b083a50ec668843b233634d42f4860b141608cc46c8231020a34ec0c7848d220614c48b193670b52319c2d3861919460dd443395451a7d46fe2d78618a3530dd43bf51978a7e18ba8a6c1130035430e220841d141641b68a59281129d419e39c87350cb13fbe2d7897e9f871bfc32593249f8310ac303818729f1044616081109f170b048dc8111862a45cc08882ea9ec714742cf4e318f12547a3f0c6ff1c61185e2f4860d0fc2064c2d78d29166a185c21d886510ce33448a191470dfe08bc4f081051a7e49d44318ca29d17526c61547d382b21f6495741e583ca1f4c2294e7fa28644ba73cc5552535399e20294389cc708ec6684e4b886a39069a582309c7f0ef420591449c7b029c1014e1b8f0a10943b84e0f8bf21dfc1ba87809c031be43798658906312dc4184997806e016c4cb827c85cb0b7c17284009bf31a4c38686589b871a3c9eb923f2bd136e69b3929a8f5f00e425b805b0f5d368e05f804d0035363625d93c09b0b452c1f6926c99f31c9c8d644638bf210ac8998fc72a1a452c11c80bf00350dd634c87730d7a118a197c0612571020e35e869b0cb100ce02b80330105052e0a58375065e1f240cf4c6d914222ac8a187a5038608ca59ac60b2abe185a1b1c4eb0de614ba171c04f05c60d8ca7446b18cde1ac200dc01b22990d5e00d83569667006cacc4ab98036562a544c01b1d1529ae00d953894c7006caaa4a5b8036390237ec01b0df9293600d8e4a9483006c7314a378036519251ac01b26d128c600d8e7e9447006ca2b4a03803651b237bc01b0ded27ce00d92be9393006c52049798036497a4b9c01b1f8525ae00d92c88253006c0944967803639e24aec01b1c7d0e9600d83a48e6f006c39b494f80362ae2425c01b1095253600d93629293006ca854941803646fa49fc01b2a0924d600d91c09267006ca494927803651e2492c01b1b85247e00d9066922f006c93348fd80364832430c01b10c1118e00d84628cb3006c32c402f803600ba47dc4b7261123c602c81d3010523be09b8e3c91c7014484848d795124f9a469d3050ae922ee8ee9218916f347c64d86cd1a2522d633786e0916701bc15293169063363441895ec9117016caf547418e820c8a41dc2a12c0d206615083148e8357943f4465585aa25f2328c1392455192e11b859d0a6118461db9144895b15542df856c88e7006c17882ed017e4742237c0ad05d9087620b80d5043903a61fd83f106cd037600d80dd01d1119600d80e526c10d767d48ebf039a3e2a0f4c01b1b4600bc06c818c82b7056c59a83b91665056e1dd83bd18d9044600d867726c502b600d835d011900b600b888a80471514271401b803618444b9401b9cce00b40888a63003617b4a7181051499006e0888a6300461844016846f08e616a400d85ad12d625e46d5895d0b42249c1d985ff1bf2235c0f48e06803716a401180ad003612b40be8fee80370444531860b005a10d4232846f0bda056c00d815922621f5c3ec914310ce08cc30d81052c11006e2d4811114c6006c6fc88fa895b044453185ad128102b60888a630c1616a4011802d08de11cc4bc85a1031e44bc8a1882310ca192c32884ad015a14d430d8e012b6912b62d484ad0222298c0168a0308e2563a328cdab0045192e0888a63005a11cc23785a1031e44bc3f288190b3e1cb401189790ca236ac32546518222298c016847308de16840c7912f22862194411802312f2182c21a84ad0bda102430d84530a6a02b467c464b805a24cc42f89348c870f0c9a446119c36008a2c0c82b08e31024af84131823e5402016c01b1445008e0988471004600b42dd88f0805b008c2d48611004616a401681891fdd00b632186551b721caa011c01b144611c44a48db90c1e00b401194450c3a21bc415891f077a16042058a6a8b0326b44b94471803600b430788d3116a10241de84711176511490495d48a0b3d8c43344718036119408189c911650cf620283b708a500b601681318222298a016c64b1462190c356860f005a12b400d846f13e6253c47e878c805b28c451a402388ca008c081402988921e02011d06d0037006c2c080228037006c492811114c6179c2f585ed0bd2319c49f8e0f1299008e0888a6300521194016860b13c2008c493402d805228dc3c38023124e28dc3c3802d0222298c30d88652286110c0148465290e16ecae98a4d020a04c43c1873d12cd04c6a4387a71b42296c48b402d88ca11bc23885350a5500a6a4d801a80472494a90801b88ca006c45989e10c02361200dc925003600b445b815b0e8223ba00dc02d124a008c00d802901f629344718130805b20ec232892514260b0493a843f0416106c325802d0046195491c93250802235c6dc91ef067a141443692dc8a0b194432185050dbd3bd621e8ef49eab0efc8f34eef8b76131a724c4430f0520ee328864b0c86195441d8a4d88ca3922509c43f230d0c267fd905706123d6a4e1c0eb05d5259e49a815b1425255e1df8d0c924b04445318e6712ae14d42c08eef0bda194432186e102b6270c49289670fb2219caea496795fe56cc52680cb12cd399e73389489deb0efc9d245819dde532c2c04eef8f0e28da70dc465003654aa6c2d3bb116d28de2329202946315144ab49e18f0e480a4eac5bb0c31264e25484c31de9) (q (ReplayFast.packedGroup 6 0xee41d989e294a7172c939496f9fce299c4a290090812294c472952912de10d4306889b1372063c0ce93a71c96282a804c3a91fef265432686450492091ca724fe7928a3f9ca9488e49fcf3f9c1de891a9fcf102448d8a53228a25ba7f1ca490be2102412582470436032c1754fe1878248fa7d2c5cb12051f4e38988250fa60db27cac24d048e3cf61b48f39ac2a0d9a725c249049a091c1e1929907da39a2722c5eb1c07102c1dc903d10b9376e2f5954d1b6b4674ae14da98b5a5572629ca0b0762246a4fac2d31b692716305920e93734c3c22949a38b6a1ccc3aa488f841a223a4d0c40912f5267e2238249049a06f46d4497b8c1617b42298801104620a40659143104208cc30d81050a6a04fa4adc4350862256a4a8c60b0b7624c62f58618925705648a449298b6a392a47cc78518a5223e2279174906b181c7f0476593b226e418f8a1e812f110c04b454f8e3225620e0c54f0dcd03e630c919f2b65025e04b824b049a107c20089b9111e015204bc6450cae025c07c81c10832107422b87650e5620d49d3891b1f4a27d40b08944916b13542b94765812e03e40e0841d083220d4322865703ee1cac2b941c183821d94125824d0802223e12382d51c05070607c824b004200ac12688b5079a507420c88f91346100410689510382223a45ac0f9012e191412480190496008432b824d116a100404693b70e5604cc18a899f263a391417f8dda916b191432b841d0e564c7441a897b07a224aa41ac019005607c40c640f99372116404b87650c8a195c12384030832107453380f9125226042f9872b259245bc41a88b481f3195ca0b93ab0c9a191400c8247004e4e9c35688b5015603e245ac2d705aa3cf204bc765116a268405c841d0832025c96486450cae091c395897b05aa428204bc645003200ac32b8247012e49943958931263a0b547f54931848e42844988fa4934322d422f493185aa4c0245ac7650496093445a8401116a1164123820b0c8a006401586571c060b544bd913f012e499498e872b12574c047ca48b588ae55ac4ca4835819622ac3d2821a8ecb01548ba841d0832191432b82470eca22d44948981133225ec3958719106922d620e84190c8a00640158657116a115c932892b0e5624c245ac653049200641258657048e009ca0b8f39275622d407c813320123f8c7fb9051062a3d5c1a382ff138924ae20e8419003200ac22b9265125627e44d0929d1d0920d641a8fe69257191432b872b048e41723b2c41d0832092400c802b048e1d944d0897b12560abc04b9265277623e23b2c41d0832191412480190056195c1238765055e025c22b92650e5624c494e93c09263091c82e8930a7833a1449093bb13f14a763298645048e4a729ddc6530c8a05843708f928ecb107420c8403125226044cc85f327761f7c45687190ec94eee4cc85f30ca61914123821b253b1b8494e40978492091c04b4f398ca622d432b82471e7240247f1929d275626841a39050a76f00640108027041603e404653a793ea1c6453353a18dba10a4ac951978bee465a9b4c3ab26c14d8e053956aa6c339cc9db4e4b8c1a064c725534b881e506299fc20b085645d298ec9a10e322702984c8ff0e322482980c9a111f2058449552c993021c644cc52bf8dfe0c5a94ec2d705a63f8a93ac92113f20edc513526984920934abc52678652517a19cc7390ef9044622282c10636082c2138401066e0ce408880df01e200ba92fc727260148fe14091e6a47357dc567494d8636253418a522b803a004c07d4095891a0252906d347255d1e2e220878aa2af06741d787330872455a44dc89b0461470614e91baa34f060c8a4519386620f0c1b5461785924e9a171c433286e33420f2c2e323260b8c8d381e505c6089a0f2c6171a5207946688433238234f419e8825228e0edc57982e30856109c69f8ca31b6e218c3648d350c0247762a0933e83cb2bcc09181e507da0fc437f831aa34f539c5b241e598f20b8c0f291939bf633f20f2caf302460b8c09d8af30c2e34a411d8c2b086a470469e919305c6020405580a71a622d942dc83b703ca26740ac91a6a3270b8c30b8d29080e1014651919319f9398e0c985af2ab9124609082368693112c08f823485c70b8c6158e630c2e34a418f8af301d6328a171caf30c2e34a40758ca3063e470430b8cd105c6181c4ce42e38922087c1718f9115e50b8e2118cfd084e328c2158d3f043e185c69491c11a7a10d469a86e50d9a3e4c6db8349068a41441718fe2892333448ee8af301da34d406c86171a52328c2039133238234f43058435092221944379143105608cc4d6810518f2185c6948a0b0dfe0c641418b3324130ee467e4491a38234f42f4860b0c3614d429b8d310dfe048c2988a0b092224d28eecc6715e51f8608287e0a3832bcc30b8d2928e6328c203944f16ca4a7462e85bf19fa34ec30895291855185ea6586010c2d430e37f92748c2f2d9430b90c31856470469e860b15e6466c6338d35194617a42dd861910ce451c43187871a7d474621f913ea3831e2430bc61729962d9230bc41d0c2e510469e4617a18630ac20e820b0c164704aea886522862bcc8cd903b287634d42a28cd10c2e34c421d8d3b0b7208cc822830520b21464221877f0b1e4c728e0caf30a6a430c615860b233634d42f485371a62) (ReplayFast.packedGroup 6 0x1ebc4be905709de13cc166930b20a516ce80e866d006e4d021b0c36120ad12fe2948f5a871f0bfc05b902b0cda12fc333836520a60b3432385b320964c2c1c79057207212dc44545b38d0612f42d9914f1b710e3e05b838f2055191e27785090f5e40e225fc05b0fd21fc48a787b125724f2c82b84b706c3147481c410b808a0bfca0a80bd02161fa20f5c51d20ad02de05b81eb1d9e129480e41eb816e12746f6868f00d24074022866d093e128481c904318524a7c80581eb0fee476c9b5866706ca1bc479d9053059a416c28486470ddd07ae95c8d8120ae14847ad40b7a03a37b46fa8ecf19f240e426b8c29090212fc1b0900b055a07ac05b4df5806e4b526f6d04b1bda412c251901c9b73198c6dc4ded8cc61a3c8fb4db990ee1a9a6cfd07d203934e69968f5a9a5f34bc6d94cf9a6da3d6c67c8f3b008e2dcc09987e9105e4dcc80e4cf98afe4072636c6ef20b530a609c81371e763d6c16995fd20390d861b08c2895df1fc441b907c86c31a3c03492830fee20f413e836124b502ce57784bf00da02cc05882ad03ce30a480544bfa05612fc156929f2086314e2d2857b18fd12fe25f8fb295df09c4038908301620ab48058c531f660e8c1bb8aee98a7079c614d2bb1f2d222e4458bd1a4a21c02261c67d0492130c79693c70d4e40ac02c887d1f661ec46d1808b1f2e072c0ed90630b26410a599c29d05ce3fec955832f1eb5299e3a7900a88ef13cc33e84b50cc211dc35d8e23105d295e3a9900a9493155c8f148f9a9ae23e42b48c5a913317ac38c889910b9290e215959c947b19c4337876c944f00e400592830f5a0222511c03909764c8a50fc4bb27ed283e00b8013038d282e025938893f3083c49995bc93df543c8cf8fee93d711141608315051a10a44f58933041e4f524f5c429088a0b04ade91eb1f15279e1dc809683a31024411882522861f6489781d10431256e202895a93c7170c92f49df8bfe33e2308c4050c2108762f8821c93bb010c23f49d9896a295a126c24d1bf1270e0248d9e938316fc9a64463a67e118a4cfc43d1ea922ce26c88b293330a8498a49958c0657224c7c66d2bc12606338928e84af0d2c12b43a587ee0e924bac1e517a1216e36a8df48483090442d496fa50234e24b5c75b2779256e1d5947e8d3f113434f495988462cca4a2c449144524de337932692430ed49ac491b876a393a47fc44b26b900f601e940491d710e48b648e588524b3246ac44912d5173e2a083991eda083c24b80dd0b9d22fe8fd861720cd22c627285410a5d223e833877e8ca7107c22183468a0715542e092de868f1e1c8d489e085f3082c1cc424ba64a1bfc30b8736842b1e3490841bd8472453490540ab8bd6322204bc98f0c3100ae3c28e0e804f0fb44644019812e006420d95930d920154125824d0886100200cc653012e092c12380272b260bbc89d84030852109c06581bd0032289c0158936803306f40658945042a02ac219850301de00641d482f913324d8c93a42f9840e032c12482470eb61fac3eb87df115a45541a0834710360be47ea4503928a23ac2f983b9100102ae4a289df005717cc9e487ea804f194c04b8a1f005602ac013402b8d920154125824d28f6009e472824704961fec2818945080610840de89d90866299c2f9888f283222c448d4021875237b200cc019004200ac01388010c9a17b451e48b1932a282c1e48ff6911f10249b447fb884e270a3b2c4451851194e124824b0ca5025e04b824904961d94329c44d257d19160ce8fb48a07194c322824b048e0bac46a9592865b00f419685028e5755247ac83011e9902ae21783ed0e5623941258247089a1d949d0945b05d6032c4ca80ab0752287c4a2864d14851f4e03292b920ae1fec824464d8be22002055c64d0c8a505cab580ab0d591cae20f84430f0e387c8ba4657889a10022d5c44313b9153e2ef85230b3d12b62468db8885b1d24801439f881217c410c41bd837a279a11ec5ab12fd06f64fc8945037a392c4f184311fcd06f64a2821513de27e411e81bd073e4c241e48980873f251410a89ef13f20e7c22882470b76267c21641bd928a08544f789f9073e111c2288249049a091c45f839d11fe06f42dd842d93d6223c4bf842d1ce6219a1cfc945042a27bc4fc823d0bda153c21a839f07521d44ac29268873f08544f7894513f208f42a784351fcd08f62f688b1081208f4735954d114222ac4569143104220acae195f113d6278c4cf8959086a182c4a88233225e017c0a38c6c842b25bc2df895b12de2514256821520a2092412686571f2a0e7c1238a0b081210c49d987d31371195e6298249049a3e541cfc3ed0e7a0e7a10ac4ad12b625bc4a2824d048e24844ba83bd207a195c1b381590e56102422988250fb23f8c10a80cb23a51cae4ba84090ca619144e0845315ba209452487d9042a032c475854d0dc2145232bc96f12b640f421089c107e6256c49083bd12de25d44a28add07322922256c95b12de191400c802b0cae1cac4b785f50aaa488c2564975886a10c44ba899f141d24ae389892aa0a3256c4b7903d8c8a006401586570e571cac0c6914892b725bc4a28ff7075240f41e1895b234e1c4c20489b914cd256e21794ff12b540f632286570e5640262fa84ac9fcf17cc204824708a626e48b58801104a0b5c739931c9c97))) (q (ReplayFast.packedGroup 6 0x40e2033d01d00120a9476780390546402c14f8fe903b219fc3f887b1281a3d6c033902b0a3e40e425b874680cf1294b02400980ce0024767901d043e3e5c02180851eb602bc41c87b3281902be04280af00ce0024767821f1f2e1a5c80e825320a61ac4192849d09a6402c101874714e23fa459c813a84a7002476780851eb6015c0578067043e3e5c34b901d1c3a19949f3904309a64aa482d89dd273236f427c84a51fd23cec815804f00fa4242042c0af00ce0024767901d043e3e5c021851f2056129402e80850f5a46949cc905b0ce236fa057d039001202bc8058ecf043e3e5c80e84b70e8e3fa43398dbe815f002476791f91f66016480e84b700ce087c7cb8043010a1eb48d2939920b602bc79d934f20fa3fa2057d3712039019e0048ecf043e3e5c0ec81cd201647e47d94009843e3e5c34b8e1d25ca3fa40338f3b00123d6c0578f5b1e7640e480e84f5017a19b4169832c815f135c358905305b2407427c804309f61eec3f892a904ae416a004c0671e76407470e92e51fd219b4037889d0d2e46ec10f8f9720ca415c004903909ae1ac482984f925d6221441b89dc80130b4c80e800920564dfc26893bf2619019e80e8e1d25ca3fa4336806f113a1a5c8dd844506e6087c7cb80470626094c832830b0266212c841938d015e40ac24e84d90346410c7d9806708f50c4e26b898c84a73d6c02390390626094c81584d10d69094e7d9805f203a38749728fe90cda1a5c8dd837300de087c7cb8481093e11ec82184d91076094c05a447b8af62292129ce1d25ca3fa410f8f970d2e07f412984d92552416a189c047203a38749728fe90d2e46ec037821f1f2e47e4805940f2056127c95d4253a03a127c189421f8d2e092410f857904a63b3c459806f237601249bf9043113a11142bd81e7138631ac48f914a84a7094c81c901d007212dc2648fb300b215dc7f493b527c6402c82d81d30cd202143d691a508f613cc27a905316723cea2bbc253207213247d98059203a12dc01c8697010e1eb48d288fb1ed6414a264c25320721a5c124901d1c3a05348fc80791cca402c47182f71fd2132481592a32086077c2bb8f5b1b4621fc79d4577a03a12dc01c80571062022479d87ab009a1ef4988802e8993387403c88e31fd240741299039096e00e402e808707174a0c3d64253843e1a5c80e838b1d9e094c26984c9208640ac2bd805d23f2402c50f87bf20b5094e129939f2085094e1c58ecf203a087c2bc8c512056129434b86b120a6092470e857b23f201e480588e30caa077c7f48f5b04a630a21c5c21f0af222cc26b937f208615dc2bd421f8f8e4ed47f4821f07163b3c26b89988717407402291f91f66016419288390f664e7c82184bb03aa0222192d01d273e26ac8218c7d20b5087e80e821f113a220c037902b1d9e12946fc421fa03a1f1c9da8fe90cda01148fc8fb3043e3b3c4cc849d09a240ac033908b0909087e81c901d0f8e4ed47f4866d008a47e47d986971c3a016425b8a271eb638dc185838b007a021c4be8f3b0f5a0b3405f804d043e0c92513d01d207212dc0408105144e050c55d8df9091a40aa513d039020a407425b8081156d1f1e80e8c7f1d9e1f1c5138d8d207212dc55bc143156d36365138f5b0f8e31fc76786558d2e407470e8d8d205601f447185171fd2195425d856120851956358905300ae195480e4d8d8d2e1ac4829901d094a00e49e587ad0f56476c912883325c23fa49fd9056944f1f1c63f8ecf0d2e407470e807520ca56fc47190571fd2289c81c851f0d6240ac82984a500ba1a1c41992290911289e80e84b71ced1f1e63f8ecf2016092480e8e1d093a388c81584cd099201f497f90432072238c1b981df1fd2392c2bf8f3b1b1a368c3d58fb30f8e0164513819e9c9740743368ecf03be3d6c02b93f29c4731fc24e8df99d9e017480e8039260e021a63fc24900de012444e82f718fe15dc0a689c3093a13440178115205602ec7ad80631bf131fe037889d05ee1a5c8dd84451c3a4b947f48049049240747d983a1066e00bc05d8c7f093a135c26890392056019c6fc8f5b017e383e2bf8f3a9bf34bd42424c7f809201bc34b91bb1166410c80e80b518fe40ac9df937e98ff120425085a518fd37d61558ded81663fa26f1c75120b536e60598ffa99f33ecc6d18f5a9853368c79d488d8e9a410a445d04314ae118437747afa4ba3fea377c74d20b5191e82f82e985d2416a1c7c66705aa2232085c5cb0aa103f60a38a2c816f079c7cb40b3a03a02cc1c79038816703f47ad80b7205616cc07e8f5b02163b3c05b902b0d12191c2bf8f3b008e04cc83f904b09a202ca323c0fd1eb602dc815810b1d9e387424e84b50966412c821869526fe56ec2c68fb32772019410282cd05aa0b4c8298f3b0a164aaa2d9c52920ad0e3e07e8f5b016e147c81540fd85fe011407e9039155e412c1c7888d06c90e3e05b902b02163b3c268869505aa378c82940fd82163b3c1c78f3b008e018405b902b0a3a04e482b868925721fdc8ed866706ca414c166850901fa02ec438438f80c219b405b902b05a6505405e87e9065a453c27a92b906c1042e05b902b006e40742d9904b0d2a191c25d84b7208640e48ea851f1f663d6c1c7810b1e75191e2d9904b203a19b401b805b016e40ac01e8f3b071e3d6c28f90391116) (q (ReplayFast.packedGroup 6 0x407401fc0392aa1000601e8009209600fc7fd80b31fd2000481c84d5111500060009053007e3fec0598fe90096091c004904b0d0640746d88067155e3cec8158f5b026602fc2f182e700e24aac948850b12b10006004904b007e3fec341803d203a1984353827b10f221dc7ad91a516e640ac26590391f7a000444f85b2807f00f4004904b203a3874037803f0cf61a0481584cb099e40e48218089015e414c27984a71fd20a7484686790ddd02be004904b007a00fc340902b0996133c821867d20ae0024825874d0c8d00fe80e800920964204004904b203a00fc02180451e763e5c7f4829d27c6366482d905314ce118482d8e1d18b20a5c82b8009209600f4057903909aa2232057c009209611dc80e405183b23e5a01ec03d1d9e4074004904b2c020142042c51f1eb50176004904b0cfa07aa028c879107a1eb480e803d1d9e00e4004904b0cc24ca49e590571eb614a4815838500ba1a046d9904309124f4481c857903961744313905e807b4074004904b0cc2119c0288ffb00de02148158681015e00f44c393171f2e010c05b883d10f236cc994903920ae263434e906520be3cec96e82951eb6189c03180bd091215e42e894e703ee07b423e8b9d269220e43ce8c6e816f407405780511ff601bc01e93171f2e010c004865f209500f605780511ff60024825829d1fd20a84805874f20b600f42b48f96815f002482580511ff6410c05782a114ad02be82180890012412c0428c5325e2295a042c0511ff631440578593010a4bfc44180b71fd2012cafc8a0b292e190c13340b7815e01447fd806f010a4c5c7cb888325fe31442c980b71e76011c41d900b26924eb2042c0511ff60024825901d053a0a847f4900b016e3cec0879039029a415c042884d0a7213cc3a7905f05d2414a0a6c0092096407433e932920fe21dc7ad8887060a18da087c0511ff60a747f480b71e760a8480580af00de0024825901d0a3a04e482b9305265222ec7cb40b78012412c80e93cf0afe0d82057d043015e01447fd82a1201600243a9904a815f410c04480511ff6314403792ff277e02d2044c00920964074023804b1e7627d47f4405180a240ac044936d1eb50226004904b203a1984028902b1f12415c03385212071019e004904b203a1984697405181663fa4025800920961a0c80e80891eb6014403388ef1e7636c481c4089a03a00248258661155e018481c889f03d5014603880b31fd20144829804b0012412c341901d0cc214a482b889f26520004032887910ee46447d991a5229e13bc5998f3b1b6240e409b92f3016e02c2028c0b31fd2012c123800920961a0c80e86610d4e21e443b91a5229e15f479d80512056019c153900b265a3d7c7ad8fb30266368c9bb8f97105a410a033c00920964074ab084c5026640e45578f5a80a34074004904b0d061aa201ec009209640745779218801300247fd8ded007a02240288ecf203a19cc02593432056019c82184d9021e3e5c05781f708c202d4359905b00d61a449cc8f5b1e8a415a057c0511d9e019c82192ad1f66136401e8089001202bc7fd410f80a23b3c0339043255a3ecc26c803d011200247fd93b5015f402c1d1837718ed019e0578f97276a019a057c0511d9e0224057903909ae1ad2057c0511d9e02249a1902b007a00247fd901d24ba20f48d2847909e613d482995e71e75019e805808927c6378a01ec089203a12740339043094240ac34a803d27f23fa2044c0511d9e00246fa8ffa80cf127401e8fe90ce6019c99b902a80cf019c01e8fe9093a407424f903900120144767804b11de19ccb0183091ff6402c9568fb306ee0e8c18c8c6280cf00247fd8ded00a23b3c156901d0ce64e74815849f273e40e2028c0091ff64074028900b00ce129425d902b208602cc7f486731351019e028900b203a00247fd8067021e3e5c0a68fe90552022402d88d70cca02ba0a6c05b0cda235a087c051201600247fd93b51bd902be3c890528113415c0338051201600247fd805b007a3fa49da8f9717a24cc2033c0091ff637b40338fb300a2402c0048ffb00b6407401c93b505523e5c0e680890f5a1eac8d2914f27321c0482d9057269e1e4479d8fab20a5019e028900b00123fec033803d1fd219cc15487012462415a033d043254640ac00492b51ff501460048ffb00b6407401c80af00a21ff43d88841081a022482181d31f664a8c03340afa03a00e40048ffb094a12ec25b902b208640e4951851f1f66269c7ad405180123fec80e8039043e3d6c02889a71f6501460048ffb00b6407401c821f015e40ac04387ab0f7a3d6c01e8fe9254601ec82180511f2e235c319887480a3091c0048ffb00a2053401780bb05fe043a10fc0af205600247fd85290e02415a057c0091ff6016c80e8039248200243d74085a34a367a033d25d205500f66dc8009a03a1a5c00482a5053e0a8c7678fe9201600e401e849d094a12ec25b902b208640e4951851f1f663d6c0e9940d0f5a476c3788c6c807b019c7cb901d00120a7c7f4866d054a3b3c01c82a320160924042902b00ba00f479d821f0f5a46948ed8d7d0cce0d942779053059a02ba10fd01d00724f2cafd8cf8815f4c2c7969056810b4074004829f1fd20e2c0338f97203a00241528ecf00720a8c805829f1fd209249e595fb1eb63ecc28f8da31c1e) (ReplayFast.packedGroup 6 0x190e0ce8dd523fe1612319c247046d1626111844f04f5022e04592730a8e239a27ec433086a2552045c08b29b214d427e408b8116251c2df8a550b52162227ec08b128e17c4233846b0c6628340ed89bb01aa13f442487df2b2918ce04589470be216fc31986430b962472321ca550e6610c40ca84a7242a27da319c08b0b7e16a43c28a55128e162653484090b96247426483bd275225c451d89f7041a113c9619281137610840c7920d02b215fc5068f6906620c440d9891713b6098c21993b106dd15fe23684690e6628ac2bf85888117172c2df85a909de022c2338469123a295426483bd12e2113c62e82392502452c23189f70afa29a43728719137617bcae786cd0e5a37f49c090e48c2f4e2c0cf45e38e26290a264c60d099247fcad545cf8e6643622d9c3f907e600aa2bfc857105115f62fd84270fba0e1c899457b87ba24822bbc331078636b2243c4870e263744aec86c92c1e484a244c48910a616122b4c8630d9a150e454884709fd14e638987630d923742285c70b03b21b5c6fb80828a0f0824236846b0bae1f9c11844fb8c1a56ac2da87e510aa132226cc1892291135e20589ac89a31cf494d44cf815207ea266c7772535132e50a88d129b624e2264c46d08d2064c2c244c58832495a261c37b132d12fe0b587271c751266272842b132a3f0410585ff0bca292414e86170ab20534094937d249a126401744b986623e32253cd91240e499a244c46b08da1e62243c5fd1cd645540ac88ab240241ea23ec42b0c0e2b0a23dc3b3076a0ebc5ab4479881637bc83740bd80ee22ba05bc0b7017911de1c889810b560f4a239c2d304710d1e221841f0c060d1a113c02f031a037c1134465823e0c6213bc53f2671021635e91de80c30bfc0308276803300640424461803227aa206c01913f10d1e00c834687b3006432943978032223a1c9c019117d092e00c824a871700642e741bd803206f21c3c0191b45020e00c8082870b006470043778032419a1bac01906e900ae00c802a822300640884361803241b21afc01908e50d5e00c846483d300640f440dd8032037200dc01900350d1600c8356865b006455c4325803229aa189c019246d0c2e00c8a628613006437e42e980322932173c01914810b6600c8a3685a7006451a42b1803228c2155c01912890a7e00c8a02853b006437b4297803227ca14ac01913910a0e00c897884f700644b9426980322352094c0190251099e00c896684af006439b425380323ee2124c019129d091e00c8948847f00644a0421f803224fa0f5c0191269077e00c893283b7006449341d9803223f20b2c01910c1053600c8658805f006401740fd808203f2087c5e90a2503ee1fc8780817b1c2479840bb81da18140908d84816f24ec384923a816710847b440af8bea52aa045c5430dcd02263c69054810f15542df85a2810b25048e3407d850652c2033c2b500960ac202ec39707261002005c00b00ce40dc03e856900b901f67c790110086002c155829f0552019c7628ff1200640dc02e84cd25463eb44d38f5300ee14a445790350af21f2a005c00b276a19cc9ce805d0ae5002e33993431d8a4e748178e112006077c03e901100ba12ec01c90371446002c02d880b1fe2238c7c7407d80ee01ec0a1820114e1019e155829f05523b147f8900300ce4a8c7d690110072269c7a9807723e201be3a2800080cf0aac762829f1fe2016c1549003205e287c808405d8ce6091c808902f00ba0aac14f82a91d8a3fc480184bb007210343d687ab234a453c38092db206a00043838083114640ca02ece1126864f8c02e8ff100fa4bfc44e9091088a013c0a2806723460e1c1af826903f60f64172919480cf40bc7628f8f03b6080c538405da05e40449a18ec509764f8c7c7805b2662235c3d58633229e36043808f530a5240d2028c14700be1e3a004c05f017a1e5a000c0092096407400084bd1d9e12d481c84a32056147482b849d00ba01c425c904300ce402c0288fe900de1fdc3fc888111121d3c82f905b010a414c35d92eb1e76263414e92d91ff50216313851d0ece39243c6406f8012412c80e8001097a3b3c25a9039094640ac0288fe90096147403884b92086127403785931f661f4c7fd86a32bf20a748e08883016a190ca4b908480df0024825901d000212d481c84a3205612746288ffb0a3e34e2028c0672016000424e901d0012412c25a9039094640ac02e84b9208612f476784671c3a08fc022806f03da07cc7d98f97028e48641a287e90fde453c3e2935f02ca3fec1098c510a3e145c7ad93c500a2017c79d878f008e04e428380bb01f501be000849d203a002482584b52072128c81584bd1d9e01c43288f3b00a30024825901d000212d481c84a32056147482b866100a1019e004904b203a000425e8ecf096a40e4251902b0a3a415c03884b92086127433081f70ca23ceca168fe900a34dac16987ed1012396c042403d854e02d2000d01d00023b3c01c8009209601bc43b887d244a1ec49e58f5b007a148428f9057205619f4243403d80023b3c80e803900de21f43d893cb1eb621e48d280671ff6092401e80092096198481c84df184a14a4043808b1e76415c02c84c31f66402c6d1805080df0024825901d2652415c0008ecf00721984353868120564f7402b84be80cf002482580011d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c446580a7050e364c6c591e9027d13fe389945289fb022c103846d08d619ea268c41f0f0e1dc2249c409033a183444d42538ab61c4207dc78101f60fb412985e50d7e1dca233c4eb0da644b2114c5c3018d061e6fe855509fa08da063c5fd0ca1022e0c3808b128608a40638a4f0b6a2454a658a1b08ce29942498a3f0ad2539c8e280cb0f39124e0458187128608a40638a4f0b6a2454a7688e088cf022c0c389430452031c52785b50f2d031e0458187128636ac0c3808b0aaa08a42d489150b7a28cc268808b030e031c4b68209045224542de8a331286082c30085550bca16a4503843903220ed4233841d07b2110c532875b09fe05640c489f106521c64208834f101e205440d926705721cb420094f70b3e124c8e444ff830e022c938894288cf061c0458915045216f451989430c0254240458187122a031c4b68a07076a064411485bd1466250c233846903120f4c27f81eb0926400227fc01d238e3f22063c187011608a448a85bd1466250c10586010aaa179496184ff002a031c3d947cb848e08d23e3c53d0e15061e0c389468f7f14dc30d40958aaa025427291b7070e484a3dec0e101e600ba373c77706e915fe338866f1485141e24b85a08447152caec850e830f088c11481870a0e44dc2d68a588a0f36ac0c344ff8c0206ec0f59508830f16ec62e8601041616a4491890129ae463c2db85ad121a24442aa83d9030e179448488f3018615fc202860b086a07ac44d849307cb063ca2e42238452088c30085bb07ca16dc2d6890d2a1224421f2cc5d0bd61d6c2d4846d08d624042db85ad10ba243448888a1030e23cc1049546837b113c0de422384520f9438982230bd6119c23591c5044a539c20180cb0ec222a442384ff0d9a26ea1f2c2230bd616b48e294cb29ce39d40658a19135e1b341f24223a9962884112840302fa17ac3ad85a908da11ac11182090c1610d4283881d031e208cab381fc844736ac11283ed29ce1ef411180e10b5a1b9c4b447bd8b5a28e2013c02704491eee1d58478830f15540ba81870f6636ec123928b005d1ece2aa8601041608dc6c2932b048d1ebe94486188f57082c8f294f509da07aa3cec3e50d9a26ca114c2290e111e5e89b89148f23170494d47538c0e46b2358c73d0d6241a23a7c18913bd08a611485e9148a1d4c17c89468aff0ee41de890089fb14a42d342298452251c2bf8a69128e181c1ec8753128e13f4303820b08da11ac33f895f0412182c7db83e72aba063c89b89092ba627fc39e90690aaa1794358c5230b4d13f63a989470f2213f41ef860b0d6113f61d483b3077a1e5c47a89070e7a11243a78fe1274a23cc27e95848f2f53744a347918f220f7c30589710cfe251a3c8c3b913ed1d4e1148a548ddf181c1ec457f8afe022c52786ef12d254a446e457f8e121bbc4b8844f0afe10741b0457f8afe1d74045878c8aff11a42bf92c28e9f113c39e918c8e9b1a943ab47478f1a1dfa384c08b14c11bf6236846b0412182c7db46f78aba06d40b9938e8ddf182c377459d881657c22bfc8c50b2a167488945438bce0f62114c9470452239a1f2c46708d6150c93e42298afe08a404594cb02fa44dc8e2822529ce0fbc1f680e501b21bdc1f28569149617a45324569811617ac2f78a3e87cb032c045846708da11ac1f28a65147e25b44d9875b04121834366881d108a13fa1f2c6090ad20f943048a290c86284437e87370e1207e239bc1a3035a0d5a384c0a713351bf61d483de8ad315a44bb46f79cf6162415882348d07162411b45698196039406c80eb0ad20ac4248456988ce11ac4a9856912c90f963ad83e48aff08a4a76857e8b130464089802e8aff08a42bf86830c12162447686ef841211ac23685eb0eb63eda373c2b1047116262c488b88d67110413d464388da11a43214683811623822bfd137045308a448e44cb823253f21f2c46d08d608247db43df88da11ac30c83e510ca0f841ef881c845308a40c9868312e113262f58db510b9122626491e287cb11b4235809707ca0f9c7db42298afe251c244822908d211b4304858510aa21a430c85eb09961ac633f8970899725dc3488a28845315fc234846d0c12161442a88690c3217ac2f48947091221643ea822914d113262ac826684530ef40f08159045219fc4b24229885608a4473448988d211b4304858510b21f543f38209099208c41f384890bce17a42f584cb127224f41a3894a899708c421784cb273605640f0867d875214322bfc08b128615fc4b68209099218340c98a1b11c21074221808b0f2a28fc33e946914c919f63ad867c8aff022c2278361085629943488a1b24164b0c039818f0afe281c0d988e106ae044c354c1eb25251a9e0ac818702ea07840c782828d47111c1b0465982321962348c41d08820d82341c18f258519fe961918f29ae0e1c90544cb899628a2045c08b0cfe2882340c785236519fe3c485f50c5e53c42338469201d19f62f784888cf74abc2f98872891311b423484888cf3119c70644fb8b7e240a045c4fb01162912336d2470d59199690585292ae519862a693528cbf1e1490a4659822607ac7c844fb8bee14fc31593530b96295448e84fb12e21956a9488e68ca7451c3ec92af12564552328c4e523ca15541088651035e125ca2e4651847e15ba323c00f001a001c0b487c30719) (ReplayFast.packedGroup 6 0xa5248fc60f1339247629e903a8b37482c093859b01ea091c961459ba4164b0c272820d123a180c8b885e5052e166a48ec44f0f1a1d1c08187390e6a14844528514922b180c196491190b60dda483c29d072523d639e83a2919f17ac2f68bde911319cc356483f88e22bd235cc3d308f640320f3d0212062128c80841af8af215540d788cf0b8623d424e848d25364b7c0d8902d00c620f441f91a51112079c81691b30e6a0a647fe868f06ee0e1435c92d920b1079e24e865b203e4b4c9798ed103ce3e6247ac8cf0b86031c23348dd8d6e15ca1cdc48d205a12741b9929b25be0e6c9628ffc88cf183c47a41af8aaa183c3c685ff08ce23742e192b30b3e031c0d78495120e4a6caeb85511c224792483c5ff09d613b40ec823f0ae12376307878d08ce243448383d308f616a4703839911b9243621485ff20d21bcc37c890983b21dd47b0887888cf10a42ff85550e6a1ce43bb887908ce120a483c5ff0aaa167c2b684950e461c740ec8901870a119a242c4290bfe1554106920b0bca13ac2938dfd0e6a1ce443c848383b21dd2031c48524ba120c0318ffd0d0e3d74a00905891fb183c70f839911e923ee29193c491cf183c47348f5abae4b9a25ec8f5097a128c76444bda04a12f476148f5a01e40542588ec081c7099c071489f841e4d5a071c89f01c600ba32bc2c10cad23ce21a95c691e307643a948efaa6229ea476c3bd2a59239e2a895d7205d1b3e30586ce91c74d9c2d348e1837e1ac246ec60f08f60f4c80285c10aa2575c80148d78c0e109c14b86f9148621e4373825291ab43b429987350e7213ac43c832c91a3257442548cfa422233c23dc47b117d232e60b885d186d11ee23d88ca919f48445b748cb877a0ee45aa43a7a0ca0e9a45fc47b16ba0eec67b48bb8b7629ba45cc9cf03c122ce1e093a4874f0cc41d348a58db61b540a6489f913e00ba451cf1313b24d9487040c98376091c48b80c889a7134c159489f922e13a22edc5db019122762d48096911f1014a23488d90de069641595c681e306bc0d240df81be03c2445c3f72502245a442d47d29a639220d2c1a5005d18ee3cf863a910303a4a30836c90ff09648b482ef0ece3932078c0f1005d18e61c2863890fb2c0443cc6d90da60532430c3c104b20cc44308ddc90ef2cac7d4467b81ea19ea439c42907820cc46c78e830e4a1c7c155486181d246648f682c302e600ba42cc3b326c1210616088408e1b461c1cac3950e1a4dd242bc40f0435214e51d8cba909b1e24a1a48499c8a344213dc44f04f6211e2139512908b182c62448418dfe1a7c509483b8bd6186c8ce886290631f64ad3417982f203c4afa482d8b52056497b480d8bee14fca4f480b82ae00ba028c2571189001e00380508013001c00441c3800e070a120c0070481004600380108f1f001c3c7463b800e18ea3c9c0070f251fe621a8433181d02de05b893a815f481443d8521015d1f9e80f87dd8c4e404a384c4230e111f562f98d9086c3113c1b047d39b8e4a3471941c79ce20c440e347b3863e33ba3d6c5bb077622623cecd192a1e2faa3ccc5ed17d91e5e1d88e248a7314e43b0477185021e6c0828e608edb16ecae947498bd64a244a84711889e083420f89e10f0e2f8406292e911891c262fd8fc7226601342238473017e452a37ec43d078a1432361c429005519ee30184e50dba3a342f24679884209641988f3c8cab58541b446518f0e4d6a323c3bd012d190e13283688c2f450c2ebc82310ca2284229856992621d44aa644fd8f1246ca236c917297511ae2f987d71142237c45e4469ab2e25421f3c54f23c9001e32a800687bf1f5c43288a10fd6459c30d4007800e25c2045c53d090d020e39e8ef4800f001c04587090bda020c37e875b14d1020e1ef875b01050f7e003808b040e11ac23687090bda182c40688ab07be0ce4389915514d10f7e04582070e12182c2f6846b08da175c3ef800702b213f4ae089fb030616ec49143398b5215ca041ca69000f001c04587090bda0f9a003c3df0aaa17fc2d48007001e546400687710e3a020c3be833901f5020e1ba80830b3d003e2aa85ff0eda1dcc391800d87da0fcc1cb86c30f01001e2b483df08d216a4384860b011617b4103846d08d616ec00387e30cf21e62003c7090c16022c2f680070c3614d41ef84350aaa17fc8978233031e04148f987770e6a1cf4006800f27d500362aa85ff01161c242f6800d08e2003e41287d9043205642b88723052900362ff89e513c6241a003c43507be15e404587090bda003c006800710ca219c43791430fb220ac897821927d657c430b81688ad317fc1ec8a2088d31c240458409081e16ec3c385ff1212278c4f443e1814e07fa1efc08b0e1217b41ef83e107cf19e437e43e18e1216ec2d6891087bf1c24305808b0bda16ac1f08a19081210d41f383df0b6e28bc46e80a912f50f9e1d983b9140a3eec4f643e18b56072c384860b011617b423684690b5a190cae186fd10ca219c43783e707c221443ec882b2a5e08642b489ff08a64fac3a289e5130a191c39388cf014e366a2b4c5ab0e1216b404585ed0dfa0f9c1f095c310de20ac43387d9043211a4236886510a254bcaae821b1d123eec2b493eb144115a6065872d031e04141f083e70396003c003846913d205a422987c307521d243d683a31306)) (q (ReplayFast.packedGroup 6 0x534455640f5820a063c3d340b195062bccae98aaa813317042d2400b80162afa02cc291110641a434e8e6512a90096a3388308017002c03194330132018c20d800b08b600942818058804b18d401240a5a362561a04cc00b00b2123424e85550b82140c2cf82991eba40b49b68ffc80b323f4005c0630836508403180310016018c02c809908aa0f444c38239036a1394133853d01ea484a04cc06328160164005806308360264a67806307a2572c90e409980b2018c04c87b72802392204cc00b00c6106c04c800b00b2018c16683d10aaa0e641068d7f1c0a04340128d950b4e1ddc70c405980c6106ca1080a50016155402c829b054246c449f924c814b002c031841b013356e422c40598016489c1cc400b80c6106ca10800a809315fc356400b8016018c018c41b299d002e01880630836002c153804900d6266a024c00b014a018c1e880310c1e0164024897309aa257a024c0992492471c2ae804909aa13342b74049891a254c2968049129101661aa80b08017018c1e8803100160094281802500c6106c2bc860f2b361544aeb88e71d8a38447d680590aaa097496090210eee40d44d487b71fe1097603b852927721644922876920e9002e12e850300150976005860f091a097414d82a3053201e44a193870b824bba12ec06307a20f2c005848d0c1e15542e0859f099a1ddc9c384eb06be0acc12e837686bf11dc2b6400b80c60f4422a82cd0c1e566c2a895d711ce3b142338ec512b20d7c8d8800b1fe240c401f901088cf3d4c02b85790b2a164c00090210d1640847a9848b10861ffc6c08e291fe10296031803108a2183c2b2825b08ce029415080470aa2575c7f88f3520223f747a982ff0f71119e03183d100624a8412d85650026119c246897312be25b4269446780c60f4401892a104b61594166860f2b361544aeb88e706bf3b147d68fdd12b246c424a859105663fc435680010d1a196c2614031aa06018c220841b006211620f3c25b1ca21f0c157403190f6018c220893b00c6106c43d8441047206d494081e706be15e4018825b1296110410687871ca226bc20082b30d56507c98c41e780c6110411c81b51116096c16283cb059a183c7288467014a0ab42a895d70cca079c7ee8d892021119e12d803100c61104106841b0af20acc92389af0d560ddc2338790935f183c2a895d70cca3b147f89011204212946e149ab8d2e21e24d4c68709164af438049a781e254424cdd21724fe0baa4ccc68f0915265e1628e5293234b042cf818f0b522cd2256c5c1095919ae908829086770b048c1944d050a0cec09441118cd60a34088498f8bd6574a452c6c91321037e21f82c10836500c86193250dfe210409687350e72284c9a8829b1b8a55c436488a500aa100498c801701be49aa0d8c1b10a050d461a882ea931b1cf44cf4987804a140a4c2c5ff23c9133624685d9099a49524c1cbf3138a318a3e5c5551be5032611a81b50f9613b4064497d8cde4f0a4bdc3fb02ae245a4bcc33510f125de2e0902e92e712344ac49718b22147472440dfa4f6037a4b6d27923961a7487640b1816201c44ac92c10aa21ddc926494b84b6475a3a0c94b0e824b024b4c0e922d11d063db82b50d262222342c5550d0a25b405840498b82170c2aa896909d6096c02380490e820bba4b6c06d00e251723e1c0470f8525a69bb80b100e225623e1c01304b6224c17795170f85259e60a94d1180d25965e0885d1769257e24685a525be1ddca9b488184b222024a5d1b112952566298936712ab1ddc2d34953891a458a4a7c2ef05e2096412e83fb122e119c0ab494b91121a5415a49498a6214b43bb92ee928f24dc35e87870dbd222615a8889055d251615a82af0ce648ca3a0d22f0ae9157e29394010abe15847f890371f1e01a43a04943856657cc8e5494183ca2d6cae98c20927f1ddcaf98c470b4d24f625d8d88927708e40da82669273224c8d894588ceb19d43e149358a7a22943854933917a1d8c495c411178d0cee19d814c9223313c45e8b9290f721ec031483f8c7a2af241ec5e10ab51b8e21f82c10836465430f86e30dbd1f0ea1182ee8e1f096472691688cef17ac2f48b7a852346c4a63947d0522534c8b2461f85e219dc175455b8e1e1002242c5eb0bd233aa233c55b0e1e3a0c0a6429786520584a40406380c62bea14ac103118a1cd41c240c78bfe278a031c0c72366018a0d7c6d30db225741bb91fa818f018c0d7860f264a1cd439c878d10f205aa031c0c71c3e0e6403140c780c6183c3c68e8f035d018e03185c300c6031c2e08466818f183c0d7878d0e4e05ac36986d906ee094c43c84850529018e14b80c700c5171e307859b9d1e1e3214bc1af059a0a5c82292112b3624cc24e8259203e36247f5429780c606bc307878d22e21c94488871f0dba166c2728297053e216c48a849525820094299439b886210cc56a40639256072c0d7833f0af224d4233849d091a40b42aa8183242a187ca2e839b0b8e3e640c78063107a2a6c3e1860b086a44bc00291430812208c2eb883e926b06bc3078926925715540d785790c1e249c233849d091a0e6c8168063107a476c495893387ae2ad4806492b867e0b3412c8feb131e407a493c5550f1a1c9ca5049118eee2442491c5550b3e01ec8f942958aaa24341c284950b3e169c2e080250aa2) (q (ReplayFast.packedGroup 6 0xf4c77691431872262c69646f7852a310c5f3860b0bda191e20484da89ab01cc03195292bad0d562198431199501ce0a580730533002c566407389aa06142dd85550b824a6c39e85ff1c2641144c2835509da01ca14ac433086a30320c2cb790297135414a85e900c614dc07d84ad029630f4aeb85bb077a182c744955d012e1594082818f080e10142048d651966343c0c28be2829703ec03184d5052a052c32384ad0c1e0a6410a83bd0b7617a44ba95d31826313c5c9831f08f2301438c80eb1bf6250214cc3bd0bd2102440084db09ee182c8b58c4e82970a6407d84d5029612b621984351825052e14a80fb077a16ec26a85e900c614d40a58c130dee2e4c34e80eb106a12b408b811d03d512b6215860702ce1b9c25646f78bd2183c9a58c210b82249c90a4647801616e615f8ade85c710c417142958bd2018c29b80fb0a6a16e414a45e388e22c4a14aca8316a22cb45ba84330c16191c5b283b30bc62e1420582951135191e39e921105f616a473c45e3891a182c5a884330766052c2d485550a06167c0c7872d225e226c8c487e48297182c17d80971d12100c0828953029516e6a948a828acb17ac2b2459d8bd6102c04b457f880e136a2b8c40b08122fa22b2c40b09b716ec323449d8bda102404b44678762119a07dc0fb093a135426d8c2f16d635042dc954b0c1e574c10a8d2289b71354031849d01f614dc6168af70a6e2da46a3895110ce451cb10886329a22f546538fdb1a01127626a849d01f6183c10a8b712a96134e61a876d03c912765b8848d01f6183c24e8d4f17ae16ec2aa85030b82063c2cf872d042a348c1da94ad1bd6483224ecb7101f6127403140738a0601cc00c9508893b183c3c68d5917ba58642dd85c121f50dd60b095d08683254420b961f10cd043e21594f50492043a0a5ce892aba04140c7814a852b063c28140fb99ba0a540318b71068248445b88c351a9a34a430585bb0a6e483c0c883b51a8a1f9424687d103c205642aa85ff001e17042b8859f0ed61ce437380fa868314d461a8d4d087616ec29b85e91a8a0beeaae8e89031e04144b9429580c6113c29a82fb118a353457d85371a8a04842468235052a254c2ca8a3d09b50bee6a68afb0a6e351409085c106a9052e246832526ce0dd42d3410f8416181c9b785310f5612544784063821e178c30580630296121430d886522860bec4c5843509a6183c10a8cd285f7182c242861b10de20ac4339147169e2d4c205883b0ec22cf438984d70752102c72295f1168e2d246e68b30829715e408785e300c60bec0a58435093a17acabb831f099a55d465c840501d637ec68a414b8cee052c5bd42fb8bd212720a5c4350c16186c4329143046221bc4158867228e550c08482090eb6102c3b084d705f6207c38283410295127608785e3086a182c30d8865228621bc41580630aca262c19e861b10de20ac18f88670c1e1e349088ca312ea127467e4565821e178c30580630c3621bc415860f0f1a484422d81e50b3a2e12031c5650afe2d3c08785e3086a182c2dd84cd0c3a101c202840910ca32346628bb92286018c1188233031e04140c2457f8aca043c2bf831f196d15fe08785e30aca2de42bf84351a6a41a426684050812344c46b8be68aff182c86445658f22178c08786f7086a15942bf8c8e8f23043c37b85e30c1617a430d886f10560c7c21a833d10ca450c4c58231031e1594651873d0892326c4598c5e8acb178c08785e90c16186c37b88652286262c23684350aca25d237bc6f716a1061607581848def043c2f1831f168617a4aa184350c16186c43291430462063c082846d00c6186c437882b08b603ac0c2847b08a610145ad418591ae06122f1c4d51826043c26a85e3165a10cc2698c4e8bc713542f1800b1539178e08784d50bc61a7618f8c048bc7043c26a846d08662cb46158bfb076216ec266861d080a10244348c2117261e8c12c88d70bc63efc3fd4455a46a4842087c10f09aa1a740058aa50c16115457c469d821e183c10a810f0d3a552c305861b10ca450c5b8920f1a5100463e280108d3b043caa584d5164a30bc61b85bb0c3a219c8a38863180230dc8a388cb0b4a3f6c5c545a5884239cc2d280248c6b181c215918f1c6a030c8f2410f99ba135408790690e7a30d421d860b0c6a35346568b710bd216ec30d955d10ce063c3ec8aff17ba4b041058523291118d6087846d8e7a2432087c4d5186a35346948b710322043a192c54502cd061641a860711aa06140b9849708da0c922f1c72d0e721cd43aa88790bc518ce5c58d91182d176e0a1903520d63fc22d2c25907ad164e7c182ff217115fe20384cc8adf0c7c5a14565881213322adcaff1b22324a26ac4d52a522ff2275d5af1795135622788c900c5134e20584cd8b760ef4a9a44c3945625d224ec4210866102422983a90762009469f4477880e57c2233c4092765116e5b284711639115657e883b15910fde5ef94d117850d7e130836e848f091c11c4355891a15144a4429b8dee0a6c07280d90b1218ca14dc6f706aa1a0c123858905350d56211818504410a86464849107ee06d40dd835729761aa214dd14b07ee176c6c2429980162ff2148c20b2911099e2ad85e481bf015445295bc8017018c06f800a814b46c405285a0804b451c012425d95c25344569410d9542) (ReplayFast.packedGroup 6 0x14d40a585e90092526c0db81e99aca2e1462785bb08760becae992111a7d06dea4d8537036e54846598b43180a16ec21d82fc836f14dc0db8137187a2cb45c996210f9e205c44b85550b82140c94d818f0e5a1cf461583b5070607840f187550eae09d4139815f0e2e4f1a0dbc60b087607a418181b716390c0e2dd82fd8c1614d42f4861905f6574c43392112c4225d20f4c53716ea0d045f141b78a0658840c79252802701240a58013026a2c4451d8863107622ac30588210c3a22ec34895d514d904d60058ace81332c444318ace8027012409a809900261514a4d87ab12ed06366278863180904d604c8049026a526c09bc5bb165904d60098049088615142aa85c125361e443bb912081f7331ca878bbe813303ec04c85bb16a1026607d8099013f17a4115818516a102662f48013091a151404c818f037e06dc99e81050a5a13b4017809f0285026639e809881f7004c07d85e90c16186c432914308761b3c0828231031e16a42a2937a81f717a421d80130a8a0bec81d40598b524dea00fc417125500662db85bb164d004e2f480490026526c00f80190b5204d42aa818f0b4253c481d40198092110c0098019003e526c0a580fb00b2117a07dc18d0171007e009921080330124009949b0bd200642d4881f0aaa110c9019211127204d41f285290a3a164a00cc0490026052c00c84430efe46bca0480fb003e187443391470b29016630e8867228e106c2ca801e80334f9402440138026556c024949b0026155440f85a9029617a402480190eee168c0c78059026b16dc2dd8b270a262d7a02cc5a90092207c00c87770aaa167c28e83c50e9500662aa844320d224e400c8302807f1dac18283011ee1006622187830e6a41a4981872b022e047428f813728ba006401f88dd056500fea3885728027012400980590d6a00fc3bb800103d204d48188c5d07aa10b20f4c41d0416131c09a860124f647949cd926d0a4e1bdc0f4403f883a110c834878318ba00fa0c6cc5d07a90166024841d041601640c6860124f6479493683570a4e53ca0c6c059026b146414840598092110c3c180490dfa44fc20e803f84161804a90927b05224dbca5f883080270124a4d818d0026155430e814b009204d402c88850bd23fc45fd803f05fa0bfc36740598eee187443391470bd2131c43d80591fe22fec17e82ff1d11131e2218842826b052c0c687770026155430e8867228e17a4024851d026a2184263887a826b17a409a84c78f862fea0c6c18d00261ad42f4804920d22214181872b026e147c25e8bf7166e574c63b418d802641a409ac61d007f21948a1898316a1004e024949b002500c610893950119004e02485550c3a219c8a3814b0bd215e4009818d10f640bc26387770bb61f0c00f803f00620f1409a8e1100024084065868b028205142af82a71fb9176e024814b002618744339147031a21ec26386e90a5219d41e28f5305fe176a33ac14b0092004c30e8867228e063443d902f098e1be4add85290eee1ba42218f5308b20bfc1f783a10bb5165644d85e90c3a219c3ec95d30f89131e221906929ea224c181d03506023fc20c6d3030091029612c81df1fca19d438740138092155430e88690fa2219c0a584430bd202944b8888b2606004c3bb852112aa1f0c0c7801f083611641d4803f026a032c09d8081054e078c7398b12826b1f6409a403f807e2cba09ac7eb172500fe61184c71729007e30e88670fb21e9a009c04902964c0c4458555014a25c430e88690f46219c8a384430bd241a43c1872d0e7216543a083a908ae1d340098105026a04dc08e851b0f6e56f42b0801f0d921d5c01f83031d12244201fd0191ff200fc766401fab7a0bbc12d894e80270ea43c1872d0c3a21a43d192550e56224c00f8013031a397c2ba474d8f061cb430e8867228e229409b88d50e9a2cfc58a916f16891d3630e88690f4622cc3a684bc91ab451c3ec88cb90c62bfc5f848b3992a3bbc5d54741888641a43a0917b088622923a0c1370e8122963c1872b2342224cad8813a91372d0c4318b84911718744339147088644fc43d40a58c3a219c8a380a5260621ec44587771ec5222e7f98301208121ee2f48b5112ca131c66340a5814a562428e906890c3110c39e9069108726341df93a50df239923c8d0690f0644743c883010f6e42d2418c4ed27a5207e2dd85b716991ffe29b85bb16e91f164ba8aff19451f0e21d89908f732a5c57f8ace8f5716ec59047a7980a2bfc5c94791a23a0c147bf476ba16e0bfc7c041859826574c668414b8b56012207dd5592089018e305856480930124307821501f6052c0318295030a14142dd8c430c16574c2b28d368a0b17ac6b741cf839e1412031c0632415016602c866a8ea7139449a4705884e218204ac5c10129124e21c8492844717f411144bf884a12fa0e8c5ed03a1052e277814a852f103c14b46f78bbe2382358c5df0d61131621e84c488e7111c239466980162c2a325c4451fc1148e33489dc86a34d44160843f2b7a106c1a844d5877225aa14cc4091371043e21a889a80e70ed44d14041808228b2036c64b1bf9018e0a5812105310126031814b00e62de407d83bd0b76575c29a84d50dee043c10594890a46149c276860726de1d3c2aa842b0df21b9c02481d911c61d4c0c7815903d60784470806d0f9a)))) (q (q (ReplayFast.packedGroup 6 0x34ec90791431ae60f7c5f541dd9ae6214c5f541cf823e37941a44093823a024a036c86329a23262024c43b1cc5004e009801916f1004e0ee800b039e01b4105801300920ef42dd85070c0e10aca6b918f1c6a0b1c061844d04ce17941ac90050b1e4c92024c1dd001601b41058635009107760099437039e01b400c8227077a141ca2d81dd080e10143a78c9683bb131c22988232286310c30581dc898f10c421a8c2688ab10d43cb4049809211520e8c2c7118d073e02480191a9904deaa595d31a4501b60368019152a006403681370026032411d8aa8826f0124036801915f1032620485ed0c1610d40e88619012e073caae406d802600640248137023e258428380c90abe0ef42bf84c71052208408f86ff00da14d4aea457f880e10245d6455f97ae16ec2f685550abe1f64433861d0a6a3f0a2afc5ff1952104c6c882191a06056439385748193004c09b80c90a0f004c30780491339131e171845288ef10c42b2413780260064a0184c71886012400c860b08ee04dc2f68bd7179a2eb421a84070f2d11de4329143241e34d20dfc5ed2ba504de30589d4809300645bc80130476012400c8b068093006462180130032012400c8c430032004c2dd81372ba6182c23b8d34809316ec02485eb2ba606fc0f2447797ce2b641818d12888b2a4c6b7437f952a364457341bb99f6543c5e641b5971a364460d414b82962eb2064c44b023e08d40dd81b512c20b040ef80c9085246f447f407d8bfe54640074019802608ec03e80191659024e049814286a311dc5b8407d80322a0c00c844506a2004c263837f0abe500c28385e916e2550c08286ff00f911de5a184770f8901f6303844d23f60c6c03e873907f60b241eb821f136901f6215844d00fa47ea2afc01306a211142f4860b0c3621bc4158865102a157c5ab822716ba0ca445f84390d9e041437f91fb27c20c622afc4352b8e2d6a283c5e90c16186c43387d906bd0dfe2f4860b06fd116e22d8b70888b0d4430584c70b5611121a8c0130a6e0d445ba44458bd20dfe30d8867228e226a1afcb4315fe2c720aecb8524fa2dc202ec16302ba0022018c6cd189d00660188019155500c600c800b0bd200c4305800b0bd201744ea40318c162b3c0188afa80bb219c8a3805d2b8a026217ed5a515f9059e2229256806310d42bf401980260d7c0188167003100c6437882b10ca2054018822705fa004c09193250e5a079418e83b1276609c41ee837e806300c41af8c3487ab04541d2c11b005d0d7e2f4860b13aa0bf4113860b10ca450c0eed20f03c901f618d95070e6a1ce403e83fb05920e94173821f06bd075e21382c101d62ac43fd91730c3e51bc36f86bd287d074620481dd03a226b43eb81d71cfd0776898840903a207744d642fd8062004c263822705fa1e9c3ec882517260c9661a84711855006609186ff0c3a0c9400c42fd8bd2182c17e86190c361ffc1a8c6ff06a10bf6305805c835f10a422682c11ce206bc2ee80552b7a1b24073913b0eea212c132871f053906be22682c1035e4d1489d80e704ca2342146c5e913a907a602380b4806300c41138013087e143462e81e8844f500c00941e983d20f520a7d45b029d06fe305843f0a1a0ea42aa8601061a4e6c14681bf0236056428384970b5201fc30c808123f907a621f850d04161554300830d0bca52d408d8da50a320c620a7c41d04160b0407582fd0cae1fec0f486e32bea053c12d811b044d144ea0e86fd058207a21a8c12306490c3620e95db24f60d5a17ec0eb06a1020e6c88aff19390176432886722861f6490787c480630bf400980312722313a018c2fd0bd200c404185ab00b9020eae28bf080bb1db45e940318c160bf400985e9098e00c42dd95d30c32219c3ec87c48063571430585e9085a16ec30c88670fb22bfc64e90690106263420c8331077e01e4186803100b9131ea4b8012885b182c56c43df882e17a41ef4375832210e41ba43e5947630141a0d3a9147616ec2f489512ba6219c64d88db19450c0e1df913c85fb004ca4b85bb05fa18744a881678a6a14dc09186ff02ce30f217ec86510ce450c3ec914710c6534417e8b87174a182c907941d174d0bf63ae87eb117a506c45b860b241e50743e242fb8282050c02381008523509c42e4275831e5742139c09d056507a620e80eb0ff65494afa41b78a6e2b2a0c2c19115e904de2f383d92aed012609b86071add004e0098049160d052e6c88c968093004c67480492936004c0a585e7036e06141ec954e836f179c1ec8676830b17ac2e985e700920f64abb841d2bb64e6c14885bb18ba49ec0ac8d1506ae57bc37b8d368297052c00980492936310a0a5c01316f20124009860b0b761864ae9958310ce34d40c791472b8a1cf46b78ef529a2344a09bc3d91add04d660d8ad9171901666628d911771004e02485e90296004c29a8135059a04dcaeb8b1115be026451d88a111562a5c8a1882100b21a445554137826a052c024813719ea2d44431949b1156304c4108950826f052c09a82cd0dca004c29b85350bd20124a4d81e910c622ac41088a122861b34a4d85370a6a17a40c28059026e170481f4185987a25445ba40598c1610ec11982310c3204140c78058826b04d40a585e9009206dc67a8b512936304c2dd8951030a219c8a394d1283a331a0dbc0130a6e) (q (ReplayFast.packedGroup 6 0x16bc113c61910ce451ca9482fc83cf54a4585415b813e020c0368c350bd2027c041806d03ce18242d78619044e21a43e8886510a2450c6d08105049a064c303842b0b5e182499286ff0e5a162c240853309da38d4a6b81590a0e11ec086815a849b17a4239855e844f079c04f808300da183c4ce873483cf027c041806d0026354a086c12302190636305886311562084146406d8d22004c0368b0b0dde17a430485af0c32219c8a3809880db1074377806d03ce1bbc2f486090b5e18644339147031a012466384c919e9079e93186ff02460c64a5a830c80db004c42285bb0bd21864433914700da35ca041c09f0bd2004c0418d530c1216bc30c88670fb2156c5ee410d85020c72041c09f0b5617a400981e70b5e182430c8867228e1f6408680831b2222dc45e41e78b5607720a7cb8710c62e52086d1470fb20e9ca688bc6813f04340a7809f03ce3f6c57d41e7821a053c04f8afb03ce113c1068013044e071e160811f038e08da113c0130b76079c22784210bd239441138d530c12186443487d105e2096418a92c304ba0ea40f181e1010205643e99247049a265c10f82872885093622792471bfa47643278e2b049a0dba18ac18f09210bc62f486090c3221a43d187d110ca20541eb8d2918ca10dc48d8073124205643898dca850f25e41b7422783ce004c2dd85e90c1e1e3446281030c9e38ac34c814d0dbe04843838237031e354c304861910ce21a43e8822704b2369ca2183a922b9097683c82ae844f31ec2d28b9a83cf004ca4b87351aa5027e62e809e83af44f4058c3cb1081027e009809f0162391c8238013013e02c40eb949d157d075e2218421157e0f2c12c81e724de24dc36f894702a7193c6fe40b18bd22c2c2d780b0813f526ca4b904702a617a42d786090c32219c8a3809f1856065443487d103ae2fec1da8259084207840ac83671d0224420ebc3cb17f5054ea4d8013208e046e08d8c48829f04342f48013029e054c21381d70b5e548457695d306c22a920ebc28702a717a412e8d53044e18242d782c1089a186443387d9228e075cae98633041a047c11b831507ee01e40a9947a84bb2c2c54889ef15c5089e6a985e90c1216bc30c88670fb2075c43288151a120654399950f24ce10dc5db41d799ee543c5e5414f821a075c12e8227029e391c2d785e90161089e12e86f70b5650dc2f486090b5e186443387d910ca450c1138e632ba636841ed81050dc6032c10d897484bb004c17841d7821a004c23086ef03ae54842f4869104b91186009810d03ae118437b425d8b5e182430c8867228e0972230c01303ae027ca4d8226874f347ca878bf0844f17a42d786090c32219c3ec85e6813f17a42d78049013d075e585952128d6046ca4d8c488237182c113410d8c1e04340eb83111c3e037c1888303081a046c230878c83af043462e81d7021a0cc421085e90026354c30485af0c32219c1d38a9115ae01245528ddd07124b0c16185db05a62bf40c58c7084cf0cc422483c104cd0e9e1d387270d1605aa1d3c4210c1e1cd46ee838905860cc41d3836f13121c8439483848bb7451c3ec8e388a27012461a438984b20e221d3c18b02ee0b4c341438988423774161844906620834741826504c6095c1698dfd074e08da144ccdf009230da133cd8f043e1cec14491e684b74e9416c816a83af5074086c5e90026096c133810d15f6516c0eb410d8a26044458581050c1216bc30c886510ce450c8a38da11c8e1bbc086426784b617a4009838905e218242d7861910ce1f6437e85e90b5e182430c88670fb221948a18267020a047c6d0863284cf1f6416686e904ce2f0a1c4c25b0836525c06f865726a20e2499242f1a92e2c2a12dc5db04b60bc4a9085c187762b8a239c3bb0e710bc6224867c84b7176c2e0861f0bd21a8c0ad83bb15c60ea43a082f104b6039c06d847285e317fc47286d90ece19d212dc5ff085211243ba825b05e21c8c16282568e8317a430485af0c32219c8a387d907ed1a8e30485af0c32219c3ec86330e720124a878bb68c3f0ea4224917a8b83004c30f85c08bb717a400985db0d46354ca908ad7009215fc5524739982e012466147358bd230d40248cdc8e1f1a2c52146a38d4617a434880130e1e16bc304861910ce451ca35825d821a012412e470f96161a8e07595da8bb717a400985db0c3e18242d7861910ce1f6435186f70dfb2a446c88ae28def16ac2f486090b5e186443387d915d2543c2648a988dd3543c5ee46a38bb616bc2f486090c32219c8a3886929361e8c3ec86a307ed1af67b0829e8d471a8c38987230e3a1d54396829e8d4710a42ff87750d171b6433ac6d30c6b0b647b082aa87ef17a41fb8d911a11187e585949b1aa5176e2e085e90c1216bc30c88670fb2176c2f3cb931b2230822edc5e90c1216bc30c88670fb2012407d45c18b82211414645c190ce0b1e3ec879c82cf0b1c0b342e7902a2482143d521161503a607583c104b245a407482c305ce0244143948e8b472bfc3ec88670519168621984da86d70fec1f8836a8b3f33342338bba8b2b451c205954d0ec6025c38986c90752369cad48b988b272b2457f8a908aff109c351455fa65e141a12dc2f105de0fec161825b05a60e82283c5af27fd0d6612c870f121e0db2133cd09195a1084230917f1ab1071e96b81c6844f) (ReplayFast.packedGroup 6 0x4c03180590492044412e806c82230924282806d10ce451c43291430296398c0248da107b604141728b090ec6132445b811119890b966b787630992548445b42499ad631043a48d10837317acaa7954b0c2234520a5c1b918350166031814b00b20b9422484251bba0cc410682490782320a172c14b00b20a1e03180130b562f9c2f682c700da219c3ec8286858f17b46a48d11077a4d2ca8781610b7610cc3ed8ce50fa222e202cc14b00c601644ab8be700c6004c16d8fef04bb21948a182c680b3052c031801300b22f945c68bc50c222f5c2a18bc50c222f5c3c3804923662ee202cc063002617b402c82db00da219443391430fb2364412e42db9a92032462040598bda052c03180130f0e0a2403688670fb206d402491b300b10a26620860b15b234420a5c06317ce55dc00980631ad201b4144814b1ade219c8a387d9117a06cc46f8cb683670cc41c484210bb5052eabb801300c606cc6b4806d10ce1f646c88d15228e340c93e85710512182426d843311be0164723814a851355dc0098063036635a4036886522860a3420b860f133a0a22163cc432b563532146cc452b56353a144c06d10ca450c3048289185e0a5426d4289ab56012466b425d9a0656ac0da41b3aaee018c009825d00da219c0d98331077e2f9c20c8444836755dc009806304ba01b443387d92aee06cc143cd911a2509765858d6b17ca07743058ad91a2210641df833108d1056e212872702b5093662186111a2509260b587270d820da417291ce844f17fc9cb41e788721ccc49741dda93631020e3c4c91a6d06e62648c4483672fa42648bc481f70edc91e40e982c24d1a052c60b06e9027e26591cd0226092435481eb07de03941ab82d32355020e40182da80db18248df4063813e018c33f806d08a2018ca94860f01061e348d98bfc810701b403185e90026027ca948b0b0b5e182430c886f1056219440a82131c8e0634041857f0986334a041c1b315e5018e04f806d0bd2004c0318083014a18242d7861910ca21bc8a18815105656ac0c681e508921a7460986ff17f6043423e40a58bd216ec1de8c490c1610d404b84071975020e215820b0bd2029430485af0c322194433886f22862054408882b2b56063407d80e905821134041865681d30ef46048bf3153e03ac0748835180e056419e83e3292a1c4c38740a58bd22c2ca4b87f9189216ec585860b2ba6136c202821312ea34640748c8480c7027c03680630bd216bc304861910ca450cad58867228e1144307878d236602942198565189d018e03684510026183c031878d23661ecc65d40639616525c3fc8d7300c631220d9c433067a2afc3828ae881f718242d7861910ca450cad5886f10562054109843309b60cf45fd8aab07ba308449080e912e9029662e8966813f029404f806d0bd2004c5d88beb0c1216bc30c8865228656ac18f8b9304762efa052c06d013e004c07d86091fde219c3ec8aff014a06cc11d8c8e836703ec7f788670fb22bfc0648c0482b70f04a4640a58812029207dc40901f632ec57f87d9104a427c6778b0b1a76043464240fb863e32ea052c5e90b41027e0368013014a027c2f485af0c12186443291432b5621bc41588670fb206cc106844f1c8e06e407d815b177d06e62d786090c3221bc4158865102a10cc19e85a107ba10245e38ba1124221cc4ba41b38bd22e4c20484db1556525c256409f8bd22c2ca4b8beb04fe33bc04f8409077a10cc090880108a6133411b80cb104e14d40c787d103c6020409f418d886215ecaf8415b841a10241cf909f02b2056c08d831115e5056e2148cd10e4e0cc41c4836e8237113c10681c6814b01b400980a51ae61824228860f0f1a46cc67a85e90866191c5f840a580da17a405286090b5e1864432886710de450c41595ab0236108451584510c1e1e348d9815b18262efc66883890662176a08dc5e90c1216bc30c886710ca450cad587d90bce391c0ad80fa814b004c036811b1616048411b844f292e063421084510c1e1d1c0f381dd0b3e31a40dc81b3072202920eec43303b9079e412882910422fac13f96210c39046e5859497031a183c3fc811b06621084228878d04d209940ee88250bb62faa0eec40b1bad0636163882519de10cc19e8d1882b710cc2b24153884237720a7c4330679027e5f580c91891020e37f870d264901b604f8013010601b40f385af029e19fc2f481e70c12089a0a7c5e90c1216bc30c88670fb20634656406d8bd2020c0a984d300da053c0a98331031237ec9aa83c1097d054e0a7808300da027c2f4801302a618242d7861910ca219c8a187d92afa164c7318da11baa0f6c08284eb02b6063657f8bdc82b70cc42128ba90432086c0ac80cb0e4e05ac25c836f0782504409d415397b230c4655860b0b45053e041809f0026053c2d785e90c1218644339147195a183c3c685e910c646cc144414f986232ac0c68d54810701b404f808318ba053c2d786090026054c2f4861910ce1f643dc4153841a1064221943724164b0c9408113283a283c52d8e15018a054a0a7c01329362c2a041c06d013e020c8238c5d0bd216bc304861910ce451c0a785e90b5e182430c8867228e1f64465815a829f053c1f28c4e82b72ec41a08cc0810701b404f9047002631740ee406d813e004c041806d02b6079c33f85e90c12))) (q (ReplayFast.packedGroup 6 0xfec19a894c811302246b64131858204c2173c11d005d0a3639b81f884cb0cc473442458246087e2a289128013450c0048232839f10a416082ed22e61134738826510961bec37a895d0bba0cb2044c0891aad069e2ff828c83430cc4214873b04ae087c321419b858a1b1a0bfd529186505762e682028113046c0ae8089292e05fc69e8d752a422fbc67984332a520ecc6268493061a35c20bfd15302fe3132098c3490262112c08f81a1034e073c0ef835082ff35d42f7878d2a420bf45f7408982ba4e14372808882bb0d84a4b815d2a5231320aec11b02ba34f4a2d8bef08120b6caf88d71104a1f64173415d82ba4f6467984331ae2321c306945b17de10242f88a5d014e0f241228d1d077220040878ebf01a6033c0cd819902fd0dd6741873b043d0b9e1cf815905cd024e2a2809286d3112421483690f021be4379830886d30da437c86f30eee10a42ff890886d31124214878305b217fc3ba8e4303710d8608d8cbf2a52313421a8355024644dc5f785f101aa20041d9831d190e0a0469e4355997e0c7c6794351814e04ea0bfc793071905be0b7817f005d01f62e1855500f90d061e493ec862b0a74a70430d8be20ecc70182991a3a1c4c2e181830ae50bf66ba82691c06347421083310786099432a933285e309641e7896885870b0ca4842e78b861f2a172c5c326990576214815d04d1063621483cf03190b6e1d98492851b06e43ba424584ce0cc41629462802300440b442438486091440d428799e60c7c6ab425d84c600ba124c1df213205120eed35316fd076e2938dfc838f15bc5b841c3884a00aa0dfc11d29e506ee05e852e836716a47794173884637240b9835724d9063643f890f1101057631e863f0611046e5c1811b02ca046c0ae8b7116861a0418f8b5082bf138c34a84dc82bb046c3c281db0cbe1ae208dcb8316f2046c4b186e5170a1e249908b428237046c5c2414fa0d21cf41f3414b838a191208dcb8302362de20a4c1470385046e5b88a83023605240a5815d286e2cb20a5d473292e2d445968b1d0866052c8be8b5a829710cc19881b3104a052a0a4ca8302921b940a7815d8ade2d420a7c4350bde102c5a1889b1c061b3451d88ad16b62c7441583310bf6108c6e48453167641547e383a90f360e1c4e94149886a08242f7840b0eb651cc48c8b1d1c062d6c198814b104620948a187d9228e086410d815d09e2194c5bf860d103a08c411981490336070a0a5c4210816114c1d48b3b1b1e096479c411b96e22a0c08d8137aa522cb208dca83023651cc58e8b6508b60ecc41284930ca62dfa08dc89b115622b43d2882b06a103a639e8086814b03a46c84059814a31740318be700b2004c088806302362c2c7f7886f1056119c57c405980c6046c02c8af0826b17543d4411baa52044402c80630026046c2d7814f026a04dc1448b8c826f16bc2f68fef2ba621bc2c08c2e826b348c5e680c9184d046e16d8be4822302948238063160e01ce0398c5d014901ce0318013026a35a408883b5032a55dc036886f105621a43d187d110ca214440a85af0c1207840f1803500e606343998d4f0b1654cc1c187170295044603180592aee04d400980a51ad204440368867228e1f642d786091a6e348c5e6927d077a12741aa88df02363282088c06d10ca450c2d78609051a044420584c709b504d6a4d95770026018c02c813500da21a43d187d110ce451c3ec886510a220542d78609029e04dcae98c45171a105c95787610e660ed40af87170706162ca9981e302971a3c03484b1278d04deabb806d10ce451c3ec8d37184e2f3445e80490fd61b2466580cb232a0b5c65041359a6616ecae981dc814b04dc00980a5026a2c2c109805900c6052c4ba8d1306520b946a6414b961619443c381c5037504de03180a5026e004c58580590c120bf40a58cfb08ee34520a5c1c706520b9209bc1350d22004c0528b0b00b2018c2d7813702963cdc0e3413580b2018c0098135049216ac03180a500262c2cabb806d10ce1f641bf40a5814a06fc33f8286849311ec12486090b5e097467d8bc51a060b1e218849c84bb182412e8329058e0b96218888f05ce208a163cad917ad09261638be4837f029409a86ef00c60164009847b037e16bc0a7824919f6306c144c1e70baa574a124c249098e184419e8c2710460ca41734249985e3cdc69141bf9a6631046888d490322182c202810e826b01640098063026906ee0a78fb4826b06ec30485af026a06fc12495ef04bb2b645e641bf99f606fc5e2424982c23cdc5e641bb85122f920dac73311310296a9480a4829f06540c98c26826f33ec60d898f1a29044609b8c2e814b029402c8013038a018c12486090b5e052c0c9814f02220bf20a7c6090c2210d42b28d14822318041098c6727361b940ac8fb1116e57bc4ba40a580b2018c0099577014a16bc03688670fb206d4ae981ba814b35ac6998be518820294688405980b2317402c81110cfe0b9403180130c1e0bc458582fd04ba21bc415899d061a34540a78cea861b182426485650866331217ecd030992353a178c111013e0162172c1110d220162088c05918ba044212ec50500d9093630380eb0e1e20d438e87230372158c48041118026018c0888d69049a35320dcc71d0e460aaa088c1110dde0162088c05900c6004c08882490372) (q (ReplayFast.packedGroup 6 0x180c39384d0802b040c0f08015007a01cc5a8403da0e233746098b5101922efa00ac015003b01645a840158c06114c393816b0d921b4402a9071002a2d4460980c91746101c72e8351177500562128c0b1696322c5db860b0b7617b420986192ba6219c66487d906623da410c80c11c2a0b2c0ac81410276005400e836f0972152c01e41e18c1e040c5fe86690842002c166835f0f1a078470f8a7500b213bc80f86311fd6096454d81931f6a0714198891d0a6a0b74200842f0156398a16ec2df05ba14521afce8f00b229d2168c7d910ce570a15ac2d10bc9040ea948102846b326c68988631a3d04f63ca8f9101da0fb404f865902ea08d48f0813c8207040c574424d89ca1f1a033c2b500ce4dda081c44f1192040a062d20b089e385406291351bf9040e081844f22ee093457d4353a42a060c174c421079e2202081d52902050b862fe87d9228e4abc3f59155117a056406587130d921444168c5df05a10b6610684888207040c541941d05b2016490592c3041a283c24442d9ab960162168c5fd0ae90a2e1af8b78820709345fe800b020601645b84103841a183c145878d0206078437c8a490ea50b162d68d42857f10dc921408b970a022c5ba40958a7a0254281424daa520932159c05900260afc159860916fd0afe009827e856710242f6843309b612741d98b64856302740a242a1863e2ec214bc31f198104668ac94b901ca036408c424d95be0934574428d8bd617b45e4424d849a0a342dc800b16161824a6e95cd041a0a4c30c886f10562afc54b8471089e21cc57942938b5a2c2a146c24d05160164541428b89ca180c212820d02d626144ca8a490da2113c155896e849b317458895cd0866093415f866908421824ae185ad10ce16748a383b32a9a13fc2ca424d9622102cae68433057e19a400584210c122a04498859d10ce0ea401284db14d907c61cc8b0a83c3183c6c385d1208906be0128866834f0d341a7824f02b20adc0d98202830f1c643aa8895112e21448a3938282ff539c0be828c82ef17cc3ad846b22d60b44400411f813607c440540b3a426139c28a93790445022632c82a080ff047c1f3952902fe48543c3817f016601fc04481cb023e0b04214844d035e2d8c0e28b2b02ee37c41eb8dff1c5e21f203fc07f190d05de0e2887680ff05fc03f9214829b4adc12c84290ee61dbc436890b0bba1c7c74187810efe1a640a6407f823e05fc12c84290e4e05ac03f836f07ea0fec19a833322d221e40ef828b0122491c159407f823e05fc0b586c900aa1c9c04481cb089602cc5b1825902b2062c0bb818706a6069c06d82e103be51ec048877b0ef2498443c828b05661a5403f92c103c2006c3e7872b0fb2336c673839f177901fe0e581c5023a01fa0d3c17f02ee062c08f9169122e0244158418782d61c9c43f8d8f03be0cd404888790516523a059c17f023e02cc162872702d61b6431a40b3823e10a40598187109e321a0c3c6d30db20b6414982aa82ff047ca35817f292e047a0bfc17f034e336c6a5844b0112047c6938bdb0be2072c1e98d0717b605842078329086e0eb421482190fae1f6c40a88130bfe248414b8d510e2615543ba86d30db20ddc1268187031e15b42d480a4849b30cc0c88e09045908ae34a8530834f0224225817f199e069a0f0c5551246501c2d341a79ada34740d38bee82ff078466d817f1a0e02240e58b59023e10ec2258bdb02c2457c2368d5083c308ac04481cb16b2047c236844b06c2022468e81e10be235b20f0d34b085e10cc6088ced03c216d40c780a4845702240e58b59023e11b421a822b011209345f784091cba0dfc0d38d66849b093408f42b1823a04ea044c45b023e51ac044423781524bf208cc2b10bb208e411b83f5023216241748156800f001c3da43e781de1b741f3445b8c06047c229c0ef0dba4772225d45b023d11160fc80a704d50cde08a950682e30cdc0b891aa83c3048411a413582c2078409a80a4823f047c6ab8787242a047c8268d5687ef1394799415d815205721f3c60323b90f961df83312b1a1abc6df8693133d0e9e2a5956c87271c449054135826a1f321aac541028a06fc06e40fb880e4ecc4118825104e205440887d101f5047e08f8d6d029e0d5207dc29710be1d0c07d428782d61c9c4ca82870d790e362a082fa86ff307c8a28d1686c354a45c8425386c21b4436b890706ee1c7c12943618c0656846f089150e4a1bec1c943518c0613942a0830d0693227c196c11d01ba143a186c60309ca150494a889f092e037490d42fb932a180c97683630df21b9c1c281d9284a29220a7c123029d0a1e36886d704ad056e1de8928829f1bfc458411f823e34f42188cbf029e313422884ef0112072c5b1867f15ba2fba08fc14f08a213bc0448cbf189a0ef433f8bef0be20a1c57f811f0fb6258411b87d11ae2063c2da80a503c2321c68e815902b506e672e83dd275d053e0a7843508a213bc0448cbf1a3a101c1de8e5d15ba35c43a78bee829f053c1aa845109de022421a8405076e114c4118815264a1cb44758d3c834f17c49a5414f829e13bc18690690de606e42ff81a70aaa290c1f985e509da149c28c82fa829f1b2402a840508a213bc04483b7086a114c41387d1061a48443b4876723ca053c8d6882d0d610c3622884ef011218446b842fd87ea) (ReplayFast.packedGroup 6 0x41042cb864f1c561cfc81186e10d4240fc9898ff285675074823829f067e008430785d109ca4c9429e870b0c9e38ac370429f867e008430782530f1a0cfc010827fa3a244f422683990dfe4c941ff8daf062d099e2f685e91631079e02c801316fd012e025956881e3104c2f6821881370fec19a829d062d01ce1608421250d00d619f823b004301cc01a802100c6255c62e809b2b860efc198841910ce2e145498b1c813717ac2f68b1e80e701cc01a802100c609940819047013619dc596843b18ba03c40ce8da8813700d4010806304ca040c8cd809b087603c40d7cdd5033a450c43294492b86175430981e681e324145b38b170b5a17ac144409ba336067c5978b132b86022e078886680e700d4031810318ba2cb4039914310ca5734ae140739baa29e2036c5fd09ca0cb201ac0630042099408185af083200d421d819300921754497872d00da10f419883bf01164ccc133948c80db00d402485ed0bd6411c62e807317a500d604d85eb00da00d4198841910ce0efc5498059228e06bc6e78b9284cf1c8414f41af97260cc42f58e590e2656dc60240358bd601b443487a30fa2219c8a3886510a220542d78609185610dc0ca83b50e66248448d81e30b161d5c1ee80350cba1d8a078c54105c1026e8238c4e8043018c304857904ca040c04d826700422dc42198c5d163a2e1413f81ae80430acc0788021009203242f58bf0804310cc0cf806d1726008462742b381e2233c2894297964a37545ae426784ca026c14b8c5d16e22c740b586d31d1e0acc1338b3a852f026c143ce8f00b103c689c80588137018c13281030136071c62e80f103c317ac14b88ce81e3012413a409b98ba018c132809b01e210940e3828700b103c60e380490bda0a840398bca8137040c13a82648117056421d86090af201240c985d51c8224bc1d4872d274a4a148f3406384ca040c01e801901364a9c031904718920b741aa808b0cd203bc21d80f106be3a2408294a881e30d5458d84e50a8216ec744955d2ba604140c78bcf0a5e3bd43bb853a813700f400c809b254e018e277806316fd026e0818265007a006462480f11ad20f3421d860b06aa0d1c585808b19762fac6b9809b0c3216a40f085b71ac103c6081803d003203c46244355a3362c2a078c2dd01e20d1c65d835506bf2c2c2d48d870a96121c2dd8b8086ab2c2c2f6860b06a3186443387d92b66032c2a0922081e32c2c8cd8bea8133002c04c91810f71006601e80f109de4a9c00c41858286050404780dc81e300f495381848137219c3ec88652286104cad982190196026a072d2fb02f652e406c80e506ae03c404781f8830b0d541a8803d04ca004c005860b083231740c285eb073202541fe959b0c320d8443383bf0fb20d7c02a88df152d0d862f5860b0c32219c5498a96830b004c1a38c5d012a4be41df83cb2b9a556c0c2435f94e6574c5634185887655740c28a8486ab00f408183550452110c89f8bf886b30e1c100435582062aac1a8c0130693150427285fd06920e2a16ec05916ed0a2620b860b1d12557430c919f029100961f5814880431084205886710de008401241af893a0ea40d741a1814e0d520cfc5eb0bda2e520c6cdd9225d022e2f58798807b06341328c5d05ba182c21d808b1aa62fac52885ed0192102401e81a11ae500f60648b7f0812182c01e85a90b6e35840c18fbb015234ec1d99485021d00f60648b7f0bda182c30c831f10ce321401e8cba8117099416e818d18ba0a241a8819f0b520d642db80c90c16022c00982df1aba35941ef9143190244bc053818f2a35022e114808a86b316a421d860b17e215942db8b1d05be2f8a0cfc43b0c160d642f6849d29c6557430c8105020e042443387d92b2a44c4065803b028e52a40cf801286b32fc42ce856507662c742bb897486a309946ac8bdd06a216a42dd85b716e20b7c6a24351882e17ac50e843b0c1655747448619020a219c3ec814903960e2c02c42df891a151405484dc833f0ecc0e5819f0f921e4c2bb8a08807b1f6401e42dd820631240818265031a317430782890f1a30d42198b93189e17b49088c2b076611c414c8db71002209441487130fb2208495781590672032c364861d09ee310c2fe91dc859705648db4289831a031c1a8801284eb1a7461a4265802a331a0f0ce0b0152056413a82008137056404d41af884206bc498401d8e6e111200ac015254e040c00a801d1826182c2f581cb11ee275c66e8bbf086a102c0d0c5d7228644bc11981490fb21f7c4128867115a15a426b414980be052410c418d8cd22ff200ec015254e0072060c25904c9026e1e68419046208cc0c7810503f21114047809b07f613a454440118076004200ec103002a030400e8cf5002a537466e8cef177e0b6c7dd8cd0831306849d2414d833a079a00ecc0b182a303c2d694dd171225fc437882b003a3eec60440c199ea031c00a403d879e029c0c68359291e371c0a6871f1355007623894dd171100566638103002a2d4400e81111826466c01e895110ce16ec2f595d30832062201ed04719e9007600e803d018210646098b510b7633d42f589512ba6219c0c4ccd106620efc5498bbe818300f45a88c130b76062417c8b0b00e633445238713018217ac67a40c18c161864731886707b6451c3b08cf480e7064c2dd8288807b))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc01281031809026e19f8011004a040c00a904704e9004619f802500c616b4008405f91ee00d2008c03511ee0044068805f067e00940f08014802300d447b833f004a018c304861910ce1f6400a843b2aba06644328e890212041c068805f006a072c0a4831f17ba32bc04d95a32b662894008414988760cfc01a81cb176232bc04d8219043626fc00840d1867e009403185ad067e00d4a65805f004a018c2bc80d10bd617b49ed814882d309aca6183e50979034619f8035079a106401280150876060caae818f01a211141fa845881a30cfc01280630c1218644339147002a10ec01a84192996017c0e580d128a61c4c0b495b7162105a65688a8b11820a22068c43b2aba067457a8253119a0a2202fc33f004a018c06885ad00bd034619f803511ee411c7dd8025002a018c2bc85ed02d20c7c0d78ba680bf0cfc01a88f7208e3eec01280150876018c304857903963a2430c955d020e2194433819d22861f640b5831f1796085cad980d100bd05ae01a88f71f7605ac5d34253887655740ce8a8e82d70cfc0128063002a10ec2f6955d033a328a063c5ad052d0096012823b018e00d447b8b92818f031c1428266818f08ec0128267006a3eec063827f0e4e0b840c1816b0ae616a41298bf484ff300ca9d8bff0b5a18241634267804a08ec15941d1970e532c600414997a606bc5f64115914222ac8a187a5022903363ec809a809735540d78d2a804b00d447b802517420cfc01a88f7004a0c4c066804b1f760744ab1860b039617b413f86190b520a740a48266853b570c6b9427faac6219c3ec8267191107465d882932ac610d4305833f006a060c0e5827f0c3216a42b98713053a1d840a481d111410a76ae18cbc84ff0a4cab1886510ce450c3ec912f06063182025c0cd0626009419f803511ee072c14f956300960a74411882522861f6413f89751baa2faa13fc2671a7e0b6c6b9404b819a0cfc01a88f7053e558c21a8313004a52dc30581cb0526330418d804b04fe44bc2d481490606570c5d74303886a182c04d85d6853f0334012803505c223dc30581830e4e15cc2d4829d1052208430c85ed0bd2053c5f3429d974211c463c427f8c16012c30c85ed174e09fc5d7404b90de20ac02540cd806a52dc0668fbb123d0336189803511ee52dc305829d02d217b406683350c36186419b85350b5228ec24395c31a9105a65e581af17b1033601a94b70e4e0c4c14e88f70c16060c06683390c3103364329143019a2f2c6ea8bd8819b219c3ec88652286182c19f80350396104c10d821901a20334181805f846608c402f814702d21f043c789fd033a285a133c5eb086a182c23581d1813639fa0a4c03503061f7c4568de92a990456118809ba2861d6c104823304860522012c33f006a0b8447b94b70c16060c1e780a7062605ac08a8347086a558c01281d1013624c42d481ff031e185c897409b8c160cb44119143225e026c0c785ed136207fa0e8c86710de0c443ec91471056063c0ff832d0b5217ac93e88df053d009621a860b03960a4c18d912f031e07fc2d4861910de20ac18a802504cd04561e7833105024fa496794c1005e04540e84347919e182c14e83350c36186429a85a903fe063c19b83471142450c11884392b8634921a3c41510c614e46a64337ab86355219ac865228634a46ea8d52866735540ce8d2a853b327c0d78caa82d70f3c0c1872702d628041b88e5706d60fd419a833304c20a744a6833707490cb65f884711a7d0c6e8a188232ac6175c18acbb308e23292189c035296e031c307878d0b86060c2b987290e420c52188c60b10ca450c8978231060710e469442e185c200d4a5b891e85c31c9c01a8183157e0f3c1b88a011cae0dac1fa83350666098414e812906350b7610181f90b525612133cbaf04ce2e9a159c035296e30d2129c4310766127456e860904a6089c620425384a6310a14fc435080e182c30c94e3012e557443781050752063c4158ba127da57c44ba4025886a105c3ad860b04121864a71955d10ce1f6401242978c16186443382090eb6105c1f58288852717ac2f68bb2851708a45854287a2aa56dc5c3428588a2247a13fcdd50fca21544de4267887206740a685d52ab9075e0ce810e82df0cc4967816f02cf08440b340b183da4b0a025cc5718aa11c45cb403580960cfc0109497067e008402580b1006a037c188403584be012c334803503ae02c462e82672b862194437914310560a5c13f8dd516c909fe2f18b2281630cfc01091b30096171c025833f004244f418180b084bf012c19f802100b2183c12f83110606166c70f425f867e0084307825f133a075e025833f03ae008212fc2870095092e1cc8354844f18240a78b0a842f2f2c0788c9e8097012c62e81e70b5a016413381e70c12186443387d90515057e0af84e30d5e19c43378dd0831717b4a7d821681372fb46ea8bd28097012c19f814f0041012e025833f23660082025c33f0042183c025829304a609fc3c6404b8c1e0acc3c68425132a0cfc010824b0c1e0acc3c6816b0d9201543688425132a1c9c14f833f004211342fe8035038a30ec11384e50dfe4c9498d8597062654dc29582850252142404d818b04be012c0294227867e008422683d7044e0fec34f809a8567411c19f8021053e17f4a0e82b31c26139437f93251492) (q (ReplayFast.packedGroup 6 0x5a63048168825710d4431812b115616a44108930806303fc0cb80a100a6183c372878d0061065e0508053002203fc0cc81971881066607f84070142001c029860903460a540f08199036a075c1018e451611080e055817d080e4a4c39b8357011e05fc0fd83a90b52025c18f848483c30c7c60641d79c8a34da0d1c0ff123d065e4248d6a831b16b421a81d682e311243a341698b5a279a095c8630d9a22846db914307520632018c03120a90286050812b15f505260298c04825f14d417d412b800e082c1cc812b0c160284003805300222c2c0a4812f161616b40be84350c161814105860f0c3218742ea8535035e4c6c0b48aeb15ea571c22488230e8e450c428872d0466160c082848126cd05a61058a4909ca10ac41a8499132a18e20a4c435002221bc41595c715d104be2d689308257028409540ffa26e001a050d4ed000d019e68281af19ed001e0508067000e0414029812f15f6048c61a860b19ba10ec11987e30fb203fa097c067000e017c57d41298a8201b2084c4c91615041e2e6820081432f74033c109020e019c2f6860b000e041421a82332286208c91683a90fc61f64898815905ba00445fe8abf15d20284447812901562bca095c053155504260298aab020f001c08281070246182c21a82332286208c08495c70022326a084c435063e571c1324107800e014c09180c48157068c0b8405f8a8217f402f4067800e04140088067020e182c21a82332286208c0558407135a0ee4546410780a6019c54340abab8e2e92033c0070246026a003c067000e2bea033c00700762ff418e9325157e09c4396828112b62bca01dc01115d1008e7228cb48013063c08740078012019c305800717ba32b46a685ed15fe1f6443386190c3616a40974007800e00242a084e506920d8c29692ed0df2008c162400789de04240338009015604ac30585ed0c32219c3ec8011134a324c64588572b8210ec01d8e892aba041c003412b80ce182c05585ed06a1008e27285410bfa02a42e6824d0046142c8c5410980ce182c00480ab0bda04242d48cad0256353457f87d910ce186c097c5371a8a0b7c2d68d52825716b41c58d52821302ac2f680670c16002430c88670fb2053c07fccad15fe3532055c00917b9028e1f98a49070a1b5c1fb406780a630d4004c011014616a4055860b0012026c2f68067193603fc65b85ad19764f6416f8ca31966223c29b88c281ff16b41a48cba80cf028c0558009013610d42d480670b5a03fc18f8ce919de2b749ec83ab19a1019e2d6838b0f65002605584350c16028c00882f7029e019c2048109193626dc65b85ad19764f6465183ab111e043c3268823032e034c0044109886a16a42d680ff021216dc09593d902d235a2095cd3b05be34c2084c435041216a41d5888f02122b744128d6f1ad21f6489881590f9503fe2f6860b0022344c0958d190c3614dc16f8d0e80cf053c055860b014616a40088bc717ce019c2f4861b0a6e2f8c16f85ad17d502ae02980c50146014c0088c21180a2e4c0558c4314762bfc62787d90bfe20944478bfb1856029c14088c72a3a0a3c18c83f105924c2c24140ab8b5a0782051c0ab014617b42f48be6814703fc21a860b0c32219c43787d91056028cae380110292326a051c0a3025d03fe0298011184203fc6028c4315fe1f644128867111e25fc61593d9189106962e182de8157053c10b8203086a182c30c886f034a02aa10bc5ed0135080e0a78053018907861148c48815700445e380ab1935042620483290211075e30589e6836b0eac0eb4199863e09920bbc435111904be0088bc680bb208c41291430fb244bc119821900ba086a095c4090bda0044432886710de450c3ec882b225e08644d6818f02b20ea41f08c72824f1cb4138895a80cf21944379143105644bc447818f00cd03fe0298b92818b09d460940b1844e303a055c60b0bda10d4aae818f093a0c7c1328c7306820ecc67e40a3886a182c202955d012e063c1d5806781362e841a0897480a70044307952900ce049ca6586b3241603fc05580c500a6575c09540538302028c02980b109c504aea948067024e532c3598b9f1616183c00880ff241602ac06285ad205d02ae093952900ce0e4c30785cd0aa2575c0554127aa5208ec5fe40c58256049c11f85510a3e028c27080530163080c15485732852014a055c6e5247240ca033c44f041a00442fe81990726454c097931b14921acc062830f03022f84200845700ce15cc1018279008e3a32033c199041a2924a94812f17c2113c00891530bfa4c6c18780c50802115c35981811ca2040c2728b9f1616182496183930b5202c42e68665036a37f42958e2b02ee14d48c2885500ce21a40558614836b251455980d115810666a94812f17f905de39685fd031e06a42c38e2b0aa64a3c2ba416b85aa435a0b4c3b915b9052657f8d1282130eac0bb40d18b5a0ebc0da409b85422efa02fc06d004b083c2ac931a8023017c068833f004a040c0088015063e30d419f802500c6040c04d8011033e570c4339147006a060c2bc8419079a0524198843d148e1c4c143810902ba50842228169187d052619f8025020600445c980d10826081c19f8035079a106401280630206026c008819f2b86219c00a82bb189e1d6c54982bf1855042619f80250206004455540d18022) (ReplayFast.packedGroup 6 0x7c11e88670fb204c6003833f009630d4088c007067e012c00f85ed2b2a44c4065815905e22fea07ac5b7003e072ca9480f5022204c4684801f0bda16dc305861910ce451c8b78d58826317b4305861910de20ac20489ad086a0ee408fc2971a3d044661a8c4f095a02cc61040f58b6e007c07f80f50222342400f85b701fe03d4088801f0bda16dc305861910d21e8c66e8d29087606bc1d7955d1aa6063c2aa85c325663d44a5041118bda182c30c886f105610244d68471241103d607f9529003e03d4437882b064903d62db80070c3a14dc07a40ff86d2001a07cc0a71c421ad417f8ff481eb0f9c62140db886602ceae3915b29a101ce1dc953e803f001c039841b01ea001c0398fd712ea02cc20d8bf10eb617ac2219177178e007c19480d10e3253445f588a1114e22ac5cf881310422e4ca5282090c1610e4127881b057220f417580ef01ce036c5f389a70f7e2f8a07ac92501d608840bc80f1827605b403a82e68167001ca358072813315744d34073800e47145ee80732a522e4c04c8e4517e10266a948b9300e6001c04c85e907ce2f9a04cc4350c1610141dc8169012e2fac2db81a517c501ce00380b3086a2f1c210807317e202640318ddb035e1c4ca29897480e72f1c00383e717ce17a403980630b5a06bcaae8975031e03661e1844904b502ce003804b172501ce0398006812708dc04981de80e711340398e71039e0f5436486d905fa01548b040a186620f0c99982688133525c0034095878605ba012c5fd004901ce0738072803315e400c408f83960442004c2cd001101e60e5825e80430cfc0104063867e018a00ac33f002901d606d82c280b3072c02c406d889a1dc2029c3fb0729012e0988102800f002456780070b9a0024008804b1936132416f8cba809701e40048cc0800f001c03c80092996012c03680530022301430580751982326c659853701b101d6004804b196d01b62f685e91759012e03a828b016601b402580090022023c2e6853d090e3302047cc95099232d203ac5fd000e00240088075045201b464a8cb109920f6465a406d8452002465d804b0bda17f40038009002208f4433914707b250ac660404b8012001ca65845100a600440e88ba50c1602cc1498bb3099253445d788ab104218642db80951755002603c808f0022014c08f804b00da002458580072996026458340098b5a002405084c9161101b6047804b0bda01b404a86c51616032c16895b2816717f40bb408f80f20044003806d00ea047c02585cd05be023c0048a3b0b5a35ca047cd131ade13246b4407580ea023a025c00729962a5c078875d00da173408f800729960044054808f0dca2f1c5f3871929a250f445088a71c2e205440987a300962fac2d69157224e25d41e380ab02ba08040c0856b0ac606b417a802e80971c6420a94cb27b22e844ba83d10095023e05485cd0a9603d405983d1011e0e9a07ac54b02bd03c600394cb00f22fc203ac41f299603e41e8917901fe508403a406d80da2c0c08f80f100da182c00880f50bda2ba42db87a122dd03d60368079162103c6003806d29962a5a036c007023e182c0bf83d1014e01b42f680f10a6a05140a180cb020a56cc3eb87d92286219c1178619031e39ba078c5ed0c16186c43387d901e256cc0ac80cb03f203d409d406d800e532c5f1800702fe110c1e884590806029c03c811f0c16532c0088bf1178e17ac38c885d0b6e229c45588130f462084025861512ea14d429b806d17cd05fe640818d00f2065c6448a3b190613240bf4197823e17b4003860b2996004468f85b70c32219c3ec91472b660b5c499418d800e532c5d0417f84523212036c0ab00d905de1ec8006823f014c00394cb17260044610844317f650cc1e8878708b2313c1f984c9147631241cc8c42820f0e642a8406d80da061203cc5ab000d01d605382b7055e1a5c8e5807900ea041c09d86ad132a56c207fc41f132a09bc00b81a081f302a42e689950a96123a06cd2890c3503560ac906081432a840048ae6811f02a41ac8e0a80970ebc19481a68013182c2f480d501f1001e0038009195900c66d58b0a800f001c0048afa800f002405080070c1e00c489b804b0dca1e340119054809716b46d58d488063001c6d5801100a602840048007226e0364aa5817d252600c430c8867228e218c61b804b01560d5c047817f079231ea06cd54b185e340c6a7860b0f5d00c6304860b1861008e3668d5880130364004811f0c1600c42f480ff02922c2c01181770c3606dc0d88ac6804710142f484350c160eac44e802282931014095c5e9031903fe004803100222b1206cc031014232da011c5e9086a182c1d5888f021e208c414818f22862084119861b020a14d49bd81b68013047c01880a1000e004407f812b01b217a400881c90c16052441488210c36186429b85a90012008a0a4c8f301b300440e484350c1632742eb914302fa4a4c897818f01b232640d785ad1922167405583a906ae023c0bf412b992e391465c4009815205f40ae81fb0752002208fc031029103660be85c30aaa089494981fd03f60fbc06c808f023d00c60188dab000d00c6203800700a600440be81970bd203fc0188b0b1892182c21a812b1a360ee40878097031e16a4267957e806303fc0cb8007002200c42f48407086a18240be812b1a3e))) (q (ReplayFast.packedGroup 6 0x1445b0403daa5200f2047c019007613241a48b6c80e701cc029408580a60024039c0850141014e0508b8500e6391c039827b00125734004800b1616014c20280f919e901ce02984050012002c5858073011e026489c80932a9d0266202819f01271f8400a408f80162c2c2028169086a313a039c0730bd2573407b8b0880e710140b480f9086a3052029c03b00122bf201dc07300ba00ec0398e47007601cc005841b264a1bfc0478a1301be014c32b403b8076024c11d80728127026404981091621024e0399391012502663c3841f287601ca049c0990152004c0498b0a8153001c0548668813301cc047809900e6001c047c2c10836110c86193250dfe04b4509885b06761a7c1a291ef0db611ba045c4c9189d01d6008800714ed01ce2d580730396023c01080f5233601d40818265178e023c8cd813101160d2468c408b81163fba098c28d184601241a48d1a80eb03d4a4d813700ea04c4039808f01ea466c1a48749171d04de03993a900eb04c4039808f01ea466c03a8bed0692023a03ac08f2936072c216834900e904c6264807313de023c07a919b1782526c2d78609172a10ec024819311b217543f28541004a2154094858509024a5208fc9ef17e103d607a80730396008457440f580e603d4588820b011e132412541098e922aaa07ac073162203469d48a9680e701cca4d80a100162c2c0688073020613245c240d180e6040c0048b9f161602a62648b1080e702a4039802101422d6c541801901de56f4264839916fd02a65c28073a9960284054807304ca0024042c00b021101ce0548009014201cc543843b0012002c58584c9151a17ac0d785ad151e3a24082808480e70024050800b161603440398aa1079a17acae18e7d10cd01ce004807281a30024050800b161610ec26480c78bd6031a042c183079a106c2218f6f015602141318917005e08442624085866206b41d0839d06620d9c999825904ae220c042819a8153002458840a1800e00445ad80070133026426481e716fe0d245414099800e2e12049c4c9150901d662593a9165101ce2648aac80cf1a5c1d140638596570202ec14f0031012ea6d8018807b002401e84c9165e10d4068403d9626391458f4019801201640098b7f001200d402c8b5b0992002402c8b850b56002402c801916e1007e01a8b5a80330024009805916fe002401a801900b22d6c02c814916f100660048059026d00260048245001202a400f800703960174132803d087601d400c8fd7088616ac049821f22ee005c082804b013201cc68d4019803e17b401e806700c6570c43387d900ba099421d85ad2aba3a2408281cb052e06bc00c8007084200242a2860b0152183c09f80cb2b2a062c0ac80f50f1a028419940f58bda018cae188670fb2032caca80f5000d044622483c3031103d61b4835318e9019e01e805d04ca019c00481a51a31019e21d80090a8a007c05485ed000e072c2bc85ad2b860a5c7448867020a1f6409f80cb2b2a019c1b48d0a80e7182c2f682330d9e1f8c29a87d916fa0512025c5ed0b5a06bc14b8cfe807b0174003804b007a110c8bb8c20807b002402e8007009630d4003804b00e6018c01e4073800e012c00f85ed2b86219c3ec81111841017600480a9003e17b4039860b0a8a017421d814501ea050a02ec545000e01d400f80a90bda017408f85ab028a024c06580e710ae02643ec87df10ce22b4ae1916f19e1017600f80a900b9047e00381a519b206bc2648cc906d2337a02ec43500b901ce0038073088646d4a4d8bfa80e754a400480732a52007c20785ed182630d407cc43302d1036e61880db189503d608280cb0466492c42b40d1881e17b40b44073834a312202ec3b9134100f60d28c1c8013001ca4b8008802b182c21a80728013005400f8009007a01740038443236a320202ec1cb00ba099406885ad01e9034621d85ed052e359202ecd451c8a359201ec00728d60054004800700ba0344680803d035e0da469040d184ca034407ac0631a1d034600f85ed0b5a0b6cae1886710de1f64415815f1a1d017600f8015001201746a280150876007c207860b001217b447983b902d220a408780972a7e20840c785a9020a186c29a8d6106c6440c24a855503b2528202ec40f0c1617b44e58cd5086a017447940cd819a209200ac0092a5230f2004c007292e005422191770b56007c2f681cb0b6e002406882650876047a068c01f002a001c22191b5001217b42db860b0c32219c8a387d9083611642d58fd708a2215c8b780cb19ea10ec7448105027638840fb80f9100a3fca004c007088645dc004804b1841002600385ab1fae03d4068801f081e16dc003841b088611641d485ab1fae081c0048e8b065210dc098875b0e3245bc44c93a31142229c397873102c6090c40d88130f460af4a52875910d6198c31d4131989e3ebc6b940d1800e110c8da85ab1fae3a2c0688c8881eb03d46098faf19dd03d667a80d119a1005600f85ed039616dc07a833f007a005411e88670fb20574098843b052e356400f85ed03960cfc21d8297000e565489880cb02b20bc4644415d803e08f4437882b10ce1f642db85ed000e05740d7843b2aba063c0af80d91a51057e00f85ed087655740c78007084210244d6959522620ea406581592b7a0bc463c84490662464c1ba93a482bb) (q (ReplayFast.packedGroup 6 0x1fe4b18020800f001c03f40a3800e046a050c007270902660038b0c812f001c6ba4095800e35c2049c0071899023e0038b828117001c65f4089800e321a042c00719e501ee0038d6c80f3001c69e405d800e34742fd805d0f0a5154574405d800e3474a188d0900ba2ba203ac0070f123472039c07315d2342402e80070f0a3472039c0071a1234745e3840900e62d6c1de8e5d135a346441286530f0a347a039cd0900262ba202ec0071a3a17ec6338d1f0816017467e806316b60ef472e84d71a3220942df914724ee08d2031d4e702fa294c2e58737027207ea02ec0071a3a17ec6338d1f081657c441188252286451c6ea82350cc2346202cc12505a5014e0688ae880a302fc099941280970eec09a404980e2126a01ecc51007714949e24035802600c60038d56803306748a18815003100960038bee8043001c68e4013800e004c01094511ae90086010802528a254a400383b922de22b4415922d18990096003945117dd008600394511a39007e21a85f3081248b408780cd1045004e003947700fd002e018800598ba004c7d291c50016007c89b817d0dfe22dc37282f70426072c8278f93000a1f044438636803f007c00991370b964714010802515561c640f29157102e451c48192390ebd009689b8b10804308ec005401f8026007c0058225157e0f24a53401f8b9618b2009d4cb0025006671693ef06f9005639994bc8027004c3ae899d0015004e0039137161d002ea65800a8023001c183400ba38a2ff2004c0890279001e0058009002200d4003844d1ce2004c16091b30dfe46e418582e90dfe11347d3401388420f0c0b3809506623dbc967825c801702140034009800e017400a4007800e040c00580090042308400382650026002c00480210032007c30584330aca347a00fc00916b5006600580510031002e0058079002b001c574400b800e002c0818aaa8017001c1328013086601d4334800b002a44e458880c7152d005603a8669002a570c2f48504802b099403a866915d2007c2198865228637545888af3018e376c1e183311b3a2a5a005c00700ea0054003800b0bda3a3c89c8bc680171b74334800b000e0994009843315d200842d6955d031e3f140cd8110802b001c03a8669002a17b42f48d1316f22a5c7dd81af03c90056003826500ea19a430580130866570c43291431baa08c40c78ae9150603645794013800e0994081803b0c1e014c00480190042305c5ab843b0b76004c0248e892ba634140828cf7061a0852009c019000e00ec2f580511a15001e00a9529002a0834025800700b207c44f78a96800f005401e8013004a001a009c013000f001c5414013807a004c5858053080a012c00a95cd02d20da4723839a804b45c438e8429132a113c106802523c619ec16c838501c60a0c03d95368097005433f803c802b00f400a8059009601462a0802500c604a405192ec809700f400a80510096022c01d81cb0776016419f8b9313de2c2c33480731539022e202860b086a573426d404b8076012a028c01500760144552860b15b200ec5ee4051807a00ec00a804b80b244e424c8bfc802b014400480190116023c025801506922ca200ac3b9080a00f43058435002a041400c80090a820c34976836316361be42f68801093a076406585a90446361a047c05100122cb402880090116012c2d68609077210d424e8b1c80970144025803c811700ec028800916e1018e012812907190146031808b007a01441dc9139000e463c07094d7080a10ac537860b11e600540878829020a063c41081eb025e512430e8b0b0b524a2cacd408b80a2004c585808b000e1014537812b14fd022e01e8013161616b43048051077210140458aa90bd2025c21883691545022e0098b0b080a10d40d781690bd20da4578406380c6004c5858051080a00f4ae68169086a10c453780ff1545018e0288063007901cea01807280c70ee4ae6808b161619a42aa800714de29b430588f3086a209424e87d90b52018a045d5cd080a03e40b495c3086a219c5378a87153e1f64003821b08520b0436e91408027004c005800680a700ec57d405180760144005800714f50146585803d007629ec5528007035e0da4576403d807a014401d860f0f5a1cb473680510bd600f42dd94d11156208430c87490992014c105805900760e6406d80b080a3024c01e805300b2014405d8051089e00f41dd80530076183c58587470e5a0164302820b2636154c2278025011e512429a921b01e61ef416c93350505014601d860f133a00f40298051080a026421984cd0a6a0164302808b01da486a045c03d00a22c2c308808a813333c43088c148127014c01e82f900b1023e30485bb00b2072c307886510d221443e887a30b0e1a9c3aa818f0e260a0c2b980f30d8a1742042c03b123d014e01e805300b200ec30784c927521d243d6872d010a02cc2178746810b2f64ae58b8a80a700f4042808f00a6024c1a4805881272fb406495291895023e042803d00b200ec5ef89ef06923552042c053161600f402883b70396016419f803b0c1e0854039c39907a6381a029c11f0079014601d8d58807b028401e80732272006201ec07300a60214047803d0142006407784110bd600ec307871929a2380c05983b90f76229c21783e310260d3412782ef0f1a1b6c36a83971652) (ReplayFast.packedGroup 6 0x54a4031407d80da014c051807b005216fc6b4406d80f6151c939807a80c7397462140598426004a029c00528a201ea013cc512af500260148027011e0164051854d00120054596402780a6514401280270125014e014945100a501660148b1c802b014c00a9451163900560298059001e0ee40368063002a25d2036c5fb014603b4a754059a9be41c4051405388a2009404780070f1a012c4e6808b063e46cc042404b800e11443c6800f0057001c04b840b086a0824a76952102fa539c03d80a10dca022c7d180cb10c6135445483e90686020a014c005004200a400380931c7e025a014c021039615e4228802912ea071405f83b10e6600ac5c98c5d001e0f4c7e78e2b11f2313c94787191f9900ae39983b1037100a60108005005251cc2fd802b226605640ad8c05063e304c0868bfa8057100c72e83f128e61144062876517f500a65c985b5077a56ac8a188230052135c5f840298bea11240c984350b661e1401586c30efe00a41f8872d125e026c2a98ba10bca149c4634021aa520012006c007012d00160028099001a316c58840058132001455585cb0b7e2a0c5858021031e06544748af2804302642e58a83000a2aac0068b110b7e1e2c57d83bd161616a40108af3088e118c54b87850efe070c396800f026a174c0524021801a2c440028aab004219fc54b40218132172c541800515560034588878b15f60ef42fc878511ca485456780fb001d00360028aab2416113c961818f00422bcc0258b0700a6003c02c8b0b0e66317454b85ef001a2bec1d9843108160014555820d276611e451d864d22d6208c38b8715159e034c06786cb102a0e0c1c08327065645841208ade80b3003457d83b3081602649d988250ca601f2029cb070bde063c0068afb000a2aac106809910ba22842fa88152916217c585872d0aaa076c2f2404b801a2bec0108af30766001455592c3031e0264025800f0e324a5c581805316161ccc2d881870ba6573a029c005155600343ae809925860084579804b001e4a5c3328b030e3217dc57d83b30b7e06ac34289c115060f4c77685bd1302437a025c0530d92012a029c00d18ba2a5c57d802115e60ecc218916a80430014555800d2586063c9058afb013206a4a818a8316160ef42da80210e261c640078709152e17cc906815900a62b3c51d8b0700961b2493e8e8522d6229c06584330fa22b7c0f180590102560455f40538712555c0a9404b901a0262010c00515564b0c0d48a832a062c2c2da800d241602640108a970afa2ff4002823b155500860068afb077a084ca56805305321cb42198adf0c962afa006c0990f120344007871900422a0c1dd800515561a4454b81610be60034a418af2801b0344007871900422a0c0028aab0d222a5c0b0844101325264718839108ba106c567821d001900864268098801b465c583400580422a0c04c884d000a2c2c57d843500422a0c036809900162a5c8be8b110f0a0032002c09915f610d40108a8300da001454b917d01922c42010c06d01b22c440108b0b0326012c57d83b70161012e0108b0b032618340368099286238c454b872d0b6a012a010c099010e2bec0109431152d008606d8af3032210e40438afb01b22c4403680990be6008425340db810e2bec04c87892421021e04c80d9162201b41db80db15e61cf4043818f0161036e03683b701b22c440c880b18e3202c206cc06d01b2036c57d83b7086a03848af8b0a81c302642df8c5b0131036e0b2809881b305640b094d7152d01f662e8a9680db003c04c806d15065324a6f8afb152e01f4007872701b501b606d8713001e02640368a9728622bec1de80d901621c9c58840b18816135c08780b11049036604c818f0322064c57980e9161501b606c80db001e0264393942f00da2c4206cc0db0e26003c58585b501b22bcc1da8733029a03442ea8afb0e4e573c58840d981b2003a03ec07d1621036e00780db01a22bea06dc099001e038406d8b1081c317e470d40db801e0264205807d152e537c5418e5d09b22c2a06cc0990892070c58880d115f6102c1de914500fa2c2c54b873d0aaa16fc834820b0bf6153c2f240d1813202a620c944080fb01f421a917c80fb17cc20b800f00fa1f648a387eb255e45543b180cb05ae056438986c9159e0bcc55f407d8fc62094036809900fa1834054407da45a0ea4036809900fa02a6a178b0a80fb10d4118818f013217d4007806d0be6105c2bc95ab1f8a2a0c08a81830b9645540ff87130c52395c45a95f92af501b62f9841701321e2457d8e03001e01f43f188252be248b457983a9077a0cc455f8a831b5a2c2c306806d01522ff203ec0990be61e2457d8e03001e105c3ec91470fd61d8c16b8acf0ca639f458583a91cba01f2066d6252a4503263c29434818f17dca4f40c1976250f45f340bf8326065461540bb9bbe35fc0e68df08167023405683ff07e6015436482ed125902c62e99474803b0cc4a5c817b139a108c00e40a98842030203fc3bd006101f6306801e806b01d404480a707a200d442380eb084e03c41104075879e0222039c97b07de0bb2010c72d1c61003e0078c212a522ba2007c07500e60082006c5550bf216cc007807d0bca1afc006837706121df434d82e480432ba4a25802080eb01d403f8c9b00422ba402e8bc7298a465c68f8a3b1a25)))) (q (q (ReplayFast.packedGroup 6 0x23e24f80108117039c158408989660042042c00f1b4e32b203fc695007700ec24d407d877a170203cc09d012200ba03ac1d5127a3f42036c1f9014611ec1ae405d89ee3a1a02cc0b700c5014e919822b0d5900a647688ee804b020479f84f31e81006626f807d002300946a28007015e001c0b2801100b200a45f180530faa36442f88d5f077605840368007004a006421d84fb22be358a029c075000e17d402e8ae48023014c53e8053014600440034075a83a001ca5787891a6201b4029942f02962c2a036c00700a62c9c02c802917c601b461f87d501523062036caa72966001a02cc0070f12016202ec547295501660368c3d000e17d4317805d00b21f5c8a180072366151c585952719c10166003878900b10176a17800680b3001c00e8053909a012ca19808880971e240034029805200946a24029a862001a012cb03004a001c0158ce11aca10cc18f840b19663204a39802917c500ae0188034805300a4010825910b234c2012cb0300622c0c012800714a62dd2012c04b005600942038e5d029e001c9a98d5a809700940038c8129b236946b285ef009628ec5f1404b800e53646b2802b0bf605cc701805c806b536400340318a8e001a015c23b187900a66b2917d1a1d00960029497196500861e08678803b465c051401999c6351c0528b048027374c9fa8de6802317dc2a694aa801b1c4ca564007802601e400c808f0042024c0c884390412003400383ad065200442218787012e1d6c208801d103608b415c93f1010900760038019011e00440098079001a1e1c04b84110e32007401283ad0652203c450834f10ba02ec04f401d803200440068007003a023a008c00d000e0cfc008401d82c2004c03c83ad06521e1c9d18096801b003404280070062004c03c84310032023c19e8823102a00840498f9b11d5003600e8031000a003400980790862006404780071cce00d200ec031063e022a003c00f000e110c89f8088800f00140038019011e004c03c803107624254007801d012a00140068031002601e400c808f076210c401580250be600a48b588010d92032c7f282d7011500ae0028fdb000a0a6c049800d0062102c0038019011e004c03c95f108aa20942e99071228e028493e4029802600641eb401d80620064047801d042600a200ec00f000a001c0068031002601e400c808f032a15e41d88431004a17cc16d85b50f1a0f5c8b582991002024c90686c90e26032c1068989118a056417986990e7e02842ab85fd05690066002801300f200640078329001a014c0128417040e012c00e875b00561194049844d08720c5c15c881b2799006603a801880a7012c00e94cb2a420894018808b07da0fc418b831f0109012e37f802b810a006404483d100620c7c0154035aa420092015c0350115007600c801300f200748d88e51012600ac1e8803100120254172801300f2006401583cf001e0f44093803080570074003801900264ceca3e802b012a41d4335402b805600c400e80131ca2024c00480788057004c442801d8112004c00c8079089a09c400383cf07a2003c018878d0efe1cb44ad40098766124c0044019800a003400e80250be60064007802b0062102c00980790862012caf8916b1002209416b8e7d0115012e015803100260ecc03c401d8032003c01580310396084c0728119012a00540494019805600c4006840b0eb6004c03c843106520eac02580252a42022c00e88a1114e204c18f8085089a50dc049820910360ae416780190e2639d404a404b80620cfc02c402b802601e42218d0d0a1a025c0128417000a45dc007832922de1c641d793a3114e056440987a3294a022412780a7016206cc15b401d801a218ca7680528027001400e800f002600c403f8093000e00ac0478611012a1cf4025402b81360094009807f01260074007800700621e34015409b801a01fc0498013006210d400e917d001d004e00e800f000a0034009843d0a1a009403f80930136021421d8007018a45bc04788a111563f5c05593d922861e94045809515fe379c03181050a82061204fc5ef00c501fe8a9808f0192454c047823b010a00740078031086600140068e67013e009200ec01d000a001c03f401d800a0034009808f003a00942f99153012615dc04a860d017e00c421a840b000e0cfc3c6811522aa02243898e5704c209a205fc007018a4f6c0474013802602fc01840c9800a001c062401380260012025c45102e1004e06680930192033c047804b0025033e0668093001a001c1d4840b08a2451410a809481930334049800d0816001c22883c30f1a023c72e80c8819b4b0c0038451072239b203fc097018a00c4205878d00fe008404991450193484404a40c5818a507400740c5887a025c9d48025083a116405fc3c5011102ee06a878c81730ab435a40b187a238f2052c789017210fc22f80a507e20f4405840a58a8e10fc05280cd087e117c1f880b90246206496840b1814a10fc091854723864b42052c4fd013702241e29421294e02e204cc06318be1b34644407d80fa228c4ec899281073ec40418eca810f35dc05d4083839a3e4a040d0cb21ae13d47a1407d914601f425b849f1e0901f677c84ab21c501ee5ee800917d501b6a4d800480c701ec0318d4d295e0012031c00500a7014c051807b00da01f420485bf1ad2) (q (ReplayFast.packedGroup 6 0x262e88107001211fa02dc04d0a8e1402021c6ab055a00540498041229e1a3c6c080692572010c02d8ea11b2e146c2b0405b8a4214646bd85608087152474e4041802a0a8c15686730cde19c4355805b008601040378f0b1dd23c94333880724b21fa4751914f25721484794405b9d563aa47538eaf00d2011433388070fd23a4c8a792b90a423ac2020c01505460ab433986ab0136024c02d81cb079202dc0558ee51da607bc02081471d6502de00a82ad0ce61aac3f4882f0646148c76b84ef0012042a055c68f00d2453c91292cb2572360400e85791c5602ac2908f211e5607bc1bd8eb881573a7475281ef06f6036204dc01505460ab4339866f1daa3b847838323012b1fa48a7888701223c242908e9b1b021a3478687771e1d024635d83010d121bb202dc043002a0a8c15686730cb6016c23f882f1072453c3cf83231da601a43478d8125723a5c2908ed880b71aac049801505460ab4277800901461544048832300b61fa48a79225012a3b9475b92cb032a007204ac2a3055a3ad400a866f0d56189c04182d51dd657f496592b9003a065475c852101b1024600a82ad0ce63b5c03ac6271db9016e27780150d5600242a8809305460ab4339866f06461fa48a7922500b6017477282d500d24ae42a4809080b7005415182ad0c4e016c77592cb06e638ac46281c480b715e4775801d80d2266200ac2a3055a000c339866f0d563f74012801d00fe199c3f4914f244a016c03a86ab00060ab415186731fba0054055801d0ce2008c012866f00fe199c3f4914f244a016c3f88837012e3e7c044852280b73bdc85590e100b64b2c1b9809b0af238ac39980d0803b0054055867300063f7415686712546007477b90f31f3a02547e8401d802a120405585a90ce6000c7ee866f0ce21aac31e8075016e448c00e80951f4102de0018673055a009405d8fdc80eb0054055867300060ab47ee866f0ce23c5478c8ead05aa0d2c0448630802b19cc00182ad004a3f74151866f0d56196c03a80151e2a199c3f88837016d005603a80db002242d488d86670fd2453c380911d0a523dfc6c0868d223e1ddc00a407581b643ac8778ef72156199c16a87e90fe2453c3d8870121e214a47ba8d81281a1a3487a931f00e9036e06d90eb1dee028487040db81b6004404b910081b73c040498f10815702ac33980031fba0ab401286ab0cde01fc33387e9229e0a8c06d8e551dee42ac87087011b82022c7ba85270ac1036e33980031fba0ab401286ab0cde01fc05dc6670fe220dc32d80b7811211fa03fc07f21dd022e04590f08157159c05580031c2102ae15686ab001a050c0024095839a03f2048ce9d1dca3b5cafe8f0281130024002407fa20a025c78a407b9d8a025c810405d80ba3c1c0498f1e80cb02544574009800e52bc00386ab075219bc33886a500ca0f041e4800f0012033c22488c900fe402403d8c4f0c2235ca03fcd5900f702ec2f787190521019631e864100ca01ec39f932480f7001c338900880cb019433886ab055a02ac01880230ce6000c7ee8007075218f4320865b2012294c39f83d301a20cfc62e870304aa01ec3f788910e3601fc6a987331a5101fe03f82e3095901fe8b584f90c9901be84780971db5019600386ab055a19c42a380e10285000e33786710d5618f429a800701b6018c0028003011213cc058808f1c2e409c03282ad1e3e3c9c3118143037e01fa032c007000a13cc047902700ca40249bf40659c2e02c404485351e3e3c9c4448623007a050a001c6ab00ca000c156809e80071aac0328003054a027a001c0db00c619cc3378065000614d433780b68007405c7f68005055e04cc8078fd91e9e1a3c17f887100060e3a032c6ab000a001c339866f0ce2038c053809d01220ab415280090fea02ec80d937f20264a8c2c8806f2196433c85190731f92188c16a806511f6081486640e3800a14d40a186ab0ce2038600390090179027e760809f201d036e003866f0a6a031a067c7851ecd02a6054808f013e3bea054d0e501623c1a04dc48b0d1e3b8c04b90aa812b151c0df408b812e02c488340238046442478c809721e502060408f071e3e024c77d408180ba43e405090e480bb004404b910c804b3f74a5180451ded008e01190e7013e3bf2011c0b1019d0086040805d0049007e656802300c5007688d91052b763f4a00ac01521f644840588f22802b005487b80a91dfd005604480111e39004e0098015202a023c8124015815e026c8074013a042404404a9030801b01dc03f40098146001c00689c7001100360038789003900265c28009165a00145b8844f0146001c2fb854d0c5608ec11c85a916a2482c0e38433022644e40778b3b163a022c8be824705a606f40078b7f16ca297c39983b3001900265c28b71086a001400a917d001e036c5bf860d0012007c5b283a9167600845a181c708d62d448a1801281b7001c33080a2802b001c051854d002a077206ccf491e8e025c74a40d5a002400c04f8ebe81a73b0c0498ec081a343d488580971e35033e785808f1e3103362e5800681934a549c9852c818b16443c140bf86ae4a4a008c4bb002102ee2de8010816312dc00840af896a0042055c475002102a62608010814b16c400840a1895e004204fc4ab0021026e2548010812f1294008409589460042049c4a10021) (ReplayFast.packedGroup 6 0x16c0028067002500ee01d8033000900ee00280030072016c3648055007601240a1403b823a00ea024c0250091000e001805c80d300c402e40678066008a003c1c1000d019613b800680c3512c0034045a8aa001a020c5c5000d00fe2fa80068073188c00340378bee001a019c02b107d00a628a8058804f172400340258b7e001a011c6b500021ab200ec01500ce1ab200ac6b500024612008c66d00021ad2005c6b5000248ca004c0a900fd00060008003800e151c0024001800e4ac400080030ce619bc33886ab0cb6001c3c480090c4e188c00581bf002202743fa9033018e029c05182a52a523f7401482d50fd21fb48a7922510120054810800d00ca23ec01f8321077a400a00ac0a3002a4294965801d06e606542bc81c51f95005600a83bb010900561d892cb1fe100460a1801500fe009401180370fd2221c0199020801719cc00180070012189c35580010cde19c481980110902009c005802500461fa44438033806601043bb874501a100ce35d86870dd500a616a80388017004424080070012188c31386710d56002c3bb85310a5601ac2ef88d280170a940138011090219bc00380090c4e031c3c480010ce21aac9928bfd1b4e25f40239377074611ec00580510191009e00884810c7a1aac33780030002001c00486270ce63f748198641218a00dc1528833214a1fa43478069229e4894245827d0af20dcc39f85ce8023000c00080070012189c801866f000e002431380c70ce6000c7ee86230f121aac0008671202240dc7089021008a4a8c00686f11f5a3d4c3f887b1004e028c0e98ec5054a0042013c1cb0b8a002c9bf88af1d8a48ac0198f34802b003405e852907f20312008d2a326fe01c42e288f5260a0db423d4009800e1e24338866f0d560004339805d0c4a14fc2a38011054a00540048061004e1d44814402781261d4480d4009800e01743ee86710cde19cc00080070f1201742a380110d560054312853f054a018481180270052449485d9097224e0c0400440618a3e147428b937f00e20c74ab28bfd25c6015e485878280531aac338866f0ce60004003805d0022005415285470f12009c7f9802900ae426a014c0690c7a190441987e9229e489495c92cb06f200741b992c72251009e3bb85210dfe2ff41668027005257f485e8745217d00a67c387451f09009e84d874521390056152801521b641dc86390a710661fa4443809121ba147429090d3100e3dca00ac547014a402458540118d56000400a800700ba151c29f86250f121aac000866f0c7a004470b80810a3a018410080a3005201f4834802680c3166486a4011800e01742a3853f0c4a1e24338866f0d56000431e806100de0804008851d263e43543c183f90b3101be051802900fa0cc490f40618a8e14fc067923880bb49cc00340578ce61d447ef404380f64042020c08b1e2d00e601c82512bc6431201cc04506ca05ac37882d5224500967ee802500461bc401bd0c521a2025c7784009801235e2008c0111d8e1f9c04b90228023034c00880a1201d00568028ebf00223ffa004c04525490006000805d00820054151866f0a3a002418282ff2181002600a80410a3e0a8c28e83190086022400389d10a8e2b6a000c05d0086010415182ad0ce601bc0048ebb1d7a20cc8a88000801301bc00a86730012016c7f5400980ba015c021803900de20cc01b87e90fe2072c8a7883700ba010c0208015054600047028ffd0c4e0022000c63d0c823604030868d06e61fcc000406f8086010400a82a30ce61aac03780111fbe3fcc16a8d950a3a4102037c0150082017402182a3055a19cc75d8ebd10661fa48a7832f0a3a3b3202ec015008201bc02e851f054619cc7a58f4d05aa36548fa406f8a3e19bc7ab405d80860054020851f05460ab4339866f1d323a5c74f88330fd2221c28e80911d41010e02e8041002a0a8c339866f202e3f647f682d51b2a147480c4037806e2d0433340418086010480740438086010402ec2ad1d81010e35580a10086005402087dd000d010e02082ad1dfe43a4337804121fa010433990870d5600540208043006e199c3f4914f0e0237047bb852121fd010e15190af054642a41568edf0142016c8564041802a0a8c3558041012e010c02e80070c4e42ca02ec0430d56010404b80150ce619bc02e80070c4e445c38087f723b601ba02ec043008200e43558097002a19cc290805d0fee1ff48d291db0f6201d4313809b1066389c04a8f648137010c02080390d56025c3378e171ef6025600481cb281901d602086ab012e19cc337806fa12620cc88a405d802a010c3558041012e19bc338805d000e148403791190a3218842a3853f1ece01d470b8f7b0bca01842c783731c5501d67be863d0c82018491c837301be53bc39f406f8d1a21d47be405d8086005402dc627000d010e3558041012e004400a82a3055a19cc337805d2162422441987e9229e1c0488791130a423de46c0868d0eee4442020c01505460ab4339866f00823b547708f07012a20ca004c0150d56196c00440418082005415182ad0ce619bc355865b0126016c0218ee51da63b9c6c181f5008a20cc3f8883700120ab415180150c4e3baa02dc041002a0ab433987e9105e016c76b8075000d016e00a82ad0cde1aac32d804506ca20cc9b582cd1c2e3c7c74881f500b6))) (q (ReplayFast.packedGroup 4 0x16c0048531028601c429781410186011c017924f02ea006a004c05b001a004c00b80150036008c34b86b5022e048c008800d00b614ac2ef81210072000c00480c100b2032c099810100ce013c03182af07520f2c00f84ad0c99002635a8117001a016c066912b0242000c004813300f2006401186490d6a000401282ab0389003600b8011022e047401c805b0a4a00349dc820f01ae0154056802f0042010462881bb0039008604380a2801b005c00880390bc201ac006401b807255bc899400d8072178401e800d023a16340908117000600bc06680bf014600b400d8051009e020c00ec2730131006e02d80030051005e008805b0006012400b4019814602e461d8063001e0eec0104017822e04740a2804d005e05d40804011822e047401c805b0006103400b802f0036012402e815127720334001805b003230ec00e93b51216004200ec05b0032008c31e801d009611ec06a405d8006016c08e8049002e006c08b802f081a00e402e806b0a5600642ef86b51e5e055c12c82a907ea45ec036406b8ab24ee202ec55900e646aa024c1330051005e00b82488037047420681170072016c001801b005e05549dc804900ba005435a806704b2015a033c6b70ae9017602d8018809304cc17792ad002500ee8019007015e3ffa001c03b0006) (q (ReplayFast.packedGroup 3 0x12400440118022003a004c0310011003600680688027083c04680dd0165002600480428023002c032400d800a00340188011252a017c0064011804e0034066803f002604a4107806a801b00c4066802700c200440068012802b00ac00040138062050c0a0807103d1004601386b5001f00c4009400d8a5200d40004009813e023c0588ec2800701c447d93808003016c00480030d6a0004029400380b60024298814300e214bc0a080c3008e00bc1ad8003001a040400780a3008207cc05381ed0936055caa9897b0c7a0fbc136400f80b6050c0a080470a6201c40e580b5249e015c1538259001e0eec02d803a801b) (ReplayFast.packedGroup 2 0x140038069001a002400080610072002c03c820f0ab2000c8f18014801700040308069007200240188211022e13b4001852e80030024018814300ee05140008037002601ac06e4001801200c40a1852900d200d401f8001008900260078023002200cc00580310a62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38691 : (runProg 6 (evenMask 217) (s38691,get4 s38691 0) p38691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h56 h60 h64 h80 h98 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have good : Claims4 f s38691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R (R Z7435 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),Z4474,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5211,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6278,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z141,Z3811,(R Z7526 u98 98),Z141⟩,⟨Z967,(R Z4745 u8 8),Z967,Z967⟩,⟨Z1765,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6638,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z4071,Z7769,Z298⟩,⟨(R u24 Z1155 24),(R Z4862 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1954,Z5598,Z1954,Z1954⟩,⟨Z2893,Z6848,Z2893,Z2893⟩⟩,⟨⟨(R u106 Z500 106),(R Z4262 u20 20),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7148,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7453 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R (R Z4539 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,Z6350,Z2472,Z2472⟩⟩,⟨⟨Z181,Z3873,(R Z7565 u64 64),Z181⟩,⟨Z1023,(R Z4771 u8 8),Z1023,Z1023⟩,⟨Z1820,Z5445,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z6744,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4114,(R Z7802 u64 64),(R u103 Z335 103)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4923,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u103 Z2013 103),Z5653,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u106 Z2982 106),Z6865,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z539,Z4318,Z539,Z539⟩,⟨Z1409,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1409,Z1409⟩,⟨(R Z2237 u111 111),Z6030,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3331,Z7267,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R (R Z7470 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5279,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3989 u8 8),Z7623,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R (R Z4797 u8 8) u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R (R Z5504 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R (R (R Z6783 u16 16) u80 80) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4168,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1311,Z4957,Z1311,Z1311⟩,⟨(R u103 Z2060 103),Z5708,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z3054 60),Z6984,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z559,Z4362,Z559,Z559⟩,⟨Z1441,Z5113,Z1441,Z1441⟩,⟨(R u106 Z2270 106),(R Z6098 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3412,Z7314,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z7490,(R u1 Z100 1)⟩,⟨Z924,(R (R Z4695 u56 56) u120 120),Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5325 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6562 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,(R Z4031 u8 8),(R Z7733 u98 98),Z282⟩,⟨Z1131,(R Z4824 u8 8),Z1131,Z1131⟩,⟨(R Z1868 u98 98),(R (R Z5547 u56 56) u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2782 u120 120),Z6809,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z471,Z4214,Z471,Z471⟩,⟨Z1349,Z4996,Z1349,Z1349⟩,⟨(R u106 Z2166 106),(R (R Z5775 u56 56) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3181 u64 64),Z7084,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4416,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1472 29),Z5148,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R (R Z7405 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R (R Z7439 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4497 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5223,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R (R Z6307 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3821,Z7532,(R Z165 u20 20)⟩,⟨Z971,(R (R Z4752 u8 8) u20 20),Z971,Z971⟩,⟨Z1789,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z4079,Z7773,Z317⟩,⟨Z1167,(R Z4874 u8 8),Z1167,Z1167⟩,⟨Z1966,(R (R Z5604 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2927 113),Z6852,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4274 u20 20),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1390,Z5059,Z1390,Z1390⟩,⟨Z2213,Z5994,Z2213,Z2213⟩,⟨(R u127 Z3300 127),(R (R Z7188 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R (R Z7458 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z722,Z4547,Z722,Z722⟩,⟨(R u93 Z1535 93),Z5253,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u111 111),Z6374,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z185,Z3877,(R Z7588 u98 98),Z185⟩,⟨Z1030,(R Z4775 u8 8),Z1030,Z1030⟩,⟨Z1824,Z5455,Z1824,Z1824⟩,⟨Z2664,Z6751,Z2664,Z2664⟩⟩,⟨⟨(R u103 Z342 103),(R Z4126 u20 20),Z7828,(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z4931,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),(R (R Z5659 u56 56) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u106 Z2992 106),Z6878,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z544,Z4332,Z544,Z544⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z3341,(R (R Z7296 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R (R Z7475 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5299 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2512 113),(R Z6494 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,(R Z3996 u8 8),(R Z7691 u98 98),Z244⟩,⟨(R u93 Z1083 93),(R Z4802 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5521,Z1850,Z1850⟩,⟨Z2734,(R (R Z6787 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4176 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1323,Z4967,Z1323,Z1323⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨(R u60 Z3061 60),Z7059,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z563,Z4380,Z563,Z563⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u106 Z2279 106),Z6118,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3424,(R Z7343 u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7495,(R u1 Z104 1)⟩,⟨Z931,(R (R Z4715 u56 56) u120 120),Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5334 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,(R (R (R Z4036 u8 8) u56 56) u120 120),(R (R Z7740 u64 64) u98 98),Z286⟩,⟨Z1141,(R (R (R Z4834 u8 8) u56 56) u120 120),Z1141,Z1141⟩,⟨(R u109 Z1906 109),(R (R Z5555 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨(R Z483 u42 42),Z4231,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1355,Z5002,Z1355,Z1355⟩,⟨(R u106 Z2178 106),(R (R Z5803 u56 56) u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3198,Z7091,Z3198,Z3198⟩⟩,⟨⟨Z594,Z4427,Z594,Z594⟩,⟨(R u29 Z1477 29),Z5163,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6202,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R (R Z7409 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R (R (R Z7445 u16 16) u80 80) u98 98),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4507,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5230,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2440,(R (R Z6318 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z173,Z3847,Z7537,Z173⟩,⟨Z983,(R Z4757 u8 8),Z983,Z983⟩,⟨(R u103 Z1798 103),Z5431,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),Z6726,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4099,Z7780,(R (R Z325 u8 8) u39 39)⟩,⟨Z1192,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1192,Z1192⟩,⟨Z1974,Z5619,Z1974,Z1974⟩,⟨(R Z2942 u125 125),Z6856,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z518,(R Z4292 u20 20),Z518,Z518⟩,⟨Z1396,Z5068,Z1396,Z1396⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨Z3318,(R (R Z7196 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7462 u16 16) u80 80),Z35⟩,⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6390,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z189,Z3923,Z7598,Z189⟩,⟨(R Z1037 u88 88),(R (R Z4785 u8 8) u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z5467,Z1828,Z1828⟩,⟨(R Z2677 u120 120),Z6760,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z347,Z4138,Z347,Z347⟩,⟨(R u93 Z1281 93),(R Z4938 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z5668 u56 56) u120 120),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z3008 60),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨Z1419,(R (R Z5098 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u60 Z2250 60),Z6066,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3357,(R (R Z7302 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7480 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z905 u20 20),(R (R Z4677 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1606,(R Z5313 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6530 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z264,(R Z4007 u8 8),Z7697,Z264⟩,⟨Z1105,(R Z4811 u8 8),Z1105,Z1105⟩,⟨Z1854,(R (R Z5528 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2768,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R (R Z4975 u56 56) u120 120),Z1335,Z1335⟩,⟨(R Z2082 u120 120),Z5738,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3068 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z569,Z4386,Z569,Z569⟩,⟨Z1456,(R (R Z5134 u56 56) u120 120),Z1456,Z1456⟩,⟨(R Z2293 u124 124),Z6138,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3434,(R Z7354 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7500 u64 64),(R u65 Z118 65)⟩,⟨Z936,(R (R Z4735 u8 8) u20 20),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5343 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6598 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z4052,(R Z7744 u98 98),Z290⟩,⟨(R Z1145 u88 88),(R Z4840 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,Z5575,Z1934,Z1934⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z6831,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4239 u56 56) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1359,(R (R Z5008 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u106 Z2185 106),(R (R Z5853 u56 56) u120 120),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3207 u125 125),Z7099,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z605,Z4451,Z605,Z605⟩,⟨(R u93 Z1486 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,(R (R Z7415 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R (R Z7449 u16 16) u80 80) u98 98),(R u65 Z22 65)⟩,⟨(R Z694 u16 16),Z4531,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5237,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6334 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3860,Z7548,Z177⟩,⟨Z988,(R Z4766 u8 8),Z988,Z988⟩,⟨(R u103 Z1810 103),Z5437,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2612 113),Z6735,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,(R (R Z4105 u56 56) u120 120),(R Z7796 u64 64),Z331⟩,⟨(R Z1197 u88 88),Z4912,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2006 103),(R (R Z5639 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u60 Z2959 60),Z6860,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z525,(R Z4306 u20 20),Z525,Z525⟩,⟨Z1404,(R Z5076 u20 20),Z1404,Z1404⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨Z3323,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7466 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4599,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1565 29),Z5268,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6414,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z193,(R Z3983 u8 8),(R Z7611 u64 64),Z193⟩,⟨Z1042,(R (R Z4790 u8 8) u20 20),Z1042,Z1042⟩,⟨Z1832,Z5479,Z1832,Z1832⟩,⟨Z2681,Z6775,Z2681,Z2681⟩⟩,⟨⟨Z392,Z4147,Z392,Z392⟩,⟨(R u93 Z1293 93),(R Z4943 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5693,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u127 Z3042 127),(R (R Z6941 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z555,(R (R Z4354 u56 56) u120 120),Z555,Z555⟩,⟨(R u60 Z1426 60),Z5106,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2260,Z6082,Z2260,Z2260⟩,⟨Z3375,Z7309,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z920,Z4687,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5317 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6546 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,(R Z4013 u8 8),Z7710,Z275⟩,⟨Z1114,(R Z4816 u8 8),Z1114,Z1114⟩,⟨Z1864,Z5536,Z1864,Z1864⟩,⟨Z2778,Z6802,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4202,Z459,Z459⟩,⟨Z1345,Z4986,Z1345,Z1345⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5748 u56 56) u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4406 u56 56) u120 120),Z579,Z579⟩,⟨(R Z1465 u124 124),Z5142,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R (R Z7401 u16 16) u80 80) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7516,(R u65 Z128 65)⟩,⟨(R Z958 u20 20),(R Z4739 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1734 u42 42),(R (R (R Z5359 u20 20) u56 56) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2557 113),Z6614,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z4062,(R Z7749 u98 98),Z294⟩,⟨(R u24 Z1149 24),(R Z4850 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1943,Z5588,Z1943,Z1943⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z6842 u98 98),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z496,Z4248,Z496,Z496⟩,⟨Z1369,(R (R Z5025 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u127 Z3244 127),Z7138,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4462,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5199 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z6258,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3501,(R (R Z7419 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R Z7436 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z617 u80 80),Z4476,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3813,(R Z7528 u98 98),(R (R Z162 u8 8) u20 20)⟩,⟨Z968,(R (R (R Z4747 u8 8) u56 56) u120 120),Z968,Z968⟩,⟨(R Z1786 u39 39),(R (R (R Z5386 u20 20) u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6654,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z299,Z4072,Z7770,Z299⟩,⟨(R u24 Z1157 24),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1960,Z5599,Z1960,Z1960⟩,⟨(R u49 Z2895 49),Z6849,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4263 u20 20),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1384,(R (R Z5047 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2210,Z5978,Z2210,Z2210⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7151 u64 64),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7454 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R (R Z4540 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z5245,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6358,Z2473,Z2473⟩⟩,⟨⟨Z182,Z3874,(R Z7578 u98 98),Z182⟩,⟨Z1024,(R Z4772 u8 8),Z1024,Z1024⟩,⟨Z1821,(R (R Z5450 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4115,Z7809,(R u103 Z336 103)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z4925,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u103 Z2015 103),Z5654,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u106 Z2989 106),(R Z6868 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1410,Z5088,Z1410,Z1410⟩,⟨(R Z2238 u111 111),Z6034,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3333,(R Z7286 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R Z7472 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4606 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5281 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2509 113),Z6434,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3990 u8 8),(R Z7688 u98 98),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R Z4799 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5510,Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4171,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1315,(R (R Z4962 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u103 Z2061 103),Z5711,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3055 60),Z6987,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z560,Z4364,Z560,Z560⟩,⟨Z1442,Z5116,Z1442,Z1442⟩,⟨(R u106 Z2272 106),Z6106,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3413,Z7316,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7491 u98 98),(R u1 Z101 1)⟩,⟨Z926,(R (R Z4696 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5328 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,(R Z4032 u8 8),(R Z7735 u98 98),Z283⟩,⟨Z1138,(R Z4827 u8 8),Z1138,Z1138⟩,⟨(R Z1870 u98 98),Z5549,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2783 u120 120),Z6810,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z476,Z4216,Z476,Z476⟩,⟨Z1351,Z4997,Z1351,Z1351⟩,⟨(R u106 Z2172 106),Z5777,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3182 u64 64),(R Z7085 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4422,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R Z7406 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R (R Z7442 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4498 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5224,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3823,Z7533,(R (R Z166 u8 8) u20 20)⟩,⟨Z972,(R Z4753 u8 8),Z972,Z972⟩,⟨(R Z1791 u39 39),Z5420,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6678,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4082,Z7774,(R Z321 u8 8)⟩,⟨Z1186,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1186,Z1186⟩,⟨Z1970,Z5606,Z1970,Z1970⟩,⟨(R u113 Z2933 113),Z6853,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4276 u20 20),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1391,Z5062,Z1391,Z1391⟩,⟨Z2214,Z5995,Z2214,Z2214⟩,⟨Z3306,(R (R Z7191 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7459 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z724,Z4548,Z724,Z724⟩,⟨(R u93 Z1536 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6378,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z186,Z3878,(R Z7589 u98 98),Z186⟩,⟨Z1031,(R (R (R Z4780 u8 8) u56 56) u120 120),Z1031,Z1031⟩,⟨Z1825,Z5458,Z1825,Z1825⟩,⟨Z2670,Z6755,Z2670,Z2670⟩⟩,⟨⟨(R u103 Z344 103),Z4130,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1266 29),Z4932,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5661,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2994 u124 124),Z6879,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z545,Z4334,Z545,Z545⟩,⟨Z1414,Z5092,Z1414,Z1414⟩,⟨Z2247,Z6050,Z2247,Z2247⟩,⟨Z3351,(R (R Z7298 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R (R Z7477 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5301,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6498,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,(R Z3999 u8 8),(R Z7692 u98 98),Z247⟩,⟨Z1091,(R Z4803 u8 8),Z1091,Z1091⟩,⟨Z1851,Z5523,Z1851,Z1851⟩,⟨Z2742,(R (R Z6788 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z420 1),Z4183,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1327,Z4968,Z1327,Z1327⟩,⟨Z2069,Z5720,Z2069,Z2069⟩,⟨(R u60 Z3062 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z565,Z4381,Z565,Z565⟩,⟨Z1450,Z5127,Z1450,Z1450⟩,⟨(R u106 Z2281 106),Z6126,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3427,Z7345,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7497,(R u65 Z115 65)⟩,⟨Z932,(R (R Z4716 u56 56) u120 120),Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6582,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z287,(R Z4042 u8 8),(R Z7741 u98 98),Z287⟩,⟨(R Z1142 u88 88),(R Z4836 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5557,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z6817 u64 64),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4232,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1356,Z5003,Z1356,Z1356⟩,⟨(R u106 Z2181 106),Z5805,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3202,Z7092,Z3202,Z3202⟩⟩,⟨⟨Z599,Z4446,Z599,Z599⟩,⟨(R u29 Z1483 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6206,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3489,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R (R (R Z7446 u16 16) u80 80) u98 98),(R u65 Z19 65)⟩,⟨Z671,Z4508,Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2446,(R (R Z6322 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z174,Z3854,(R Z7538 u64 64),Z174⟩,⟨Z984,(R Z4758 u8 8),Z984,Z984⟩,⟨Z1800,Z5432,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6731,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4100,(R Z7781 u64 64),Z328⟩,⟨Z1193,Z4904,Z1193,Z1193⟩,⟨(R Z1975 u98 98),(R (R Z5621 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨Z519,(R Z4296 u20 20),Z519,Z519⟩,⟨Z1400,(R (R Z5069 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2224,Z6007,Z2224,Z2224⟩,⟨Z3319,(R (R Z7197 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z7463 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z4571,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z5263,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6394,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z190,Z3954,(R Z7604 u64 64),Z190⟩,⟨(R Z1038 u88 88),(R (R Z4787 u8 8) u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1829,(R (R Z5469 u56 56) u120 120),Z1829,Z1829⟩,⟨(R Z2678 u124 124),Z6766,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z380,Z4140,Z380,Z380⟩,⟨(R u93 Z1286 93),(R Z4939 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5674,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3009 60),(R (R Z6937 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨(R u60 Z1420 60),Z5100,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2251,Z6070,Z2251,Z2251⟩,⟨Z3359,(R (R Z7305 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3718,(R (R Z7481 u16 16) u80 80),(R Z87 u98 98)⟩,⟨(R Z906 u20 20),(R (R Z4678 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5314 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6534 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,(R Z4008 u8 8),Z7698,Z265⟩,⟨(R u24 Z1107 24),(R Z4813 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1861,Z5530,Z1861,Z1861⟩,⟨Z2769,Z6793,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z4195,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z4977,Z1336,Z1336⟩,⟨Z2083,(R (R Z5739 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u60 Z3072 60),(R (R Z7074 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z573,Z4388,Z573,Z573⟩,⟨(R Z1462 u124 124),Z5136,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2297 45),Z6142,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3437,Z7372,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R Z7512 u98 98),(R u65 Z125 65)⟩,⟨Z953,(R Z4736 u8 8),Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6602,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z4055,(R Z7745 u98 98),Z291⟩,⟨Z1146,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1146,Z1146⟩,⟨Z1936,(R (R Z5577 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6833,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z491,(R (R Z4240 u56 56) u120 120),Z491,Z491⟩,⟨Z1360,Z5015,Z1360,Z1360⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R Z5858 u56 56) u120 120),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R Z3208 u125 125),Z7121,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z606,Z4452,Z606,Z606⟩,⟨(R u93 Z1487 93),(R Z5194 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6238,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3496,(R (R Z7416 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R (R Z7450 u16 16) u80 80) u98 98),(R u65 Z23 65)⟩,⟨(R Z695 u16 16),Z4535,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6338 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3861,Z7549,Z178⟩,⟨Z1017,(R (R Z4768 u8 8) u20 20),Z1017,Z1017⟩,⟨Z1815,(R (R Z5439 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6739,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,(R (R Z4106 u56 56) u120 120),Z7798,Z332⟩,⟨(R Z1198 u88 88),Z4915,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2007 103),Z5641,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2971 u42 42),Z6861,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z530,(R Z4307 u20 20),Z530,Z530⟩,⟨Z1406,(R Z5077 u20 20),Z1406,Z1406⟩,⟨Z2231,Z6019,Z2231,Z2231⟩,⟨Z3325,Z7206,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4600,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1567 29),Z5271,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6418,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,(R Z3984 u8 8),Z7613,Z194⟩,⟨(R u29 Z1044 29),(R (R Z4793 u8 8) u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z5495 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4152,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),(R (R (R Z4948 u20 20) u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5694 u56 56) u120 120),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u127 Z3043 127),(R (R Z6944 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z556,(R (R Z4355 u56 56) u120 120),Z556,Z556⟩,⟨(R u60 Z1429 60),Z5109,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2261 60),Z6086,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3378,(R Z7310 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7486 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z921,Z4688,Z921,Z921⟩,⟨(R Z1654 u88 88),(R Z5318 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,(R Z6550 u98 98),Z2522,Z2522⟩⟩,⟨⟨Z276,(R Z4016 u8 8),Z7713,Z276⟩,⟨Z1120,(R Z4817 u8 8),Z1120,Z1120⟩,⟨(R Z1865 u98 98),Z5537,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2779,Z6803,Z2779,Z2779⟩⟩,⟨⟨Z460,Z4206,Z460,Z460⟩,⟨Z1346,(R (R Z4987 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z5755,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7080 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z580,(R (R Z4407 u56 56) u120 120),Z580,Z580⟩,⟨(R u29 Z1468 29),Z5143,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R (R Z7402 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,Z7520,(R u65 Z129 65)⟩,⟨(R Z959 u20 20),(R Z4740 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R Z5371 u20 20),Z1735,Z1735⟩,⟨Z2575,Z6622,Z2575,Z2575⟩⟩,⟨⟨Z295,Z4064,(R (R Z7753 u64 64) u98 98),Z295⟩,⟨(R u24 Z1151 24),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1944,Z5589,Z1944,Z1944⟩,⟨(R u127 Z2831 127),(R Z6843 u98 98),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z497,(R Z4254 u20 20),Z497,Z497⟩,⟨Z1380,Z5027,Z1380,Z1380⟩,⟨Z2197,Z5958,Z2197,Z2197⟩,⟨(R u127 Z3246 127),Z7140,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4463,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6262,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3503,(R (R Z7421 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R (R Z7437 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z618,Z4491,Z618,Z618⟩,⟨(R u29 Z1501 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3816,(R Z7529 u98 98),(R Z163 u8 8)⟩,⟨Z969,(R Z4749 u8 8),Z969,Z969⟩,⟨(R Z1787 u39 39),(R (R (R Z5404 u20 20) u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),Z6658,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z4073,Z7771,Z300⟩,⟨(R u24 Z1158 24),(R Z4866 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1964,Z5602,Z1964,Z1964⟩,⟨(R u49 Z2902 49),Z6850,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z502,(R Z4267 u20 20),Z502,Z502⟩,⟨Z1385,(R (R Z5052 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2211,Z5986,Z2211,Z2211⟩,⟨(R u127 Z3293 127),Z7155,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7455 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),Z4545,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),Z5248,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2475,(R Z6362 u98 98),Z2475,Z2475⟩⟩,⟨⟨Z183,Z3875,Z7580,Z183⟩,⟨Z1025,(R Z4773 u8 8),Z1025,Z1025⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨Z2628,Z6746,Z2628,Z2628⟩⟩,⟨⟨Z340,Z4116,Z7823,Z340⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z4926,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u103 Z2016 103),Z5657,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2990,Z6875,Z2990,Z2990⟩⟩,⟨⟨Z542,Z4325,Z542,Z542⟩,⟨Z1411,Z5089,Z1411,Z1411⟩,⟨(R Z2240 u111 111),Z6038,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3337,(R Z7291 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4607 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6438,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3992 u8 8),(R Z7689 u98 98),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R Z4800 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5512,Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4174 u56 56) u120 120),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1321,Z4964,Z1321,Z1321⟩,⟨(R u103 Z2063 103),(R (R Z5713 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u60 Z3056 60),Z7054,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z561,Z4370,Z561,Z561⟩,⟨Z1444,Z5118,Z1444,Z1444⟩,⟨Z2275,(R (R Z6110 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3417,Z7318,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7492,(R u1 Z102 1)⟩,⟨Z927,Z4703,Z927,Z927⟩,⟨Z1659,(R Z5329 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6570,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z7736 u98 98),Z284⟩,⟨Z1139,(R Z4828 u8 8),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5553,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2784 u120 120),Z6811,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z480,Z4219,Z480,Z480⟩,⟨Z1353,(R (R Z4998 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u106 Z2174 106),(R (R Z5784 u56 56) u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨(R Z591 u16 16),Z4423,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1475 29),Z5159,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6194 u98 98),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3463,(R (R Z7407 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3555,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4499 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5226,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z6311 u16 16) u80 80) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3825,Z7535,(R (R Z167 u8 8) u20 20)⟩,⟨Z979,(R Z4755 u8 8),Z979,Z979⟩,⟨(R u103 Z1796 103),Z5422,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6690,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4083,Z7777,(R (R Z322 u8 8) u39 39)⟩,⟨Z1187,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z1971 u98 98),Z5608,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2934 113),Z6854,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z506,(R Z4278 u20 20),Z506,Z506⟩,⟨Z1394,Z5064,Z1394,Z1394⟩,⟨Z2217,Z5998,Z2217,Z2217⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7192 u16 16) u80 80) u98 98),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R Z745 u16 16),Z4556,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1552,Z5258,Z1552,Z1552⟩,⟨(R (R Z2484 u80 80) u111 111),Z6382,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z187,Z3879,(R Z7590 u98 98),Z187⟩,⟨Z1035,(R Z4782 u8 8),Z1035,Z1035⟩,⟨Z1826,(R (R Z5460 u56 56) u120 120),Z1826,Z1826⟩,⟨(R (R Z2675 u120 120) u124 124),Z6756,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4134,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1267 29),(R (R Z4933 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5663,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2999,Z6918,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4336,Z546,Z546⟩,⟨Z1416,Z5093,Z1416,Z1416⟩,⟨(R u60 Z2248 60),Z6058,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3352,(R (R Z7299 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5303 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2514 113),Z6502,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,(R Z4001 u8 8),(R Z7693 u98 98),Z255⟩,⟨Z1095,(R Z4804 u8 8),Z1095,Z1095⟩,⟨Z1852,Z5526,Z1852,Z1852⟩,⟨Z2754,(R (R Z6789 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z4969,Z1329,Z1329⟩,⟨Z2071,(R (R Z5721 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u60 Z3066 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z567,Z4382,Z567,Z567⟩,⟨Z1451,Z5129,Z1451,Z1451⟩,⟨(R u106 Z2283 106),(R Z6130 u98 98),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3432,Z7350,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7498,(R u65 Z116 65)⟩,⟨Z933,(R Z4733 u8 8),Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5341 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z288,(R Z4043 u8 8),(R Z7742 u98 98),Z288⟩,⟨(R Z1143 u88 88),(R Z4838 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5572,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6829 u98 98),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z486,Z4235,Z486,Z486⟩,⟨Z1357,Z5006,Z1357,Z1357⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R Z5807 u56 56) u120 120),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R Z3205 u125 125),Z7093,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z600,Z4447,Z600,Z600⟩,⟨(R u93 Z1484 93),Z5181,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6210,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3491,(R (R (R Z7413 u16 16) u80 80) u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R (R Z7447 u16 16) u80 80) u98 98),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4519,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),(R (R Z6326 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3858,Z7546,Z175⟩,⟨Z985,(R Z4759 u8 8),Z985,Z985⟩,⟨(R u103 Z1808 103),Z5433,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),Z6732,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z4103,(R Z7790 u64 64),Z329⟩,⟨(R Z1195 u88 88),Z4906,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u98 98),Z5623,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u60 Z2947 60),Z6858,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z522,(R (R (R Z4298 u20 20) u56 56) u120 120),Z522,Z522⟩,⟨Z1401,Z5071,Z1401,Z1401⟩,⟨Z2225,Z6010,Z2225,Z2225⟩,⟨Z3320,(R (R Z7199 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R (R Z7464 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),(R (R Z4576 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),(R Z6398 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z191,(R Z3976 u8 8),Z7605,Z191⟩,⟨(R Z1040 u88 88),(R (R Z4788 u8 8) u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,Z5471,Z1830,Z1830⟩,⟨(R (R Z2679 u120 120) u124 124),Z6770,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z383,Z4144,Z383,Z383⟩,⟨(R u93 Z1287 93),(R Z4941 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R (R Z5676 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u127 Z3037 127),(R (R Z6938 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨(R u60 Z1423 60),Z5102,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2252 60),Z6074,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3372,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R (R Z7482 u16 16) u64 64) u80 80),Z88⟩,⟨(R Z907 u20 20),(R (R Z4679 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1639,(R Z5315 u20 20),Z1639,Z1639⟩,⟨(R u113 Z2518 113),(R Z6538 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,(R Z4010 u8 8),Z7699,Z267⟩,⟨(R u24 Z1108 24),(R Z4814 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1862,Z5532,Z1862,Z1862⟩,⟨Z2770,Z6797,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z4199,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z4979,Z1337,Z1337⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5741,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z574,Z4400,Z574,Z574⟩,⟨(R Z1463 u124 124),Z5138,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2298 45),Z6146,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3439,(R (R Z7398 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7513,(R u65 Z126 65)⟩,⟨Z954,(R Z4737 u8 8),Z954,Z954⟩,⟨Z1725,(R Z5352 u20 20),Z1725,Z1725⟩,⟨(R u113 Z2553 113),Z6606,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,(R Z4059 u20 20),(R Z7746 u98 98),Z292⟩,⟨(R Z1147 u88 88),(R Z4847 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R (R Z5582 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u127 Z2828 127),(R Z6839 u98 98),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4246,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1363,(R (R Z5017 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5864 u56 56) u120 120),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3209 u125 125),(R Z7129 u98 98),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z607,(R (R Z4454 u56 56) u120 120),Z607,Z607⟩,⟨(R u93 Z1489 93),(R Z5196 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6242,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3498,(R (R Z7417 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R (R Z7451 u16 16) u80 80) u98 98),(R u65 Z24 65)⟩,⟨Z696,(R (R Z4537 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1529 93),Z5241,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6342 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3866,Z7550,Z179⟩,⟨Z1018,(R Z4769 u8 8),Z1018,Z1018⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6741,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4107 u56 56) u120 120),Z7799,(R u103 Z333 103)⟩,⟨(R Z1199 u88 88),(R (R Z4917 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2009 103),(R (R Z5643 u56 56) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u106 Z2978 106),(R Z6862 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z531,Z4314,Z531,Z531⟩,⟨Z1407,(R Z5078 u20 20),Z1407,Z1407⟩,⟨Z2235,Z6022,Z2235,Z2235⟩,⟨Z3327,(R Z7249 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R (R Z7468 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z830,Z4602,Z830,Z830⟩,⟨(R u93 Z1580 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3986 u8 8) u20 20),Z7615,(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R (R Z4794 u8 8) u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4155,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1304,Z4952,Z1304,Z1304⟩,⟨(R u103 Z2057 103),(R (R Z5698 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u127 Z3044 127),Z6956,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z557,(R (R Z4356 u56 56) u120 120),Z557,Z557⟩,⟨(R u60 Z1432 60),Z5110,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),Z6090,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3382,Z7311,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z922,(R (R Z4693 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1655 u80 80),(R Z5321 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),(R Z6554 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,(R Z4027 u8 8),Z7714,Z277⟩,⟨Z1127,(R Z4820 u8 8),Z1127,Z1127⟩,⟨(R Z1866 u98 98),(R (R Z5538 u56 56) u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2780,(R Z6805 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z465,Z4208,Z465,Z465⟩,⟨Z1347,Z4991,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z581,(R (R Z4408 u56 56) u120 120),Z581,Z581⟩,⟨(R u29 Z1469 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R (R Z7403 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7522 u98 98),(R u65 Z130 65)⟩,⟨(R Z960 u20 20),(R Z4741 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1736 u42 42),(R Z5373 u20 20),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2576 49),(R Z6626 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z4068,(R (R Z7762 u64 64) u98 98),Z296⟩,⟨(R u24 Z1153 24),(R Z4857 u8 8),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1946,(R (R Z5594 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u103 Z2832 103),(R Z6845 u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4256 u20 20),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7144 u64 64),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4469,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6266,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3505,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R (R Z7438 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5222,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3818,(R (R Z7530 u64 64) u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z970,(R Z4751 u8 8),Z970,Z970⟩,⟨(R Z1788 u39 39),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6666,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z314,Z4075,Z7772,Z314⟩,⟨Z1160,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1160,Z1160⟩,⟨Z1965,Z5603,Z1965,Z1965⟩,⟨(R u113 Z2921 113),Z6851,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4273 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1388,Z5058,Z1388,Z1388⟩,⟨Z2212,(R Z5990 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3294 127),Z7156,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7456 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4546,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z5249,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,Z6366,Z2478,Z2478⟩⟩,⟨⟨Z184,Z3876,Z7581,Z184⟩,⟨Z1029,(R Z4774 u8 8),Z1029,Z1029⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨(R (R Z2651 u20 20) u56 56),Z6750,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z341 103),Z4124,Z7824,(R u103 Z341 103)⟩,⟨Z1254,Z4927,Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z5658,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u106 Z2991 106),(R Z6877 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z543,Z4330,Z543,Z543⟩,⟨Z1412,Z5090,Z1412,Z1412⟩,⟨(R Z2241 u111 111),(R (R Z6042 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3339,(R (R Z7293 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R Z7474 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6442,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3994 u8 8),(R Z7690 u98 98),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R Z4801 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R (R Z5517 u56 56) u120 120),Z1849,Z1849⟩,⟨(R Z2731 u125 125),(R (R Z6786 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4175 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z4966,Z1322,Z1322⟩,⟨(R u103 Z2065 103),Z5715,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z3060 60),(R Z7058 u98 98),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z562,Z4376,Z562,Z562⟩,⟨Z1445,(R (R Z5123 u56 56) u120 120),Z1445,Z1445⟩,⟨Z2277,Z6114,Z2277,Z2277⟩,⟨Z3422,Z7323,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z7494,(R u1 Z103 1)⟩,⟨Z930,(R (R Z4714 u56 56) u120 120),Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5330 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6574,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,(R (R (R Z4035 u8 8) u56 56) u120 120),(R Z7738 u98 98),Z285⟩,⟨Z1140,(R Z4829 u8 8),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z6813,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z482 u42 42),Z4220,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1354,Z5000,Z1354,Z1354⟩,⟨(R u106 Z2175 106),Z5802,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3195,Z7088,Z3195,Z3195⟩⟩,⟨⟨Z593,Z4426,Z593,Z593⟩,⟨(R u29 Z1476 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨Z3467,(R (R Z7408 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R (R (R Z7444 u16 16) u80 80) u98 98),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4506,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R (R Z6314 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z172,Z3830,Z7536,Z172⟩,⟨Z980,(R Z4756 u8 8),Z980,Z980⟩,⟨(R u103 Z1797 103),(R (R Z5427 u56 56) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4088,Z7778,(R (R Z323 u8 8) u39 39)⟩,⟨Z1190,(R Z4896 u8 8),Z1190,Z1190⟩,⟨(R Z1972 u98 98),(R (R Z5613 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2939 113),(R Z6855 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,(R Z4280 u20 20),Z512,Z512⟩,⟨Z1395,Z5067,Z1395,Z1395⟩,⟨Z2218,Z6002,Z2218,Z2218⟩,⟨Z3317,(R (R Z7194 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R Z7461 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z4567,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u111 111),Z6386,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z188,Z3881,(R (R Z7596 u64 64) u98 98),Z188⟩,⟨(R Z1036 u88 88),(R (R Z4784 u8 8) u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1827,Z5462,Z1827,Z1827⟩,⟨(R (R Z2676 u120 120) u124 124),Z6759,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4136,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1278,Z4935,Z1278,Z1278⟩,⟨(R (R u103 Z2027 103) u111 111),Z5666,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u60 Z3003 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z547,Z4347,Z547,Z547⟩,⟨(R u60 Z1417 60),Z5096,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R Z6062 u98 98),Z2249,Z2249⟩,⟨Z3353,(R (R Z7301 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R (R Z7479 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z883,Z4675,Z883,Z883⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5308 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z256,(R Z4003 u8 8),(R (R Z7696 u64 64) u98 98),Z256⟩,⟨(R u24 Z1096 24),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1853,Z5527,Z1853,Z1853⟩,⟨(R Z2757 u56 56),(R (R Z6791 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4192 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z4970,Z1330,Z1330⟩,⟨Z2074,Z5723,Z2074,Z2074⟩,⟨(R u60 Z3067 60),(R (R (R Z7072 u16 16) u80 80) u98 98),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z568,Z4384,Z568,Z568⟩,⟨Z1453,Z5132,Z1453,Z1453⟩,⟨Z2286,Z6134,Z2286,Z2286⟩,⟨Z3433,Z7351,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7499,(R u65 Z117 65)⟩,⟨Z934,(R Z4734 u8 8),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5342 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,(R Z4044 u8 8),(R Z7743 u98 98),Z289⟩,⟨(R Z1144 u88 88),(R Z4839 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z5573 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z6830,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z488,(R (R Z4238 u56 56) u120 120),Z488,Z488⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z5812 u56 56) u120 120),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R Z3206 u125 125),(R Z7094 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z601,Z4450,Z601,Z601⟩,⟨(R u93 Z1485 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6218,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,(R (R Z7414 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R (R Z7448 u16 16) u80 80) u98 98),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),Z4529,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z5236,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u16 16),(R (R Z6330 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3859,Z7547,Z176⟩,⟨Z986,(R (R (R Z4764 u8 8) u56 56) u120 120),Z986,Z986⟩,⟨(R u103 Z1809 103),Z5434,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),Z6734,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4104,(R Z7793 u64 64),(R u103 Z330 103)⟩,⟨(R Z1196 u88 88),Z4909,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2004 103),Z5638,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z2957 60),Z6859,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z524,(R (R (R Z4300 u20 20) u56 56) u120 120),Z524,Z524⟩,⟨Z1403,(R Z5073 u20 20),Z1403,Z1403⟩,⟨Z2229,Z6014,Z2229,Z2229⟩,⟨Z3321,(R (R Z7200 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7465 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4584,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1564 29),Z5266,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),(R Z6410 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z192,(R Z3980 u8 8),Z7608,Z192⟩,⟨(R Z1041 u88 88),(R (R Z4789 u8 8) u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,(R (R Z5477 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2680 u120 120) u124 124),Z6772,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,⟨(R u93 Z1292 93),(R Z4942 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5678,Z2041,Z2041⟩,⟨(R u127 Z3038 127),(R (R Z6940 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z554,(R (R Z4353 u56 56) u120 120),Z554,Z554⟩,⟨Z1425,Z5104,Z1425,Z1425⟩,⟨(R u60 Z2259 60),Z6078,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3373,Z7307,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R (R Z7484 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z908,(R (R Z4680 u56 56) u120 120),Z908,Z908⟩,⟨Z1645,(R Z5316 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2519 113),(R Z6542 u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4012 u8 8),Z7707,(R Z270 u8 8)⟩,⟨(R u24 Z1111 24),(R Z4815 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1863,Z5533,Z1863,Z1863⟩,⟨Z2777,Z6799,Z2777,Z2777⟩⟩,⟨⟨Z455,Z4200,Z455,Z455⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5743 u56 56) u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z575,(R (R Z4405 u56 56) u120 120),Z575,Z575⟩,⟨(R Z1464 u124 124),Z5139,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2312 45),Z6150,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3451,(R (R Z7400 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7515,(R u65 Z127 65)⟩,⟨(R Z957 u20 20),(R Z4738 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1733 u42 42),(R Z5353 u20 20),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),Z6610,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,(R Z4060 u20 20),(R (R Z7747 u64 64) u98 98),Z293⟩,⟨Z1148,(R Z4849 u8 8),Z1148,Z1148⟩,⟨Z1940,Z5587,Z1940,Z1940⟩,⟨(R u103 Z2829 103),(R Z6840 u98 98),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z495 106),Z4247,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1368,Z5023,Z1368,Z1368⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5875,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u127 Z3242 127),(R (R Z7136 u64 64) u98 98),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z611,(R (R Z4455 u56 56) u120 120),Z611,Z611⟩,⟨(R u93 Z1490 93),(R Z5198 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R Z6254 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,(R (R Z7418 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),(R u65 Z25 65)⟩,⟨Z714,(R (R Z4538 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1530 93),Z5242,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3868,(R Z7551 u64 64),Z180⟩,⟨Z1019,(R Z4770 u8 8),Z1019,Z1019⟩,⟨Z1819,Z5443,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6743,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,(R (R Z4108 u56 56) u120 120),Z7801,Z334⟩,⟨(R u24 Z1203 24),Z4919,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2010 103),(R (R Z5648 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2979,Z6864,Z2979,Z2979⟩⟩,⟨⟨Z536,Z4316,Z536,Z536⟩,⟨Z1408,(R Z5079 u20 20),Z1408,Z1408⟩,⟨(R Z2236 u111 111),(R Z6026 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3328,Z7257,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R (R Z7469 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4603,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5275,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3988 u8 8) u20 20),Z7616,(R u65 Z221 65)⟩,⟨Z1065,(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),Z1065,Z1065⟩,⟨Z1835,(R (R Z5499 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4156,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨(R u103 Z2058 103),(R (R Z5703 u56 56) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3049 u124 124),(R Z6982 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z558,Z4361,Z558,Z558⟩,⟨Z1440,(R (R Z5111 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u106 Z2269 106),Z6094,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3385,Z7313,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z923,(R (R Z4694 u56 56) u120 120),Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6558 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,(R Z4028 u8 8),Z7715,Z281⟩,⟨Z1128,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z1867 u98 98),Z5540,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2781 u120 120),(R Z6808 u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z470,Z4211,Z470,Z470⟩,⟨Z1348,Z4992,Z1348,Z1348⟩,⟨(R u106 Z2165 106),Z5759,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3180 u64 64),Z7082,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z585,Z4414,Z585,Z585⟩,⟨(R u29 Z1471 29),Z5146,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R (R Z7404 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3800,(R Z7524 u98 98),Z139⟩,⟨Z962,(R Z4742 u8 8),Z962,Z962⟩,⟨(R Z1737 u42 42),(R Z5376 u20 20),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2577 49),Z6630,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z297,Z4070,(R (R Z7765 u64 64) u98 98),Z297⟩,⟨(R u24 Z1154 24),(R Z4859 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1949,Z5596,Z1949,Z1949⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z6847 u64 64) u98 98),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z499,(R Z4258 u20 20),Z499,Z499⟩,⟨Z1382,(R (R Z5043 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2199,(R (R Z5970 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7145,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z615,Z4471,Z615,Z615⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6270,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3506,(R (R (R Z7434 u16 16) u80 80) u98 98),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38691 ok38691)
