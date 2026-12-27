import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s22912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039060579942512) (lf 57349) (lf 57349)) (node (lf 3825655861) (lf 8855446067257749012544) (lf 3825655861) (lf 3825655861)) (node (lf 14967038111) (lf 1108016358136594459) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 1071964470836232240) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 9298167905236374257692) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575583) (lf 138001997414408) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 107757508788232) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 14832345237) (lf 7527082324569524437036) (lf 14832345237) (lf 14832345237)) (node (lf 61028331806791) (lf 5368971291) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 9076861015148939018260) (lf 131407344877742) (lf 131407344877742)) (lf 3539327)) (node (node (lf 1062952877763674276) (lf 864790092957876276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510288981) (lf 1044936279022436408) (lf 6510288981) (lf 6510288981)) (node (lf 135805122822326) (lf 882796790993436704) (lf 135805122822326) (lf 135805122822326)) (lf 98964502765620))) (node (node (node (lf 2483200005) (lf 711654511487467548) (lf 2483200005) (lf 2483200005)) (node (lf 1564861) (lf 1008918475173527628) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 1071938082556772360) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007))) (node (node (lf 47832446984211) (lf 8264925058224903012382) (lf 47832446984211) (lf 47832446984211)) (node (lf 565315) (lf 698140415546802196) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 675621311187435540) (lf 16175145189) (lf 16175145189)) (lf 3375445)) (node (node (lf 6509830173) (lf 8265096202707324796972) (lf 6509830173) (lf 6509830173)) (node (lf 14295916691) (lf 891802896575283236) (lf 14295916691) (lf 14295916691)) (node (lf 62129722499121) (lf 7305658333195195957270) (lf 62129722499121) (lf 62129722499121)) (lf 1008913529384468508)) (node (node (lf 1369155862660497452) (lf 1008905281033994292) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (node (lf 860249) (lf 135247849455648) (lf 860249) (lf 860249)) (lf 1008911876090257472))) (node (node (node (lf 1237127) (lf 8264952078723155656732) (lf 1237127) (lf 1237127)) (node (lf 1548349) (lf 8855446078252865290324) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 91262015504392) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 8781713156148537688168) (lf 3457327) (lf 3457327))) (node (node (lf 1543675913) (lf 864777995108745246) (lf 1543675913) (lf 1543675913)) (node (lf 12027664488512300269574) (lf 1071941933398343700) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 1062930883167911956) (lf 68727060930605) (lf 68727060930605)) (lf 3539291)) (node (node (lf 8412526040113556504708) (lf 8264961095818015064110) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311307415701) (lf 1130522264866586662) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 9076626829067826954262) (lf 16577880275) (lf 16577880275)) (lf 1008895937332641822)) (node (node (lf 101716973740181) (lf 8265096208204882935862) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321741) (lf 1107994370387132486) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 1062958370958917664) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1135019269370642508))) (node (node (node (lf 1302663) (lf 9298023790048298139676) (lf 1302663) (lf 1302663)) (node (lf 16980091061) (lf 85222083428360) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 891803990382395400) (lf 15638241445) (lf 15638241445)) (lf 3359035)) (node (node (lf 5973155873) (lf 7896161313535881281566) (lf 5973155873) (lf 5973155873)) (node (lf 5302231115) (lf 1071941933532561430) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368015970476) (lf 828743700665794580) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3482023)) (node (node (lf 15570616484) (lf 963865986225324078) (lf 15570616484) (lf 15570616484)) (node (lf 103367511405016791359471638) (lf 138003205521456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513980596) (lf 9076843001849941131286) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 94566456254508)) (node (node (lf 34638307581975) (lf 9298077853035035983936) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353229) (lf 1108004263508508699) (lf 16980353229) (lf 16980353229)) (node (lf 1024097) (lf 1108015258624950304) (lf 1024097) (lf 1024097)) (lf 1008923970718318659)))) (node (node (node (node (lf 1335429) (lf 138549404876924) (lf 1335429) (lf 1335429)) (node (lf 4362543157) (lf 1080969472141819968) (lf 4362543157) (lf 4362543157)) (node (lf 6510321697) (lf 675621309442588680) (lf 6510321697) (lf 6510321697)) (node (lf 3391755) (lf 135247849717808) (lf 3391755) (lf 3391755))) (node (node (lf 117108525670533) (lf 6420241643651337650206) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 16844980232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 127550328799240) (lf 15638257831) (lf 15638257831)) (lf 3375437)) (node (node (lf 10551960966121102983190) (lf 9297969755648862617644) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 53331750412365) (lf 138004279394336) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 828744798566613014) (lf 62129856946225) (lf 62129856946225)) (lf 774708756574732316)) (node (node (lf 11142328850567662002218) (lf 9298077846437966217268) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 123709622509781) (lf 1071957876786708536) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913369) (lf 1071947978161569824) (lf 7986913369) (lf 7986913369)) (lf 1008906378532118582))) (node (node (node (lf 1351813) (lf 7527046286976412385308) (lf 1351813) (lf 1351813)) (node (lf 2056381) (lf 1080980466318344270) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 738672804676943880) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1062968266563715152) (lf 3522847) (lf 3522847))) (node (node (lf 118209782145171) (lf 8264952079822667284510) (lf 118209782145171) (lf 118209782145171)) (node (lf 1614019) (lf 747682760227078164) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 7969669061156398088212) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 319523) (lf 963864886713696300) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 1044925283906158628) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 828744798566744086) (lf 7583965233) (lf 7583965233)) (lf 1135014318951071772)) (node (node (lf 12282405043) (lf 7896071254737473241142) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 13872483031964266987576) (lf 972878680487821344) (lf 13872483031964266987576) (lf 13872483031964266987576)) (lf 1135012670153392192))) (node (node (node (lf 13355901063) (lf 7084369465202851627036) (lf 13355901063) (lf 13355901063)) (node (lf 4094074925) (lf 1135023662786642004) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 108856349032456) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 3825475607) (lf 8855301933377975222302) (lf 3825475607) (lf 3825475607)) (node (lf 15503909063) (lf 738675561106538518) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091627) (lf 738671708118220820) (lf 139104396091627) (lf 139104396091627)) (lf 3473761)) (node (node (lf 12282290311) (lf 7527136368864564609070) (lf 12282290311) (lf 12282290311)) (node (lf 8117540287063797563540) (lf 1071947981182058534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64329148440629) (lf 972859988790345750) (lf 64329148440629) (lf 64329148440629)) (lf 1134993975838007326)) (node (node (lf 134702591025317) (lf 9298122883533751631926) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 138004547862608) (lf 8389369941) (lf 8389369941)) (node (lf 8523800687) (lf 127550328799264) (lf 8523800687) (lf 8523800687)) (lf 123151745400899))) (node (node (node (lf 1204243) (lf 954848888547295260) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 91269867290632) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 108856349163528) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 237595) (lf 954849990877544478) (lf 237595) (lf 237595)) (node (lf 128656552321218) (lf 90170355646496) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826572574767) (lf 9076626827968315326484) (lf 69826572574767) (lf 69826572574767)) (lf 3449251)) (node (node (lf 3154485291) (lf 1080959576537169966) (lf 3154485291) (lf 3154485291)) (node (lf 135804250415303) (lf 130852286480432) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 9076897045045469675542) (lf 8523800679) (lf 8523800679)) (lf 1135002774548742190)) (node (node (lf 105015777091751) (lf 1008911876090347584) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 1130534363923857512) (lf 6510338135) (lf 6510338135)) (node (lf 794689) (lf 90165322580004) (lf 794689) (lf 794689)) (lf 117656200593475)))) (node (node (node (node (lf 1597575) (lf 6715326497336932417564) (lf 1597575) (lf 1597575)) (node (lf 12416639157) (lf 8265096220299510841420) (lf 12416639157) (lf 12416639157)) (node (lf 106389051217826615441096736) (lf 81367081844744) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3490073) (lf 1108015258624950320) (lf 3490073) (lf 3490073))) (node (node (lf 954862087519248530) (lf 7822194193255813709854) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362477601) (lf 138004279394312) (lf 4362477601) (lf 4362477601)) (node (lf 16577781959) (lf 1062968266563715080) (lf 16577781959) (lf 16577781959)) (lf 3408207)) (node (node (lf 12819095703) (lf 819749698637578284) (lf 12819095703) (lf 12819095703)) (node (lf 12396716473473078771788) (lf 135247849324571) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584211025) (lf 972859988789952534) (lf 7584211025) (lf 7584211025)) (lf 864780749122306076)) (node (node (lf 16040452263) (lf 98964502855732) (lf 16040452263) (lf 16040452263)) (node (lf 123159866687700) (lf 891820488761327684) (lf 123159866687700) (lf 123159866687700)) (node (lf 974905) (lf 107756703318048) (lf 974905) (lf 974905)) (lf 107214598553654))) (node (node (node (lf 13221798021) (lf 8264916049926136627228) (lf 13221798021) (lf 13221798021)) (node (lf 2056383) (lf 1080981565829988430) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 891795194289242120) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 1099005860212703312) (lf 3309861) (lf 3309861))) (node (node (lf 118209782145159) (lf 7084369466302363254814) (lf 118209782145159) (lf 118209782145159)) (node (lf 1613893) (lf 1130511268542185492) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 738671705165398036) (lf 16040960235) (lf 16040960235)) (lf 3424599)) (node (node (lf 1466531) (lf 1080958477025542188) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 91269867372582) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175186156) (lf 1044917583901753366) (lf 16175186156) (lf 16175186156)) (lf 810737553727979550)) (node (node (lf 16308953267) (lf 864791192469504054) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 1130522267014070342) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 1107986671322202144) (lf 1007723) (lf 1007723)) (lf 105561572532288))) (node (node (node (lf 1286277) (lf 9297978754052024352796) (lf 1286277) (lf 1286277)) (node (lf 8389107757) (lf 9298240000213807661152) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 129749620097032) (lf 7852630117) (lf 7852630117)) (lf 3391797)) (node (node (lf 2214764553) (lf 8855355976573503766558) (lf 2214764553) (lf 2214764553)) (node (lf 15637995717) (lf 1130504671606538262) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091597) (lf 828743699055116308) (lf 139104396091597) (lf 139104396091597)) (lf 3178857)) (node (node (lf 127005875298439) (lf 9298023799943902789678) (lf 127005875298439) (lf 127005875298439)) (node (lf 65426915254343) (lf 1130538757541249062) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 1098960780235767830) (lf 68727329169461) (lf 68727329169461)) (lf 810742501865848876)) (node (node (lf 9002857885867424759972) (lf 1008906380545622070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369885) (lf 138005219033168) (lf 8389369885) (lf 8389369885)) (node (lf 8523849825) (lf 1044953867785797664) (lf 8523849825) (lf 8523849825)) (lf 1008922871206674499))) (node (node (node (lf 14161207443) (lf 85770363322396) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 8254783496) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 130849266073608) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 1269907) (lf 963857190132301854) (lf 1269907) (lf 1269907)) (node (lf 12249052440094493458500) (lf 101163324604448) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110620845065368920025317422) (lf 972858889278717972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3416479)) (node (node (lf 1053937981860438178) (lf 8855256909476329340980) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8191327264458147414166) (lf 135250333057072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 65428660084791) (lf 882795691481792544) (lf 65428660084791) (lf 65428660084791)) (lf 954870335466537012)) (node (node (lf 135801968320663) (lf 8265096213702441074752) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 1130534364192292972) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 972867685371740196) (lf 3219847) (lf 3219847)) (lf 1080987068958376032)))) (node (node (node (node (lf 1089541) (lf 7895918118056491204636) (lf 1089541) (lf 1089541)) (node (lf 516157) (lf 8855401037858544992332) (lf 516157) (lf 516157)) (node (lf 15101296856) (lf 81369229328392) (lf 15101296856) (lf 15101296856)) (node (lf 3440925) (lf 9076861034940148318264) (lf 3440925) (lf 3440925))) (node (node (lf 1237015) (lf 774706005782396958) (lf 1237015) (lf 1237015)) (node (lf 106115624304824) (lf 134150821412872) (lf 106115624304824) (lf 106115624304824)) (node (lf 1621357445551800420) (lf 1099008059235991560) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211601)) (node (node (lf 4362346527) (lf 864785694911365164) (lf 4362346527) (lf 4362346527)) (node (lf 1728595) (lf 747687708499165220) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 738672805482364950) (lf 62129722695761) (lf 62129722695761)) (lf 954870333855924252)) (node (node (lf 62125695688749) (lf 8855401024664405458996) (lf 62125695688749) (lf 62125695688749)) (node (lf 778323) (lf 1130522266879852612) (lf 778323) (lf 778323)) (node (lf 958553) (lf 127550328537120) (lf 958553) (lf 958553)) (lf 954868679756505152))) (node (node (node (lf 4764803079) (lf 8264925057125391384604) (lf 4764803079) (lf 4764803079)) (node (lf 1400987) (lf 123153758814286) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1071939182068416520) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 8781695132953935151192) (lf 3227943) (lf 3227943))) (node (node (lf 963870385950048390) (lf 8855256897381701435422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295867589) (lf 1044920335634071572) (lf 14295867589) (lf 14295867589)) (node (lf 16040943787) (lf 882786895388737556) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 10773348927598900822020) (lf 8855247898978539700270) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 102762974726248130400632852) (lf 891803996086911014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 7305739397988488773654) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 89620801503262)) (node (node (lf 64325255864357) (lf 963870381587415094) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (node (lf 8389566573) (lf 1062957271447273504) (lf 8389566573) (lf 8389566573)) (lf 1008918473160097859))) (node (node (node (lf 1679517) (lf 7822284264148849655836) (lf 1679517) (lf 1679517)) (node (lf 12953559197) (lf 90170356359204) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 90163174998024) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 5972860937) (lf 963857187447881758) (lf 5972860937) (lf 5972860937)) (node (lf 14497136836) (lf 1044920335768289302) (lf 14497136836) (lf 14497136836)) (node (lf 139104127393965) (lf 1044916484390125588) (lf 139104127393965) (lf 139104127393965)) (lf 3342697)) (node (node (lf 15637880999) (lf 95665967972398) (lf 15637880999) (lf 15637880999)) (node (lf 65426780905495) (lf 108862053597232) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 9002983967960930648086) (lf 139104664461525) (lf 139104664461525)) (lf 1008913530458210348)) (node (node (lf 31339772698647) (lf 918839882334961728) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 1130533263338471512) (lf 15101304989) (lf 15101304989)) (node (lf 1040449) (lf 1062977062656868384) (lf 1040449) (lf 1040449)) (lf 1135023662652096579))) (node (node (node (lf 5704491029) (lf 954848891365916700) (lf 5704491029) (lf 5704491029)) (node (lf 8523341871) (lf 107756703145992) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 972878680487821320) (lf 7449927751) (lf 7449927751)) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 9298239963929923944478) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906480331) (lf 108856349032475) (lf 15906480331) (lf 15906480331)) (node (lf 1080995317913796782) (lf 8707908119275567382548) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3383707)) (node (node (lf 59926672416805) (lf 7896071253637961613364) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973401685) (lf 891813891691561016) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259798) (lf 1071946878649925664) (lf 135805928259798) (lf 135805928259798)) (lf 1080962874132160564)) (node (node (lf 9076626847213796245654) (lf 8265105220901695832128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6375989279) (lf 1108015258960576620) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 1098968476817162276) (lf 3514795) (lf 3514795)) (lf 123156242088032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131952335110256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825655861) (lf 9298167925027583557696) (lf 3825655861) (lf 3825655861)) (node (lf 123160269340830) (lf 1108016360619688046) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293449) (lf 127550328799280) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 1008892086894460956) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292335) (lf 5368930312) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1062957271447273480) (lf 16040927463) (lf 16040927463)) (lf 3227975)) (node (node (lf 990895282651873428) (lf 7822230229749414133804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 61029271330887) (lf 8255045664) (lf 61029271330887) (lf 61029271330887)) (node (lf 1974385) (lf 9076870022348193775636) (lf 1974385) (lf 1974385)) (lf 734173611149213724)) (node (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 1130531062167699512) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 891803990382395424) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 878307492667850806))) (node (node (node (lf 4630683653) (lf 6420241642551826022428) (lf 4630683653) (lf 4630683653)) (node (lf 1548467) (lf 9298239989218691383372) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 1098959680723648520) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 8560262136579375169606) (lf 3408159) (lf 3408159))) (node (node (lf 47832447049751) (lf 8855220868584682405918) (lf 47832447049751) (lf 47832447049751)) (node (lf 581699) (lf 1130485979774369812) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 6789077440436839301140) (lf 16175145189) (lf 16175145189)) (lf 3391829)) (node (node (lf 6510092321) (lf 8855392013067104190508) (lf 6510092321) (lf 6510092321)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 747680006884605974) (lf 7584161873) (lf 7584161873)) (lf 1080949679992627228)) (node (node (lf 1369155863667154990) (lf 9298239976024551850036) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1810635) (lf 1071964473856475204) (lf 1810635) (lf 1810635)) (node (lf 860217) (lf 882806686598234144) (lf 860217) (lf 860217)) (lf 1008913531800387648))) (node (node (node (lf 1368199) (lf 8855247889082935050268) (lf 1368199) (lf 1368199)) (node (lf 4362575925) (lf 1008922873220038740) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 3221487624) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 9076861061328427384936) (lf 3506479) (lf 3506479))) (node (node (lf 3825393685) (lf 7822284265248361283614) (lf 3825393685) (lf 3825393685)) (node (lf 12027736546106338197510) (lf 1130534358286712852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722466349) (lf 1071938082556870676) (lf 62129722466349) (lf 62129722466349)) (lf 3318163)) (node (node (lf 10847144907794593103878) (lf 8855256906177794457646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134704738771093) (lf 1044926383417786406) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 882787995705966614) (lf 16577880243) (lf 16577880243)) (lf 1008893184392585246)) (node (node (lf 134702322573461) (lf 954863185017077814) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 1130538759688732742) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1071965570347876384) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 112158642372675))) (node (node (node (lf 1433735) (lf 864776898818342940) (lf 1433735) (lf 1433735)) (node (lf 16980091053) (lf 85222217662472) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 91264834125832) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 5973155849) (lf 8265096195010743402526) (lf 5973155849) (lf 5973155849)) (node (lf 5167996939) (lf 1130534358420930582) (lf 5167996939) (lf 5167996939)) (node (lf 9298226494919463764140) (lf 7969822183543728963604) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424627)) (node (node (lf 15570763942) (lf 8855446057362144362542) (lf 15570763942) (lf 15570763942)) (node (lf 103367511432038939215052822) (lf 138004279394352) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513849524) (lf 8781713111068560949270) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1008901980485607470)) (node (node (lf 65424633159703) (lf 918839885556187200) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832738461) (lf 1130538760896692312) (lf 14832738461) (lf 14832738461)) (node (lf 1024065) (lf 1108016358136594464) (lf 1024065) (lf 1024065)) (lf 1080981565829988419)))) (node (node (node (node (lf 1597573) (lf 138546921832515) (lf 1597573) (lf 1597573)) (node (lf 466997) (lf 1135012667670364224) (lf 466997) (lf 466997)) (node (lf 53332287299617) (lf 81366008102920) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440907) (lf 1062977062656868400) (lf 3440907) (lf 3440907))) (node (node (lf 117110136348821) (lf 6641602572536254922782) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581121) (lf 118753161601032) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 129749620490248) (lf 16577847527) (lf 16577847527)) (lf 3391821)) (node (node (lf 86441664369572614550798358) (lf 810742499382820908) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 62127843434573) (lf 129752774836256) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 882787994900365334) (lf 7584211049) (lf 7584211049)) (lf 810737553593761820)) (node (node (lf 11745452199) (lf 918833288486420532) (lf 11745452199) (lf 11745452199)) (node (lf 14564384981) (lf 1130534360702631992) (lf 14564384981) (lf 14564384981)) (node (lf 7986913337) (lf 1098969576328445984) (lf 7986913337) (lf 7986913337)) (lf 1008913531129298998))) (node (node (node (lf 1613957) (lf 774704903049543708) (lf 1613957) (lf 1613957)) (node (lf 1564851) (lf 1135023662652096590) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 747680004065902600) (lf 1925349) (lf 1925349)) (node (lf 3277089) (lf 1108004263508508752) (lf 3277089) (lf 3277089))) (node (node (lf 100615985488007) (lf 8855247890182446678046) (lf 100615985488007) (lf 100615985488007)) (node (lf 1630403) (lf 85222083657748) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 8707538824106122330132) (lf 7449976939) (lf 7449976939)) (lf 3539285)) (node (node (lf 1351843) (lf 8855446056262632734764) (lf 1351843) (lf 1351843)) (node (lf 64327135158341) (lf 1062939682415673380) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 891795194289455126) (lf 132507192107241) (lf 132507192107241)) (lf 89620667678748)) (node (node (lf 12148170899) (lf 8265006136212335362102) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 1062950674377408544) (lf 1024123) (lf 1024123)) (lf 1135012667535679552))) (node (node (node (lf 13356032135) (lf 7896026204447548293148) (lf 13356032135) (lf 13356032135)) (node (lf 4094074909) (lf 1008923972731666518) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 5368971272) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 5972959255) (lf 9298023791147809767454) (lf 5972959255) (lf 5972959255)) (node (lf 14430036103) (lf 747682760361295894) (lf 14430036103) (lf 14430036103)) (node (lf 139104127639757) (lf 9002749779680795328532) (lf 139104127639757) (lf 139104127639757)) (lf 3514795)) (node (node (lf 15503646887) (lf 864786791201767470) (lf 15503646887) (lf 15503646887)) (node (lf 9003002018649834406036) (lf 1098969578946330662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 1044917583902015510) (lf 8389566549) (lf 8389566549)) (lf 89620801896478)) (node (node (lf 134702591025301) (lf 963870384271835190) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 130852286480464) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 129749620490272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 131954482479182))) (node (node (node (lf 10134659219) (lf 963856087936253980) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 137999849668616) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 5369102344) (lf 16443547813) (lf 16443547813)) (lf 3522875)) (node (node (lf 253979) (lf 8265105202209998159902) (lf 253979) (lf 253979)) (node (lf 1679437) (lf 91269867290656) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 9002893894868871446548) (lf 62129856700463) (lf 62129856700463)) (lf 3187075)) (node (node (lf 11745468587) (lf 1135002772065714222) (lf 11745468587) (lf 11745468587)) (node (lf 119311441649815) (lf 138004682096688) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 747687700647411744) (lf 8523800663) (lf 8523800663)) (lf 95668451393582)) (node (node (lf 101717107859607) (lf 1080969471202017344) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338127) (lf 1099005862830047336) (lf 6510338127) (lf 6510338127)) (node (lf 7584096321) (lf 828752496758816804) (lf 7584096321) (lf 7584096321)) (lf 117660831432790)))) (node (node (node (node (lf 1335443) (lf 7084261378811794538524) (lf 1335443) (lf 1335443)) (node (lf 12953526455) (lf 8855392030659290234956) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095064) (lf 828743699054886920) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522841) (lf 1108016358136594480) (lf 3522841) (lf 3522841))) (node (node (lf 954862087049461892) (lf 8264916051025648255006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 96716463925156082222497824) (lf 129752774836232) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781927) (lf 1071975465952673800) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 999903581552459926) (lf 7527136367765052981292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1513271052884099148) (lf 135250333057056) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7584210993) (lf 1062931982679539734) (lf 7584210993) (lf 7584210993)) (lf 864776894858919964)) (node (node (lf 16040583343) (lf 8265096207105371308084) (lf 16040583343) (lf 16040583343)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 108856349163552) (lf 7986815065) (lf 7986815065)) (lf 918839882200670272))) (node (node (node (lf 1105927) (lf 8855211860285916020764) (lf 1105927) (lf 1105927)) (node (lf 1466539) (lf 1135024762163740750) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 82468740972552) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 1071986461069115472) (lf 3326245) (lf 3326245))) (node (node (lf 819742003734659206) (lf 819741998834958366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940565911115702338) (lf 891797948303196180) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906726091) (lf 747678904554356756) (lf 15906726091) (lf 15906726091)) (lf 3490135)) (node (node (lf 1351717) (lf 1135001672554086444) (lf 1351717) (lf 1351717)) (node (lf 64327135043605) (lf 137999849750566) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175186152) (lf 1062931982679670806) (lf 16175186152) (lf 16175186152)) (lf 864780749256523806)) (node (node (lf 8929043885775664726162) (lf 8265060179407863906358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 1044943975603830854) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 891820483057057824) (lf 2072827) (lf 2072827)) (lf 107215269642304))) (node (node (node (lf 1417349) (lf 819740902544556060) (lf 1417349) (lf 1417349)) (node (lf 8389107741) (lf 1080987064327864416) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 130849265942536) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 3825475605) (lf 9298077834343338311710) (lf 3825475605) (lf 3825475605)) (node (lf 15638143175) (lf 882790749182656534) (lf 15638143175) (lf 15638143175)) (node (lf 139104396091565) (lf 882786895388868628) (lf 139104396091565) (lf 139104396091565)) (lf 3211625)) (node (node (lf 8486322024707295297670) (lf 864786794422992942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 138001057775664) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 1107967979624726550) (lf 139104664576213) (lf 139104664576213)) (lf 918841537910636588)) (node (node (lf 9002857885867424759956) (lf 9298239977124063477814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305045) (lf 1044953869060997208) (lf 15101305045) (lf 15101305045)) (node (lf 8523849793) (lf 1062968266563715104) (lf 8523849793) (lf 8523849793)) (lf 1008922877850550356))) (node (node (node (lf 7748434236364146507923) (lf 8265096193911231774748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 16844718088) (lf 4228309023) (lf 4228309023)) (node (lf 7986815079) (lf 134148203610120) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 1286173) (lf 8855446048566051340318) (lf 1286173) (lf 1286173)) (node (lf 12249124504285802504266) (lf 107756703186971) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507192090799) (lf 1062930883168305172) (lf 132507192090799) (lf 132507192090799)) (lf 3441021)) (node (node (lf 1417261) (lf 9297978767246163886132) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 138005219033136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 891802890870751264) (lf 69826975031351) (lf 69826975031351)) (lf 1008905283517022260)) (node (node (lf 7010591510958326464662) (lf 8855392024062220468288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604055) (lf 1130537662727225452) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1044925280483409956) (lf 3350935) (lf 3350935)) (lf 1135030262339436640)))) (node (node (node (node (lf 1409359877) (lf 8264852999531353325596) (lf 1409359877) (lf 1409359877)) (node (lf 516147) (lf 9298122895628379537484) (lf 516147) (lf 516147)) (node (lf 843877) (lf 972858889278226440) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 7969885260326791331908) (lf 3473693) (lf 3473693))) (node (node (lf 3691241495) (lf 7084333437505344225310) (lf 3691241495) (lf 3691241495)) (node (lf 12953567420) (lf 138005084798984) (lf 12953567420) (lf 12953567420)) (node (lf 16175145191) (lf 1108015258624950280) (lf 16175145191) (lf 16175145191)) (lf 3244369)) (node (node (lf 6509830175) (lf 7896125292435443646508) (lf 6509830175) (lf 6509830175)) (node (lf 5839167571) (lf 90170355744804) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 738672807629848598) (lf 62129722695729) (lf 62129722695729)) (lf 963856087936163868)) (node (node (lf 62126769446959) (lf 963869284760207412) (lf 62126769446959) (lf 62126769446959)) (node (lf 778315) (lf 1044942876092203076) (lf 778315) (lf 778315)) (node (lf 958521) (lf 129749620228128) (lf 958521) (lf 958521)) (lf 963875884313002048))) (node (node (node (lf 2617434119) (lf 8855220867485170778140) (lf 2617434119) (lf 2617434119)) (node (lf 2056363) (lf 131949851967566) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1098960780235292680) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 9003056061838852423768) (lf 3309863) (lf 3309863))) (node (node (lf 963870386419851398) (lf 9297978755151535980574) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14295801989) (lf 1130531059751780372) (lf 14295801989) (lf 14295801989)) (node (lf 1941613) (lf 891794094777696276) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 12148121765) (lf 9297969756748374245422) (lf 12148121765) (lf 12148121765)) (node (lf 102762974708232082422267924) (lf 1130512369261789222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 828744800177422358) (lf 16577896691) (lf 16577896691)) (lf 86866653634590)) (node (node (lf 64324987297813) (lf 1008906378532208694) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 1130534361642156102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 1071964470836232224) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1008918479804039244))) (node (node (node (lf 1679533) (lf 7896071240443822080028) (lf 1679533) (lf 1679533)) (node (lf 16980123837) (lf 10402881584) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 90165322481672) (lf 6778560549) (lf 6778560549)) (lf 3408183)) (node (node (lf 5973155861) (lf 1080950779504345118) (lf 5973155861) (lf 5973155861)) (node (lf 15570878660) (lf 1130531059885998102) (lf 15570878660) (lf 15570878660)) (node (lf 9298240007368016167116) (lf 1062930883168043028) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244397)) (node (node (lf 15637880997) (lf 8855392014166615818286) (lf 15637880997) (lf 15637880997)) (node (lf 103367511432038939215151174) (lf 138001997414448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 9076770944255903072278) (lf 139104664461493) (lf 139104664461493)) (lf 1080971124496269356)) (node (node (lf 65424767508519) (lf 7896125303430559924288) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804045) (lf 1071975468972752984) (lf 14832804045) (lf 14832804045)) (node (lf 8523751521) (lf 1071984262045827104) (lf 8523751521) (lf 8523751521)) (lf 1135023667417153620))) (node (node (node (lf 5704425477) (lf 8855401011470265925660) (lf 5704425477) (lf 5704425477)) (node (lf 8523341855) (lf 107762541953032) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1062950674377408520) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 10478164998020239958042) (lf 1080950780444147742) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 130306960629957) (lf 108862053597216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 9003056024455457079316) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3408255)) (node (node (lf 11068532865974057410602) (lf 8265006135112823734324) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6510288983) (lf 1130512370469748792) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259766) (lf 1098968476816801824) (lf 135805928259766) (lf 135805928259766)) (lf 1135006073083625524)) (node (node (lf 9076653869361651826838) (lf 8855401031261475225664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523603999) (lf 1130538762238869612) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 1107975676206120996) (lf 3547567) (lf 3547567)) (lf 123153758814275))))) (node (node (node (node (node (lf 1106053) (lf 131949851967555) (lf 1106053) (lf 1106053)) (node (lf 4362543159) (lf 1008911878103760960) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 1130538762373087342) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 129749620490288) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283283) (lf 1080949680932519964) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292319) (lf 10402529288) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 108857020432392) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 1302559) (lf 8264952087519248678956) (lf 1302559) (lf 1302559)) (node (lf 12322920488879407095882) (lf 118753161642011) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 62129856946281) (lf 9076897043945958047764) (lf 62129856946281) (lf 62129856946281)) (lf 711654507528044572)) (node (node (lf 26941189349415) (lf 8265060178308352278580) (lf 26941189349415) (lf 26941189349415)) (node (lf 729173) (lf 1062950677531951160) (lf 729173) (lf 729173)) (node (lf 974965) (lf 91264834125856) (lf 974965) (lf 974965)) (lf 963877534855512118))) (node (node (node (lf 4630814725) (lf 6715389547731715719196) (lf 4630814725) (lf 4630814725)) (node (lf 1548459) (lf 1080976069211586636) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 1107966880112607240) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 9076861042636729712710) (lf 3440927) (lf 3440927))) (node (node (lf 100615985488019) (lf 783713205037154334) (lf 100615985488019) (lf 100615985488019)) (node (lf 614467) (lf 85222083526676) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 7305586274501646270484) (lf 1908965) (lf 1908965)) (lf 3424597)) (node (node (lf 10625756967207516225564) (lf 954857687458938924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16309182611) (lf 90165322481691) (lf 16309182611) (lf 16309182611)) (node (lf 7584161841) (lf 8560036930209727168534) (lf 7584161841) (lf 7584161841)) (lf 1134996726765027356)) (node (node (lf 1369155863667154988) (lf 1080962875072053300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413)) (node (lf 729145) (lf 891813885987192864) (lf 729145) (lf 729145)) (lf 1080969474624847936))) (node (node (node (lf 1630343) (lf 9297969746852769595420) (lf 1630343) (lf 1630343)) (node (lf 4362575917) (lf 9298239993616737894484) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 101158828113928) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 9076870070726705397868) (lf 3522863) (lf 3522863))) (node (node (lf 5972877333) (lf 7896071241543333707806) (lf 5972877333) (lf 5972877333)) (node (lf 12027736550504384708614) (lf 1130538756333289492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792233005) (lf 1107966880112705556) (lf 68726792233005) (lf 68726792233005)) (lf 3375457)) (node (node (lf 10847144912192639614982) (lf 9297978763947629002798) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134704470204565) (lf 1130531060959739942) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 9076680872263355498518) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913529518686238)) (node (node (lf 103916265447573) (lf 8265105215404137693238) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510321693) (lf 138004279394384) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 1107994367903711264) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 117653516173379))) (node (node (node (lf 1433759) (lf 8855355975473992138780) (lf 1433759) (lf 1433759)) (node (lf 16980091037) (lf 10402136072) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 101158828245000) (lf 15906676933) (lf 15906676933)) (lf 3440955)) (node (node (lf 10330573028833030750228) (lf 8855392005370522796062) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 5302214667) (lf 1130537656955863062) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007367613317292) (lf 8707691946493453205524) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619)) (node (node (lf 15570763940) (lf 9298167915131978907694) (lf 15570763940) (lf 15570763940)) (node (lf 119311441748167) (lf 129752774836272) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 9076861016248450646038) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 1008913530592428078)) (node (node (lf 93696104730989123407855638) (lf 954868679756595264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 1062977065811017832) (lf 16980353181) (lf 16980353181)) (node (lf 925793) (lf 1108019656671526944) (lf 925793) (lf 925793)) (lf 1135024762163740739)))) (node (node (node (node (lf 1204359) (lf 138551552360572) (lf 1204359) (lf 1204359)) (node (lf 532537) (lf 1080976068271784012) (lf 532537) (lf 532537)) (node (lf 6510288929) (lf 738671705165299720) (lf 6510288929) (lf 6510288929)) (node (lf 3408153) (lf 1071984262045827120) (lf 3408153) (lf 3408153))) (node (node (lf 810733704834072708) (lf 7084324430306089467934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953509409) (lf 118757658394632) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911047) (lf 130849266335752) (lf 16040911047) (lf 16040911047)) (lf 3440973)) (node (node (lf 10551960982613844549658) (lf 8264961094718503436332) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 62128917192783) (lf 138004547862560) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 891795194289324054) (lf 62129856913489) (lf 62129856913489)) (lf 878300893853155356)) (node (node (lf 16040452267) (lf 1080962874132250676) (lf 16040452267) (lf 16040452267)) (node (lf 15101272279) (lf 1130537659237564472) (lf 15101272279) (lf 15101272279)) (node (lf 974953) (lf 1107976775717404704) (lf 974953) (lf 974953)) (lf 1080971125167358006))) (node (node (node (lf 11074183301) (lf 7822194192156302082076) (lf 11074183301) (lf 11074183301)) (node (lf 1564843) (lf 116556688949326) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 82466593488904) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1062977062656868432) (lf 3178789) (lf 3178789))) (node (node (lf 118208171532423) (lf 9297969747952281223198) (lf 118208171532423) (lf 118208171532423)) (node (lf 1663171) (lf 828747553519894548) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 8781325800401094754324) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 1368227) (lf 9298167914032467279916) (lf 1368227) (lf 1368227)) (node (lf 64327403610181) (lf 1071946881670430756) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 82468741185558) (lf 132507124990184) (lf 132507124990184)) (lf 85770363232284)) (node (node (lf 16308936883) (lf 8855301946572114755638) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 108862053679174) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 1071957873766367264) (lf 1040507) (lf 1040507)) (lf 1135014321366990912))) (node (node (node (lf 145136138895364) (lf 8264961085922410414108) (lf 145136138895364) (lf 145136138895364)) (node (lf 8389107765) (lf 1080981566769725526) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 118753161641992) (lf 7047258181) (lf 7047258181)) (lf 3309873)) (node (node (lf 3825393673) (lf 864777998329970718) (lf 3825393673) (lf 3825393673)) (node (lf 1035945575395639430) (lf 1130494776001740822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 747678907372978196) (lf 139104127639725) (lf 139104127639725)) (lf 3162467)) (node (node (lf 15503515783) (lf 8265006131814288850990) (lf 15503515783) (lf 15503515783)) (node (lf 9003002017000365523092) (lf 1130537658029604902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 1062931982679932950) (lf 8389566517) (lf 8389566517)) (lf 86869874860062)) (node (node (lf 134702322458773) (lf 8855446061760190873654) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 138004682096720) (lf 8389369933) (lf 8389369933)) (node (lf 1040509) (lf 130849266335776) (lf 1040509) (lf 1040509)) (lf 8456355907))) (node (node (node (lf 12013707411) (lf 1080949679992717340) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 3221446664) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 127550328537096) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 1286299) (lf 8855401012569777553438) (lf 1286299) (lf 1286299)) (node (lf 44535388921925) (lf 10402267168) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076637231) (lf 891794095449096212) (lf 61030076637231) (lf 61030076637231)) (lf 3219847)) (node (node (lf 15772000427) (lf 7084369478396991160372) (lf 15772000427) (lf 15772000427)) (node (lf 135804250415255) (lf 134150821412912) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 90163174998048) (lf 8523800631) (lf 8523800631)) (lf 107214061682734)) (node (node (lf 135802102669479) (lf 1135012667535769664) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 1130537662458789992) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 882795692287361060) (lf 3187075) (lf 3187075)) (lf 1080987066810892384)))) (node (node (node (node (lf 1597587) (lf 7526983236581629083676) (lf 1597587) (lf 1597587)) (node (lf 12953526453) (lf 9298113888429124780108) (lf 12953526453) (lf 12953526453)) (node (lf 15101313244) (lf 882786895388639240) (lf 15101313244) (lf 15101313244)) (node (lf 3375389) (lf 9076770962947600744504) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957683957892) (lf 8855211861385427648542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115624304824) (lf 130852286480392) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 1108013059601661960) (lf 15503777959) (lf 15503777959)) (lf 3539279)) (node (node (lf 2214846493) (lf 8265006130714777223212) (lf 2214846493) (lf 2214846493)) (node (lf 1513271053890756686) (lf 135248185573408) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856716849) (lf 1071939182068498454) (lf 62129856716849) (lf 62129856716849)) (lf 878307490923020316)) (node (node (lf 1071961176664260774) (lf 9298113875234985246772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 761939) (lf 107762542051396) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 5369102368) (lf 7986815033) (lf 7986815033)) (lf 105564055650368))) (node (node (node (lf 1543577607) (lf 9297933718055750565916) (lf 1543577607) (lf 1543577607)) (node (lf 1466523) (lf 117656200593486) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 972859988789870600) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 1108015258624950352) (lf 3162407) (lf 3162407))) (node (node (lf 963857191810515078) (lf 7822239229252087496734) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11953940561512599404548) (lf 972862741596012564) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 81367081943060) (lf 15906726059) (lf 15906726059)) (lf 3539287)) (node (node (lf 10773132750418740527108) (lf 7084360467899201519662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 102762974726248130400632900) (lf 1130504672680280102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175169768) (lf 1098960780235505686) (lf 16175169768) (lf 16175169768)) (lf 864777994370547742)) (node (node (lf 1482805) (lf 8855355989767643299894) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 1130531063107223622) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 107757508788256) (lf 2056435) (lf 2056435)) (lf 954875276826345539))) (node (node (node (lf 1679493) (lf 7527136358968959959068) (lf 1679493) (lf 1679493)) (node (lf 12953559221) (lf 1135030259856408672) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 134148203479048) (lf 7315693605) (lf 7315693605)) (lf 3473717)) (node (node (lf 5972959253) (lf 918821193858514974) (lf 5972959253) (lf 5972959253)) (node (lf 15638143173) (lf 1130511268676403222) (lf 15638143173) (lf 15638143173)) (node (lf 132507057627309) (lf 891794094777827348) (lf 132507057627309) (lf 132507057627309)) (lf 3228009)) (node (node (lf 12416508069) (lf 918829989951537198) (lf 12416508069) (lf 12416508069)) (node (lf 47834326425623) (lf 107762541953072) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 8560262110191096102934) (lf 139104664576181) (lf 139104664576181)) (lf 963864884029186092)) (node (node (lf 9002857884217955877012) (lf 1080963974583681078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 1130531064315183192) (lf 15101305037) (lf 15101305037)) (node (lf 1040497) (lf 1071975465952673824) (lf 1040497) (lf 1040497)) (lf 1080980466318344259))) (node (node (node (lf 1220629) (lf 8855392004271011168284) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 101165472088072) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 135247849455624) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 10478020867438799962132) (lf 9298167906335885885470) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12249124504285601153092) (lf 107762541953056) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507192058031) (lf 1071938082557263892) (lf 132507192058031) (lf 132507192058031)) (lf 3539325)) (node (node (lf 26941055131685) (lf 819754096684089396) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 882806692436803640) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 90165322481696) (lf 135805995245751) (lf 135805995245751)) (lf 1008905279020490804)) (node (node (lf 9076653869361651925158) (lf 9298113881832055013440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 1108015258624950299) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 1062939679261327396) (lf 3449251) (lf 3449251)) (lf 1135030259721961539)))) (node (node (node (node (lf 2483101701) (lf 8855148809891132719132) (lf 2483101701) (lf 2483101701)) (node (lf 1007679) (lf 963882478899740748) (lf 1007679) (lf 1007679)) (node (lf 876645) (lf 1044916484389896200) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 1098986069003206724) (lf 3490077) (lf 3490077))) (node (node (lf 5838725143) (lf 783713201815928862) (lf 5838725143) (lf 5838725143)) (node (lf 12953567416) (lf 135250333057032) (lf 12953567416) (lf 12953567416)) (node (lf 16175145191) (lf 1108016358136594440) (lf 16175145191) (lf 16175145191)) (lf 3260753)) (node (node (lf 53330676293663) (lf 918828890439909420) (lf 53330676293663) (lf 53330676293663)) (node (lf 14430150867) (lf 828752501791981604) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 9076536757075279380502) (lf 7584194641) (lf 7584194641)) (lf 1008895937198424092)) (node (node (lf 62126769446957) (lf 8855446060660679245876) (lf 62126769446957) (lf 62126769446957)) (node (lf 679963) (lf 1130531062973005892) (lf 679963) (lf 679963)) (node (lf 7852597337) (lf 130849266073632) (lf 7852597337) (lf 7852597337)) (lf 963875879145463872))) (node (node (node (lf 4764917767) (lf 783712105525526556) (lf 4764917767) (lf 4764917767)) (node (lf 2056347) (lf 138546921832526) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 1107967979624251400) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 9076843038133824847960) (lf 3326247) (lf 3326247))) (node (node (lf 7896026205551422750854) (lf 819742002056183838) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172895966150788) (lf 1062934734143586324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727060930661) (lf 81369229426708) (lf 68727060930661) (lf 68727060930661)) (lf 3473755)) (node (node (lf 15369412773) (lf 810743598894448686) (lf 15369412773) (lf 15369412773)) (node (lf 102762974726248130400518164) (lf 91269867634726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 7969822184643240591382) (lf 16443662547) (lf 16443662547)) (lf 954849988058832926)) (node (node (lf 93091568025198314593337364) (lf 1135007169977630774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 1098987171132375110) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 1107993268392067104) (lf 139104664527069) (lf 139104664527069)) (lf 1080976073842098252))) (node (node (node (lf 13758734493) (lf 8265006121918684200988) (lf 13758734493) (lf 13758734493)) (node (lf 12685058221) (lf 10402881616) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 1098968476816801800) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 3825475593) (lf 1134993975838097438) (lf 3825475593) (lf 3825475593)) (node (lf 15571026118) (lf 1062934734277804054) (lf 15571026118) (lf 15571026118)) (node (lf 9298240007368016167084) (lf 1071938082557001748) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244399)) (node (node (lf 12349391012) (lf 954858786970566702) (lf 12349391012) (lf 12349391012)) (node (lf 103366625961301253300994070) (lf 10402529328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 8707908120375079010326) (lf 139104664330421) (lf 139104664330421)) (lf 1135001675037114412)) (node (node (lf 65424767508503) (lf 8265060184905422045248) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353237) (lf 1130534362850115672) (lf 16980353237) (lf 16980353237)) (node (lf 8523751489) (lf 1108013059601661984) (lf 8523751489) (lf 8523751489)) (lf 116556688949315))) (node (node (node (lf 5704687637) (lf 963856090620674076) (lf 5704687637) (lf 5704687637)) (node (lf 12953575607) (lf 108856348991496) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 1071957873766367240) (lf 7986798663) (lf 7986798663)) (lf 3342661)) (node (node (lf 10478164998020038606868) (lf 1134993975972691998) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15906480325) (lf 108859906113568) (lf 15906480325) (lf 15906480325)) (node (lf 131957436268718) (lf 8781713109969049321492) (lf 131957436268718) (lf 131957436268718)) (lf 3441023)) (node (node (lf 15906218155) (lf 8855301945472603127860) (lf 15906218155) (lf 15906218155)) (node (lf 6510288983) (lf 138001057972280) (lf 6510288983) (lf 6510288983)) (node (lf 135805928128694) (lf 1107975676205760544) (lf 135805928128694) (lf 135805928128694)) (lf 1135014320561684532)) (node (node (lf 9076653868811560468630) (lf 9298122889031309770816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 1099009161364930670) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 9076861023945032040484) (lf 3178761) (lf 3178761)) (lf 123158389571680))))) (node (node (node (node (node (lf 1204357) (lf 131954482593904) (lf 1204357) (lf 1204357)) (node (lf 466999) (lf 9298239982621621616704) (lf 466999) (lf 466999)) (node (lf 6510321753) (lf 1130538762775740532) (lf 6510321753) (lf 6510321753)) (node (lf 3358987) (lf 130849266335792) (lf 3358987) (lf 3358987))) (node (node (lf 99516339626117) (lf 1134992876461064220) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226783) (lf 8255045640) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 1062958370958917640) (lf 15638257863) (lf 15638257863)) (lf 3342663)) (node (node (lf 10551816850933027127318) (lf 8855247897879028072492) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12322920488879339946054) (lf 118755510911008) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946257) (lf 82466593570838) (lf 62129856946257) (lf 62129856946257)) (lf 878288799225069596)) (node (node (lf 61026184060967) (lf 8855355988668131672116) (lf 61026184060967) (lf 61026184060967)) (node (lf 794713) (lf 1130533261190987832) (lf 794713) (lf 794713)) (node (lf 7986913385) (lf 1062940778772611104) (lf 7986913385) (lf 7986913385)) (lf 1008906383028650038))) (node (node (node (lf 1220741) (lf 7084324429206577840156) (lf 1220741) (lf 1220741)) (node (lf 1548443) (lf 1135019264740130892) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 82465519747080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1044953867785797712) (lf 3490079) (lf 3490079))) (node (node (lf 118208171532435) (lf 7822230222052832739358) (lf 118208171532435) (lf 118208171532435)) (node (lf 680003) (lf 738675560972320788) (lf 680003) (lf 680003)) (node (lf 1974505) (lf 675621313334919188) (lf 1974505) (lf 1974505)) (lf 3473749)) (node (node (lf 303139) (lf 9298122878036193493036) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 972867689868099620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129454063665) (lf 9076545764274534137878) (lf 62129454063665) (lf 62129454063665)) (lf 1134992876326379548)) (node (node (lf 3691421747) (lf 1135006070600597556) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 1098986071620747332) (lf 1810587) (lf 1810587)) (node (lf 7047159865) (lf 101160438923296) (lf 7047159865) (lf 7047159865)) (lf 1080971125838446656))) (node (node (node (lf 11208417415) (lf 810733703289798684) (lf 11208417415) (lf 11208417415)) (node (lf 4362575901) (lf 1080980467258097748) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 107756703186952) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 9076897092324469669996) (lf 3178801) (lf 3178801))) (node (node (lf 2214780937) (lf 8265006123018195828766) (lf 2214780937) (lf 2214780937)) (node (lf 98531217821735768159698950) (lf 82471626735638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630630988) (lf 738671705970737172) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408225)) (node (node (lf 12282355879) (lf 819750798149206062) (lf 12282355879) (lf 12282355879)) (node (lf 9003002018649834406084) (lf 1062940781927301158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 891795194960723990) (lf 2007157) (lf 2007157)) (lf 1134996726899245086)) (node (node (lf 101716973625493) (lf 8855401025763917086774) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820749) (lf 129752774836304) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 118753162035232) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 123156241842254))) (node (node (node (lf 11678236806) (lf 918820094346887196) (lf 11678236806) (lf 11678236806)) (node (lf 1564735) (lf 90170355646472) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 107756703318024) (lf 15906676901) (lf 15906676901)) (lf 3473723)) (node (node (lf 1269787) (lf 9298113863140357341214) (lf 1269787) (lf 1269787)) (node (lf 15772262603) (lf 1130538756467507222) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574799) (lf 9002839851673342902292) (lf 69826572574799) (lf 69826572574799)) (lf 3375481)) (node (node (lf 1400875) (lf 1008901982499110958) (lf 1400875) (lf 1400875)) (node (lf 122610110881991) (lf 138004547862576) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041811574325428) (lf 9076870023447705403414) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 1080971124630487086)) (node (node (lf 101717107957927) (lf 963875879145553984) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 925761) (lf 747687703466000420) (lf 925761) (lf 925761)) (lf 1135024766928781398)))) (node (node (node (node (lf 1335431) (lf 6346391615862070296604) (lf 1335431) (lf 1335431)) (node (lf 106115288719541) (lf 112158642389068) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510223393) (lf 747678904554258440) (lf 6510223393) (lf 6510223393)) (node (lf 3424537) (lf 1071986461069115440) (lf 3424537) (lf 3424537))) (node (node (lf 954848892909928580) (lf 7527046288075924013086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543153) (lf 127553751547912) (lf 4362543153) (lf 4362543153)) (node (lf 16040911015) (lf 135247849717768) (lf 16040911015) (lf 16040911015)) (lf 3457357)) (node (node (lf 10551960982613777399830) (lf 9297978762848117375020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 62128917192781) (lf 130852286480416) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 82468741054486) (lf 62129856913457) (lf 62129856913457)) (lf 819744752848519196)) (node (node (lf 12819226791) (lf 1135006070466002996) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 1130538758749208632) (lf 15101272277) (lf 15101272277)) (node (lf 974937) (lf 101158828245024) (lf 974937) (lf 974937)) (lf 1135007172595253302))) (node (node (node (lf 13221666949) (lf 7895981168451274506268) (lf 13221666949) (lf 13221666949)) (node (lf 1564827) (lf 1008923970718318670) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 828744798566531080) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1071984262045827152) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 810734802801426462) (lf 118209782210711) (lf 118209782210711)) (node (lf 1728707) (lf 882790749048438804) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 9002686729286012026900) (lf 7315742763) (lf 7315742763)) (lf 3408215)) (node (node (lf 1400995) (lf 1008900882987483180) (lf 1400995) (lf 1400995)) (node (lf 48933972254741) (lf 1098968479434702884) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 972859988790083606) (lf 132507124990184) (lf 132507124990184)) (lf 107212853723164)) (node (node (lf 12282388627) (lf 9298023804341949300790) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 138001997496390) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 1098979471933243424) (lf 1007731) (lf 1007731)) (lf 105564056043584))) (node (node (node (lf 1197998185629564939) (lf 8855256896282189807644) (lf 1197998185629564939) (lf 1197998185629564939)) (node (lf 4094009373) (lf 1135024762298269782) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 127550328406024) (lf 7047258149) (lf 7047258149)) (lf 3375413)) (node (node (lf 5972877321) (lf 8265060166213724373022) (lf 5972877321) (lf 5972877321)) (node (lf 14564253893) (lf 85222217875478) (lf 14564253893) (lf 14564253893)) (node (lf 139104396091621) (lf 8707610881700160389140) (lf 139104396091621) (lf 139104396091621)) (lf 3195235)) (node (node (lf 127005875364007) (lf 8855301942174068244526) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 1107976778201088038) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1071939182068891670) (lf 7852433461) (lf 7852433461)) (lf 107212987940894)) (node (node (lf 6936804533563976614036) (lf 9298167919530025418806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241755165) (lf 138005084799056) (lf 6241755165) (lf 6241755165)) (node (lf 8523849841) (lf 135247849717792) (lf 8523849841) (lf 8523849841)) (lf 963886874261880899))) (node (node (node (lf 14161191059) (lf 1134992876326469660) (lf 14161191059) (lf 14161191059)) (node (lf 8523358271) (lf 10402267144) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 129749620228104) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 1302683) (lf 9298122870339612098590) (lf 1302683) (lf 1302683)) (node (lf 59928820162629) (lf 101165472088096) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 9002902902068126203924) (lf 69826438094895) (lf 69826438094895)) (lf 3375485)) (node (node (lf 15772016811) (lf 8264961099116549947444) (lf 15772016811) (lf 15772016811)) (node (lf 135804116066455) (lf 138005084799024) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 828752495148040224) (lf 7986667575) (lf 7986667575)) (lf 819754099167117364)) (node (node (lf 135802102669463) (lf 105561572622400) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 1130538761970434152) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 891802891542118436) (lf 3195139) (lf 3195139)) (lf 1080987063388209219)))) (node (node (node (node (lf 873787397950718084) (lf 711654508266242076) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 105565532897460) (lf 954875279644983372) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101313240) (lf 891794094777597960) (lf 15101313240) (lf 15101313240)) (node (lf 3391773) (lf 8781713129760258621496) (lf 3391773) (lf 3391773))) (node (node (lf 954862087519248516) (lf 9297933719155262193694) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115624304824) (lf 138004682096648) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 1071986461069115400) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 53328528793629) (lf 8855301941074556616748) (lf 53328528793629) (lf 53328528793629)) (node (lf 1513271053890756684) (lf 138005219033120) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584194665) (lf 1107967979624333334) (lf 7584194665) (lf 7584194665)) (lf 918820090991370268)) (node (node (lf 35737416622125) (lf 8265105214304626065460) (lf 35737416622125) (lf 35737416622125)) (node (lf 1007709) (lf 972885282054144068) (lf 1007709) (lf 1007709)) (node (lf 958569) (lf 118753161773088) (lf 958569) (lf 958569)) (lf 105558351306816))) (node (node (node (lf 2617319431) (lf 774704906270769180) (lf 2617319431) (lf 2617319431)) (node (lf 2056371) (lf 1135030259721961550) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1062931982679457800) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1108016358136594512) (lf 3211559) (lf 3211559))) (node (node (lf 963870386419851410) (lf 8264961087021922041886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11953940565910645915652) (lf 1130522263658627092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 828743699054985236) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 10773348923200854310916) (lf 8264952088618760306734) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102762089264516544363790356) (lf 882796796832153638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 1107967979624464406) (lf 1990771) (lf 1990771)) (lf 878307491057238046)) (node (node (lf 31339638464533) (lf 918834387998048310) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 1062958374113345606) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 972885277557686304) (lf 2056427) (lf 2056427)) (lf 963882476215304259))) (node (node (node (lf 1417373) (lf 864776895597117468) (lf 1417373) (lf 1417373)) (node (lf 12953559213) (lf 1135039055949430896) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 135247849324552) (lf 7852564549) (lf 7852564549)) (lf 3506485)) (node (node (lf 3825377289) (lf 954849988058923038) (lf 3825377289) (lf 3825377289)) (node (lf 127557845958852) (lf 891797948437413910) (lf 127557845958852) (lf 127557845958852)) (node (lf 139104127590573) (lf 81369229557780) (lf 139104127590573) (lf 139104127590573)) (lf 3309929)) (node (node (lf 15637733541) (lf 963865983540903982) (lf 15637733541) (lf 15637733541)) (node (lf 52232641372183) (lf 138001863180336) (lf 52232641372183) (lf 52232641372183)) (node (lf 134706483601589) (lf 8781623039076013375510) (lf 134706483601589) (lf 134706483601589)) (lf 1008900880973979692)) (node (node (lf 1499191) (lf 1135007170112225334) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 1062968269717995608) (lf 16980386013) (lf 16980386013)) (node (lf 1040481) (lf 1108004263508508704) (lf 1040481) (lf 1040481)) (lf 1135023665269669972))) (node (node (node (lf 3557007381) (lf 9298113862040845713436) (lf 3557007381) (lf 3557007381)) (node (lf 4228243487) (lf 138001057775624) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 101160438923272) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 10478164982626875818004) (lf 1008893186406088734) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13758980293) (lf 107760394469408) (lf 13758980293) (lf 13758980293)) (node (lf 131957436268774) (lf 1098959680724140052) (lf 131957436268774) (lf 131957436268774)) (lf 3359103)) (node (node (lf 59926672416811) (lf 7822284277342989189172) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973401685) (lf 1130511270958104632) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 1062939679260966944) (lf 135805189939383) (lf 135805189939383)) (lf 1008913530995081268)) (node (node (lf 9076653869361651925142) (lf 954868682575216704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604047) (lf 1108015261108060268) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 1071946878650286116) (lf 3482023) (lf 3482023)) (lf 1135030264486920288)))) (node (node (node (node (lf 4630585349) (lf 9297870667660967264284) (lf 4630585349) (lf 4630585349)) (node (lf 94905178124558540946620442) (lf 8855446073854818779212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 827459) (lf 1062930883167813640) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 9076770969544670511172) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 7822203200455068467230) (lf 5838921751) (lf 5838921751)) (node (lf 12953551032) (lf 138005219033096) (lf 12953551032) (lf 12953551032)) (node (lf 1908967) (lf 675621310113693716) (lf 1908967) (lf 1908967)) (lf 3293521)) (node (node (lf 4362346525) (lf 94566456344620) (lf 4362346525) (lf 4362346525)) (node (lf 16309199059) (lf 882795697320525860) (lf 16309199059) (lf 16309199059)) (node (lf 7584194609) (lf 747680004737122326) (lf 7584194609) (lf 7584194609)) (lf 1008892084880957468)) (node (node (lf 1369129474381430828) (lf 9298167918430513791028) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 104576584825608356753915930) (lf 1062957274601717828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597305) (lf 134148203610144) (lf 7852597305) (lf 7852597305)) (lf 1008911880586788928))) (node (node (node (lf 4765048839) (lf 7084360458003596869660) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150015983770) (lf 8855401042256591503444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 90162369658888) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 9076861052532334362712) (lf 3457325) (lf 3457325))) (node (node (lf 2214780949) (lf 7527136360068471586846) (lf 2214780949) (lf 2214780949)) (node (lf 1630279) (lf 1130533258775068692) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 972858889278324756) (lf 68727060930637) (lf 68727060930637)) (lf 3490139)) (node (node (lf 15369281669) (lf 7896026214343152943150) (lf 15369281669) (lf 15369281669)) (node (lf 134704738771141) (lf 972868789379727398) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 8781478923887937257494) (lf 16443662515) (lf 16443662515)) (lf 963857187447791646)) (node (node (lf 93091568025198314593222676) (lf 100064014483510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510321749) (lf 1130537660177088582) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 108857020432416) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1135019264605519939))) (node (node (node (lf 112161730035844) (lf 8855301932278463594524) (lf 112161730035844) (lf 112161730035844)) (node (lf 12685058205) (lf 130852286586990) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 91262686642184) (lf 16443580645) (lf 16443580645)) (lf 3506487)) (node (node (lf 5972959241) (lf 86869874950174) (lf 5972959241) (lf 5972959241)) (node (lf 15571026116) (lf 1130533258909286422) (lf 15571026116) (lf 15571026116)) (node (lf 8855504637150434525356) (lf 1098959680723877908) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3285391)) (node (node (lf 127555698213028) (lf 8855401021365870575662) (lf 127555698213028) (lf 127555698213028)) (node (lf 103367511432038939215151126) (lf 118757658394672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 9003056025554968707094) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1135014320024813612)) (node (node (lf 30239992635415) (lf 8855355995265201438784) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 1130537661385048152) (lf 14832803997) (lf 14832803997)) (node (lf 1024113) (lf 1071986461069115424) (lf 1024113) (lf 1024113)) (lf 116561319805012))) (node (node (node (lf 46732801187861) (lf 8855446047466539712540) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575599) (lf 108862053597192) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 1098979471933243400) (lf 7986798631) (lf 7986798631)) (lf 3162439)) (node (node (lf 12684861589) (lf 8264925065921484406828) (lf 12684861589) (lf 12684861589)) (node (lf 1062970472097464516) (lf 138001997414432) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436235950) (lf 9003074038853966594068) (lf 131957436235950) (lf 131957436235950)) (lf 3506559)) (node (node (lf 15906218149) (lf 9298023803242437673012) (lf 15906218149) (lf 15906218149)) (node (lf 729175) (lf 1130522266074546232) (lf 729175) (lf 729175)) (node (lf 1112522164304265398) (lf 91262686642208) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 98966986276916)) (node (node (lf 1515577) (lf 963875881829974080) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 1130537662861443182) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 9076861025044543668262) (lf 3211529) (lf 3211529)) (lf 1135039058432458864))))))
set_option maxRecDepth 524288 in
private def p22912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c601c82a30c7a18d433686eb0d0e17f4162804d06fe3c7c6f842b5807216946f88f1f009a181430185fd0cda1b0c37586870c760ad46f384811d5a37ec2428f291e310ad62d28df1056a12b406680d71a3633241b68e8a895b07c425640039be6000c212c2d31be23bec6f38037095e37ac30485ff0dda19dc21282d11bda0a8400f82b7065a0cbc2b883291bf233246fd81cb03c6009c7038d1a9dfb061c6f44571854215c2304c04d003e1822212c037025217fc30186ed0d8619dc31d8145084a11fc6fd82d11bda15c600f82b7065a0cbc2b88df90396332277dc4af1d7305646f54b258c2e188a326c16f047d18261688dec8bdf3ae433b4581803e0cb22b8c01f056e0cb41948df908be1602257c2d31df512ae094847f03c60512001cdf51be637bc15180391e063c7c02686050c0619b436186870c76000c0eb81531bce12ac6f581ed03d637ec7798d1a895737cc25584ad819a346a255c0391e3e013430186c30c76000c0eb81531bce193479182b58b2237ea0a9c12909020512001c0391e3e013430186c30c9a181433686870546000c68d8ef31bf63c846f38481058a0d3c2be40038c061b0c32685ff0dda19dc2fe86eb02a637ac001857102b2379a001c6030d861934302866d0d0e17fc37685ef0d9e0a8c59284851e460db46f3857f017204a42408ec50a6e01a421382c5000612ac25684af07e20c1434886f10c12013a0a9c2a31e5637ec23e8ead1bce37a47928489025a37a40a981830346067c2618efd056a37b2795c48506da15fc794c53b1e4f166c6fc4f25851a35d2790c489025a054c0ac81831bd23c846f54f23891204b40ac81f11bd6054c0c18de91e43147c14781a28ae337ec2408129054617fc30286030dda19b436186cf0d0e18ec1628145028615c40c18427095212ac6fb84830a013c7e00f8f1d85aa37b278dc5991bf13c6615181290902051416281d7069e15fa78bc18300cd3c560138e9c86a30a8c23e835105891a0673386809e27001400683430396024a788c58d1bf53c3e361863a9e1b0eac17f4f0b88761402784cea70da13c1e00f8f059bda0b54781cdf101be35d2780c18702853bfe21d855e865b0a8422b832d056d3bf616a8efb98b63be60718df09def0cbc15b4ef5818e35d2776c1e31dd93bce23e8359058907ee361860283f307e411581fa9d43049c7504eed82523bb2778c007000a02ca777c00501693bb623b803b02893bae1e98ee987fa104a773c0bb196e03646d440bb81ae038c65f40b78176003405b4ee5981631540dd8c3e8acf01ac046456387a60e3c20944e58ace10b42b144e189ca10ac2704ee387ae105231fc6e10c7d3b86236814089f312c427c4287850a0a1c0a94edf850607ca76ec443002d3b6e03580b48db319b436c4e0780d6024a701c08b03a5160629d85648afb15f421a85808a0b381470385051c053b66140829a80e303bc03883ba9daf020c7684ed5825a1c06249815288330aa41e983d50579105e20c83a1082d19ae380821f0ce619aa32ec6e90cb93b4e1548469057a0f7c1a281029da30f7c08145458af615e40f88370863f0c7c2a24eb580723ad2767ce4b01193b360ed81449d9709fc14a4ec9830613ea763c00f08893b1624082c385460b0a761c2a3007e0b12760c1a9047d3afe096848f08893af627f85fc9d770134317c62f1d731bb42ff464b8dca192a75bc499028613fc368469f8d861a7a323c6eb0c8d3ace7568eb300993ad615182c30cff013433f8eb38dd617f2758c58717a13abe37986a58dd21a922a0c4450b6a15041dd4ead854604a431a867f028a15bc1624eab841a081c4d64ea985420ad2753c6eb0cfd04de09381369947034406380dd19453a967528a63017e2982752c0d1018e2a8229ec5b50a793a8e150844d056914f629e83ba9d4306dc227802102713a7e2ae85c29d3b01ac0474e9b81d609cc04d810a9d3303ac13b810c8ab315642a98444822703bc0894e9786be183e2fa86248b8b177c2e68a52853f0f842e240978b66170c2e2853b08c61112048c091000e025a14ec29f04420a722f8c0030be217ba25bc4b705d10b3602482cc86df1ba430742cd85560dbc24882cc9d2b113c09b4e9386860e42748c1f11d093a3e29d81ef0afd3a360d481f49d1701ac05c4e89855204ac018801685f7119417d82bc8cf71b0c33d4e878dda18ba742c53b0afd3a0e0da82169d0301b411f4e7f80d618ce01681cd012517ce2f986329cf3123424a81948c4339e43104e7d896213da73dc12d02a539e637c86c48113022404180169cef0f6c1a44e75892239ce15582cc9ce30aac24a82cc9cdf096414d4e6d84b60a6a36dc6e50db539ae1eb82611cd316cc2e24e678dda19da356c6f90d591a4e30b86c68bef17dc34946b38d961aca2fac5f50d61399633d86c30c61398e32986e90c31398632986e90de5397e0b581949cbb10d421d84f69cb7122c2bd4e59825e04c411f4e578ce2185e378861680e301c408946518de2194272ac2ad055e0eea729c1a703791b361bb831b0671191607483d101f113fe375863489fb13f421984fe8bf717ec32245ed8bda1b3421346418dc21902728c06b002d393e37c86209c9b1bfc313c6cb0c4d1bde37c86f69c970854724c2550529187612e81808bf317e430e410381da040a173c2e705fd) (q (ReplayFast.packedGroup 6 0x55c6fe801d1d6a3c961808e349e470adc75483c7063635d6179868f0d710a1e64d8287006e3c846ff4287850e3c94680428799360a1c00f82d11c410a1e7088e45008a0aac64d804d0bfa180427f864b0d362fec6ff812d004e0a1c00b8bf780d63592143c0991c8a38445fd8dff025a011424382ab004e2fdc73d8017035e05640fb828700cd2fee23d8d7497ef009c7088e451c6a14545fd8bf7030606840d1817305163c8c6f0828d1c323cf40c78f329e7b03fc01380450556396400b806d010208fc0c581fd042d3c8e71a805f05d60c5c6f0840b1e453cde0dc8f369e77013464d4f3988b63aa279bc45902713cd633e860500993cce6ff847b02853cc606f8de09e5f03746f04f2d87ae39a2795c04d1d7a050a794c47906023ad2793c0d11bc13c9664d80d91e470b4c71f4f21993605641698e1901c638fa78fc527093137de6fb82c29e3b1a9435d4f059e0a38fa78dc67d0be604e278cc32f056d3c460db8e189ccb116c09b8e65056d3c3e2938e349e13168c70c43e387c6040a783c5a71c7d37ee01282b702720ca46fd4f058b3a391a781c481007e061c18086de9e0306442478e7a9dfb0a140fb4543864a150c0394e9189263a4225ac23f02fb05f425a81709df709f414b4ef982de111277bc34505793bd621984da8dc7122c3714ef385de3a8a775c1cb068d3b862468e729d9b0f5417f4085810a01ca759c457056d107e0a2841f05893a7e12c81029d2b06ac0394df9890a191a340c68105892c8e34d86788df32c8459183ba8de31ba422680230da6399c15b46eb88ee050a34fc69f0dad1ba622684988dcb107c0a946df8dbe3ada371ce5d0af11b862418e7c8dbf1a1c31e81428d97075c05b46c3807e3c6223fc47f1d65151624985448d8311dc6fc46bf88921baa0f1c03f03c51af61518ef28c1300fc30446a9824e3a5205dc0dd017519ce2d98e9e81f303a407c410781d6041a086c0eb021916ee2d585ba826b049c09a4139824e04e207dc0e901f503f607480fc81eb03a407a40f781d203da159c2a10565043e075810e821703ac085410981d60422162c2a30589050e09481428b9716b42e542c185460b02163c2a3058d18a633986288c3f19cc30f46138ce6184a333c6cb0ccd19b636586a88c231b2c30846058cda1812342c6c30d091a3e370868e8a731ba429c46538dd2194a332c6f10cc9182e378860a8d171bc434546b78df21ada303c6f90c0d196637c86588c571b7c315469b8dca1a6a29cc6e30a710e7e360839e8d771aec1cf46b98d7a0e7a35bc6b7073d199e35f839e8ccb1ae41cf421f8cca087a331c667043d182e331821e809f182c02746078c0e013a762c3891dd5054e01f8152850f04b41434eb982563b8218fc5b5063d3ade01f8ec4896f0ab425b429f8b660a7a74cc3f91d310bee15482fa80e703c40394171825e05c2174c2ad05d105060958140857b0aa415e45c38b66170a2e0c5b30b8116fe2d985be836704c40d94327855e0c9a2e3c5b30b8d3ab6119822d03e939c60a380b68cd30e7c10f86690d7d37ce0118df29caf12c426d46698d9619a26fdc1b5012518f6336863c83cf079c11f4df98252061c2878eb69bef3c2424c4df58d8e1a8e37886a29be70a842268ef69be3395c149435385460d4a6f7c49303da3a126f5c0491ce137a60258e70856f0a8415b47018a1612620a2c12902891096023812d03e21c02001c4250b42000a1a9c353058935d60948f008d630e7c35886e90d7510962128df11aea000c1b48f109aeb10946ba8dfb1bcf124468dc0451ce5316e22684710a1e1262212c4251be11bb600d804c884b316c2128de71a3637a46f58003092e01ac16d8341005e024c0e58df90dda161c6fd46ed83de1bb26f4c5a30005379e77a8c5a9aeb163400146d98c0a1b6424c4cc98db21812375c51b09311b7637286dc8ae315c40d0457f825215fa330c6f90cc2087a001c00300821baa376c36d0af91bae62d8ef51a35191e29d85788c6b1174258852b09bd18260ec81528007000c62d460387fe10522bfc143034615c63238634838b072c1a18564838307140e0823e895f04a437544ad886e10e400b41e38546078c7798153083f3c3c34240039be6107c001435180720d42210c53f047d107e20d86ed083e10842568de7006e182430186c30c7615c40a144ad9d7212bc20fc41b1bde00e46648def083e3c0c01c86ed1e3e01342568de70afe37a2256cdfb02b216446f5441f9bde1bb420f84ad1bce00e46f4857f1e0e01322bfc4210836180c361863b0286060c0c38df709f314ac27c44ad9df23ae220fc039083e106c78f804d0c0a180c33686c30d0e18ec162834f095a379c78c853b1bf2115c78e44ad9d723c9c29d84ad0afd332624484851bce37ec7818f1f1d651bb66fa84531e091b3e1d58414884f1bb43678426884b33240688d74800737cc21280028ae315c40c184871bd2061c27c8df69bdb04a401b86eb88fe3b3233bc2a1003e0ada2b8c52b1dfa37da29bc52b090613ea15ac52b1cf9000e6f982b5000513b60b984de856b37bc22e82b51bd605646f384ed0032007c00d8f1f1bda33246f882a905fa0af41a28f1a89db120409480390ae2050c0c182a3009a3ad42ff86050bfa1bb433686eb0d9e1a1c7568dfb090a3c6421d8537084e13b46fb852b09f5) (ReplayFast.packedGroup 6 0x274084467387ba09843394f57878a1ae27a8c0271e1102b605380ad002d0b2626883e1063a0e2c15c82c9068e0b9c2ac4f4f863a0e2c1a44f4b839a3c927a4c2a9055a0bfa7a1c3c11c493cee26784c908893cc62aa855b088902be1428401015e044a797c43508521592757c3e504ca040c01382bd1da6133c2e342d785be0b642438e728593126c16482d68aa30f242a885bb1d5e1b32784c3e51e113c9e1f282650b8538fe1f28e3e9e4b11ac0a04f2187b21052788c46102813c3e2b58e209e1309940814e4d864601ca182c25b1cd10bb61fd827b0ae639320c4c18905da0c12782c5c31cd2118c7a184de9da309542fd4e4d8146172c726810e8c87190c0c4421f8cba087a321c6270c8539860ff829c9cbb09647684e49828e0652336c21505390e760de864f0cae1984336839d0671391e1c083389c8713141e685ba9c7f09947344e3580ea0cda712c2e105e5388618d837706bd38661fe84149c23095c14d4dff84260a52630c26318c137f602980169bf704ec0e74d6587ae170a690c65d0c4934061ec81028d57187c3554c9b84ae17ea630c3d71857134c7344bf984fa0a6a303c5ad0ae6069c3034bf784b617ea5fac48b0af11b9e2b685ca8d7301dc07c46b39cc206f234ac08b020519ae14385ca8cd3173451146678cce1bfa319c6a50669181e33585ca8bf709fc14d45a98b9a28922a4c3d91d3d14e604f81e4895317344d24427834e1982196c07f01f90bb62fd869485cb1a3c30d42878d661bfa0f0c27d03bf083c72441bf9cc606fa0dbc185036e00fc01e8c2a836f0614630803b1861061601a803700723482080c027012a03b408083ba82530104728404f8c663cc402740a18902050a027ce111936388400f82a10c66129c5fb828709062fd45fc832d1c4a06dc02180411bfe359409484810b5217fc2fe8e671d0e13fc753860902a6050c75b82c51c3202840ef8183030a0d540ad85f109f637f417284a908b6109c15b81390a9214e402741b79c420cb47128c9b003e18cc2538bf7050e2fd45fc86b91bfa116c0db8d650b5217fc2fe8e671d0e13fc7538ea9056e04dc09c83c7049205d471a82ed0c0e37fc24081531d6e0b140f081a707e20c6c3344607832213f22d4cbf71e7506de64d8bf71c42007c1968e25050e06dc7a5834f1bfe120433f82c4836f1ae46fe8e21065a0b6422d832d1c4a326c00f8bf70c6601342ff85fd1d0e13fc09b813902ea06dc05c81d70b52054c0138dff1a02056478845a99936007c5fb804d0bfe3a1c7338dfb1e4d06de3198e351936007c22d8e671d520bb4743813906ea049c1508bf7092e2fd4034806b0be2340430381b71d661b9c2d446b9993618cc0ad86b8865b326c00f863317ee0b4c79d85ff1cce3a1c1968dfd02b63d2470c432d9936007c71f832d1c8e18cc25384a5050e116c09c82b7036a0ca472e856497ef18cc64d8037007237fc7908e248c670a1c64d8e431e9e37f43198033006a00dc01c8d651bfe38940aa848f17ee3862319cf051c4a18cc6808287091a011464d8e731e5e18cc6808c9b01b238fa319ce431e123d3c6fe802d1c86326c0aa81c71bfe384423b86330da21b5436b84ff0c9607ec0a281d7042e0a2c2928f3b003e3c92319ce431e9e37f40aa8dff08ee38447828e251e1e390c7a78dfd19361ba424c8e2108960b3c7238e3f068a18cc03580cf1ac93c967108eb902e606920d9c06d03653c1664d8f510032007c00d8e211a023d3c6fe846d1c863c9478281c71ead3c161a08f049e4b3d3c6fe846d1c8638642cf8f251c8d3d5e6f0805d828201740484f519c8611d479d85fd09fe3a9c7a882c49e03010c7804f55868618ca7a9c04100cd3d461a78f4f1bfa326c7a88f531aca3d540aa86b89eab37fc0a981d71d163c9a7a9cc9b019a027c70c815302aa37fa7a8c043008237fc6b2809f02a53d3e64d8f4f1c4a00e47218e111e1e1c027a7c133050e12340228e7302ca058478081911e9607a40338f4d8802044a7a5cf01032202bc0334f49808a0a1c2468e731936038c0668e3f06d63592331c477006e1bac0a281a70c8309c40c486410cc53d1e23b844f1e3d3d1610181e49e630b5471f8f3119353cbe1b580c11ac93ace1998eb2883f0d3c0eb841e8d733cbc70c45f7860a17dc35c4f43887615927a0c36b1ce53cfe31d81fb009937ee22d8dfa9e7b14fc0d94f07803e01340fd86d71c8b14943744de188da00c415e4bf79ce60dac783470188ea007436cc44f06cd05c60b8823e897312e40b8442b887610ac2b243678db201321b2c36706ca0eea189c2eb1d510a1e1438e431e7a37f42278e4508e20c4c5fb81fb0dae1c02189c3131c4a326c01a80371aca37fc6f080df1c7e0dac6f54bf797ee3cea79ecf3d1e4f34047938c9a9e7b00a40958bf7062638941558e45050e390c2388c9b008a005c0358d65006a01340fd86d71c6a143437484991c42112c7998e4697ef0c4c7128c9b003e388400e8dfd003634040228de11d12031c5fb4f3388da3c961a281cd057a016c0a043139c8a0a1c721847119360afc01c8f2505863ad43418019003a007c00d869b1bfa3884680846d1c6a14346fb831308960bac16e8e4706860af2782c3451e0937de238850d060237da143ce45050e38947088f331bfe3c0c71a4f339c8a0a1c71284791936))) (q (ReplayFast.packedGroup 6 0xd452d8aa1163a3dcc5564a5b8b622b2252cc0ef163e2abc2278ba308e212643698e871d4203045ba8b1d15a51be62d780271556034457646638b5e009c00284f1083a198c0268037006a2aa45658f7301b22cfa331c5af0052009c015800909e210740fd86d70df2296401b866294b307ec36b85ff1cce0aac5498b31166e2e7c55485270962123475986e9169611cc2318b4f0a761112331c44f0bfe3a1c09c86a9049207ec36b85fd09fe039c7a38f910dd6296c28681690cc51be658f8b1b163211342938477093116be278841d05562a4c0788b0b0b5e0bac17e86f914b201342ff8e671d462c7c0958045002d29660788033006e005c0958b188df310741558b0b026605822d7c41d05562c2c54980ed00be05fc0b044f1883a0aac54980ed0032007c00e801b161613c423282fd057a017c167817f164e2e1455344f1963e2abc233817f0282071c0b1441d952610742588a5f0b5e006400f801d003613c4076805f02fe2c7c5538465057a0d0416e45ed9e963e522d7c6f90bda2a4c0768bad007201342ff8e671d0e296402f817302fe1aa42d78f9694b30bac7518f4a8df317b437c85ff009a00e401b803516722b5c7808afb03d603745bc46f99d0e0b6c54983b901da0ebc1d383b508ca0bf415e805f05ba0cfc0b9817f0d521be4597803908ea112c0268cc91e3d17b654984b100a601540148027005603bc2f685ff009a00e401b803515662ce456b80d7163a2de22f6ca931d0e17b45578f79163e140c227813909be06ec2318ba68bdb3a1c733844d056e16bc5598b210b6301f409c45af889a0a84073803908ea013475a85fd03f63a9c36b82c51f3616bc2d88a59024e17b252fca9301da2d6401c84750db201342ff81fb1cce3a1c36b8a5f1bee017c7b884990a062d1a6fbc2eb05fa3a8c5aa4a5f952605cc0bf86a916351b660768eba883b03c407680ef083a04b47a48df714be2ee4238850f0db2316c22686d30dae399c0fd82b7009a0ca4019803515ae02cc0f58b7901ae3c5455946d9952603c45c882a90056005c5f280330db1297e54980e701da00e423a8eb5009a17fc2fe81fb1cce3a1c75386d7058a3e6452f8f9d1f362e8c7c282fd0d523e7e0b9805e9f370fc423a844d1e3e3e6c7544f9d94be0fc423a80e7005600a45d18b2d089a3ce478f8f9b85c23c8a7ccca930a1e0c0462d87011f2e00ac0148f789f2f3d2c0768f9580be05fc0014f4b85fa2e526fbc12d152603c40008019003e007400d8f850a1e2f94021801705523de4557817f1e962e9c2258df717292f961dc80ed075e0e9c1da86f917ca2e427c2c0ed17462f945964f49883a2d645b4847517ad3aee00c8eba97af2d640968043178e03c400c801f002e0aa45aa441d952603b45eb8477083a2d645b486dd0e723ad475dc01f003a2d5458d8be585fa05fc02f46dd806e001400c8f2a883b2f5c20e8639800a2ad220ec41d17722a4c0768bcb0a4e1c04596817f00be13c617e82da883b11dc01b8a9301da061c2878bfb0d8215c431c863b083a11340b986dd03f613c4026801900be0bf47c28b9497af2a4c5988b39169200e428787011632119c0bf802902c605040e48b4b167a112c6fb4bc78e723ad25dbcacf0d7a2dc25cfcb431692316c59b4b85868a16745974b658bae28ea5a3c227074e138426f84630b852a4e5498bc696570cfc2b24b0b81e204b4025801695bb009c02f4abd88b6009475d813695272d9456e83b9047203c411380ed074e06045cf8a93170a011455e805f002e0bfc0968b47006e2b74595801d009a0b440fd8be50dae3d1a55eca931616009c0688abc970b2b7411c822703022a4c5cf80f1176e2f5c5a3812d0086005c015802705b62af406b815917092f5e11c8add044e06045498b2b003a0ee407683a7007e1204795804d000a17f40fd805f09fe3a9c36b82ff17ae3d1c5f24b9f81da0e9c0058f4900bd2b76078812b00523e545a38add1d12005c5cf82ab176e00fc2408a93003e3caa56ecf9700822b727cbca93018e2c2a7cac043005203c4744812b002e0aac0ab82da9f27027c1624bd781de0b4416a8bb717ae12041a9814315ba060c7a94f9188ee1b627c7c11f022a23027c6c3fb02193d760228f5c9f1700140334f8996463aa27c3c44909311f1e02180668f2b2d745e58bfb16791ce65ae830116b1047639c8795023a1f1a399c1150e653dfe008800f0962001411383a709ba3dfc0a04571830e15c45fd4f619ec204da7c2cb9106022e8a2a8c07d0aa114de25885368e8b1c8408a87449f030a3439b8715822a1c5255ac239045e3e02556cab501c62ab27c1c0371e7e2fea7c0c1951eb900b60168f4a9eff3cc42e14351807219fc1a84f7d867e165c54c4bdb97b6316c5cb44ed85d613b27bdc1eb02c93de65c88701163d3dde21d84e28e0300e43804def86d237ba7bac4b11d7d3bae07880ed074e0ed40478eeb01193dce07880ef06d602d27b8c44d089e2d540188b1a9dbb03c42208edc895b03c42564f6f8866138a7b6c0d915553dae07880ef01693d867b086309ed300e428d844908ea0d9a7b3cf351d513d96077819100cd19267438648963b07ac7784ac981e203bc06b80c1163a2b240f580b29ec733240264f618cf63aa27afc4a70ecd3d7607780669eb7129c16d4f2b81de019c0c18f2a9eb3) (q (ReplayFast.packedGroup 6 0x2d1a0d0c0bd0186067c0258f64833f0b3c53d82d3151e29bc542852714d211dc37486d1008a13fc0cf848d1eba39cc0c1836b028600ec531419f808a2ad2080c03f09f1039e75981bb1e35030e05e80c3151e2a4c16d846500560bf47be82bc8187129c05e82d514f629fc5378a9308ba030c53480e70962120c080815b14ce00940cf862d0cea04742768f38833f120401f84ff1d92050a080c483152612c405e82d514f62a14537845d01e2089c076822f01de29d40cf8101025605fc0148f7f002e299414a8f80833f11740ae812b02fe00a40a084dd03423cc2061c0bd05aa29ec5428a7f14de2a4c22e80ed025a12240ab815914ea067c080853b03462a5428a83010f961114061855f03da132c2668adc81870e2c1a18e9114c2030c53141a38a7612c475f81a194ea29bc113822f052e14a414787a6820329d4533802508b608f41dc80f1044e0ebc11a83b503a22a6479b86310cf60adc7598329020229820cfc159017a2a742c88a74823b009422d813681cf29fc5428a951e0629a205ec0bd06a217b40d180f1044e03bc08e8bad01ce04b40ab8b210c722ee428a819f17220c4c019801700ce056457d8ecb16f20a3425387a6833f04b407882a90839039e1a880bd023a2eb42f68a930346117411380ed045e2ce401b80e7025604cc0bf8be502b6017c00f8b7905d601342ff85fd1cce13fc7548bfb095e115c5dc8bc1177a12c429584830a7614a41478445052e1e9a073c11d017a2ce401b83511526068c590801d009a17f427f80e6823b0d442f681a305562c2c168804508fa047457a82d301be2e5a08ec2ab161603c400b812b060603b41d783a701de007c02685ff0c02399c3258f2b1eba0b4c20d818308263aa4175805f02e62af40cf81a100062ba4145830b02390c0e1818b3688fb00dc57582d301be2cfa181c0ed16320c0c36f8abc86072c6459b82c1803a3cd479c40e797f616bc5dc40bd834602f400e801f01ce2c7c16a8b2701be2ba2073ca93034617b405e801f01da05fc0ad805f05fa2dd406e8af4817b18e41a885ed034611f40ab812d007203c407780431dba005c03382a9009a17f475380e7095a3ad41608479069e02f2073c039009a17f475385ff1cce039c5e58a5d172a000c23c8f3908b63ad416282e106063c8a256c039009a17f475380f1025a005c1548edd057e03b41808b0f05b202f41c5808f01a22b0205ec0f101de12b460186bd15c2051c05e44ad891215e223ec039095a2ad4020804d1d6a17f427f847d0f2a0c040638ae08c73068c241863889f7004476344ad88f212045a4447d961e2fec57543518bda198c5ac81a306a20b545aa801f08fa121436c84ac88fb068c1a882d516aa007c3318b5908fa13ec0218b3109021b7400780111526117411383a7096214ac22280970a76136c26e8b6d05d605cc0bf84571ec22c6a27dc1a306a211f416a8b55003e17b43318b5900723b7402685fd09fe3a9c3618b310cc62d647b28b6908f22f5a23ec1a306a20b545aa801f0cc62d645b8847d09f61b765e38b6889f7198c5ac803915260d440d182d516aa007c36c86dd096214ac0c884fa8dbb2dc423e80f101de2cc40f18acf1ed60d3c16280b30d0e075c31e81528db300e402685fd1d4e01045db43518cc62d7c16c82a9152617b43318b590072068c22e80ed0db20bf402f817302fe2c6c02683510bfe17f45b88e871d4e121409b841b08b20d4c75a82c516da2b3c39c834f0a762da474784b11d7e0572331c1a30cc61b7402486f88dbb0aac2f68b0b034603c400b82d105a61b7237cc0cf159d1b7e1758f9e8dbb04ac0ae8b5f1dd63db2331c2d316bd0ad624382b48bdb068c2f680050052009c01580ef00ce014c02a84a71526117426f84e10876051c0ac8227046a073c0788227074e03bc2e185651e9e02f47528aa501ae2bba31cc2b5152517b654981a30c7216be29586e089f3120436f44f1830613e20f6c45d044e08d429d85650af608440e741a3834616bc5a185ed176607b424086dc83db068c2d78b43006e07b45cd801f152613c40268b290bfe119c0bf81411cce058c0e381c915723acc5f545ed808a0aac0d180f10bda2ca40958029002d17b62d781a3168600dc0f68b9b003e01342ff8e871cce116c27882b70272009c03e8ab88b5f068c07785af05562c2c0138ab901ae17b45c08035163a2b622f6c1a303da2e6c2d782ab161600a4594845b004e2ae400f8a93009a2af42ff81731cce3a1c75482b71d6604e4175832917d606d423185650876137c0258f650a6516be0f682da89e307b45cd831388b6007c076804d157a17fc0b98e670626017a0f6ca9301e203b4154846500560bf415e805f02e605fc59481ed168604b420ec043002d07b600e8037009a17fc2fe8e8709fe04dc20d845902862fac0c1833f1eba0b720d1ca9301da068c0f68019003e00742f641ed834610740f6804509e20aac585802b172907b620e804503da068c278cb3d006e11dc79541ed883a0aac58580270052113452d804b03463d945ae8c5b1795068e20e84f10b5e001401580270052198c37c85271eca29642268a5b18b61ba45968ac108e6035c6018b8903da3b540c18a5f0cf219f432585f3034604e41458e8294bf316c7598df317fa37bc5ed4a5b800a03bc36986d71cce3a1c0fd82b7009a) (ReplayFast.packedGroup 6 0xfbc1f488f09c8f09b41894e43892a111235cc2fd0d7137fe037808e864304ac6ff431f87ca171a042c321010906b60d6831e9633134c58c4e038fda040a23dc18708f537fe09781808aff118c77f84e288f711ec2bf4a9d84c22a726fbc09f0ade356a425c56d10950c9e0d583269be710b47bb4327846e06b41934df180aa005a042c1ab010937be218843f09c5155e2148f6e863f155c18f48138236048c09088128d73119435c46218c42042a690c25f01da1bc672c86f1047d300e21a84290abd2b861e183c1077e28523f8cae10fe1041e13b810697fb0fd4051810e97d71104217856497cb09bc13688f697b704544494bd787ba15642e14b2d8a9e2cb25e5c37f013a2bac1894bc791ee045444141079c9e041a5e0c1a7174523ae12c8dfe8e7323ac39c465d84e619725dec46b0ac12ee6105820d12f52ede03c8992932f264c1bc89968deb09cc37a415182a207e2196c24b07960cb25d9c0e901d6206a056c40101590c0e1f9831b060627a2577c27515dd21ce03b887297373b6447946b38d662e6a2a0c4910a812eb65d68a5c8cbb189432e8a5e975b189432e856d14bd2e9e139827b13a12e8e0b482490c152e7e12c8ed894bf069c1008a5e973709342dd4b97886a3c2a5cacf091ea2024a5c8c5e70df12dd6131823e8a17142c6cc4b2d84962dd459c442784e2109a3cac37f0f29159e42e8b2d00ee342465b8ef10acd2e260d881f4970b051c5c0c2831cbd28be1f983f7145d0a36131828c95df0fcc5774b79815e27e2439c07d10e52dd603f82b496e3095c5fc4b6d835e07da5b4c4d10b7d2d7e134826f13a12d7604e80e496b317644e84b558a7615ea5a7c97b0bb226825a5c07f1693153c0de4b47890e11125a1c53b1e5e15ea59fc99d0baa2682574c5cd134112e65748618831b063425c4b3d84260a72308c6110cad2ce612583cb00fe03e2340c2730d011bd605183f503ca348408542b59cc606f2129c3d104a61bd415a429984c22a8414c4b378ada15bc5254b3194ba2cbe59283a6965b231c04d89aa965309845204b27894e0592590c5d90ff92c7e635852318d92c76002808e96370fec13d810a963309842ae83dd0b8d2c3e13d8f8c9617081c58541df8506077a585c20d135523ae04f809b11d52bee1c5831d057239da57ac46709b92bbe2b985ca8c9b16dc3264add83163b7a055c0ab014a005a343cadd0b9a1a1a29cc56f0a712bb6103856f1c291f2e2ae87ca95d71894574c36f01c92b860e7846b03a52b7650185d914a9190e0b4864295b3175447b4ad78baa24ba569c0751e1129a61fa837914d12b3e37f85ca95973a6451c4ac987c213442e34ac1894e058a55cc5d911052a3e52d8a8e956b176447b4ab38bb224ba557c5d912cd2aae1e58aaa955b0bbc20e4aab80f20e1419e4aa984e209e44e8464389d6190a43fc5d510fd2a9e2b7831b06ee028c1af46f58c3e1bd252dc5d914b52a962b7831b065f0fd41974a9387962a4a550cf0903963c9a54ec3e51e12072c2e34a99893614ba54ac3cb048e2a4e03c80f8951f2804546c5d5140929fe03c86cc94f710dc21e84f694eb09742ad84d70b8129be269852c8c8b094c3224a6986360cba533c1a903e51bd637a85ba94cb01040894a63830e378a530c4850af50c9e19383ba8cb3196430a460d8d46183252fc09b03c929761fd8e9a94b3178c52c4a5b8bce294a52cc5e714a12906268829e938b04c437847f18abe074a3f6c081010e005a34ac3db0d291f2e12f8e02815b02b40894795813e039211cc233044a08e436e4741822601c405c4739938a027445b46f98fda1fc422246f18356005a321ce9904ee190a375c2e113d11b7e01582de8dbb396477c823e8db309b413488b68d87129c29a46bd8276058235cc02b05791a5615c82fe86a70f7c1a946878bc628121dcc25f07711a0605183f50215198e09e81648c7b06a477e463984be040a300c16b030117b627984f508890176013805c8b3311dc7c34551877e391a27cc4751e3d030e22c80c289db09342a844d986123d0a265c1211ead12b61fa8f588913092c35c447d804e3cca011c0231e310e9e12783a6856b094c15a441d804a3ce2050c03f0141102e0118eb284a3094472143b987be1a52117c36d1d210746233822e8387070c0e841a188d206821dac25b1e590ebe0188eb8874f0f3c07d4371879e37c407d43538112040a1a8c1471dbd0d2617f83b1069a01d407a432f9d2e042a189c3f5013a042a181c2e1078e0e7a15ac3d101f50a3626c829e845f00a40bf8140844f118c7ba41ed88ea007c226838506fe1a0415b41d180da3cf20d1c0370dd506860178ef6833f009422d82b681cf12c424684f6818706ec09c40bd817a039c0228a7f01862a340208a63008629a424083af076a0dc40198a6f150a3c0c1a981e3152a1a1c54e863d0916054c0eb8e850b322a62073c0c3017a2a3454983af074e2a1453284130816067c16c82df055603bc546840b01e203b425380e714f62a3453783a7076a009c15a8a6106922a5419785151481067e07880ed01de0aa401580e7802e1c7408a874081872a4c05e80c3059e29ec1698a8f089a0aac0cf8b0b0032009c530802914ce039c54c8463009604b45378a850a4e03c46fe805503422a542388c5b0de21b4c1948e87027206d42b2843b0a66)))) (q (q (ReplayFast.packedGroup 6 0x7b406b80cd156e2a8c1178595158908f62da85b3177908de2cb8ba901c6035c0668b9915622b541a18e7e83b707340e841d98b6a068e24985788063076401881a3095e165c5a641a3834600c40ed85971535076e25781d8834707642578031034613fc36881d9046e0dc416384770b6e16cc77f84990a06076c2c3841f17e5076e01881a309fe1b440ed84770932140c01b81d9046e0dc436082c70c761a14761834f047a11842be848b0422074478a44618b6e16cc027841f82fe2bd211ec5b709ee107c602423780620764257857103b200c40d1863b09fe1b440ed84af0d0a3b0c1a782c7006208dc01881d904221d9c2be844b0b0e13e45e84237846e13e422581d117e508de0e88bc883b7068c27f86d10c6e399c018847703b216d42d981db0dd2118478c846d055216dc1db823d075a0e94095823708962efc5ef85410b26301a374c4af0dd22d5c5b0858116dd1ba677f84770eda007c15b86e918b60b1c1c2850317ba2ec40738bd88edb2ea42ce8b988b33113433b41db834613fc368803108ee076409584af03b60aa42368f19046e112c1678bbe846f08dc24c852716b508de2db83b7047a0eb41d28baf179e150475841db83b212bc0d184ff0da200c423b81db0dd214942b841db8b2e2ea20d1c1d90b6a16cc23081d9006208dc1b885990dae07ec0ed803703b200c411b83710dae07ec3688ea717f611dc0a281d70346060c5d2876d1dda2b54020879117263b0c1a78e8b009a006c55847918b6e2dfa3b6cba50b6e3c6c5d545999dfe00dc5fd8477028a075c0d181830932140c3b685870f22007c0d1819b1d9217fc73385990ced1e462da8bab1cb62e923b6c4fd17fd16662d9854f0a9617545058215134d15c62cb8b6e895f16d42d98460846f00c40ec823706e316d42d9859708c22dba11bc037006211dc0ec8bfb046e2f3429383710392071c5ff8ac30896006c246c49919923b221b8c03717f611b41548477028a16dc1db823d075a0e940958371180a15045dd81d117e216643688ea71d86027c571804109190dc601b8bfb0b6a16cc2c38370891b00dc0e88bf11d12166403586d7158607ec376423780623c640d1818308ee00dc0a281d9091612342578571046e0b1c2c3876703a216d42d98bbd17e51d9e23685b70b66072409d8bf305fa138a11bc03103b211dc01b81451e32122c24681a3030612bc2b886d11d4e08da2b8c03703ae2f44293804d00362b140e381d1009e16643688ea71d860d3c04f8ae700823a2a257c4770b6a16cc2fe81fb1d4e1b5c76184fd0a0612642b7844b08c2301a246cf19091612342da85b31786161c5df846183922ef21b8cbbd17fd0b1e28d8598846f15bc76141db803e3b22018c1d902b62a445a2803716c62f140188be917f6145431d857103f605cc026801f00362e7455d81c7075d00c60ec815b15222d140188045091a39cc78c82df06d62b6c0638b088063056c5da80311e32107c0ed8bee8063056c5da8a91025610dc2458bef03c62b6c0ed803106e2010400d8e511575076e5da8a91173a007c1b841d982c6127c095846115a2076c3c881d90b6e16d478c8445046e2e4c00f85b5058e15e41b680e317610b1e59d803717863cfc6f64237846e164411d823116e62d442538a7b032a30140c38f050eda139c3b342378b6a15e42bd834f06da075c11b80e3168108de3728ec283b71e343c8812b152211845688a81166629ac240803f14e608ec1188237093a121424181f5153e065454b84af03b6061c31d894303ba251c342834f09ce0b1a599cad1150229ac2c88a9f083f120401f85b50af2107c2bd4ad18b6e16d41558b46959b167c5e74a6188da16d42d98782927f16cc2c38b6b171a0cfc601479182c61e445bd812b08c2127c5a98b350b6e08ec2da8231088a24fc0ca8b8b030e3c143b684e71ebd24fe2538a7a8f2316dc2da812b05561e345c18461168d1e3624b81628f070cfc2af41d982c6127c0ec41dd927e15ac4a341d9825608dc11881f302c6118453085b70b6a11140b182ab046e08c40f98229094e2b4414b81d916662b345a8828f03ba1e0a0ecc3ad07660aac1b981d903b61e163c8856b0f0907665b98ae717a20764294878c95a32cd45688b7b03c62e3a530c5b514c13cb65bd859f177d3cae4098f239e46046408a885c9e47231c08f881a9e3f16545e14b7f891a14025b5c5950b262dfa5adc50d16b612345b54f1b8916140278cc5b70b6a04ac154846d08893c565f88c5b17411afe35f8f0b8b3e2fca782c18702013bfe226844b17513bf617784531f120c5a77cc25b0b853bde0bc81368c9304dc32481a49de3120c2478160959f0fec13c8e9909de189c5674eeb80f212e45494edf87fe0a040894edd81363a6c1008aea9dab007c22982b69d9700740264ec9806e0132761c4811d853b1e63c80cb185d3aee49184c514252c760068b1c9d7303dc34984109d6b096c2e04df5877e0fa43668df5082102b614080ac9d671914592810a9d4b122459283129d47096c5204ea184f6043a74bc56b06c52a9e1fa8aa683db00e40f64e478232391a5fec27317f928be1f68a2e818700840614e9184ae3b62265c24b09953a3e00e80028c0f0f5c782447f84ea181a1b8c03f08fd0aee1278370810b0aec04280169d0b046c090870681f7093c07d4e7787da) (q (ReplayFast.packedGroup 6 0xc4a233c5e508cd079e2a081e70462119c199454184621a4a0f3c1e704620ccc751856888cf175c40341e783d208c419986c1087a10bc26f8eb5060a0f743368bea8317062c0f34231802208c464d8e9100cd08c611883d7085e1ba41ea843d09c614c423942af97ee019a118c231055a0aba211c27d1cd90abe5fb801100cd08c620a83fd0dd211cc3018231087a10dc21780150022002c2208067193617ec29884e30482095404682af0ac215e42a0858308ce0f2c07e86151c9e1c342a284231a091c363a787eb022a12b22a2c5cd0a89160e386872e8a83160c38c807d0a81160e03c84678fb617343ef423183d2016402b843d085e137c1da846701da10dc2208e6f046209f472a83fd0b061afc0274493850a044a0ecc49303b10abe21784410ac20aba38ac22905351c362e687288e0f1ac471046f98c2a1bd67278b0e8dd307a453d46db84aa3b62263c383098d1b262f485d70f6515a62eb85e11019108e2b4842288cf119c400875f09861f02360c5e50bc220022c3cf2706863c22246c48d0b0e1c1a257c4af06651afe3c2856d0ade1faa14ac25905291a4e2f28332895f17a42574679878a0d32322c24b1dd5180618484d908221a3c364434d82420d322f7c4d11c7d171603e8edc869b104434984ca855f0aa415783db0699164e13b8ea48ae315b4027433396421e8c19987210b2607a42b845a78796153c366459f84c6134c2e0459984c630aa2c5cb390d560ce22b8ce3f087a10bc02c805709bd157e1858e24866711042178437087a0ccc37c85d50ff90cce33680f3002a002c046829d0cda1ddc109878b034e0cca219c3dd072f134c1824333853a07fc336877704960ccc1cb857103790e5e32986f30cae17e41cb866d0eee03cc19985710abe10cc32284890fee0ef4182455f872e19b43bb824b0976134c3fb83d10b750e5e14e81ff0abe1d943368777049603cc0748333002a002c3ac8169042602343c581a704e215c40de864f0cae19842fc839701f915c615482af0a8e15342a787f70b321f4a2afc7fd17ee17343fb43e389a61802199c07506661c842b880770eee167c2c9433380ea10f421784410552171433c87d300fa1ddc12f83e30f76169c1f280570b16138c64183330abe32622d3c0750cf21f4c03e85a68b8b01d4217844105520abc2e287d307be17bc1a6467980ea0abc15483df069a10bc22085ef877219e22e2c2ab05520b6c03e8777065217bc2e282150f4610f421b842f0882129c5c845c581ae034415485c51b4517be1948075085e11042f746799e1215822c9c5930fed083e1078efa8bdf3c242af45c581a21f4c1998dae8b4f18e43bb459f85520abc2ae859987ba0d322cac1a7040615bc37a45938b9a1ff22b4c54b0ad1162e3fb84c50eb1161e246811f0e6d10ce2198121023e3a443d1457180f21f4a2b4c54d0ee115162b587e68a83096412a870c898f048403c8eb8895f17943d344938bb2178c406448d82321c52223c2ab05520b62156c3d70b660ab4157844688e712342398800891b1754239880c888f03bc22344738bbe1734403446788ce1ef4262875a88cf12fc260875288c308b4736444787fe0eea219ce850e89108e3ed854f0ef9107e03c8cbe84bb06a412e8dfa83d30aac1548f5a83cf07a40f3440b885210cc26f43b7889e12621d9c2590bf50eb622a8ef686e3113c27c436d87ae3be21b4c49b0a690d1e1d683a508290b1e52b85d714a108f62f085c483db07b4754422f88ee149c24641ed8bde3b220ecc7ad0b9a1eca09fc31b1e3a1b32018c1ed006204fc5d74031825600c411e846b027e05540ab8bc5159a2df209fc1ed006205540ab812b027e11ac11e8b7b176a07645c98f1909263c7a0ecc12b006204fc235823d02ae0ac416d413f845e00c40aa81570256076409f82c7092a08f478c8447068e0da428c84990da6399c11b8b77019a2b521b4cb9d15b6007c17780351ecd0d1e02584951e820b7a163c22f03da00c40aa834716f508de00f8ef2827f07b40188155025608dc09f846d058d0d1e06e8afe827f08dc0ec822f006205541a38467027e04f45c38ba116ce2fcc35f86d31cce166420580cd06522afc7038ade868f08dc0f6803102aa04ac163cf2d047b16dc2da82ab1c8508de0f6803102ae16dc2da812b176a2f9c15584950479076611781ed006205540ab85b70b6a04ac2378f1903b208dc5da8be7055608f62338444846f00c40ab815503da08bc2378f19025607642db85b5046e119c11e42379e162e1a0ecc1d90a4214645b141d988de16dc2da823703b2198c11ec44505560b6a11bcb77173a167c5d441d9876e0e9425d82ff08de106c211801f05de3aa433c86db098e08f42398237177e2e3460381d90b4e0da45ef42378a96153411b423d97062ed402580e3019a2f547a08ada846f0e941d9898b130615a41a3838b03b22fbc2cf8b8e83db07b4117c03102ae2a440aa85a314ed07b6018815702aa07b45c182bf0b6a0eb41d9822f17da162c5f781d90a8a0db40668ada845f00c40ab8155170616d42d98bbd039a035c55d41ed806207b478c8493045e167c2d3859517c62984603422f806207b478c849302aa24fc5c741ed88ea00e4018815503da2d4c7838b7683db165c018823703da08bc5ef80cd15ca1654603836d03b108be018823d039a) (ReplayFast.packedGroup 6 0x8bc6e7476b86663af43a943678a1e11c40968f2906ce371401a8d170dba331406c8deb06d6375a18fc5a11bad01fe1e5807f067102e6132831e800f001c00280b88ed303c4223475d87e63a5a051c273014503de1e580f68b4f01fc2d346438332190a3a9c03717f51b263be86c88e83047c54a46bf87f63a8211cc22d04710be63a9884e815b0be405643db94ca1d021a4c3db0691181e12d860688ff0fcc23f432784be1afa11ac235064d1d2e1398bac8a73081c29c4733840e1e52394c27d11d508ee1398a5e847308ec11c47118e22003a392c5fb0ed617343b4471184c61d72381c5b316e910fe381843f0bbe1ea2381c43f0f490abe22d81ec81df03bc08f81190e0503be3998710801f1db4392800f0e5203bc2ea874a801f1c94082800f0baa0abc3d7476d8e4a003c3d28bf701de019a3b2c4bb1c7d1d76269832087c7098c1f147518396085a3a3c26116551cc614181fc81df03bc2d9878a8e5317543d747258bb2179c401471d84221db238ac3ff02251c3e2ec85e310111c2e1c684168e130fbc74d46b3832e0a4a051c0a30ec919262eb87ae8b730f845b44561813611ea271c37f0e5111ee1c28eea887f178c3ae408d811a09fc14082ed801e019a14fc4ef05d904c62808530825f15343bf856d0edd02ce2b6878e811b1c54004812f0262023412d877d047e02f425d829f00bd0236046829b053a096412a84310012004c22182131d9e1584145812b016610fc384847b1b3e05e46bd447b825611ec0688c5c88f705e40688c72887f332c66f8c2308aa147c0bc801d0c9102ce007801302561d442dc877b0e4a153c03b87d701661ecc08a87f30e8e3b1405c8ede816732d40bc8cb0811b02f472c847b053a096412a843f086200240098443011a1acc2b0871d0e161e8c10980b30eb2138c67f80d1193102ce387800f002602cc381809b18760344657471d84aa1acc00982590012023423d812d0256058438e843f086204b4097800f0e6213746f7852b07aa065430180668e6301dc21884430ac2002467f87a700bd1c7600481150e621d6402f46b388f60a740ff825904aa090410987ad0ee61e4438e87f30f0e01dc1e881a70d651ece09087a28f5b04842f087248f4f045409087910eb215343a3447b84b20954218812d0012004c221812b02c23b3c2b0847b0e4a1cae2e6872a88f70a2c3d3847b0ef51e9e145847b0b9a1dfa23dc43f086204b40958ee500ee32d46598cc1006e1374295850308f6330a3d1c54d0e491e463b9854d0fe51e2e140878a883f0e0c20f478b84b63962070c0e10246048438840e18e3a047c3cf40bb8176035406f80e1182502ee05d8c7901a6306a05dc0bb01a2338a3c2c7850f16031c0688ca88f171e1460d80bf18691e1606a80df019630223c1c0dd018e34f2394c3f5013a1ca23bec0ed0b66099472c475d8bce1ffa3a8c7510a9a1d72384c75100ee1c223bbc3ef07f60fe451c4771834e3d12243c4871a351db60a38e8c8ecf0a04736476586ee2a923afc5ab079219923acc3ff0d811d4e3a989ad0bb227523a9c7530eb21d6e550829c8eb31d144e6875304b2016402b84170b0e181a3a9c9d30b9a27523a7c25907b21cdc081435394ca0d4a3a2c5d713a91cde36e8ede8de31b3437883128e5f0e141068eea8e530464136872195d6042a38cc2610b85162e1e5807f0b151c3604e8a688de31a9431246e9875e07240b141ed803e07b236ec02702511b261eb83ff04ca040c7a881290225089e11384b10aa6138a20fc121083d1b061ea84148c430fbc310841088d300ac35c82bd08d2171a056c4b305d1002e00580ac810b002c04246bf8016380a349c00b13891a3600586f08bdb002c690458380162f5a2acc00b0fd902ae00580aa895f002c36e4239801608e21a9c00b06a5089e0058226891b002c2f6447380163cea164c00b0591119e0058f308113002c0444447801637f2094c00b025111160058ebe8883002c2ac40978016025a21ec00b0889005e0058016886f161c20b442f885e10dc48084bf120d10de26284c1130d10be4c489090986268a199c0371d95055e0ab8bdb10610ab62da85b308d21e0a155c2ab055a257c2738960855b13bc2758a4c855728d44ab84e9146101c603780710442040a07bc07901ed0aa60058df08463002c028801683d307a46848c45018232da0f4cca3182602fc61741e7800e3bba0ecc5d70bd2278a0e7c53b1711055e08d8121101d0056352868c802319cc1c8400b83ce002c364833280170764118843d085e002c02b80591c7e07a426f400b87ae10dc2208417071a15e400a8011055a02d415582a905b60e3c005808f088e11cc2e18beb08ce1afc0fc81a902ae073a239c437088215e4111822103ee1afc233cc571b62035c662444783ce111c24641d983ce0762118c1e903ce12bc118844783d20ab42394231888e07a40f3843d085e0aac00a80110552119c199838d05b602d40ac81b70462123402b805909be38fc23942318dd20aac154815b046236146c08c411b06362400f8f2884631ba415582310b06312c6248c531e06310a2c1c6e905563b2c2fe84ff0b06370c5fd8d928b07004478b80a084631ba41558d6d1af2000c7818d7283cf079c1188467066515a61ac8d9283cf08c4199856903ce1ba426985308a8b093c549454184f6))) (q (ReplayFast.packedGroup 6 0xd9e1ec841286bf0d7c20b436587920d4a1afc38f071a0dd41b286a306be0fd419e86b50c52391c1b3837107260a843d8836d0a8e0cac55580750a921cb21c9c3f5067a1ad43148e47013a1a8c07582a7054a16b458d8665022a0f1c1ca85d507250e563c980590e250e4e150836d0a8e0cac03a85490e2e3a8c3914371871a0e3c1b286a306be0dd41fa833d0d6a18a404e86bf0fb90d9e1c6838f06ca1a8c1af837507ea0d9c1b887d90b9a1f721b8c0eb054e0a943af83c707961efc02c872686cf0fd419e86b50c52391c35180eb05420a9c18f85ab043a1f643d58313066e045403a85490e4d0d7e1ba82a1054e1f3c1af87e50a960f2419a435f86be0f1c1e587b70e3609941b3879d1482179c3f14365871e0e341ba86af06ca0e4c19e87cf078e0f243db87e506ce1e742ec87e886cf3a8c3f485d50fc50d961c7838d06ca0fe41fa87c486cb1abc1ba80eb054e0a9419e87cf06a61f941af86a10d6e16b43f4435f86ea0a84153833700ea01e4784871a86a70a8415382a50b56152c31986ba867b0a9c151809d06b90cee12a8ec086570cec1ca833c864f1a1c2f486870bc2175c5054321891219643b8431f854a0a9c33242ff8ad60d6a176c3d70b8d0b461ff80ab8156044a038c0ed00e20eea164c05700b2102c71f400980121da2154c0090db9094e0048736846f00241a9423180121d3a117c0090461089e00482a8801700240054085801202120edc009064d05960048582828700242ac40ab801202aa097c009091904b600484728257002416441298012119a044c009011103be004844681c3002409440b38012110204bc009012d0236004843c802f002400b403b807612aa025c4210b85004e2538160801f0ffc790400980120234009800f087d004e02580090026023421b81648027004c5ca812d02562a840ed404b8012012c046c057011900260708009011a095c19084bb0e2210e42218bf9053a0854059857b00461cac0978252801303840b28009009610e42218ee307fa1ebc0a1879a80130024387871100be003c1eb843108863b8c20b84d114820eac2df874705fd03861138711011a03840cf80ee844f089c077808d04ae1c940c182ed044f012c748808c83b7129c0af419f87fe3b8a025c04b0e1e1ea20b2c1650c921e7a0b2c5e90bb21fe2025c70f009505560d3860a8167202421c84430af602cc01141438af215ac011404b8b9a1eba021c3e10b8d00be29984b10a69008e6d0819f1b1a315c0178dbd003e012c36b81fb0086008c16d82df092a089a025c0231bba1494117804f02ca375c0cf8d8d004637740178dbd18b6378c247844d093211d46e2804b004637740178dbd18ae007c0ed804d0bfe2c4c58b8e73015a0d942d185971b6237940aa85bd028635f2117c1651bae067c6c680231bba00bc6de8c5b1bc6123c62b801f089a146c24c84751b8a012c6e782370cfa1814113c04d03b700d4739836b1a2d067e62b8037005e36f400f8f630046377423b802f1c8a36f20b2c023044d05560e481d08287399c743841d033e0474175832902e615fa099c1af1c99017621d84de8047315c0118db10266056c6be402380ba36340178dbd003e2c4458a81331afa008c31b863b1cce1a140718dd701ae03346628d1700d60b4c7aa8dc51bca3b0c75b845707e23aa433b82e1078e0cac383402380ba363401b802f1b7a007c79a81331afa01746c68037005e36f400f81651b8a0b4c6eb85811b9e3794011841b08a6050c0aa804e804700bc6de8ea900460bbc66281db009d059602e8d8d006e00bc6de801f0cfe01746c680a1030618247618eb702ca013c29b8de30ea636820b2c3f1005e36f400f8b11162a114c76a8ea906360f1c17086bb0bea038c1af4155830601746c6853714c63682099c22f00bb01746628c5702b236c409680cd0dba345a02ecc5702b2035c6d8402f98ae00bc6ee82d51bae01746be815b01c636c202ec22f005e377416a8dd701c605646d8402f80ba36346e781331afa00bc0aa804706ce36c2099c31f1b8a3684293870080bb0b440b2813300ba35f40e3833380b60eba02ecdcf00ba07ec36b84770a460eda168c133034237942ce8dd7068237842788d7c80bb01741998d7c80bb0594099846d038e0b4415c805c85a304cc0d08de105a237920b2c78d1b620594017804706cd059624b8164805f04b40aa8db1005e0d9e0668d16805f04cc017806b002d0c7e167831e85a30d042ce8dd6845f13c46c6413382663682113c5a11bb904ce62b82271b1a1dac6ee8cc5003604cc6be8dcf045e112c2248de5009e05fc3744227826635f43b58ddd02aa168c6d841338ed63774662802105a2113c6c68c570266013c23283710da63a1c35480c302e6379417e86b9044e373c1b38de286e337741b882d11b1a37743b68495032212c4280413398ae0b446c68ddd004204cc28d83ad1d0e1b4c1db80c108e2345c6f18f7b1e010dc66e283711b9d1db66f184710a1e0eda3b5ccc505aa375c06c8c5689e33684168cc5709e237741688dbd08b600dc6e7876b03da2af46f182eb05de05cc31a804e89e30b446de845b0edd0b4600e82d11bba113c3b642d189e20b446e244f198ae373c00e8773090200fc7818de30666120c2ff85fd1d0e13fc1d6814309e2013a3b9cddd089e315c3b7c01d0edb) (q (ReplayFast.packedGroup 6 0xf947848f51061a1e8408c874300b2015c20080650eae1d8c2ee87c90216065c3f784ef010601c475784b71c010c36784807504ca16b411883650e8603ac1fd805700b21d5c186831d0eea0ca45fc8788865309ec07585ad0462069c2b6823b0cb62e8c2fd8762861b08c415082a7054a1f4419e83d0801708c43f0800b041a081c10587a10f1207843ba400b8462002c045c5d90f41002e118800b0e860fec07585ad05420a9c152808b0652016478487b9067a1fd402b86b70eae1a2418643299cba022e118800b0e860fec03a83290fa2022c3ba8edd0f120d741a082131b510d76150838b1b6d08de11b83378b9a1fd211bc2311d4608da194c2a1054e0ca41af835d066d0d7e1fd80eb0b5a0a9c15286a10d6e0d7602c833c801708c4200800b00ea17643d0836505021fd402181130fa202641ae860d01c90d7615082a707920cda18fc6b707ee1f22005c23100161e8478481a18ba61fd2005c40105420a8c1408113001600ac6db836b1b65040e11887fb06ba0a5418f85e90bca040c1ef82a110161ec44028f2706ca3a8c3a6811b1d3e161c0d08db6820717a41ae8295063e0a8415382a510161ec43ee8f2706ca0efc2a3874d06be0cd407583ef0d421adc15082a302050d9620082811e120aa4089435f8236029c3a6431d87ca0c742ae808b07160d2a1aec0150fd10c7e2f08370860f0c7c3488306814f1004140811314ca029c11743238646029c0408e94852b08c414a871e868b08c41e183cd0f710cf6118833d0fa20f1c3dc433d877e0f043da410b80c2005a081caf715fa0b3c583401582060a5400a810302160a3e2f4833c8217027414740158206042c14a8015051f2e7c14742f18bae1784405428f8bae1d3200ac01502060a5415182a707d20d74357868b05e20a3a19ec5d70f610a3e150833d1e120a3c79387990b0e0d146db428f85460a9c1f4835d0d6a184c784807501ca3d447938265054217ac104828f072617bc7698d90867b17a41f482a105461eac2d583c306be106a178c1230812103c15082a505e20e52186c4c505e90a562eb872c82170a8c15383e906ba1ad4309862901d60d9408d810b043a106c1de83c107860a5438987170e4e3a8c2f28722852b046c085826705290bfe2f28804852b046c1ca8e9f00ea03940ff829482070054118871f0fa21fec11883f3054e0a8c2e687f50f92040c37e85f505fd040e1f9856b0462040c13782790f422fdc3b142378baa1fba081cf0904ca0f7c11882a10546172c27385871e4e39a43f78553068a04b470d84911c3d010e12c8281046d0056118833d061a11dc38f8743087208c402c87b900861fd41e4801507420e94081877509da13142e987571d221e82081c3291bc20a84153825f00563b4c08186a1066e01d40ea822b046629942f6410387e60a9c15186ad08960d7422b80c708e500561e4823105420a9c15280570eae131427687750c7201d419b801505e9010e1f9832905420a9c15183e504ca119c08180750d72010c2a383b688cf09941f28468887308c423b871f061a10e423a846d08ce0fcc2d682a1054e112c20d86a1066e02fc6db446d869e0ca42364475854229e221cc23108ee1c7c186843908cf0f1c233443987e611d422b82a1054e0a8c06380d108720d7223ac3f30b5a0a84153844b08361a8423a44778bae0c3223ac0c1066d11ce53e82cf151511b6118839088af0a84151835f960a2be41678af2861b0cf43a6830d04621cb43fd8123173e1ec2186c33d0e5a08c4186835f0bc21fea1afc74904621fd45cf85e90f550c3615082a707ca09941b883e9077e0d7c35386a30d1e1b1c2088e3f0976115c3e185ef100a0c343e6445785420a9417a437184621fea19ec231054e0a9407583f5013a0cf41b886af0d6a17d4351862908ae042c10e86bb077e0f1c38f846780b21ee222bc2310542046c38f87f51e1201d479385470655112e15382a50b5a0fcc35b444789de172a221c27b08830454189443f87fa3c8221ec3d51c3110c61fe8ee288370a9c151841a84a3075c12844218afa008a1e8cf1d066d0d961fa833d0c1e391a1adc5471e4d08c61ad823086bf38d40814231846217642f1880a86b708c41af819f0bb21d321a9c54f0b1509462be8573004508c61b2825106b60ffc1a985631dbe02643b382310e160f4407485cd0b5a0a9c15182a508610f461e883cb0fb1106e18f86af06b90946128835b07fe158c3ee425184a20d961ba841684a30d942a5823107960d6c1a982a1054e0cd4385825086cb0d4c1ad87671015094635286f307fe03a41b286c11d2209441f887cc84a31edc128875486b70d7c3a6835f06b617343a4435b86be0d4c11882a1054e0a8c1eb836d1c3210543a684170a8e1cfc1f3856b06ea0e3c1ad873d0d5e1a8c555423186a60d7c21082310e921c14784841b00ea0d7c39d82a1054e0a8c20b870b1e4e0dd41c7873f0a8e1cf41f883b78ad60edc195423184621d9c393442186a60d7c21044138d1e0bd21a9c35f0e6a104c1af873507fe0d4c77187aa86a70d7c39a83ff0ac61e641e580e90f2e105c1ba838d06a60fc43ce44398d5e1a8c19b44318fca0fcc358875c8843173420dc74d04621cb2209c00f0e250ede1ad83798d5a1a821b8c3f501d60a9c15283790ebe0dc21c9c7d501161de21b8c6af0679) (ReplayFast.packedGroup 6 0x12ec30244958ece0c2446f447384b6125447483dd0b86151c041838a814f1d9c0538433104223a446f83eb061211ca24ac20307172fe445e422d87de01c412085d7045a0e2c0f08387092a393c362841106121d6c438438b8c1a09dc1f78423092a188c345867701360e2c784829d070e01d40ff8720871709dc1f780eb106e211c1c381690492171404581a710f2163430584a707162f4a33bc8531c7e12ec26c89be8c1b09dc05383870c1a0784429809b0c420c24438460d814e10cc43c838707de211c2e2842310a508b613b83ef00e209042eb822d0cee19cc0f083870c1a3a6c04d82070c461c8430b8079074e2492306c3ef1386183407b467787de108c344890b0cee25d2353cb251d351a261f784890c2a393c24ace991d3626fa116c071048210cc2cf84d3045a1252343c2070d0d08b62698e6d045a0e4a343c0790e41183618489be892b3cbc098c42b0261090612082718bae1252120c0710c1a1a1c2eb8689065219241408401173e09c4089829b053a184c04c824104aa07fc1d3861d0c320c840d3807706de194c0de858901c91a2630680710bae1a22348c5e111751a261948e910c651a1e05783288d0b0fbc32486130cef2cbc74d465d87de19da306c0710bae183432e467f8bc2214233bce991d3617844de465d84ee192404d85e1070e188432cc309147919262f089d68c1b09f40f08e6f0c26183430e463b8cf20c242f646338bc224ca30ec5e1134d184e2f088868c1b122430a8e4f1d3217b2282c2790b5a2f020a6ce3f099e029c2828f27099202cc12c8ed7045e12740a68160808710041b2804315c118162a38eb486bf13bc1af45f18aae00ba1f6c3eb07da237a2f6c5e1147917ae6218cb50182341a2eec4bf0986225a2e9c49b0a6516f6436883b09de22122d0c89d09ce2292209c8fb1d3228ea03fc54f00fd036e2908412817702ec06d40838496020a186c0290619113e2278138867709f419d4251869e09422cec2830e39164e1be8df48b0704542c94581822a3a922accb970ac901c62f480710bae278a094c2610252170a038c071098f0c2428740718bd216042f4855900e2175c4f183c107de0e1c26384108af70e9c48c407180e215ea263c6c51c9e3a644f740f78782131a038c5e90aba01c407b81d88b03175c4a9434d8bca253a07bc3d1063e15641c383c10a1e0fac208834d0d8e185c1d385d71302246458c80f713ed15fe03c89768ab317a42ac432386460144085457b8bae23322acc5590abb101419345598bae046c09088cd10c601c620085b31c7e0f947a880ad00e2042a2a9c931097e24ca2a1c4e913d5143e2eb89ee8a0b00a40a044fb8bca175c2f08a5689ab1354361425784ae134c537815b030113c62f288fa836306c40fe44ab9d36251a24ac5e1144d123e2eb8968891b0f0c1e085d7144d11de73485c107ba3cba23ac54f11cd11ce1e284c688db0e8478644578122150a099c0a90265112e0b08ef11cf5036e7738c0b188a036c626443988523bd2216c5050837104c716850f1c65104e284851b1c5d10260788e80805f14cc017850087bf17844a843d18bae179450443bf8bae29221dbc5d7148d0e9603c8a16873f10ac05c4381841a081c1c04395816202a400b4393827618721c0c20b12d90dc60d481fc86d715dc2ba84fa8673152c19c435f89d228321aec4d70ac90cde1df8336868b06bc381433d82760f8a19bc3c1142d0cd62eb88208653175c2f088fc863f175c43141b38bae266a02ec1c3036602e4216805c800b0034002809282e301b40b8431d8bca175c526430d9e4a074405c412f825e14c20a7c14f0e610c1e15c838f05b10bfe2ec8a4c85eb175c4ff42f193fe15b44d442d185063922153ca4d0ada271a101c1a704062cb2152c84b10f90a8e4b0856d03b90a8625f84c112350a561038d40851f1764527400b801617c211bc56d137101fe1c2807e8343178408bc5d7149d040e14282d0814f0f941cb408b8cba3a6a005c23703420a3c75180a70bae1f0c0058103060a0f7414a808a80170a3c0d080a70016045c3b3874c8207002c05383c505420a9425d84d30205022e05385d703420a3c7518eb5060a151c1ee82a30fba3844045829d045a1e040e4861c852b0a5405342a38016029c1e282a1054e1f0c3ee8761066a1aac1d342958702175c3ee428f85e2029a11bc0a70bae0bfa118c3dd016616fa0d0c28f014d040e3b083a70826186a053c231014e1e842ec87fa814f08c43fd85ad001603a415382a50f920fdc0d087b9079e029c1cf86150c52040c3a181151d32297424487630f12077c3ba41a1846208dc3fd410384621fec2d6800b01d20a8c15280650f921d8c1fb84ef060d029e11887fb0b5a002c07482a7054a0c7a045c00b054e0d4a041c0770416394a005c08304621fec04182310e3e002c053874302060dfc3f083650115040e1188083066d029e0418231011608c404183370462020c38f825900160dfc3f083850fa20a8c339877500ae3b5c3ab822f06520b2c3c480b1014e032c0678c48814f343406f8c3081070e1c005401580563b4a005c00b0bae040a005c103052a005411887e1001608c404187f503421e8402b875705ea029c3a142f58b5a08c415082a7054a03ac1fd80590f720d1426286b70d120bd20d0c2310342020e11882a10b66))))) (q (q (q (ReplayFast.packedGroup 6 0x104436386170c0a02745fc81de82ab171417a825b0bae24a443e88f1074e1854727870917f2272a08bc405064e06841be811707d20a047378405064e0a0472585d7083d045e0d0837d080a0c9c27a8e770652046c04e811702aa0ee41c881e10c15055627a81a11cee045c2eb861d04920ca40d0809d023603ac20283271cde0ecc133827d01ee0c4c05b864902d2188c5638154822f0ca408d8405064e045c12a848d041e1a12246c11b0ba2150459784f0822f0df41e08117083f184c31d861c822f174413d84f10b021a3a053c0a7022e134c71f841f02423a4418f441f8086029c20f81170b320f742cf854709a638fc74885d710c627dc03c84c70b25107e74882f4822f10147488326814f045c2cc83dd09a638fc0218405070e0e4424680a7102615ec04e8d1103ce3a742eb8863083e27da053c59907ba010c2028391070e175c05384d31c7e133c021809d16e2182e05b8d10891b0bd42698e3f0b8a0e1c73b83c117ee175c43e88f112c209dc30586210cf2026c4cd81e11395045e021811683bf133c2088621091a09cc42941178652178408b81df09e21a2404e837d0236101419383c106121a1c31041df8652178408b809d06fa10141938e770782077c18486888d1f175c30e41df8236188433c827704f609cc0ef89d68d13175c51e468784ce39ba33bc21114cd1966451819d111118ce0d482110f95186e12a8bf9016d183675d8a4484870914121890a8c170c2451a46059042122445745d39c0e2db404945c986fa046c5ae448d8d8e185c244848d115d077e4d381df12d51716090811b103115662d9839f80ca04ba0b8cf511c0e3c22097cf0904ca0f94076828500c208bc04481db02e213241cf4043825e010c0ec44f387a23c22021c0430bae04bc2f08bf7144d08c627982308aa3130c503439d840e09240d3807d169104be09780650085059e0b3839c8a1f175c44c44738bae11ca27ac5d70c650e4e44a84c511f1042604c8108825f04bc1c9857b0bd2046c1f783c1070e131c208446b89ea174a097c12f072617a423544d98bae26c2235c405064e38fc25d86c70d16136428743e380c6005a1e8c063011104be1c9812f067b17a41e8412f880a0e4c40980430aa20cf4193857b07de04bc2eb85e913621a9c2ac412f87c6134c2cf859900a611ac1ee82bd0b8a0e042aa812e8b8b36ac6d182ef1b4d0cf62a883931026010c2028217064e15ec19e83ef0b8915461c985510af7175c2f488cc8ab315ec4314551808615442ac83ef0726204c2e2c3870b1f0f042e486730bae163c2e283a712321d0449245c98782175c2c784ab0b8b185c3638411061217a44f7458f8bd2218a2acc5b3050605ac131805300c6005c20481328aa315741c9c04304fe39bc1c9453d80c6096476b822e8727010c1c98bf706510e4e2f0804307262fdc278c5d7110d0e4e2f08043072613ec5fb80428593046c1e0839b04e60b221c9c5d717ee046c1f78387072618cc34281e10c76269a1c9c11b07de0f041c9865908210e4e363861709121b147278e9b02d613c44eb848d09a60e4a278cbf703be269a267c12102362082255c489074e242a246c6c50d8e393c30b8e9b091225d21b2c1210236205212bc11b024206262f0881e80e306640b4827705c213ac0c4404380e2123412b804306ca13ea021c0430236095c247c5d709e1123602182570827048419dc5d707d5095e038833b0ece104a0e4c25b0b3e134c219818108d607242ac82568827010c038833b053a0cd47848aa1029a101e0028066866b048408d8334867701c4021833b02420a04737835f8bae184a19dc04302360ca2056c5c91ba9010e021833b078202b219dc5d712a902b602180ad066f179424740ad808603dc0388767066e03b41f28e3f1e4e39bc267827d053a02b4550814d16861594011853d07ce175c2c788a5128e24f42e2895c866f175c1c3883d114a0cdc1848958866f0fbc20886790d8a24f472781e1095503de2f085d712d5010e24680f7066e19cc1de807104b639a42e184630782101c1e285510c0a0cec26f80431d3e12c403a83431baa0d7c46a84131315181624680f7066e19cc038814d0c090cde2eb83368c0b03dc1e083c50c03175c433455187820f141de839700ae0cea246c48d01ed11ce2f28930874b131452b433b8bca2192120c5e5144903de2eb80f7048201c43b388d507de09dc1c3833b10ce39bc13e8f09053a26dc03a81ff01361c8219dc5d7048203dc1c380710ece23541f7827706760e9423981e1136e125604d82070e4111ce4c584890c2a393c74c8a0e8677096c339898b00ee3b745fc89b685930fbc164830f134a275403b8edc85930fbc3108679013625d207bc0f700e2090412d85d705923b6427842f386120c3c5b242c981ee09042d985d700e20fbc13b82f307d603b471f8f2705923c2403a817d08e60cec1c3839b16aa026c01185910e4111ce7848075045a0e1c209c3ef1dba1ca41cd43eb8bca2212179c27707de0bcc33981e1070e0e6c04d8621061e1a1c523439b8bca2752179c3ef020a08b424486151c9e0bcc1c3867885e70c3c209422d8bca269207bc07104821d9c2eb822d070e029c44c80f7104238fc25d88df07d6180207bc767074e186c30c868f0ca61a9423988af0ce623a403c849501ee0e6c1cc82f30aa2) (q (ReplayFast.packedGroup 6 0x13cc5028065118e09ec13283e512f62ee414189f100fa0e1439080991e4e38fc2158f2f025a025c0d8406f8bb20224032805d0112051c0378bb91342220c03b828317ca23dc5e58a4b025e13440318149044e06bc05481fd0aee08c42984149812204cc113412f8eee220c4978a21074e02be30a8e4f021901be02e80890506051c2d980ed07ca0994032830d09e63c2402c806d172a06bc037864d05d20eec20185770aea12bc251816081130224097805d02923cac03080af050a28bc2ec891512f6253442e89e913f2092413c807709de15ac2e586fb0c2e1a8c2d389f1047627742688227014a044c1d58694847721741e780fc8293176448a897b129a21741248077047602bc46389e91d32133c311408980ba0c341b282651e12090c0a480888487101c784416586ca231c13289f90ad602741bf8243000a05260a48161093a38fc2648164848725ec0448edb13e20e442a78d590956356a11dc97b10ba01dc13c824913f20fcc2b589e909de172c26786fa825f281402e8967125e090c4d0820905b223dc0578a4b032e09ac2d9812f1106047c03b82bb06fe0a4c11d8cb51442365c33884d106820d0c30b834885b3065c1358119052619bc7278aca8477024428988731969017611d805d14b619b4500423b80ba2674495824914a616b452d8a0104b62fe44e6856d04ea2fdc4b181691736087e0d380eb043e08ea11fc8b7022a2132064c23f01ba032461c423f98fa031c69f405d951e096c76c805c811708042c0405d80ba022c02c85d5178d059e41c81151141022e5478bf7011502f645481151081022e547876715b22b5c2ea8967147201c4510404980920b6202eca8f0ece2b5c56c85d50a16143c02e854113a2026c103808b00b2220c127847b0ce6290a045ca2107660b9202ec5410a16143c2ea89d11342017402c888300ee1ddc74d808b1dba188c2c484e280bb288426180bd1442268412489d101362e9c02e8883074e0f3c190405d944226844e881a7040209fc12d85b31e123d4429e807500ba381c521823f158e0e141e3854f02cd0c8630c832104e2194c2c480828b0b25043a589368b03082c4b742e585ca220a2bdc545074e28422a0cb3d0a150b961728a388a270e444cb8d968a1f17544b386431471142e52d8a8c89e3026c103847a89c7194404144d795a61c82134c269048a0a4c3388077099f185c07a44c7841a138a25ccaa70c1e2ff2255cf2f0c8d05ee0b481970caa18fc3b2817a891b092c5a5432d865a1aac2d3441f85c213bc20f445f87e217da20fc3c70b5a15ac18d86670b950ce618d833888270f1c3664411878e157a036cf091ea20a0c5ca8e0700da051c0fe407186160fe4038440d9e5e129c01743eb8aaa04b2172c3cf09860e9c172855e87830f04289850a878336742928dda873f098c26b845f0b8d0d160b58283068900460088d10861302dc18443358bd2276a138c2010483107c24441df878212220ecc1d9014e175c12041d9814e175c138839f014e076419a81df04e3029c138439f8246046c4f1876711a90d962d98057073d0cd619a80a703b2029c3b38270866b0cd4053836503b209c412d8601081a0fac33985d7142e028c10789b6881b175c46a43eb813a0df42eb898b09960f0603b820b09710cd602180a70bae2872179c3a712450b2614289d4814f17a40534297848a09ac35940a7852e029c19e4297815a2e7c05384130086029c206829707820c74239833b07d20e9c30b86c705e61042116c5d704590a5e74880ad814e0a5c056833d05920c3e08d848e8593010c27d831d1e4e151c1f2840d1cee0f04164830f11f63a7c04e8bf700ea25a413b86f10e42291c1dc820b04590b26021831d081a39dc1e084110d8a393c256848e815b029c14b82c9067a010c27d831d1c7e3c9c23184df096210ec20583e5081a0f0419a840f008610142bc8e9f00463a4c05642c980ae0a5e02180a709f6103473b82c9063a0fac187840f0bae23ec504888504b60a5a1f5c3c1091a133c20886c70c2e0fac1d38472891b0f0419ac48f0236027413d86208593029c2478043014e103419a833d008613ec187840f063a098c20685d7110a0a5e04e829707360b240518673148d0a5e13e81e1052e08b40ff84cb083f01dc25c440d86fa0c7219ace77063a123c1e0811b06690e2e2f0894486130e0410b8d0882ab1c342c286f0822f027c2b98e20814f029c0218405022e055479383090ece0e1c17a8f091d2615642be87510bae2bb44d843098086029c08b81551e4e1014184811b081a3c242bd8e931cde09f405b857d0bae23c46fb88bc8613010c73b80a702aa0c242bd804305ea0e1c1e084c7066b10443628e4f09590c26021811703bf3c9c1f28043080a39bc74f827d1d260e1c2be80230b1a129c6e841558086029c08b815503be04842eb876710c5077e0aa8043014e045c0ef83e906fa163c0218767022d077e3b382f482ab0cd402180a7022e05541be8e770b1e010c053811702aa175c08b840503be19cc0f083910c3615f4184882110f2028c429430986fa0f0418483a70c2a1864727836f0d4a0e2c47488bd00f21cca1c5c09d0d02356c4e1858514fd0c262878925014624420efc1171cee077c184887103be0c241e084ab0c320dbc4c8825b00ee082c39985c90715077e12d837d0782) (ReplayFast.packedGroup 6 0x68c53340f7825e03dc2f085e5127624e4098cea303b104be07b85e9126903de09780f7066d04be097813082870164795412f825e2ca42f483de825f17a409741318bd20d32097c0a7129103de0ec8ea301ed02ae055812f0ece1a3a097c0ab0bd204aa096c5e1108904ae2eb898081cb04841c180790a8a0394103890e822f13bc2a1410d8ad60bc2083c4eb13dd02ae0838261021a02ac0ec410d84c23b62083c4050db60c9a07ac261051a290423940bd8afa008c0ee856f054502c603082268157290419e40a9850a02aa045c049064d01fe63d8dab01a23392037cdd318a20364660405d997e327c0678c0a80930124146805c80d701fc1438aee80bb0174336804900ba29d409d826300de17040c0855502da0234547849d0a5a1114035406f8092134c547406d89160232035c0490d7a017602e8049193601aa02ec04900d6015c05480b108661d9c02e893712de26844208993115202f45548207070a01e404d83fb0e410176024859f08662d0c02b80910ece022c03680f5020e0124219876700ae01b4439839700ba0ef445b823f091201bc30a41078092015c219876700da21cc426805d8ada0174674406d91062f1c03640b1967e02a4024806b00ae02c4748887f0baa273447981150e9503d645081670b0902c6054804900d6015c4b38883144227441e78e9111062f1c47b84890136041c30a40a9809201ac13e8263053501ae02480b1151e015c0358bb9042e01942cc8f2b07ba02a2058ca8f0092134c131859f0b3211dc1ee8130815302440a48cb7176e2102044c31b0d622a9a035c06301de00241a2405d88c20722024c05d00d60984520806b0092022433987671242224c0f0875b121a20c40ab8079013609cc1c282070e420fec4974089809203d203fc3f3022d01be72780a8809301ac336806b00de01244ee8a050ce627c403f89ab04ea15b4044832310ba093c03c823b0c2a1bdc032894d13d20fdc2234089940a26ac2b689f1070a0f1c2d6857d13f20e441f9809f06362f840958e2080ff01ac33989f100ba28142ac885d01d2093c03c823b0c3e2de42d683028093176403780b100922d7c441811f00fe065c044404981e60122058c05d0ab2220c510811f074e083430b8671052e02260328966809301ac02e888307ca0d9419183b903b627442be8a4b166e0e44233837f013e01246ad406f80d601bc044894d01620434791412b8d5e1bac33240b180de02244a680b11356231c50289dd00d629743118617074e043442e408980de02c44d588c700d609842d98183051204ac7918f0901da3c9c0448e3e825728142b68acf13d102c603789dd118e2814058885d1e461be41d340b193ba3c2403a83e500d6076c31989f1078e0174502812b13f202c47938e3f1542156c2aa84c906d60544096412b87f602742b58e210d5e1a8c1ad86cc812f09ec2b5870c80df01ac0378b0b012e3cac2ec82450ce623dc4e888830ac2290a04bc06f1616176404b410d80c6050c7844097812e046447b40978db201ac33988f713a2290c04d83850eee135a044c1c3096901be0378f2b0bb22f9409788f680df01ac02e8f271c7e1554037812c80ff2884441820d057501be108814b093a057c0168f0880db27441018a4280d70174037876700fe224c036890d120a01ac0a681570e9624ba035c07f00de01b448687671126026c482820112420e14035883102ae1912035c05d00de01fc036890d0ece224c04d83e51d3e0ecc7938e3f172a24bc5a1800511fe3cbc035856d025a39ec6938d37172e061c6b3407f80fe01740378ea304b61d9c0368089012e0f742e18547021a210405e88a9130a2cc44d0410d976609240d3812b0b5a09d408685fb0ada059c0b48661043e193c041881a821b0434041864f0cae393c2fc8a5d074e233a095cbc7110605d47318082812f0224751825b0ece025c0958841017a22a44c9824f09e104ae13a85ad1766092410081a7025617ec2b6816702d2198410f864f10361234471412b821a15ec30a86191c9e194c52e80830a9e238a086c74b1035025e5e389a10402025a03fc05d00de1d9c036807f011208fa03fc05d00de01b403f40a99d3226ea03fc96f04923a8c4d98767116e096c2c08089109a01dc1d386150c32393c329807f07ba170c2a381bd04361ddc086407f909a0e9c30c86a50c2a393c2c0896f13822cb403f821b07320432044c767029a0f9474f83b3080d01be07a8b4f00de022403689ab01520174502812b00ca2532095c56d04ea16b442e807701d2069c100824902d21414330865b0c2a193c29c81e50476020c4fc809913ba151c200811304422b22037c08900de02a4044806d16b201941048ab904d2065c55740a981123cac0368b0b042e159c03680891e5602a4585821715e201746c7814902ca04ac36c8bb304922d640d386610c2a17640bac883074e28820b2c17702ea36ac0e88d6e829302444398cb681eb2acc48a40a98e720c2204bca4311ee274403e838501360e7430880e481130174186806d042e2c9a036c42300d901be2ec811f110501b602e8089050601bc0328f2b01da0f94132830d09e63c24054806d172a28140d7864d02ca15dc04b40a980ca046455a406f8112019402e808900de25ec48a80a910ba01dc5028249118e1bd430a80f4815328144f483f7028e))) (q (ReplayFast.packedGroup 6 0x95c4d28bf71dc6263449c83fd159e15ac4cc401180220122152c0111df90a5e0088ba68527004452c428f80222592146c01111010a1e008831684e3004418a426f8022273a135c01113a109a600888e2824b004409242618022280212bc0111339093e008899e848700444d04241802224b211fc011106108ee008885c84630044441422d80220c4210dc011146d080e0088a1e8403004447a41f3802223da0f2c011144107660088a54838700444b341bd802224ba0d9c011133a04c44be83d904b2269420a85fb131a0ff449c8999053e1ca44b841a19042391c43e411785ba045c16d4197823e04547c788bf061623220c4c85f0232207208bc38f1bc102ce059811682cb041408c811f103d041608b801102ca280c082860311950416082811503122182082c011140605940828e1913f904160088a03032e27d41c78a0b04f627b41fc810502ca0d3c1bf809d062615ac3128627159e0cbc2fa86ff12a20c643ae85cb08d60c046a48e2b00823b6c323834a832f004450581651406386404b89fc82cb00444f68a0302ca1c2c4fe41658022280c1ea89e107a627d40b28a0a8313004450184170022280c1ec8e1913fa0e3c4fa831b0312232c04e83f501d601644f083c7032e068433286af0392282a0d0c5ad14150626008800f1405059e22e8e5682cb00441f98a0302ca232c1ff806512a209e4277806b135e0a1408980990ad619ac710416586360f1c17085ad07e603ac33286af0ad60274710408d8b6a16dc046415787b218e2045c0110115052e2f1828e8267004455c41318bb22692096c5d9110904ae0228ee08247048c453854b1159048e2a684748243130c45f411b898615c2059c5e30165045e08b85d50bb2281a08bca0b0bce295a084c5d911f503de0088ae881cb17344f740b38bbe173450440ad898212fc48940ab86ee0792053c5d51191028e03a84128107045c4a784e71295010e0ab82a48023004404180a7008608b4021808309f6076412d805907c22fe419d85c30146092c26580770a8e069c10082b48087004404180a7015a1a3c0558ea3008502b60418131010600440d0804300b20d7c1e281210996185472780b30bae17841c3820b12d6090404c80ad05023d32059c08300220684021805906be048413f806502460ca408d816717f2084c0a38223021207ca056c3291d320592055c0110365029e76880ac81470e6c2ed8744810717a420283270386028c59485ef0b7204ac18f85470996186432980830156029c26c40ab880a070c19380b30145029e20281c3064e028c2f7831f165204ac26586190d4a01dc00882f5014e16e42a384d1043602441c3842b0266162c1958319056211b402a8227072a0b2c1b982db09420daa053c405064e070c05185ef02420c7a051c0110086029c4ed4011880a004405181c317ee13ea051c5e5002206f419d80a3045a13ec055825b01ca2fe43a240e582420f141be820281570cf4008c23101562fdc05581bd06be0f1409080110d1e122430a8e4f00ca12b419440ab815613540ec40ab84622cf411881bd0146076475180ab029604b407b823b04ee110431285f506de188c30b837d013a0fa42f0897301ca15bc4ca836305720afc7ad414b84ae052c2ca867f07160f142c1414b84ae0df40a5818904061a42055c231037a0764751837d01560a740ff823f06be059c1e2809f048108fe090835e8477178445642318aba08c459481d8846317a42ae823103b202ce1ee84d10b7e0ae41738369016508c609581bd063e0dec1a7840501220e4410d82210462103c678423186360dec1a94221841215fa10fc56b0ade26c210dc5d713ed083e2148d1a841301dc03e88588407027c13841bd80b207620a8c151037a228a083c117020d01763c2805c83cb0f2419c41dd879629fa0e4c3f31e1d070e19e8a8e82eb09b40ba40f181e20d1208dc11b0e11028e0da80a2815b06d405640a785d6029a025c5b5009506f60a885a08363153c50a419785c227b20c3c4c50aa105de2608a2682eb09ec13b895282db09bc46f415f829219620abc56b0ade214a0a6c3e51c7e132409441438aa62472091c3ef07d900460ec81231652101419381b51da20042091c1b500223b4419e40fb85ce13da07cce791a3502be24f84a50119028e05580110236028c0ec8157061d028e091811b080a050c05388be802302bc12a820f015a03dc05580af01f209dc18986230c2e00440ec816701460ee41af83c500b603ec27a40f5808a0b6a051c0a301e9004605580ad069e02dc05780f9013a0df4202801081f3078419481d90ce60d3c2028391016e0df47518d11013e179445c40af867a05340ec40ad815a02bc07c8131034103e618e80af82be046c056804302be016407b80af03c203e20b3c5d70c9103e60218ea300b6059c1af84f50cba0f1412786230c2e03e403a8afa82cf010c751835f09ea197431186170a8a03d62f083be815f03dc0218059015e19cc27d40af87de13ec19d80f5015e059c32183b682cf28a42ed8a2c815f09dc057854482cb175c2f6415182a213bc27588fa82a3054446f415f815a02ac021848f02af3a8c194415189d2236a056c5e902ae054405580ac82af055c0a8833482af010c0a8c33d029b2ca42ae414b87860f1440f41498292066c0cb8894829323240cc888c825f) (q (ReplayFast.packedGroup 6 0x1902120c2f90091080600882008437129c299853500ca01840e8844a84030c9c1878011040209bc36d824f173e0a340748e910482086c0ec827500ca0a3a13ac3f704ea13bc28286fb0dcd0c3e04580110cda093c0ec83fb04de026c139856d0ee2197c313810e85e3082c024423d847a0bc2182c23315b909fe66c851919b508de15c82a68447013c11b85090a0e3822091c27f0536088c0328b3d060a018c09183d50d8238641d480b700e6089a091c30f167a09fc182829b044a392c14e8c9b1cde39b403281830e16105c05b838f01f2139402f82db003200a40ac84a709c20c541888123085e012466d852919e50c5627081b7053e10bc772830d009a17f427f80a11b1632cc0dd8d6a862302fc0688311186e30b40bc8c28862701dc03c8115114d0c4611f8077022a222a187c27f05362cf403183050446326c73780650e1602dc015801700be01cc1d486c0861b0c3406380c119750c3668680d119490c2e04e809f11650c1620b827f1cde392c18243098a2214a428e85231b3a366c3708d98860b0e3c0484123860a048c08a854d0a9e21da182ccaf018e308a181c0c7183d0be62a6854f14890bd670585071c190b9e1eb80108593173447442218b9a08c207bc0f7049d06f62e681bc84130884104883e840b012403b820484bb141c6ce404b8b8639a4025835c83bf0f3c0ef41978422097206cc0d9102a047c45f4189832e0624083830b102a046442a4107902e046442b4083820e020c50442c79baa314c0678d1484af054408c810704ad0a7e6898c5101823302149cd150182330a13dc09d13fd095e12b885e84c3062412bc11f022a2322071c0e302190946458811f1021080e08a884881b3046406c40e3823e010a06cc11510a901763c2805c818b038c688405d80ba031406080d91a21031662680c5184d07de2148e72839305ec51f41758baa2332083c083020e254a0abc175021d04fe1d186ce8263217c096887a8113045408c80890cda217c130843f13f5022604e8119022a06cc0ab813f01120bc43368a0710be3c9c2a381c90261055e1dc885f04aa07842fd886d05f220ec14f8884827f27cc12a81e10bf6291c12b8a28811306cc1e685ab07ea046408a80eb0112217c130815700ea27ac170854b027d022608a81b303c20be41e685ab07ea03ac2e6808905c228ea0d9c27b143207dc512829313be06cc12881e1136906ce51282c711a209ec0fb829313be080c08a886507721734511836d082e151c0d9427b944a19a416482e7040507de14989df040609ec04c8edf11a2027404d8a19136a09f42d48a2307ae0db4182846305ea0e242b2853b0a7e084c0fb42f584060a4c4ef827b01323b7c468809d143216a41738a2284f701245128203058e234413d85a914460bd443280770496045458d86230c2e2a4c5098ec51432082c5e542f58526277c101854906da105c02b83430c0d0b1e14989df0ece0b1a179c3791c410b261c68202858f16a451142938bb228920bdc12d05e605ec122c079098d05ee122810905e605ec16585d90132027c1648714825b05ec09682931e1201d4263810885270a2c0594205809201f443a417b848a0a4c0bd82850d9204b20bdc29302f60be4096820506fe0b1c179c5d9148d0b1e2b7834f0afa0a2c1dc82170b0e3852149c5e30bb2295a122c011052505ee0bd80110bc60b1a0bdc5d9051605ec14288850d9202ca0bdc0650bb20be42f1888512d2295c1ec8057126209140bd839d009201840ed42f180220b1a173c3d71dd109de1eb8718843f175400885df03b10436086821f13fd08de70985211c6d05de2b5823682871d9c0bb80650a0613f4748875904ee13ac2ea850309c2050c719830b0bbe289a13bc5df0baa28f20bbc2770ece01942ef817685cb0ffc2b14247848e047c77542cb823e091c39742778bce067c08280650b9e254a11fc837047e09dc40783ff1dc60b2a16cc075015509de13b88270bb220da13bc2771066175441b427784ee20bc16c883504b62fdc14d8837104620ac13e829f104909de11f8ec505ca09dc16c883484ef208c4168ea3106e20a41fd823f04ee03ac4158ee3083e0ff441742e584fe0b64736883485b3173441b42cb8b9a20d20bbc5d512d503ee73e80fa8287050c16584c302ed0b2e1d28a24857f177444784c111a50aee1c988d08573027404f88b8856b336c6cd80d118dd0ac62e6828e854b008c63a80c71a6d0a660648dac852b32340638d4e80ff01fc14a8c5101a6307a14ac0d701ba330206dc0db085a14542938e40843b007c1524131878e1a8436681dd0261072635681c9141106ce3b381b3043a236c51d8a310ad6027404b811503c221b417c80b70afa2a8414a421d8ece0dd414c80e9079601e415883f9022a0ad45128a4d05c2055410e813e856b04541fc8079079609ec378849503c2271a158c8ed11a223ec1f882e10b5a04fa14cc767056223b440e88fb053209fc13e815100d622e2158c2b1110a293414c827d09720be2158c2b10eb621ea158c09d03921ad40f0862917fa0be20d9c76711ca28a451f8a470ad606cc43a829904fe09f412bc95b053e0be20d9ca13148e04542218acf0c46256c30b8c9b05e504c642f807502ad012602488ab0952268c098876712f901260d98843022a0124098897c8093012425489a28093) (ReplayFast.packedGroup 6 0x34b42918d3083330fd471041718a1a11c4143869f0931052e2e681e4827f00fc0cd411b967a022a086c2ff09a204fc76682d50a6902a635c829e801f003c05440cb819603740698c10819731940688cd0815300445cf832680c301840ed83a100a202a205ec037006a348a043cc43185a02fc6084081863a142418d4071840a090467f402d80ae00b428180590082020403889290b9e249a040c3d91d3e015c1da836d053a118c26f843b038a0bfa038c071005a010402c850300ae138404384fd05561ca42be80810542013c70781990545021e09180408103286c08d89c880e30104016814300b2287451a88f100e2048c4b04041808227fc2ea802c8083179c016c0bd005a003c0408041010e1d6c065809b11e2173447740cb939617344e44087918a026c4d44081817a00b406581e1031e065c4ff4041817a00b42be80410cda0432020c29301960f6431c8081010e0f8c020805900ae008c61e80dd1a822a840e640bd87b2003c20b814b1d3e048c05e414b8196003c01689ff12f223142e6820b020a05ec0c781710afa043410b89a901363502016c14b0516032c02b8f091e4e00b40c78751164d063e02b8f091e4e00b40bd805908ce09d47938f511e1205ec0cf80e1053e37e424d81f9029a1f1c0c785d2853f14cc14cc12b05b509d6784817b033e2a8420381470025032e52685d9019627ea11fc2750232047c40c412181b2130c11f811f022a048214acd5d018e3762149c3d903b507d61668de903e905d62f38174851b17544f740a7814e2332090c88d02422322131c0031d1e0094640406b935a020c4f989fb00d62822089c263054d001e003805e81630ffc1428113014a02c213ccc9d018e03446b38d03163a3a2a0c3cddf192e037406380d11c2e358c67e8b1d0122084474540ad820a02b40c3891684ef0a7c13b80d1017e30da13bc3031955061e2608187036508ee64180d11b7108c618a823e8443060408a811910b1041e7c7810682670884099823a844308c421182210519093e290821c848711e41808515049d039607289ec83b3090c2a681d884d30fac0b542638ade15ac4ea424f85861a0c34d8270849335b462c80d1018e331c1548d18846f17542f389e28457032414c8c53019a34520f4c1a70492093a0f1c9170bb224c20efcc451b52033c68441cd8d86129c2f8418191d206042ea88e48303060444888e904d231840e6418183be060433688c283bf077c1348123113e05a4453824911d20b2447383d71cda0db470c88d704fa10ac79788e10afa13bc45a85010ae6300423f41df8302230a0e6c5cd11cd06ae10881471581066e37282c2832f1734082406d8a7601b20c0c5d911d1057e13c815e8087010c16341678a56059a094c2e7025105fe771801082f710dc00841438286087a0b5c2770021057e1f8841e829317642f18a3c81e33e2c006808e81df05240af889a81b7087c11e40cb8246105c3368b9f0a9202f61c7840681770afc15d407381b610b403982f4815f106470c4073885a143428c8e0e80a70aa405d404b8526314a021c04301be032c61c40439aae031c649401788620042004c2ff00a601cc02180630022048c032801701e2002410b81e9071a02da004c04300c6005c025800904c605ac02d82e70b661a340c780bd05d20eec19280af0d7902f6021816b04c6133409d818080e7012c05e804300c600240b5805b0022015c17382630b6602440298693002e03846ff83bb05d212cc17681cd0301012e05e804300c600240088263024605ac03282e707520ff473485c301de05fc078804b0e06063c05b80730ea20572025c263045606ac02540bd871e0042021c011071e010a04ac151013a0aaa021c2e704c6170c1738323033e010c033804505b60e7c3e38f53002231840068f8b00b6015c73680bd012a159429d853f03fa085c0f440bd85b6015c1c6808f052a37e4011837102f6043405e819b0bd5010e0cf800d1f160c8c008805718c20b9c0b98f5300ce1f1c01980450652065c1da829d04fa3c4c0bf8e190afa13f410a81df0086008c0f18309046d078e6138d0d193e345400d8f28808715f427e81e30656010c189811502a232b20f1c0c7017e078a195cd1d1a8a2af461e41df8afa13f418e832b02a20aac08a809d0086354a0cbc2890652077c02b808f032d077e00882e706460b6c1cf837500b6015c63081730aca14ec0fc838d02b60a54195830903bd0cae6da8c4b157a000a14ac4fd0312095c14a400d801a019a0cfc19f002107a61c081e8839b0ec41748073039a10aa191c32306530b9c13185c286470b9c13182ff067e016c23442ff882e00420efc2ff03bd0c866978d490a2a355a13dc5e70baa09ec46641df836604c40ef804885ff004463083210646027417f4323802231840844321919202744fd417b821a05ec15341c9839227ca10cc8c913f608645e5431f8a4e376218ecc8d1b9a034467a431b856a0c642838d9518d6034466b43199b3a31c40688cdc862f146428d8d9480ef045403b827301361ddc759431580ee01e4481431199ce36bc0688c7e861f3b8454c8e7285f30d8c1cc836085630c6c22f428f8a2e36620f1cc171812303c0f18c2484eb231408a885a84df38a406f8c8a83870ac40e1423184de08c20f9c26f03e509ae135826f8b9a0802127c1690332)))) (q (q (ReplayFast.packedGroup 6 0x1204012803f1d4e19ec19882c3058a3aa417082b080ff057c29085070a32310c1248c1114e229b418d8c6d01961154010815902560b5462f8c6918ce0bbc20e86750cfa13fc2f98153014204dc0f4813880fb057c0b4807d040a30446058c19181a11540bc80d3182a0b3c16a8c17183a13e436a864b034a0a2c13a4051805200dc03f8051011602b41028c19183a112405e81b302e2016c61083af053102f617582ef1bc23052056c51b0a423222045cc1118d631b428c820480ff00a40ad8f110012139403f8241006a14840658c42806b31dc1408c4a803b1b0c038815f02d200740148037006a02b416a815b1e22050c00480570a42022a056c16902be00740148037006a1b0c0388051027601c40af8169059e01140958073011600240fb814081170814272826b0482093c675405180b201f408b812b00e500de048805700b23c440a0820f022d00d600e86c300e2057c0b48035196a035c6c7815b014a01f41024035803a01c406880cb19ae056c13f821d19a60b3c086401d8d8601c40af8169011600d41248037003a01f41028cdf196a13940e68050803b115400e815f063604ac05e8039009a17fc7338e87026e130c75480ad01a2029416a8d90815b335c66982d504fd01ae0358ca101a2341a035c0c1018e32d201bc03501161b0c0b48091004e03fc0708059009200dc06380cd1b2a363c6cf80a502b20054035403782d202440708d351c7e139201ac08b0d8601c401b802701c20124290851b0006061c01a80391a960b4c6a3404982d2024402c805702be00b407980ff00e204b414785c1015a2fe40f982b9022615f46b440378d8601c40af8169006e064c024807d01860734004813103920bc41e5824b03c603f40bc81be8187057c03e816909ca09ac0b2821d030e33ac01c82cf19dd01f6079802d03c23c2402b8059025a02b201bc0370092081403e8f0900ae0164306403781a2148428d811b000602046e4818702b204ac01b80391b05022e361807102be05a404580c3031a03440ce8521000602040c3812b007236fa0cec2411e1208120c6c193048207340c641938a42000c0408187025600e4676418d8092153c0e440c38d8601c40af81690492030c02482410376073478480511969030e00e815f063604ac05e8039009a17fc7338e870186335c13f8aad05aa334a05ecd9301a23352045c5470122009c070805700b202e42178241017a092400e808b0c6207ec0268035006e00e46958de91a3d022e22881370116130c0d840bd8a42146c00181b9030e00d405e8d3b02b2352a0c3c01d075a18bc7654165999603446bd41438236338406e8cbc8237034406b8da681a70bbc058407f98aa0c440698c2280df0b4c037407180fe05a40388091000a046c0078067024602ca08dc169000a024411780ff00ae046c298800f00ce06340c9840880e301c4361807f016501c6361816900e209dc0918f5282770b6c086c333022d01fe0af8169039a00240a1819d1e1201fc13b821703d6043400c802903ce004c03284fd02ca061c60f8f83199d04360ce81cd00fe085c78481690286002402f8103021a059460f8cf3198209842938515027633f416a8054833b05a4048828f0171050e6378d9b018e0ad40a18d3282cb0824102819d0461050e0138e0680e3073427281f3173e050c03841498072090a09dc2951bb20aa40688cf880df052409d807500de056c03f406f82ca0bac2ff8e6701a201bc16a823b083a35da0b2c0390dd904ee0a480390036013403782d502be034401c80750bfe17f474384ff056a08ec13b807f1b962c340ac82431b0e377c05084b702a6060c0eb8f53029604441ed810b000e05cc748811d042e04ec6bb406f80ea01ba0a4cc8701a23702072c14901c901460288260817702ec02b80d904c212fc0b24083810604640a8429382d203ea11fc8d9022a21aa020c041047d0a3e1a184e51c7e0242140c0d3183101460288275823e04c2135c241040a33da05dc0bb023202b2035c06b1b220bbc6cd40b1850e2c8c20e401181620042129ce6b002101060208010805b00b4008424d85260042086c10d002108f621e8010843f359400841238246004210dc367002102be0578010822f045c008410382060042100c70b002107e670c801083e7094c00841e58eb200420f0c5490021077e76f801083b70db400841d98c0600420e6c3b500210716630801083873b1400841bd883200420d3c3fd002105a61c7801082bf0e34008414b87fe0042099c4150021042e1ec801081f7105c00840e98816002421c40a5851e366a035cd6d1b22310c1578d7e80ab00441ea848301f5014600882e50022014438589fa80a30044504806513e6253c1a7806b050a1c54052810b13d6014402a885f036603a40af40d585ca0042037c06f01aa0344648411b868e004207bcd01002100960128e6481d70c1c00840c583be031476340db9bd20b6a045c4bd098204da008c0db011619b408d8011094e14d4780807783a20582008c11b040216ac0e280110a6212ec04581f304d603ac14b809b0cda03dc12681a700ee04cc02c83b30296070c1e68057037a05a45d184270c461bbc35f81d90b7503de00880f6838b0044193811b043e08f41408e4b0435037e68380df1a5d00be2fd802e818b031406f8782818b077c06680c48337) (q (ReplayFast.packedGroup 6 0x56c0ac8c6305aa098c001803f190231ac1548c1900da18dc0508bfb030613f4646406d88b6399c74385b1056d00460b482db00ca0042005c0fb0036002c056803902be01b416a80d1001e079405e815b00063a3c060804d055217fc0678e870032075c00381731d223a0c09a40d180da006c00580ad017a034200cc0390031034616a816902be00e40ad80031d1e01342fe84ff0182079c05b81d70422054c70380cf999a03446c240c1809a17fc7438d2d1a86348c0c382c1023a3e0c6a682eb02e618d46a740bd80da056400d406d801602b416d81690d72011c6968d4d1a96343c2cb8f6901a23544747847d194d006e005806d01ba006c687406d801634ec00dc2a90285002e00580c7019a369a00ccf3f02a5002e00580191d1e006c036815b05b901b60af8169018e32f40e380368017031c067800b1b8d01a675384ff090201b2005c0c1018e02b465e816902be00e402685ff1d0e399c01380bd003a024404984bb0d720744016806916022c0c6da800306ae0d5422d82c1024e0adc1e3800b05c635d205ec1b50396071c001844f0272116c22c8e3105aa3872056cc851b7e031c0688d47055233b2055c06505b9025e0748e7c80e3048c27e406d9f260512030c01502cd005e0ff829d002e0184730806d041a081c05e85d5135901860368e610166166c2c881ff00e2083405e82f113f60fcc339816b13e6155403080e5012e022402c826080c327ec030810b020a217a038ce610baa01c2036c5a30b36169405580ad021207340ed806d1bf214ca084c20d094e04240b4810d0a762fd4299410d9e4e05ac048820919f504267138e3b005e14ec3238bf5092238e41808e228157168c2c880aa820b026408440ad9cc208340cb80bc8157129c01180dd1929005e05e85cd040e08340558017135d02ae05581a7017a1734105820d015a05fc4bf40ad817a1734106810d0aee02b4082410d8b4a16442d1815f094e38f205ec20100e102ae00b80b280e3083410389b1041626040d4859b03fe27fc03880ab06a21ad431486af0d460a4c4fb81dd10c6003c466809d017902ae03886af0d461a2c10682071362082c4c0859b0b22168c0ff810d086a10ec09480b3141602ac0d681f1158102ae10689ff0416260410389b103fe27dc05584a7158206ac06b8425192904364ff810d016628241298673097627dc0ee886300b208dc20889ee821b27fc0d4829313ee0774431825f031e27dc50582d90fe101c610689ff040e26c410589810b4a166c2c885a303fe01c40598a0902d6155433989f7021a01840858863013204241f8828c821b05d413d819882170a14097863c80e327fc4d8810b021a027403888cc821b27fc17c84a71aaa35846af81690a76191c4fb81a308de388469283f1027d042e4ff8099052627dc71083f1005d042617981dc81fb09840908009017503ce18b80a50a423722036c4b100d9039605381750211037e0c887c6810f233416581a080f3072409882471dd601e410c406b80d6021a069c5290a220c62028c11500a102e616780fa811702e403e808a81732c7c2948525191102a614980a88147066c29485251a95022e2be8113187901d606f80c7019e365a036c46300d900be0458075005e19b44c8402f836a0a4c0458a2d00ea03ec0af84a70d8628d425d84ed147a076c12d8f2f005d01d6149808b13de01d40f288df017221c407d8a2d048a028a05cc0750bde039203ac0e5038a01d404580fb13de283c438891f023e0e9c0cf861511be393c72380a382be28d203ac08b0216003c07289ef141e237c08c80b902f63c240fc8a2d00ea00b41e38154811703ec05185cd0116057c519408b81460a4c2e68a2b011621bc07280d31db20954196898e81a703f408a88dc81470b9c0fc819f0526022c2ec80d3020e028a069c2e701160a4c0cf813307ce39b40ed826704fa151c0698177047e0c2c0798869022a0602079ce210d5e1ad4351862903ba043c40b40a39182279404b89e68117003c051808b04b20a6c13e80b70afa05dc016830b1aa6034c2e6828b01e6140c14982710d3a18ac092810d145612e44de410d85260ecc793875b0819028e2ec800f021623041fd81f9005a15ac04e829313ca388407286af00b23c9c78486a313b2151c05140fd8b9a025c46e40d382ee108205cc26d02d900560048635002a120c056801d05fd00560048635002a094c00e401585ce07e4004863509fa005403182d6802b00ac06980b904ca0052069c00900bd011e03282d5008d01960b486b8808f05a400840318422058a008c15f003a011c01582bd037a016417b8e9d002202dc1088163028e3d4a008c14b002208d408883db045200c415681d4808f10a409e866302c2084402380b700ca39ea065c6b905b502a610080a90a69030e2ab8df30af102f61fa815680ff01fc01140ad84d2094a045c10b03f10206089802280ff15a4683407d8572271c04d88ec80e3052c24940518b7a01442ea887080a3139c275883c809330e40688cac806b02fc6104025828600d2010c1c9135a27ec25c88c8803b1b0c0388169003a0084048802701fe03840128049051e170412040258a3a147c635402182d2057c03886c3003a014403e807f18d62a1c54180030102306401a80ad0a121154010817902560b540ac83ad190a3204631862d0c62) (ReplayFast.packedGroup 6 0x3e003800b1ea60004253822b053a020a005c00700c6002c141801301f6057c00a82a903ce02d40d781f5001e129424f8147170a0b440ae822504723c440e781d2802b004c005830505a1004e07d80150016018c0af801b001e007c0af84a702b2004a00fc00b04220072007c12300c6005c00e824d001d006e1418e731cea03e4119814e802b002c1418123055207ac0f78195044a03dc00a800f0b3a01da00ac001000e0aa4005828303d6065411280f7024603ec1698003094e034c130400f8002001c297807304c1002e007800b0246018c00080070036005410b824d003e09440008007001e048c031800b0036005410b824d020e080402083f106fe02dc00f8261013e15bc19081690442175471086b50c52021a00fc001000e098408383f9022a0464424809b04e6043c311868b003e08f40fc80d901fa0ef42af401f8002046408a88490136001c02080b706fe12e419081690441006e0008007070209341068207040622c200ac001000e00540af82d3016e000c115801b018e34e40a48d28803730bc632851500f9005602980c4801f129c005c53302460004003800b034e057c11e81f90386086c16f86df031203f417d826108363812005c007016e048c00082930116031c05180e502320082004c05102a100060008015001e002c0c182010012001c6258c53189e121c62483010486040401e8c411ce2309a000c201000204ac00cc5af002d00560008497002a005e05582da802b0804004812b189602e41008de91bce008c68d846f001e149c00480011882314c623844d093205c436882eb09fe009c01d8c26801f0024621400b801200046218c4b001601140198c490486314c29b80ab01e9002e003806680130804018800f0002001c24380030012018c29b800b005e126c149801701e2001402b8059029a00b40618023002a370c1ac8d14802b00c4243800f00160004149800900c614dc017800301f6005c002849b000e03c40a6805700b2030c016807f00ca00dc00f801b06023e0c6c1400b80620024031801b001e121c0c2800b0062121c000800900c614dc00a8065006e007c0b4801b001e001c6e1804b1a2a36240788019013e00b2005c003000e02540058d06802b0004018800900c614dc00d800f090e0614001800700ea010c04a800b84863432004c0310002006c007800700ce0024005801505ae017401582fd0d720f442d78b8500bd00560038067002611742588029002a00e2009c169050611745c08195046605bc0fe84df090a15e402c82270cee115a005c4a700610026000803101f6019400584a7000200c42438003001e00242588012801300c424380030002117400780390012137c02a8013802600dc115801f1e5214546c9403989b6016c26e400b800e019c091803101f605a41ba8007090e000c10b824d094e0c2400540318036003c000803105ba0b7c02286b9010a01da018c01b001e0004003815f00ca03d416d80671cea00c414181fd046603e2018c00100ca057c16d812b07820a7c009401b8002006c018815f00ca036a018c2dd05be1b7c6f48465015d006e07d8001000e037c007806505a6056400180370456007c7948d0d019a369200bc04b06020c32007c00701f6057c05b800f01be07ac6f4801b002e363c6d281491b59003e003800101f6057c05b8b3d02d20dd40138059005200c41e08533001d00c6253800101f60b4c001845d004e001c0af8f53016e0a0c014819502de089402c805b167a05a41ba82a90132137410f8df91d5a07fc0698078805301940af812b05b614ac02a402781f601940af80071ea60aa4013812b00c20b6a013c007016e0a0c0f381951cbe089407b805e800303ec0008027059e000c01480f3063e0292014c15f0052004c000853480530004003802901be00c400e40298002001c0138047059e00740af80730a5e00a43e3814702be004a014c003000e06dc018807d1a1a341c1218d14804f000400e815f000e0b6c07a812b061e39d4033807300461674089400185a60b540018029000200dc0138d9b1bbe05246e04037800636cc6c881491b75009e127825d043900060018c511892311c621802718a6141c1218453060208b40008f8880530b4c00182d5000e037c014803718a231246238c411886114c290828701621a6434b8c3f1cce13fc75482b300f6302c154815b184e18246224037800e037c01482d300060b540af8037007e36cc6c88d8100721484143869709fe01a40a986cb1a1500fe00380df049e114c0f68d7e806f0b54169803680530b4c00182d5004e00a401bcdb91b0e3704037801f007e330402682a90bfa01a4689402980060bbc6d98d910072061c6b8802902b6368c06680d71a16038465c402798a20bbc623400b84c23aac00540258446013c152812b0a42000a009c57d0101003e003816300ee07fc108800b80fa01e2003c1e501f6002c0ef800f02be0a747488213000d002e07d80d500261b0c00584a70195004e0ec82e70165002e0af82cf05a60a7a001c0fb015a002c0018c33002e009463b816902be2a246358a85189602fc1488c19004e040c1088005006e024401680ff013a019c091818b0026029a012cc7702d2057c6198c4b017e30642be8c8f06b200b4048821501c5004604e80ee8007000c15480248007002c0568011094e))) (q (q (ReplayFast.packedGroup 3 0x854002400d894e0044003800b1f160034000800903c200541498092802b004410a800e8027012406380348023129c003800b00ce01140018001002a001c005800101060004003800b00ce011400180110312006c0078f53001a010c009816904222e52008c0070016019c0228f8b1ea60034000823d00b203ac020808f04ae01ac00880488037003c003800b1ea6000414480830086057c0b482170afa129424f808d0036007c02c80e304f1007e003800b00ce011400180010312004c076825f01ee2a740be81c08037001c0058067008a000c000801580ae016c0c44013800e002c7a980010176138464b80c71ac5) (ReplayFast.packedGroup 2 0x1c0c480fd000604ac073815f04dd002603880058002001c0058067008a001400b852f001a002400680070016019c022800505ba005c00e80730a5e000402c808902a10036003800b00ce011400282dd002e00747a987c70002032400981c702c10016003800b1ea6019c000800f00220034021801302d2)) (q (ReplayFast.packedGroup 1 0x1e02c80018002000e25380a8800300240028003047a04ac00c80010012001c0028003047a13f413080fb003a1b8c2ce80b701c60092001c0050002) (ReplayFast.packedGroup 0 0x140008003000e0024126806309f9001e0038003012e0012004c01d01f5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22912 : (runProg 6 (evenMask 217) (s22912,get4 s22912 0) p22912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h80 h84 h88 h100 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u72 Z186 72) 84) 100)
  have u8 := (R u72 Z353 72)
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s22912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u12 Z1416 12),Z5743,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2421 109),Z6693,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3353,(R Z7648 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z491,Z5185,Z491,Z491⟩,⟨(R u93 Z1582 93),(R Z5996 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),(R (R Z6840 u68 68) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩,⟨⟨(R u70 Z715 70),Z5434,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1983,(R (R Z6317 u80 80) u104 104),Z1983,Z1983⟩,⟨(R (R Z2839 u103 103) u127 127),Z7285,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z3886⟩,⟨⟨(R Z1143 u88 88),(R Z5607 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u60 Z2254 60),Z6510,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7413 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5072 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1484 93),(R Z5810 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),(R Z6760 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩,⟨⟨Z528,Z5230,Z528,Z528⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2666 100),(R Z7176 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3707⟩,⟨⟨(R u12 Z790 12),Z5489,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u109 Z2116 109),Z6366,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2856,Z7323,Z2856,Z2856⟩,Z4172⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z5646 u127 127),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7432 u80 80) u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩,Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1500,Z5843,Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R (R Z6780 u68 68) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z7833,Z3540,Z3540⟩⟩,⟨⟨(R u12 Z567 12),(R Z5260 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1787 u36 36),Z6218,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2749,(R Z7197 u80 80),Z2749,Z2749⟩,Z3741⟩,⟨⟨Z934,Z5527,Z934,Z934⟩,⟨Z2177,Z6424,Z2177,Z2177⟩,⟨(R u113 Z2933 113),Z7351,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4234⟩,⟨⟨Z1336,Z5688,Z1336,Z1336⟩,⟨(R u45 Z2331 45),Z6594,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),(R Z7456 u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4616⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z5146,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u93 Z1533 93),(R Z5962 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6809 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589⟩,⟨⟨(R u12 Z584 12),Z5292,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u45 Z1873 45),Z6278,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2784,(R Z7240 u104 104),Z2784,Z2784⟩,Z3830⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z5576 u127 127),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z2213,(R Z6468 u88 88),Z2213,Z2213⟩,⟨(R Z2994 u124 124),Z7386,(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4367 u127 127)⟩,⟨⟨Z1377,Z5723,Z1377,Z1377⟩,⟨(R u109 Z2363 109),Z6645,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7481 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4730 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u12 Z1425 12),(R Z5749 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u64 Z2451 64),(R Z6748 u68 68),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3363,(R (R Z7665 u88 88) u104 104),Z3363,Z3363⟩⟩,⟨⟨Z503,Z5208,Z503,Z503⟩,⟨(R Z1604 u127 127),(R (R Z6000 u68 68) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),(R (R Z6857 u68 68) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3671⟩,⟨⟨(R Z746 u7 7),Z5441,(R Z746 u7 7),(R Z746 u7 7)⟩,⟨Z2032,(R Z6328 u80 80),Z2032,Z2032⟩,⟨Z2844,(R Z7296 u80 80),Z2844,Z2844⟩,Z4130⟩,⟨⟨(R Z1172 u7 7),Z5623,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2269,Z6518,Z2269,Z2269⟩,⟨(R u60 Z3055 60),(R Z7419 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩,Z4495⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5093,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u93 Z1488 93),(R Z5819 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z6765 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7798 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z554,Z5242,Z554,Z554⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z7181,Z2681,Z2681⟩,Z3713⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5498 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨(R u64 Z2860 64),(R Z7332 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩,Z4184⟩,⟨⟨(R u93 Z1281 93),Z5657,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3076 60),(R Z7437 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5127,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1505 29),(R Z5852 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),(R (R Z6784 u68 68) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨(R u12 Z571 12),Z5264,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u100 Z1799 100),Z6238,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2762,(R Z7207 u104 104),Z2762,Z2762⟩,Z3761⟩,⟨⟨(R u84 Z970 84),Z5533,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2184,Z6434,Z2184,Z2184⟩,⟨Z2956,(R Z7370 u104 104),Z2956,Z2956⟩,Z4247⟩,⟨⟨Z1348,Z5696,Z1348,Z1348⟩,⟨(R u45 Z2335 45),(R Z6612 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3216 64),(R (R Z7462 u80 80) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩,(R Z4631 u103 103)⟩⟩,⟨⟨⟨Z406,(R Z5165 u103 103),Z406,Z406⟩,⟨(R u29 Z1554 29),(R Z5978 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R (R Z6820 u68 68) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5297 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6294 u80 80),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2796,Z7246,Z2796,Z2796⟩,Z3861⟩,⟨⟨(R u29 Z1044 29),(R Z5583 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2223,(R Z6478 u88 88),Z2223,Z2223⟩,⟨(R u60 Z3004 60),Z7395,(R u60 Z3004 60),(R u60 Z3004 60)⟩,Z4414⟩,⟨⟨Z1391,(R Z5727 u103 103),Z1391,Z1391⟩,⟨(R u45 Z2383 45),Z6660,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7504 u88 88) u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5061,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1441 84),Z5797,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2457,(R (R Z6752 u68 68) u88 88),Z2457,Z2457⟩,⟨Z3437,(R Z7680 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z508 u76 76),Z5215,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u64 Z1626 64),(R Z6008 u68 68),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2615 113),(R Z6864 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3682⟩,⟨⟨(R u71 Z767 71),(R Z5453 u127 127),(R u71 Z767 71),(R u71 Z767 71)⟩,⟨(R Z2051 u36 36),(R Z6341 u80 80),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u64 Z2848 64),(R Z7300 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4146⟩,⟨⟨(R u71 Z1193 71),(R (R Z5631 u103 103) u127 127),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6534,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7424 u80 80) u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5097,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1492 93),(R Z5824 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R Z6770 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R Z7805 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z558,Z5247,Z558,Z558⟩,⟨Z1712,Z6196,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R Z7188 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5505 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2154,(R Z6402 u88 88),Z2154,Z2154⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7337 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,Z4202⟩,⟨⟨(R u93 Z1293 93),(R Z5662 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),Z6576,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7442 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z5136,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u29 Z1509 29),Z5864,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),(R (R Z6788 u68 68) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3564⟩,⟨⟨(R u12 Z576 12),Z5281,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u100 Z1847 100),Z6252,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2774,(R Z7227 u88 88),Z2774,Z2774⟩,Z3793⟩,⟨⟨Z982,Z5540,Z982,Z982⟩,⟨Z2197,Z6444,Z2197,Z2197⟩,⟨Z2965,(R Z7374 u104 104),Z2965,Z2965⟩,Z4318⟩,⟨⟨Z1355,(R Z5701 u127 127),Z1355,Z1355⟩,⟨(R u45 Z2339 45),(R Z6624 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3267 64),(R Z7468 u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩,Z4655⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z5171 u103 103) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),(R (R Z5983 u68 68) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),(R (R Z6825 u68 68) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5302 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1946 u6 6),(R Z6307 u80 80),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2810,(R Z7265 u104 104),Z2810,Z2810⟩,Z3875⟩,⟨⟨(R Z1091 u69 69),Z5594,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2237,(R Z6486 u88 88),Z2237,Z2237⟩,⟨Z3015,(R Z7401 u80 80),Z3015,Z3015⟩,Z4444⟩,⟨⟨Z1406,Z5733,Z1406,Z1406⟩,⟨(R u45 Z2393 45),Z6676,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,(R Z7539 u104 104),Z3320,Z3320⟩,Z4696⟩⟩⟩,⟨⟨⟨⟨Z35,Z5067,Z35,Z35⟩,⟨(R u29 Z1468 29),Z5803,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R Z6756 u68 68) u104 104),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨Z3454,Z7725,Z3454,Z3454⟩⟩,⟨⟨Z512,(R Z5221 u127 127),Z512,Z512⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6018 u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6875 u68 68),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3690⟩,⟨⟨(R u12 Z783 12),(R Z5463 u127 127),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨Z2852,(R Z7308 u88 88),Z2852,Z2852⟩,Z4164⟩,⟨⟨Z1205,Z5639,Z1205,Z1205⟩,⟨(R u45 Z2302 45),Z6544,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z7428 u80 80) u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩,Z4527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5110,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1496 93),(R (R Z5831 u103 103) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z6775 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,Z7819,Z3501,Z3501⟩⟩,⟨⟨(R Z562 u76 76),Z5254,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u100 Z1749 100),Z6210,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2720 113),(R Z7192 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩,⟨⟨(R Z907 u20 20),Z5517,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2159,Z6414,Z2159,Z2159⟩,⟨Z2916,Z7344,Z2916,Z2916⟩,(R Z4222 u103 103)⟩,⟨⟨Z1322,(R Z5681 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3169 64),(R Z7448 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩,Z4603⟩⟩,⟨⟨⟨(R u72 (R u70 Z288 70) 72),Z5141,(R u72 (R u70 Z288 70) 72),(R u72 (R u70 Z288 70) 72)⟩,⟨(R u93 Z1529 93),Z5899,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R (R Z6794 u68 68) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩,⟨⟨(R u12 Z580 12),(R Z5286 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z6270,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨Z2780,(R Z7232 u88 88),Z2780,Z2780⟩,Z3800⟩,⟨⟨(R u84 Z1024 84),(R (R Z5565 u103 103) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2209,(R Z6458 u88 88),Z2209,Z2209⟩,⟨Z2989,Z7380,Z2989,Z2989⟩,Z4352⟩,⟨⟨Z1368,(R Z5717 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2359 109),Z6636,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7474 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩,Z4667⟩⟩,⟨⟨⟨(R u12 Z472 12),(R Z5177 u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1568 29),(R Z5989 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R Z6832 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩,⟨⟨Z694,Z5308,Z694,Z694⟩,⟨(R u70 Z1960 70),(R Z6313 u80 80),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2835 u127 127),Z7278,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3881⟩,⟨⟨Z1108,Z5602,Z1108,Z1108⟩,⟨(R u12 Z2246 12),Z6498,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7407 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,Z4455⟩,⟨⟨Z1410,Z5738,Z1410,Z1410⟩,⟨(R u45 Z2397 45),Z6683,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3337,(R Z7543 u104 104),Z3337,Z3337⟩,(R Z4706 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4718 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u60 Z1417 60),Z5745,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6694,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3357,(R (R Z7661 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z492,(R Z5186 u127 127),Z492,Z492⟩,⟨(R u93 Z1590 93),(R (R Z5997 u68 68) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z6843 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3645⟩,⟨⟨(R Z720 u80 80),Z5436,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1994,(R (R Z6319 u80 80) u104 104),Z1994,Z1994⟩,⟨Z2840,Z7288,Z2840,Z2840⟩,Z4122⟩,⟨⟨Z1148,Z5618,Z1148,Z1148⟩,⟨(R u12 Z2255 12),Z6512,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3051 u127 127),(R Z7414 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5088,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1485 93),Z5812,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),(R Z6761 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z7776,Z3462,Z3462⟩⟩,⟨⟨Z531,Z5231,Z531,Z531⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2667 84),Z7177,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3708⟩,⟨⟨(R u12 Z796 12),Z5490,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u109 Z2122 109),Z6368,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2857 64),(R Z7324 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z4175⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z5648,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2315 109),Z6554,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7434 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩,Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5123,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1501 29),(R Z5846 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z7835,Z3542,Z3542⟩⟩,⟨⟨(R u12 Z568 12),Z5261,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1788 u36 36),Z6220,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,(R Z7198 u80 80),Z2750,Z2750⟩,Z3756⟩,⟨⟨(R Z959 u20 20),Z5528,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7354 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4235⟩,⟨⟨Z1343,(R Z5692 u127 127),Z1343,Z1343⟩,⟨(R u45 Z2332 45),Z6596,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R Z7457 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),(R Z5147 u127 127),(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u93 Z1535 93),(R Z5966 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),(R (R Z6810 u68 68) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩,⟨⟨(R u12 Z585 12),Z5293,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u45 Z1880 45),Z6280,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2785,Z7241,Z2785,Z2785⟩,Z3837⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z5577,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z2214,(R Z6472 u88 88),Z2214,Z2214⟩,⟨(R Z2995 u124 124),Z7388,(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4403⟩,⟨⟨Z1380,(R Z5724 u127 127),Z1380,Z1380⟩,⟨(R u109 Z2364 109),Z6648,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7484 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4731 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5752 u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2453,(R (R Z6749 u68 68) u80 80),Z2453,Z2453⟩,⟨Z3365,(R Z7673 u88 88),Z3365,Z3365⟩⟩,⟨⟨Z504,Z5209,Z504,Z504⟩,⟨Z1606,(R Z6001 u68 68),Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R (R Z6858 u68 68) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩,⟨⟨Z747,(R Z5442 u127 127),Z747,Z747⟩,⟨Z2033,(R Z6330 u80 80),Z2033,Z2033⟩,⟨(R u64 Z2845 64),(R Z7297 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z4138⟩,⟨⟨(R u71 Z1186 71),(R Z5624 u127 127),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u100 Z2270 100),Z6520,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3056 60),(R Z7420 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩,Z4496⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5094 u103 103),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u93 Z1489 93),(R Z5821 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z6766 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3472,(R Z7801 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z555,Z5243,Z555,Z555⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6186 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),Z7183,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5499,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2144,Z6382,Z2144,Z2144⟩,⟨Z2867,(R Z7334 u88 88),Z2867,Z2867⟩,(R Z4186 u127 127)⟩,⟨⟨(R u93 Z1286 93),Z5658,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7439 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5132,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1506 29),(R Z5856 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z6785 u68 68) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨(R u12 Z572 12),Z5266,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u100 Z1800 100),Z6242,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2768,Z7212,Z2768,Z2768⟩,Z3763⟩,⟨⟨(R u84 Z971 84),(R Z5534 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2185,Z6438,Z2185,Z2185⟩,⟨(R u60 Z2958 60),(R Z7371 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4250 u127 127)⟩,⟨⟨Z1349,(R Z5697 u127 127),Z1349,Z1349⟩,⟨(R u45 Z2336 45),(R Z6614 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,(R (R Z7463 u80 80) u104 104),Z3237,Z3237⟩,(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5166 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),(R Z5980 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z6821 u68 68) u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3596⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5298,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1924,(R Z6298 u80 80),Z1924,Z1924⟩,⟨Z2797,Z7254,Z2797,Z2797⟩,Z3866⟩,⟨⟨(R u93 Z1070 93),(R Z5586 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2224,(R Z6480 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3005 60),(R Z7398 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4418 u127 127)⟩,⟨⟨Z1394,(R Z5728 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2384 45),Z6662,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3284 64),(R Z7514 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1444 84),Z5798,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6753 u68 68),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3439,(R Z7683 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z509 u76 76),Z5217,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1627,(R Z6010 u68 68),Z1627,Z1627⟩,⟨(R u113 Z2616 113),(R Z6865 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩,⟨⟨(R Z773 u80 80),Z5455,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6342 u80 80),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u64 Z2849 64),(R Z7302 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z4147⟩,⟨⟨(R u71 Z1194 71),Z5633,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),(R (R Z7425 u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩,Z4519⟩⟩,⟨⟨⟨Z88,Z5098,Z88,Z88⟩,⟨(R u93 Z1493 93),(R Z5826 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R (R Z6771 u68 68) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R Z7808 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z559 u76 76),(R Z5250 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1733 u36 36),Z6198,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2713 113),(R Z7189 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3722⟩,⟨⟨Z883,(R Z5508 u127 127),Z883,Z883⟩,⟨Z2156,(R Z6404 u88 88),Z2156,Z2156⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7338 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,Z4210⟩,⟨⟨Z1304,Z5675,Z1304,Z1304⟩,⟨(R u109 Z2323 109),Z6578,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7444 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R Z5137 u127 127),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u29 Z1510 29),(R Z5865 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2528 49),(R (R Z6789 u68 68) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨(R u12 Z577 12),Z5283,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u100 Z1852 100),Z6254,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2775,(R Z7228 u88 88),Z2775,Z2775⟩,Z3794⟩,⟨⟨Z988,(R Z5541 u127 127),Z988,Z988⟩,⟨Z2198,(R Z6452 u88 88),Z2198,Z2198⟩,⟨Z2978,(R Z7375 u104 104),Z2978,Z2978⟩,Z4336⟩,⟨⟨Z1356,Z5703,Z1356,Z1356⟩,⟨(R u109 Z2356 109),Z6631,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3268 64),(R Z7469 u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩,Z4656⟩⟩,⟨⟨⟨Z455,Z5173,Z455,Z455⟩,⟨(R u29 Z1565 29),(R (R Z5984 u68 68) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2577 49),(R (R Z6826 u68 68) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩,⟨⟨Z671,Z5303,Z671,Z671⟩,⟨(R Z1948 u6 6),(R Z6309 u80 80),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2817,(R Z7267 u104 104),Z2817,Z2817⟩,Z3876⟩,⟨⟨Z1095,Z5596,Z1095,Z1095⟩,⟨Z2241,(R Z6488 u88 88),Z2241,Z2241⟩,⟨Z3018,(R Z7402 u80 80),Z3018,Z3018⟩,Z4450⟩,⟨⟨Z1407,Z5734,Z1407,Z1407⟩,⟨(R u45 Z2394 45),Z6680,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R Z7540 u104 104),Z3328,Z3328⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5068,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1473 29),Z5805,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R Z6757 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,Z7734,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z518 12),Z5224,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6020 u68 68),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u100 Z2660 100),(R Z6876 u68 68),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3691⟩,⟨⟨(R u12 Z784 12),Z5475,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u45 Z2084 45),(R Z6354 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,(R Z7312 u104 104),Z2853,Z2853⟩,Z4167⟩,⟨⟨Z1210,(R Z5642 u127 127),Z1210,Z1210⟩,⟨(R u45 Z2303 45),Z6546,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7429 u80 80) u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩,Z4530⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5111,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1497 93),(R (R Z5834 u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R Z6776 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z7820,Z3505,Z3505⟩⟩,⟨⟨(R Z563 u76 76),Z5256,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u100 Z1753 100),Z6212,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2734,(R Z7193 u80 80),Z2734,Z2734⟩,Z3737⟩,⟨⟨(R u84 Z920 84),Z5519,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2160,Z6416,Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R Z7345 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4223 u103 103)⟩,⟨⟨Z1327,(R Z5682 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2328 109),Z6588,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z7449 u80 80),Z3183,Z3183⟩,Z4604⟩⟩,⟨⟨⟨(R u72 (R u70 Z289 70) 72),Z5142,(R u72 (R u70 Z289 70) 72),(R u72 (R u70 Z289 70) 72)⟩,⟨(R u93 Z1530 93),(R Z5907 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),(R (R Z6798 u68 68) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3574⟩,⟨⟨(R u12 Z581 12),(R Z5288 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z6272,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2781,(R Z7233 u88 88),Z2781,Z2781⟩,Z3813⟩,⟨⟨(R u84 Z1030 84),Z5568,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2210,(R Z6460 u88 88),Z2210,Z2210⟩,⟨Z2990,Z7381,Z2990,Z2990⟩,Z4356⟩,⟨⟨Z1369,Z5719,Z1369,Z1369⟩,⟨(R u109 Z2360 109),Z6638,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3272 64),(R Z7475 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩,Z4668⟩⟩,⟨⟨⟨(R u12 Z474 12),Z5179,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1569 29),(R Z5990 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),(R Z6834 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨(R Z695 u6 6),(R Z5309 u127 127),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1967,(R Z6314 u80 80),Z1967,Z1967⟩,⟨(R Z2836 u103 103),Z7280,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3882⟩,⟨⟨(R Z1119 u6 6),Z5603,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u60 Z2248 60),Z6500,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7408 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,Z4462⟩,⟨⟨Z1411,Z5739,Z1411,Z1411⟩,⟨(R u45 Z2398 45),Z6684,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R Z7544 u104 104),Z3339,Z3339⟩,(R Z4707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4719 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u12 Z1419 12),(R Z5746 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,⟨Z3359,(R (R Z7662 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z495,(R Z5189 u127 127),Z495,Z495⟩,⟨(R u93 Z1591 93),(R (R Z5998 u68 68) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),(R (R Z6848 u68 68) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩,⟨⟨Z724,Z5438,Z724,Z724⟩,⟨(R Z2001 u7 7),(R Z6321 u80 80),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2841,Z7290,Z2841,Z2841⟩,Z4123⟩,⟨⟨Z1149,Z5620,Z1149,Z1149⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6514,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7415 u80 80) u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5090,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1486 93),(R Z5813 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),(R Z6762 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3463,Z7789,Z3463,Z3463⟩⟩,⟨⟨Z550,(R Z5234 u127 127),Z550,Z550⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6174 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 (R u84 Z2670 84) 100),Z7179,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩,Z3710⟩,⟨⟨(R Z801 u8 8),(R Z5493 u127 127),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u109 Z2128 109),(R Z6369 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2858 64),Z7326,(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z4182⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R Z5649 u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2316 109),Z6556,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7435 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩,Z4538⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5125,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u29 Z1502 29),Z5848,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),(R (R Z6782 u68 68) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3543,Z7844,Z3543,Z3543⟩⟩,⟨⟨(R u12 Z569 12),Z5262,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1789 u36 36),Z6228,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2754,(R Z7200 u80 80),Z2754,Z2754⟩,Z3758⟩,⟨⟨(R Z960 u20 20),Z5530,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2182,Z6428,Z2182,Z2182⟩,⟨Z2942,Z7360,Z2942,Z2942⟩,Z4236⟩,⟨⟨Z1345,Z5693,Z1345,Z1345⟩,⟨(R u45 Z2333 45),(R Z6608 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),(R Z7459 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5161,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R u93 Z1536 93),(R (R Z5970 u68 68) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2554 113),(R (R Z6818 u68 68) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3593⟩,⟨⟨(R u12 Z588 12),Z5294,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u45 Z1886 45),Z6284,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2786,Z7243,Z2786,Z2786⟩,Z3854⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z5579,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z2217,(R Z6474 u88 88),Z2217,Z2217⟩,⟨(R Z2996 u124 124),Z7390,(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4404⟩,⟨⟨Z1383,(R Z5725 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2365 109),Z6654,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7486 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4732 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5792 u103 103),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u64 Z2454 64),(R Z6750 u68 68),(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3433,(R Z7674 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z506 u76 76),Z5211,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1623,(R Z6002 u68 68),Z1623,Z1623⟩,⟨(R u113 Z2613 113),(R (R Z6859 u68 68) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3674⟩,⟨⟨(R Z748 u7 7),Z5449,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z2038,(R Z6332 u80 80),Z2038,Z2038⟩,⟨Z2846,(R Z7298 u80 80),Z2846,Z2846⟩,Z4140⟩,⟨⟨(R u71 Z1190 71),(R Z5628 u103 103),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u100 Z2273 100),Z6524,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7421 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1490 93),(R (R Z5822 u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R (R Z6767 u68 68) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7803 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z556,Z5245,Z556,Z556⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6190,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2687 49),Z7184,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5501,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2150,Z6386,Z2150,Z2150⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7335 u88 88) u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,(R Z4187 u127 127)⟩,⟨⟨(R u93 Z1287 93),Z5659,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),(R Z6570 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7440 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4548⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z5133,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u29 Z1507 29),(R Z5859 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R (R Z6786 u68 68) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3550⟩,⟨⟨(R u12 Z573 12),(R Z5267 u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1817 u103 103),Z6244,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2769,(R Z7219 u104 104),Z2769,Z2769⟩,Z3765⟩,⟨⟨(R u84 Z972 84),Z5537,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2187,Z6440,Z2187,Z2187⟩,⟨(R u60 Z2959 60),(R Z7372 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4251 u127 127)⟩,⟨⟨Z1353,Z5698,Z1353,Z1353⟩,⟨(R u45 Z2337 45),(R Z6616 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z7464 u80 80) u104 104),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩,(R (R Z4647 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5168 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1556 29),(R (R Z5981 u68 68) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R (R Z6823 u68 68) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5299,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1925,(R (R Z6302 u80 80) u88 88),Z1925,Z1925⟩,⟨Z2803,(R Z7257 u104 104),Z2803,Z2803⟩,Z3868⟩,⟨⟨(R u93 Z1077 93),Z5587,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2225,(R Z6482 u88 88),Z2225,Z2225⟩,⟨(R u60 Z3006 60),(R (R Z7399 u80 80) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4420 u127 127)⟩,⟨⟨Z1395,(R Z5730 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z6664,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,(R Z7523 u104 104),Z3318,Z3318⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1450 84),Z5800,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6754 u68 68),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3451,Z7716,Z3451,Z3451⟩⟩,⟨⟨Z510,Z5218,Z510,Z510⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6014 u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6872 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩,⟨⟨(R u12 Z778 12),Z5459,(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6343 u80 80),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2850,(R Z7303 u80 80),Z2850,Z2850⟩,Z4148⟩,⟨⟨(R Z1196 u88 88),Z5636,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2298 45),(R Z6538 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),(R (R (R Z7426 u80 80) u88 88) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5100,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1494 93),(R (R Z5827 u103 103) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z6772 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z7810 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z560 u76 76),Z5251,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1735 u36 36),Z6206,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2714 113),(R (R Z7190 u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3724⟩,⟨⟨(R Z904 u20 20),Z5510,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z2157,Z6408,Z2157,Z2157⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7340 u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,Z4211⟩,⟨⟨Z1307,Z5676,Z1307,Z1307⟩,⟨(R u109 Z2324 109),Z6580,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7445 u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4595⟩⟩,⟨⟨⟨(R u72 (R u70 Z286 70) 72),Z5139,(R u72 (R u70 Z286 70) 72),(R u72 (R u70 Z286 70) 72)⟩,⟨(R u93 Z1527 93),(R Z5868 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R (R Z6790 u68 68) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3568⟩,⟨⟨(R u12 Z578 12),(R Z5284 u127 127),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u100 Z1858 100),Z6256,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2776,(R Z7229 u88 88),Z2776,Z2776⟩,Z3795⟩,⟨⟨(R u84 Z1017 84),(R Z5558 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2204,(R Z6454 u88 88),Z2204,Z2204⟩,⟨Z2979,Z7377,Z2979,Z2979⟩,Z4347⟩,⟨⟨Z1358,(R Z5704 u127 127),Z1358,Z1358⟩,⟨(R u109 Z2357 109),Z6632,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7470 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩,Z4659⟩⟩,⟨⟨⟨Z459,Z5174,Z459,Z459⟩,⟨(R u29 Z1566 29),(R Z5986 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R (R Z6827 u68 68) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩,⟨⟨(R Z692 u6 6),Z5305,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1949 u6 6),(R Z6310 u80 80),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2820,(R Z7268 u104 104),Z2820,Z2820⟩,Z3879⟩,⟨⟨Z1096,(R Z5597 u127 127),Z1096,Z1096⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨Z3041,(R (R Z7403 u80 80) u104 104),Z3041,Z3041⟩,Z4451⟩,⟨⟨Z1408,Z5736,Z1408,Z1408⟩,⟨(R u45 Z2395 45),Z6681,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R Z7541 u104 104),Z3333,Z3333⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5069,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1476 29),(R Z5806 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2491 49),(R Z6758 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R Z7745 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z519 12),(R Z5227 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6022 u68 68),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u84 Z2661 84),(R Z6879 u68 68),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3692⟩,⟨⟨Z787,(R Z5480 u127 127),Z787,Z787⟩,⟨(R u109 Z2110 109),Z6358,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2854 64),Z7318,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4170⟩,⟨⟨Z1216,Z5643,Z1216,Z1216⟩,⟨(R u45 Z2308 45),Z6548,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u60 Z3066 60),(R (R Z7430 u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5114 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1498 93),(R (R Z5837 u103 103) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R Z6777 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7821,Z3506,Z3506⟩⟩,⟨⟨Z564,(R Z5257 u127 127),Z564,Z564⟩,⟨Z1763,Z6214,Z1763,Z1763⟩,⟨Z2745,(R (R Z7194 u80 80) u104 104),Z2745,Z2745⟩,Z3738⟩,⟨⟨(R u84 Z924 84),(R Z5520 u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2162,(R Z6418 u104 104),Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z7346,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4227⟩,⟨⟨Z1330,(R Z5685 u103 103),Z1330,Z1330⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨Z3201,(R Z7451 u80 80),Z3201,Z3201⟩,Z4608⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5143,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u93 Z1531 93),(R Z5923 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R Z6803 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨(R u12 Z582 12),(R Z5290 u103 103),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u104 104),Z6274,(R (R u100 (R Z1869 u68 68) 100) u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104)⟩,⟨Z2782,(R Z7234 u88 88),Z2782,Z2782⟩,Z3821⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z5571 u127 127),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z2211,(R (R Z6462 u88 88) u104 104),Z2211,Z2211⟩,⟨Z2991,Z7383,Z2991,Z2991⟩,Z4362⟩,⟨⟨Z1370,Z5720,Z1370,Z1370⟩,⟨(R u109 Z2361 109),Z6640,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3273 64),(R Z7477 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u12 Z475 12),(R Z5182 u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1580 93),(R Z5993 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),(R Z6835 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩,⟨⟨(R Z696 u6 6),(R Z5312 u127 127),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u70 Z1969 70),(R Z6315 u80 80),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7283,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z3883⟩,⟨⟨(R u70 Z1131 70),Z5604,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u12 Z2249 12),(R Z6504 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7409 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,Z4464⟩,⟨⟨Z1412,Z5741,Z1412,Z1412⟩,⟨(R u109 Z2409 109),Z6690,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,Z7559,Z3351,Z3351⟩,(R Z4708 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4720 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5748,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u64 Z2447 64),Z6704,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3361,(R (R Z7663 u88 88) u104 104),Z3361,Z3361⟩⟩,⟨⟨Z502,(R Z5192 u127 127),Z502,Z502⟩,⟨(R u93 Z1593 93),(R (R Z5999 u68 68) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R Z6851 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩,⟨⟨(R Z745 u7 7),Z5439,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R Z2003 u7 7),(R Z6323 u80 80),(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨Z2843,(R (R Z7295 u80 80) u88 88),Z2843,Z2843⟩,Z4124⟩,⟨⟨Z1155,Z5621,Z1155,Z1155⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6516,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3054 60),(R Z7418 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4494⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5091,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u93 Z1487 93),(R Z5816 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R (R Z6764 u68 68) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7797 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z551,Z5240,Z551,Z551⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 (R u84 Z2673 84) 100),(R Z7180 u104 104),(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩,Z3712⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5497,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2133,Z6374,Z2133,Z2133⟩,⟨Z2859,Z7330,Z2859,Z2859⟩,Z4183⟩,⟨⟨(R u29 Z1255 29),(R Z5652 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),Z6558,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3072 60),(R (R Z7436 u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩,Z4540⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5126 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1503 29),(R Z5849 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,(R (R Z6783 u68 68) u80 80),Z2522,Z2522⟩,⟨Z3545,Z7846,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z570 12),Z5263,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1791,(R Z6235 u80 80),Z1791,Z1791⟩,⟨Z2755,(R Z7203 u88 88),Z2755,Z2755⟩,Z3759⟩,⟨⟨(R u84 Z967 84),(R Z5531 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2183,Z6430,Z2183,Z2183⟩,⟨Z2946,(R Z7362 u104 104),Z2946,Z2946⟩,Z4246⟩,⟨⟨Z1347,Z5694,Z1347,Z1347⟩,⟨(R u45 Z2334 45),(R Z6610 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R (R Z7461 u80 80) u104 104),Z3209,Z3209⟩,(R Z4630 u103 103)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z5164 u127 127),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1553,(R Z5974 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R (R Z6819 u68 68) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3594⟩,⟨⟨Z618,Z5296,Z618,Z618⟩,⟨(R u109 Z1905 109),Z6288,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2795,Z7245,Z2795,Z2795⟩,Z3858⟩,⟨⟨Z1042,(R Z5580 u127 127),Z1042,Z1042⟩,⟨Z2220,(R Z6476 u88 88),Z2220,Z2220⟩,⟨(R Z2998 u124 124),Z7393,(R Z2998 u124 124),(R Z2998 u124 124)⟩,Z4408⟩,⟨⟨Z1388,(R Z5726 u103 103),Z1388,Z1388⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7493 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1440,(R (R Z5795 u103 103) u127 127),Z1440,Z1440⟩,⟨(R u64 Z2455 64),(R Z6751 u68 68),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3434,(R Z7678 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z507 u76 76),Z5213,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u64 Z1624 64),(R Z6006 u68 68),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2614 113),(R (R Z6861 u68 68) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩,⟨⟨(R Z750 u7 7),Z5452,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z2044,(R Z6334 u80 80),Z2044,Z2044⟩,⟨Z2847,(R (R Z7299 u80 80) u104 104),Z2847,Z2847⟩,Z4142⟩,⟨⟨(R u71 Z1191 71),(R Z5630 u103 103),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R u100 Z2279 100),Z6528,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7423 u80 80) u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1491 93),(R Z5823 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R Z6768 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7804 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z557,(R Z5246 u127 127),Z557,Z557⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6194,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2688 49),Z7185,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5502 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2151,Z6390,Z2151,Z2151⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7336 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4188 u127 127)⟩,⟨⟨(R u93 Z1292 93),Z5661,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),(R Z6572 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7441 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u7 7),Z5134,(R (R Z218 u6 6) u7 7),(R (R Z218 u6 6) u7 7)⟩,⟨(R u29 Z1508 29),(R Z5862 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R (R Z6787 u68 68) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3563⟩,⟨⟨(R u12 Z574 12),Z5280,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u100 Z1846 100),(R Z6246 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2771,Z7222,Z2771,Z2771⟩,Z3767⟩,⟨⟨Z980,Z5538,Z980,Z980⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R Z7373 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4252 u127 127)⟩,⟨⟨Z1354,Z5700,Z1354,Z1354⟩,⟨(R u45 Z2338 45),(R Z6620 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3266 64),(R (R Z7466 u80 80) u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩,Z4651⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5170 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1557 29),(R (R Z5982 u68 68) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,(R (R Z6824 u68 68) u88 88),Z2575,Z2575⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5301,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1936,(R Z6306 u80 80),Z1936,Z1936⟩,⟨Z2807,Z7262,Z2807,Z2807⟩,Z3873⟩,⟨⟨(R u93 Z1083 93),Z5593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2235,(R Z6484 u88 88),Z2235,Z2235⟩,⟨(R u60 Z3009 60),(R Z7400 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4422⟩,⟨⟨Z1396,(R (R Z5731 u103 103) u127 127),Z1396,Z1396⟩,⟨(R u45 Z2386 45),Z6668,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R Z7531 u104 104),Z3319,Z3319⟩,Z4695⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5065 u103 103),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5801 u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6755 u68 68),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨Z3452,Z7723,Z3452,Z3452⟩⟩,⟨⟨(R Z511 u76 76),Z5220,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6016 u68 68),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2628,(R Z6874 u68 68),Z2628,Z2628⟩,Z3689⟩,⟨⟨Z781,Z5460,Z781,Z781⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6344 u80 80),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u64 Z2851 64),(R Z7305 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4155⟩,⟨⟨Z1203,Z5638,Z1203,Z1203⟩,⟨(R u45 Z2300 45),Z6542,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7427 u80 80) u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩,(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5101 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1495 93),(R Z5830 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R Z6774 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z7813 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z561 u76 76),Z5253,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1736 u36 36),Z6208,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2719 113),(R Z7191 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩,⟨⟨(R Z906 u20 20),Z5516,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2158,Z6410,Z2158,Z2158⟩,⟨Z2893,(R Z7341 u88 88),Z2893,Z2893⟩,Z4212⟩,⟨⟨Z1321,(R Z5679 u127 127),Z1321,Z1321⟩,⟨(R u109 Z2325 109),Z6582,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7446 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4599⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R Z5140 u103 103),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u93 Z1528 93),(R Z5871 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R (R Z6791 u68 68) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3569⟩,⟨⟨(R u12 Z579 12),(R Z5285 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6258,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2778,(R (R Z7230 u88 88) u104 104),Z2778,Z2778⟩,Z3799⟩,⟨⟨(R u84 Z1019 84),(R Z5560 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2207,(R Z6456 u88 88),Z2207,Z2207⟩,⟨Z2982,Z7379,Z2982,Z2982⟩,Z4351⟩,⟨⟨Z1360,(R Z5707 u127 127),Z1360,Z1360⟩,⟨(R u109 Z2358 109),Z6634,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7472 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩,Z4666⟩⟩,⟨⟨⟨(R u12 Z471 12),Z5176,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1567 29),(R Z5988 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R Z6831 u68 68) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨(R Z693 u6 6),(R Z5306 u127 127),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u70 Z1957 70),(R Z6311 u80 80),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7269 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z3880⟩,⟨⟨Z1099,Z5601,Z1099,Z1099⟩,⟨(R u60 Z2245 60),Z6496,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3045,(R Z7406 u80 80),Z3045,Z3045⟩,Z4452⟩,⟨⟨Z1409,(R Z5737 u127 127),Z1409,Z1409⟩,⟨(R u45 Z2396 45),Z6682,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3335,(R Z7542 u104 104),Z3335,Z3335⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5071,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1483 29),Z5807,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2493 49),(R Z6759 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,Z7752,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z522 12),Z5228,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6024 u68 68),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u100 (R u84 Z2664 84) 100),(R Z7173 u80 80),(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩,Z3694⟩,⟨⟨(R u12 Z789 12),(R (R Z5487 u103 103) u127 127),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u109 Z2115 109),Z6362,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2855 64),(R Z7320 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩,Z4171⟩,⟨⟨(R (R Z1222 u8 8) u20 20),Z5645,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3067 60),(R (R Z7431 u80 80) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5116,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1499 93),Z5839,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R (R Z6779 u68 68) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z7825,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z566 12),Z5259,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1765,Z6216,Z1765,Z1765⟩,⟨Z2748,(R Z7195 u80 80),Z2748,Z2748⟩,Z3739⟩,⟨⟨(R u84 Z925 84),Z5526,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7349,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4231⟩,⟨⟨Z1333,(R (R Z5686 u103 103) u127 127),Z1333,Z1333⟩,⟨(R u45 Z2330 45),Z6592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u128 128),(R (R Z7453 u80 80) u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4615⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z5144,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u93 Z1532 93),Z5939,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R (R Z6806 u68 68) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3578⟩,⟨⟨(R u12 Z583 12),(R (R Z5291 u103 103) u127 127),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),Z6276,(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,⟨Z2783,(R Z7235 u88 88),Z2783,Z2783⟩,Z3823⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5573,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2212,(R Z6466 u88 88),Z2212,Z2212⟩,⟨(R Z2993 u124 124),Z7385,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4364⟩,⟨⟨Z1374,Z5721,Z1374,Z1374⟩,⟨(R u109 Z2362 109),Z6644,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7479 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z478,Z5183,Z478,Z478⟩,⟨(R u93 Z1581 93),(R Z5994 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R Z6836 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩,⟨⟨(R u70 Z714 70),Z5426,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1971 u104 104),(R Z6316 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7284,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z3885⟩,⟨⟨(R u70 Z1140 70),Z5606,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6508,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3049 u124 124),(R (R Z7411 u80 80) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4466 u127 127)⟩,⟨⟨Z1413,(R Z5742 u127 127),Z1413,Z1413⟩,⟨(R u109 Z2412 109),Z6692,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7625,Z3352,Z3352⟩,Z4714⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22912 ok22912)
