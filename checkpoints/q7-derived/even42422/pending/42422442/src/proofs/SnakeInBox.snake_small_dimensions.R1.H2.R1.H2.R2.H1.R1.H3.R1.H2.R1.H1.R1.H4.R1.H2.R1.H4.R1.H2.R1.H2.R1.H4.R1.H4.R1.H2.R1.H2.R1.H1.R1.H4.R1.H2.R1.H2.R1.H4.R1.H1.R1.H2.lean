import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s27516 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 954842291477438480) (lf 548871) (lf 548871)) (node (lf 1062944631225090188) (lf 7379517383576880857140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448785) (lf 1153035863212032012) (lf 5436448785) (lf 5436448785)) (lf 68727329300533)) (node (node (lf 9961448974183116652550) (lf 6715389541134645952528) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 1130493675550572552) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 8560226081394077073430) (lf 1843401) (lf 1843401)) (lf 2072827)) (node (node (lf 31338296188949) (lf 9371756720948718764056) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091037) (lf 1130512369261789222) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 8707908128071660404772) (lf 17248821471) (lf 17248821471)) (lf 3375389)) (node (node (lf 127005875314855) (lf 7822230227550390878248) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399305) (lf 8559955857719852957704) (lf 14027399305) (lf 14027399305)) (node (lf 7315742795) (lf 9076843033735778336848) (lf 7315742795) (lf 7315742795)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 918833285130903604) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 9298113875234985246772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 8781713106670514438158) (lf 16309199059) (lf 16309199059)) (lf 139104664461493)) (node (node (lf 5436088337) (lf 9297978747454954586128) (lf 5436088337) (lf 5436088337)) (node (lf 31339772813353) (lf 1130531059214909452) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 936849882931986464) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 828746454143238280) (lf 9371909843336049639448) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 936856480001851419) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 7305793459875714990136) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 57727112241161) (lf 9371846801737359360040) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 140746615422984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1153056760509939822) (lf 130307900154029) (lf 130307900154029)) (lf 3539297))) (node (node (node (lf 11342585993) (lf 1008922871206674499) (lf 11342585993) (lf 11342585993)) (node (lf 16308936883) (lf 123158724870216) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 7305739396888977145876) (lf 14295802005) (lf 14295802005)) (lf 16577880247)) (node (node (lf 46731190542357) (lf 6198808653873847435288) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 1130534358286712852) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 1098992666072973344) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 14899396750) (lf 100066027552796) (lf 14899396750) (lf 14899396750)) (node (lf 15436677319) (lf 140750776918086) (lf 15436677319) (lf 15436677319)) (node (lf 15369543845) (lf 8560181070686570725444) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 128104447402121) (lf 100067101294636) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 1153029265873731592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735087) (lf 3178869))) (node (node (node (lf 9887797121270329483274) (lf 6420169578360718196752) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134702322573477) (lf 139653010145376) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650839) (lf 1153051256911921172) (lf 16577650839) (lf 16577650839)) (lf 2023657)) (node (node (lf 10256632912558071889926) (lf 8264898033328603856920) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466539) (lf 135247849324571) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 7674674287159932289060) (lf 778327) (lf 778327)) (lf 3227913)) (node (node (lf 10773348927599102173218) (lf 9298113862040845713436) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455614661) (lf 1108015258624950299) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 8707800060372300988486) (lf 16040911047) (lf 16040911047)) (lf 3375437)) (node (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (lf 893033) (lf 3416479)))) (node (node (node (node (lf 1220745) (lf 10469269532) (lf 1220745) (lf 1220745)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 9076861010750892507148) (lf 123709085556937) (lf 123709085556937)) (lf 13724904574675183108148)) (node (node (lf 18143082831885) (lf 9297933711458680799248) (lf 18143082831885) (lf 18143082831885)) (node (lf 93696104730989123407855638) (lf 1130511267736879112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1153052356557783062) (lf 778333) (lf 778333)) (lf 2072701)) (node (node (lf 10330320810210796666888) (lf 112160387203096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8523341871) (lf 1130537658029604902) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1153051257985663012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 126456052383911) (lf 109962437656616) (lf 126456052383911) (lf 126456052383911)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 9003083079038570184784) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 13690830915) (lf 2617434119) (lf 2617434119)) (node (lf 385069) (lf 112162400469046) (lf 385069) (lf 385069)) (node (lf 64327135158341) (lf 6789077440436839301140) (lf 64327135158341) (lf 64327135158341)) (lf 2023543)) (node (node (lf 114908697043081) (lf 117657408552976) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405154423445291048) (lf 140754333827084) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2056395) (lf 891820483057057824) (lf 2056395) (lf 2056395)) (lf 115457101795695841518534718)) (node (node (lf 18143888187405) (lf 7379454319987958022172) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 1130534361507938372) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 8560181064089500958776) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 31338833158153) (lf 8265096200508301541416) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 1153011673687425032) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 5756068777307456864272) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003847) (lf 8560172037099036901396) (lf 65426781003847) (lf 65426781003847)) (lf 16577781975)) (node (node (lf 99516339658901) (lf 7526974227183351070744) (lf 99516339658901) (lf 99516339658901)) (node (lf 499739) (lf 1130531059885998102) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 140753058463776) (lf 15101304989) (lf 15101304989)) (lf 3293443)) (node (node (lf 18143888220177) (lf 116558702215196) (lf 18143888220177) (lf 18143888220177)) (node (lf 44535120453701) (lf 1071971067906097179) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 9076689904751377694788) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 128105521160329) (lf 116559775957036) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747527) (lf 9076689871766028861448) (lf 7449747527) (lf 7449747527)) (lf 1144045712696983726) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 7822122127965194256400) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 9371900862525073948744) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 738672804677025814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248985273)) (node (node (lf 12282175639) (lf 7822194189957278826520) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 1130494776941264932) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 7674728330355460833316) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 125905692598437) (lf 94569274638376) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 140753461166107) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 1153035867104346182) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 3020251149) (lf 116559910174766) (lf 3020251149) (lf 3020251149)) (node (lf 5436448785) (lf 1107962482066194444) (lf 5436448785) (lf 5436448785)) (lf 7986913395) (lf 3539325)))) (node (node (node (node (lf 1351821) (lf 810742495423397932) (lf 1351821) (lf 1351821)) (node (lf 96218744414351) (lf 139650057355316) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 1107963581577822222) (lf 123159329734856) (lf 123159329734856)) (lf 16443662517)) (node (node (lf 44531361898505) (lf 7822203192758487072784) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 1130531058946473992) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 1044925280483049504) (lf 778323) (lf 778323)) (lf 114852565098911132447113276)) (node (node (lf 10330428900450345582600) (lf 138548666662936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564847) (lf 891813885987192859) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 8707755006783841157158) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 31338833174565) (lf 123156577386536) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 747672307484590088) (lf 15772262603) (lf 15772262603)) (node (lf 8389501035) (lf 1153056758496673872) (lf 8389501035) (lf 8389501035)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020234769) (lf 138550679928886) (lf 3020234769) (lf 3020234769)) (node (lf 12544308438262509879364) (lf 1044916484389994516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 69826975162455)) (node (node (lf 114358941221000) (lf 7527172381168909221904) (lf 114358941221000) (lf 114358941221000)) (node (lf 1405154423310975000) (lf 137998641659924) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510321741) (lf 140750642249760) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 85837127663780156267462668) (lf 94568469331996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276964864197) (lf 936857579513495579) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443580645) (lf 8707800052675719594040) (lf 16443580645) (lf 16443580645)) (lf 3522869)) (node (node (lf 7046897705) (lf 95669054717996) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 7231952413996934955016) (lf 121510062301381) (lf 121510062301381)) (lf 1135037413930401964) (lf 3260777))) (node (node (node (lf 1006739467) (lf 6715299469142098378768) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 117661971955796) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 9076689878363098628116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 135805189939383)) (node (node (lf 12147990677) (lf 6346436649659320827928) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558540946620442) (lf 137999849668640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 140753461166112) (lf 16980353229) (lf 16980353229)) (lf 3416479)) (node (node (lf 1297054836503805968) (lf 139648446742556) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 44535120453641) (lf 140754334384208) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1153035866970128452) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 8560118005452542083208) (lf 139649520484396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449862215) (lf 1153035862943596552) (lf 7449862215) (lf 7449862215)) (lf 1144045712696983726) (lf 3252619))) (node (node (node (lf 13758603405) (lf 6641584550441164013584) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424759972) (lf 9298122895628379537484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843415) (lf 936831191234117654) (lf 1843415) (lf 1843415)) (lf 2105577)) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 936838887815544859) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 8707755005684329529380) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 15369412773) (lf 9297933724652820332584) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 140754334695542) (lf 13490512009) (lf 13490512009)) (node (lf 7047028777) (lf 9076843028238220197958) (lf 7047028777) (lf 7047028777)) (lf 3490127)) (node (node (lf 130303739125925) (lf 139649654702126) (lf 130303739125925) (lf 130303739125925)) (node (lf 794705) (lf 7674584201973245181964) (lf 794705) (lf 794705)) (lf 16577880275) (lf 3441023)))) (node (node (node (node (lf 1613989) (lf 11677491246) (lf 1613989) (lf 1613989)) (node (lf 855780147877691534) (lf 7822338320538517733428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1008921229187940496) (lf 8707754993589701623822) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980549813)) (node (node (lf 5435957261) (lf 9297969740255699828752) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 140754333794312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 936839987327189024) (lf 1810643) (lf 1810643)) (lf 9445872513900345131196)) (node (node (lf 10268893321) (lf 7896125281440327368728) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 1130537659237564472) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1153049059096592422) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 2751782921) (lf 7822320299542938452008) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 936823494652723208) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 9076870070726705397868) (lf 7315497005) (lf 7315497005)) (lf 3440993))) (node (node (node (lf 9740205152083120300038) (lf 17046683715) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1369119578441187344) (lf 9298113876334496874550) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16443416787) (lf 7674584206371291693076) (lf 16443416787) (lf 16443416787)) (lf 13798732086116386390070)) (node (node (lf 29139004465171) (lf 9371864802941729341456) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107875993) (lf 1130512368053829652) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369941) (lf 140750776483872) (lf 8389369941) (lf 8389369941)) (lf 141304359002337)) (node (node (lf 120958896808076) (lf 98966515908636) (lf 120958896808076) (lf 120958896808076)) (node (lf 5839052807) (lf 1130533262130511942) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 1153049060304551992) (lf 15906676933) (lf 15906676933)) (lf 3211577)) (node (node (lf 92919941079177) (lf 7379508371979579588652) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 8707691939896383438856) (lf 130306155323533) (lf 130306155323533)) (lf 8523735143) (lf 3375473))) (node (node (node (lf 42333143965709) (lf 9297843639466133225488) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740197) (lf 123159664394326) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 9002947938064399990804) (lf 14430134423) (lf 14430134423)) (lf 2023669)) (node (node (lf 954862087519273109) (lf 7379454317788934766616) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2056381) (lf 108856349032475) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 6789149506826970382372) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 1351717) (lf 7896125283639350624284) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1130538761970434152) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 9076861041537218084932) (lf 16577798375) (lf 16577798375)) (lf 3260743)) (node (node (lf 3154485291) (lf 9371900847131911159852) (lf 3154485291) (lf 3154485291)) (node (lf 12322848423588385046542) (lf 9076861008551869251592) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7449944145) (lf 3187075))) (node (node (node (lf 1171471) (lf 7822176171160722800656) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 16844587035) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843413) (lf 7674584207470803320854) (lf 1843413) (lf 1843413)) (lf 1153056760913526968)) (node (node (lf 18143619768329) (lf 7527082313574408159256) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058205) (lf 1130537657895387172) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600452128) (lf 8781587017975575740452) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375385)) (node (node (lf 88859811084653856798556166) (lf 6715425583125804515368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 666607513789169672) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 1153051260267364422) (lf 15638241481) (lf 15638241481)) (lf 3473749)) (node (node (lf 130303739076749) (lf 7896125293534955274286) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 7674737324360576057356) (lf 5436448841) (lf 5436448841)) (lf 2007157) (lf 774698305241579536))))) (node (node (node (node (node (lf 548875) (lf 1008885487811190800) (lf 548875) (lf 548875)) (node (lf 1062952877763674252) (lf 7822239241346715402292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223433) (lf 8707908114877520871436) (lf 6510223433) (lf 6510223433)) (lf 68727329169461)) (node (node (lf 11745239183) (lf 94567664025616) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508519) (lf 1130494775062216712) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843353) (lf 1153035863883120662) (lf 1843353) (lf 1843353)) (lf 2089211)) (node (node (lf 31337759285257) (lf 100065759117336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135011022027194524) (lf 1130531060959739942) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101305041) (lf 1153049058962374692) (lf 15101305041) (lf 15101305041)) (lf 3391773)) (node (node (lf 127005875364007) (lf 100066832859176) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 1153002877594271752) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1153049061915164752) (lf 16040960235) (lf 16040960235)) (lf 3473751))) (node (node (node (lf 4764803079) (lf 1008905279020490804) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 9371900851529957670964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 9076861011850404134926) (lf 16309215443) (lf 16309215443)) (lf 139104664330421)) (node (node (lf 79724190736521) (lf 109960827043856) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772813337) (lf 1130533258238197772) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1044936275599491104) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118)) (node (node (lf 237595) (lf 6346436651858344083484) (lf 237595) (lf 237595)) (node (lf 11953940561512800755778) (lf 1130517868833275972) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 7674728341350577111096) (lf 7852630117) (lf 7852630117)) (lf 3260711)) (node (node (lf 3825541157) (lf 7822338313941447966760) (lf 3825541157) (lf 3825541157)) (node (lf 100344237589254090412032012) (lf 7305649318299359805448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605) (lf 3162467))) (node (node (node (lf 13490069641) (lf 1135023662652096579) (lf 13490069641) (lf 13490069641)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 16443416725) (lf 7674674278363839266836) (lf 16443416725) (lf 16443416725)) (lf 17114783975)) (node (node (lf 46732801155093) (lf 6346382606463792283672) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1130537656821645332) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 1107999865461932064) (lf 15101305045) (lf 15101305045)) (lf 3195139)) (node (node (lf 14899724438) (lf 7527091322972686172188) (lf 14899724438) (lf 14899724438)) (node (lf 126458200129735) (lf 140754334302278) (lf 126458200129735) (lf 126458200129735)) (node (lf 9003074085041038983332) (lf 8707755023276515573828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491)) (node (node (lf 101716168319113) (lf 7822239236948668891180) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 7674737322161552801800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773485231) (lf 3195253))) (node (node (node (lf 10537279629) (lf 6641530507245635469328) (lf 10537279629) (lf 10537279629)) (node (lf 134702322573461) (lf 139654889193596) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 1153052356423565332) (lf 135804116164759) (lf 135804116164759)) (lf 2023609)) (node (node (lf 10256777027746147745798) (lf 6715389545532692463640) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056371) (lf 135248185573408) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 8560118002699601379364) (lf 8523604055) (lf 8523604055)) (lf 3260681)) (node (node (lf 10773348927599370608674) (lf 9371900838335818137628) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512069) (lf 1108015258960576620) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 8781587036667273412678) (lf 16040911015) (lf 16040911015)) (lf 3391821)) (node (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 5436448841) (lf 675616912067182604) (lf 5436448841) (lf 5436448841)) (lf 893009) (lf 3441021)))) (node (node (node (node (lf 1351817) (lf 10469531676) (lf 1351817) (lf 1351817)) (node (lf 3154436111) (lf 117659824472116) (lf 3154436111) (lf 3154436111)) (node (lf 114912724066449) (lf 1153051256375050252) (lf 114912724066449) (lf 114912724066449)) (lf 112434676543674628493180980)) (node (node (lf 1140973581) (lf 9371720687753653223440) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 891787497707888648) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 747687700647411744) (lf 761939) (lf 761939)) (lf 14020088513050675347548)) (node (node (lf 10330428900450345598996) (lf 116558433779736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819292335) (lf 1130538757541249062) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 126456052433063) (lf 112161460944936) (lf 126456052433063) (lf 126456052433063)) (node (lf 630859) (lf 7674521149379438624776) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 9076870055333542608976) (lf 16040943787) (lf 16040943787)) (lf 3440987))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (node (lf 3154452497) (lf 116560447045686) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 1153003977911222292) (lf 46734814781461) (lf 46734814781461)) (lf 69826975260759)) (node (node (lf 79724123619464) (lf 123154966773776) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405154423445291032) (lf 1130531059349127182) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1126021967398977738) (lf 936856480001851424) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 141304358953199)) (node (node (lf 85837127537679366701088780) (lf 7527028272577902870556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13758963909) (lf 1130537660042870852) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 9076689898154307928120) (lf 7852564517) (lf 7852564517)) (lf 3211569)) (node (node (lf 57728185999397) (lf 9298113868637915480104) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 6789149491433807593480) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 6198790635077291409424) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907527) (lf 7674737328758622568468) (lf 65427317907527) (lf 65427317907527)) (lf 16577781943)) (node (node (lf 117108525703317) (lf 7895909108658213191704) (lf 117108525703317) (lf 117108525703317)) (node (lf 1007677) (lf 1130534358420930582) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 1108015258624950304) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 53328528777241) (lf 117658213859356) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 1071971068778758224) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1153030369411907652) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 828755251310133384) (lf 117659287601196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436399631) (lf 1153030365385375752) (lf 5436399631) (lf 5436399631)) (lf 131407344877742) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 9297861653864642740240) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460773) (lf 7896161338824648720460) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150857) (lf 828744798566613014) (lf 14430150857) (lf 14430150857)) (lf 2007273)) (node (node (lf 14429659287) (lf 7895981166252251250712) (lf 14429659287) (lf 14429659287)) (node (lf 4094074925) (lf 1130504672546062372) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8707745998485074772004) (lf 17114587351) (lf 17114587351)) (lf 3244301)) (node (node (lf 12148088997) (lf 7379472340983537303592) (lf 12148088997) (lf 12148088997)) (node (lf 128107132035271) (lf 140754334629998) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 8707908146763358076998) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 3020201997) (lf 117659421818926) (lf 3020201997) (lf 3020201997)) (node (lf 6510223433) (lf 140746883858444) (lf 6510223433) (lf 6510223433)) (lf 16577896691) (lf 3359103)))) (node (node (node (node (lf 1613965) (lf 11543273516) (lf 1613965) (lf 1613965)) (node (lf 131403384971407) (lf 7822320306140008218676) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912656949392) (lf 7674584203072756809742) (lf 114912656949392) (lf 114912656949392)) (lf 139104664576181)) (node (node (lf 2214731791) (lf 98965710602256) (lf 2214731791) (lf 2214731791)) (node (lf 7010591510958326464662) (lf 1130533257969762312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1107975676205760544) (lf 680011) (lf 680011)) (lf 141304224719085)) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 1130512370469748792) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 8781587019075087368230) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 15705145547) (lf 828737101985218568) (lf 15705145547) (lf 15705145547)) (node (lf 8389501029) (lf 9076861061328427384936) (lf 8389501029) (lf 8389501029)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (node (lf 368681) (lf 139650191573046) (lf 368681) (lf 368681)) (node (lf 12544200348022960848916) (lf 1107966880112705556) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 69826975031351)) (node (node (lf 1543675923) (lf 9371846788543219826704) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974313) (lf 1130493676355878932) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 936857579513495584) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318)) (node (node (lf 103364630315148) (lf 7822194192156302082076) (lf 103364630315148) (lf 103364630315148)) (node (lf 1630279) (lf 1130517868967493702) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9002947957855609290808) (lf 15638241477) (lf 15638241477)) (lf 3359031)) (node (node (lf 7046766601) (lf 7527055302971760164908) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323589) (lf 7305739390291907379208) (lf 130306155323589) (lf 130306155323589)) (lf 9298226494919463764140) (lf 3309929))) (node (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 123159530176596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672278) (lf 1153030366190682132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372058511608756486326)) (node (node (lf 14295474325) (lf 6641584554839210524696) (lf 14295474325) (lf 14295474325)) (node (lf 1564861) (lf 138001057775648) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1108019656671526944) (lf 14832738461) (lf 14832738461)) (lf 3449251)) (node (node (lf 303139) (lf 7822320292945868685340) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1130533264412213352) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 8707908145663846449220) (lf 7986798631) (lf 7986798631)) (lf 3342661)) (node (node (lf 1044936279962468488) (lf 7896125292435443646508) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6375923727) (lf 8707908112678497615880) (lf 6375923727) (lf 6375923727)) (lf 7449976937) (lf 3309943))) (node (node (node (lf 13758734477) (lf 6715371526736136437776) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 9298167931624653324364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 1044917583901622294) (lf 15101255833) (lf 15101255833)) (lf 17248886969)) (node (node (lf 18143619768341) (lf 7822203197156533583896) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389107757) (lf 936838890701586468) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 8781541981979301953572) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3358995)) (node (node (lf 1026919682631073957) (lf 6715398561528040243240) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595147913) (lf 630578716770140168) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 1153049061244076102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375445)) (node (node (lf 130303739125901) (lf 7527172397661583638574) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223377) (lf 7674674273965792755724) (lf 6510223377) (lf 6510223377)) (lf 16577880243) (lf 3473791)))) (node (node (node (node (lf 882795696851353736) (lf 1008901980485607470) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1071961176664260774) (lf 7896125296833490157620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 8781587005880947834894) (lf 1728595) (lf 1728595)) (lf 16443547861)) (node (node (lf 2214731785) (lf 9371756716550672252944) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 675616911731638284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1044926379994693664) (lf 1810635) (lf 1810635)) (lf 9445872513900345000124)) (node (node (lf 12416393367) (lf 9298077831044803428376) (lf 12416393367) (lf 12416393367)) (node (lf 614467) (lf 140754334187576) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 8781713119864653971494) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 7046766631) (lf 7896107275837910876200) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1044909887320227848) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1153052362329145452) (lf 68726792233005) (lf 68726792233005)) (lf 3473761))) (node (node (node (lf 9740205152083657170950) (lf 954875276826345539) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 8781388850795878055956) (lf 14295916693) (lf 14295916693)) (lf 13798700558169410289718)) (node (node (lf 46731190509587) (lf 9298113855443775946768) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639145) (lf 1130517865612050452) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 1044949469739221024) (lf 6241820701) (lf 6241820701)) (lf 17249067233)) (node (node (lf 990895282651824268) (lf 7379508363183486566428) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821732469624815622) (lf 1130534361642156102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 9076861034940148318264) (lf 15906676901) (lf 15906676901)) (lf 3277113)) (node (node (lf 128104447402149) (lf 7527082324569524437036) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629957) (lf 1153022668803866632) (lf 130306960629957) (lf 130306960629957)) (lf 1040495) (lf 3408241))) (node (node (node (lf 42334217707533) (lf 9371630615761105649680) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 138552827412566) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038151) (lf 1153035863748902932) (lf 14967038151) (lf 14967038151)) (lf 17249001705)) (node (node (lf 1237015) (lf 7527028270378879615000) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 138004279394336) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 7674593222366639472676) (lf 6510338135) (lf 6510338135)) (lf 3383707)) (node (node (lf 29140078370853) (lf 9298077833243826683932) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 140754334580840) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1153051260133146692) (lf 15638257863) (lf 15638257863)) (lf 3293511)) (node (node (lf 7181000715) (lf 9298122878036193493036) (lf 7181000715) (lf 7181000715)) (node (lf 12322920488879407054862) (lf 1153051256106614792) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 909417) (lf 3219847))) (node (node (node (lf 3154255887) (lf 9297915697060171284496) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 138005084799003) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 7674728322658879438870) (lf 1745097) (lf 1745097)) (lf 2056315)) (node (node (lf 31338296188951) (lf 7822230218754297856024) (lf 31338296188951) (lf 31338296188951)) (node (lf 16980091061) (lf 140754334023716) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457250336) (lf 9002947946860493013028) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408153)) (node (node (lf 88859811120682653817520134) (lf 98967321215016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 6789068426640514777096) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 1153052359779008582) (lf 15638241449) (lf 15638241449)) (lf 3539285)) (node (node (lf 130304812884109) (lf 9298122879135705120814) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388905489) (lf 8707754992490189996044) (lf 44535388905489) (lf 44535388905489)) (lf 68727329415253) (lf 810727102260609040))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10200834072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 1153049057351761932) (lf 53331750363153) (lf 53331750363153)) (lf 64328208916533)) (node (node (lf 11678122127) (lf 7527046280379342618640) (lf 11678122127) (lf 11678122127)) (node (lf 65424767508503) (lf 1130504670667014152) (lf 65424767508503) (lf 65424767508503)) (node (lf 1646745) (lf 8707908120375079010326) (lf 1646745) (lf 1646745)) (lf 2056435)) (node (node (lf 31338296188937) (lf 7896026202248525037592) (lf 31338296188937) (lf 31338296188937)) (node (lf 4228309039) (lf 1130533259983028262) (lf 4228309039) (lf 4228309039)) (node (lf 17248821457) (lf 8781713118765142343716) (lf 17248821457) (lf 17248821457)) (lf 3440925)) (node (node (lf 100067236446375) (lf 7379517376979811090472) (lf 100067236446375) (lf 100067236446375)) (node (lf 15638012041) (lf 675614713043927048) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 9076861048134287851600) (lf 15906726091) (lf 15906726091)) (lf 3490135))) (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (node (lf 3154485289) (lf 9372080995515052818484) (lf 3154485289) (lf 3154485289)) (node (lf 133055269994707) (lf 1153051256509267982) (lf 133055269994707) (lf 133055269994707)) (lf 134705544077493)) (node (node (lf 114908697059469) (lf 112159850332176) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772715033) (lf 1130534357749841932) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1107986671322202144) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014)) (node (node (lf 221203) (lf 6641584557038233780252) (lf 221203) (lf 221203)) (node (lf 11953940565910847266882) (lf 1130531062973005892) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693637) (lf 8560172056890246201400) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 2751766537) (lf 9298077839840896450600) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947084) (lf 7674584199774221926408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573) (lf 3195235))) (node (node (node (lf 11342651529) (lf 1135030259721961539) (lf 11342651529) (lf 11342651529)) (node (lf 133053122248883) (lf 139651399532616) (lf 133053122248883) (lf 133053122248883)) (node (lf 9003002017000365523092) (lf 7305793440084505690132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783959)) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 140747421474836) (lf 12416524441) (lf 12416524441)) (node (lf 15101305037) (lf 140751447654432) (lf 15101305037) (lf 15101305037)) (lf 3219847)) (node (node (lf 14899724430) (lf 109961632350236) (lf 14899724430) (lf 14899724430)) (node (lf 15436792007) (lf 1130531063778312272) (lf 15436792007) (lf 15436792007)) (node (lf 1892455) (lf 8781541999571487998020) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 128105521160357) (lf 109962706092076) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898083468) (lf 8707754990291166740488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140203773452463) (lf 3228021))) (node (node (node (lf 11611021453) (lf 6715317483540607893520) (lf 11611021453) (lf 11611021453)) (node (lf 103916265447589) (lf 7896125307828606435400) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 9076897043945958047764) (lf 122609976533143) (lf 122609976533143)) (lf 17248985321)) (node (node (lf 84023517546404981246148614) (lf 94568200896536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056363) (lf 138005219033120) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 8707691955289546227748) (lf 1040479) (lf 1040479)) (lf 3293449)) (node (node (lf 99517413531813) (lf 9371909845535072895004) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 140754334613612) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 9002947965552190685254) (lf 16577781959) (lf 16577781959)) (lf 3440973)) (node (node (lf 128654538801323) (lf 109962840309806) (lf 128654538801323) (lf 128654538801323)) (node (lf 6510223437) (lf 828739301008474124) (lf 6510223437) (lf 6510223437)) (lf 860241) (lf 3473789)))) (node (node (node (node (lf 1613961) (lf 1008892084880957468) (lf 1613961) (lf 1613961)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1153052355886694412) (lf 123709085556881) (lf 123709085556881)) (lf 16980549875)) (node (node (lf 18143082831881) (lf 95667175669776) (lf 18143082831881) (lf 18143082831881)) (node (lf 101717107859607) (lf 1130512367248523272) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 828752495148040224) (lf 761931) (lf 761931)) (lf 14020088513050675216444)) (node (node (lf 10330428896601853558792) (lf 117657945423896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564855) (lf 140754334040102) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1153022670817132582) (lf 1925349) (lf 1925349)) (lf 3244321)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 876619) (lf 1153003977105915912) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 1153052360450097232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 385065) (lf 117659958689846) (lf 385065) (lf 385065)) (node (lf 64327135158293) (lf 828743699054985236) (lf 64327135158293) (lf 64327135158293)) (lf 69826975260727)) (node (node (lf 936828446616682632) (lf 138548129792016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511025036863824265240) (lf 140754333843470) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 1044942872669356064) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 85837127663781805736280084) (lf 7822176177757792567324) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 1130538759554515012) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1153030368606601272) (lf 6778560549) (lf 6778560549)) (lf 3391797)) (node (node (lf 57727112224777) (lf 8265105207707556298792) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 8560036922513145774088) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413930598572) (lf 3178857))) (node (node (node (lf 110512261243017) (lf 6346364587667236257808) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864357) (lf 138552156323916) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 8560181044298291658772) (lf 65426780905495) (lf 65426780905495)) (lf 16577650871)) (node (node (lf 12147957909) (lf 8264843990133075312664) (lf 12147957909) (lf 12147957909)) (node (lf 516147) (lf 140754333909014) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 140753326932000) (lf 16980353237) (lf 16980353237)) (lf 3326211)) (node (node (lf 53328528777233) (lf 123155772080156) (lf 53328528777233) (lf 53328528777233)) (node (lf 40136939708425) (lf 1130534362313244752) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 8560226106682844512324) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 1044936279962468516) (lf 123156845821996) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449698375) (lf 8560226073697495678984) (lf 7449698375) (lf 7449698375)) (lf 139654017663150) (lf 3162487))) (node (node (node (lf 112711552868493) (lf 9371648630159615164432) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 9298113888429124780108) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761493) (lf 882787994900365334) (lf 1761493) (lf 1761493)) (lf 16443580601)) (node (node (lf 14429905047) (lf 9297933715856727310360) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 1130511269615927332) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 7674737337554715590692) (lf 1827031) (lf 1827031)) (lf 3260685)) (node (node (lf 12148121765) (lf 7527046293573482151976) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 1130538762775740532) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 8781695123058330501190) (lf 7047274569) (lf 7047274569)) (lf 3408207)) (node (node (lf 7315234853) (lf 123156980039726) (lf 7315234853) (lf 7315234853)) (node (lf 663625) (lf 6789140486433576091660) (lf 663625) (lf 663625)) (lf 16443662547) (lf 3383707)))) (node (node (node (node (lf 1351829) (lf 954857684640227372) (lf 1351829) (lf 1351829)) (node (lf 131403384938639) (lf 9298059832039456702516) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734800) (lf 7674593210272011567118) (lf 123159329734800) (lf 123159329734800)) (lf 16980549861)) (node (node (lf 1140957193) (lf 7527082309176361648144) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1130534357481406472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 140748494503968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224653533)) (node (node (lf 10268893333) (lf 7822320290746845429784) (lf 10268893333) (lf 10268893333)) (node (lf 2089151) (lf 1130531062167699512) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 1153035864956862502) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 882780298318970888) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1153051262549065832) (lf 8389501005) (lf 8389501005)) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 16912449571) (lf 40134926082057) (lf 40134926082057)) (node (lf 368657) (lf 7822338321638029361206) (lf 368657) (lf 368657)) (node (lf 12544308438262509879316) (lf 140747420729364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 65427854778423)) (node (node (lf 82814444134824463330082835) (lf 7822338300747308433424) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974297) (lf 1130494775867523092) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 1044943972181000224) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054)) (node (node (lf 120956816359564) (lf 95667980976156) (lf 120956816359564) (lf 120956816359564)) (node (lf 5839069255) (lf 1044943972181000219) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 1153035866164822072) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 57728185999369) (lf 9371729710346070769708) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 7674674271766769500168) (lf 114912724033677) (lf 114912724033677)) (lf 1135037413527748780) (lf 3342697))) (node (node (node (lf 15944059559947) (lf 7526956208386795044880) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593337380) (lf 138552693194836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 8560226080294565445652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249001717)) (node (node (lf 117110136348821) (lf 6715371531134182948888) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 107756703186971) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 140753863868448) (lf 16980353181) (lf 16980353181)) (lf 3482023)) (node (node (lf 319523) (lf 9371846795140289593372) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1130534363923857512) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1153049061109858372) (lf 6912794663) (lf 6912794663)) (lf 3162439)) (node (node (lf 1044936279962452104) (lf 8265060173910305767468) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449665551) (lf 1153049057083326472) (lf 7449665551) (lf 7449665551)) (lf 7449976913) (lf 3342711))) (node (node (node (lf 112711552966797) (lf 92368640737296) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 9372081013107238862932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761481) (lf 1098960780235374614) (lf 1761481) (lf 1761481)) (lf 2105529)) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 1130531060825522212) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600452128) (lf 8560226089090658467876) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162391)) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 6789032397843495747592) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 8781713137456840015942) (lf 15638257865) (lf 15638257865)) (lf 3391829)) (node (node (lf 103915460010125) (lf 9371846805035894243374) (lf 103915460010125) (lf 103915460010125)) (node (lf 663569) (lf 8707691942095406694412) (lf 663569) (lf 663569)) (lf 16309182643) (lf 3506559)))) (node (node (node (node (lf 1006706695) (lf 12080021539) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 7896161325630509187124) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 8707908115977032499214) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 44532435656713) (lf 100065222246416) (lf 44532435656713) (lf 44532435656713)) (node (lf 9076653868811560468630) (lf 1130485979237498892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1107976775717404704) (lf 2056413) (lf 2056413)) (lf 9445872513899808129212)) (node (node (lf 10268876937) (lf 9371864807339775852568) (lf 10268876937) (lf 10268876937)) (node (lf 680003) (lf 891820483057057819) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 9076861025044543668262) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 31338833174537) (lf 8265042157312772997160) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 1062924286098145288) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 9076897092324469669996) (lf 139104127639757) (lf 139104127639757)) (lf 3490145))) (node (node (node (lf 9740205152083657228297) (lf 1008918473160097859) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 3691421747) (lf 116561655005256) (lf 3691421747) (lf 3691421747)) (node (lf 16443482325) (lf 9002758786880050085908) (lf 16443482325) (lf 16443482325)) (lf 17114783987)) (node (node (lf 46732801122323) (lf 9371900831738748370960) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639129) (lf 1130531059751780372) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 1062963868517138464) (lf 8389369933) (lf 8389369933)) (lf 17249050849)) (node (node (lf 14966513807) (lf 7527082315773431414812) (lf 14966513807) (lf 14966513807)) (node (lf 126458200129735) (lf 1130538759688732742) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443547845) (lf 1153052358839484472) (lf 16443547845) (lf 16443547845)) (lf 3326265)) (node (node (lf 101716168335497) (lf 7822230229749414133804) (lf 101716168335497) (lf 101716168335497)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735087) (lf 3457393))) (node (node (node (lf 42334217805837) (lf 6198808649475800924176) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 139652339056726) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650887) (lf 8707908119275567382548) (lf 16577650887) (lf 16577650887)) (lf 2105591)) (node (node (lf 47832447000599) (lf 7822176175558769311768) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 130850138996768) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 8560036937906308562980) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 10773132750418941878306) (lf 9371864809538799108124) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12101424440460528091144) (lf 1130534364192292972) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257831) (lf 1153052359644790852) (lf 15638257831) (lf 15638257831)) (lf 3342663)) (node (node (lf 90068884478223274941366282) (lf 9298167914032467279916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879407022094) (lf 1153052355618258952) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 909393) (lf 3375485))) (node (node (node (lf 3154239499) (lf 9371702673355143708688) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508531) (lf 1130484879457419272) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295834777) (lf 7674737329858134196246) (lf 14295834777) (lf 14295834777)) (lf 1024123)) (node (node (lf 31337759301641) (lf 7896017195049270280216) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 1130504672680280102) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323032608) (lf 9076734923155465437220) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424537)) (node (node (lf 100617059377319) (lf 7379508369780556333096) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 7305577260705321746440) (lf 13490495625) (lf 13490495625)) (node (lf 15638012073) (lf 8707908152260916215888) (lf 15638012073) (lf 15638012073)) (lf 3359063)) (node (node (lf 846771849111306380) (lf 9371954891426951331886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 8560226075896518934540) (lf 6510223437) (lf 6510223437)) (lf 68727329415221) (lf 9664225296))))) (node (node (node (node (node (lf 1155209) (lf 10201096216) (lf 1155209) (lf 1155209)) (node (lf 1062952877763625100) (lf 112162266251316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223377) (lf 8781713105571002810380) (lf 6510223377) (lf 6510223377)) (lf 13724936101522781798452)) (node (node (lf 1187857) (lf 7822194185559232315408) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 882780298318929928) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008923978503880856) (lf 9076861016248450646038) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2056427)) (node (node (lf 84626873552489231146975240) (lf 109961363914776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8523341879) (lf 1130534359494672422) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 9076861023945032040484) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473693)) (node (node (lf 126455515512999) (lf 7527091329569755938856) (lf 126455515512999) (lf 126455515512999)) (node (lf 8560226109437932765320) (lf 6789077433839769534472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1153051260938453072) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 13422362691) (lf 4764852231) (lf 4764852231)) (node (lf 3154485265) (lf 109963377180726) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 675621310113693716) (lf 1744981) (lf 1744981)) (lf 9298262528114529304756)) (node (node (lf 114908697059465) (lf 116557896908816) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638497305) (lf 1130537656284774412) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 140749836845088) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 92369446043676) (lf 1286173) (lf 1286173)) (node (lf 11953940565911115702338) (lf 1130533261996294212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693605) (lf 7674737348549831868472) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 7046766629) (lf 9371864816135868874792) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 8707601867903835865096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130307497500845) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 1144037459110920259) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7674728321559367811092) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 10537345173) (lf 7379400274593406222360) (lf 10537345173) (lf 10537345173)) (node (lf 833265998702641304) (lf 140754333892628) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980386013) (lf 1108013059601661984) (lf 16980386013) (lf 16980386013)) (lf 3227907)) (node (node (lf 122058542596238) (lf 112160655638556) (lf 122058542596238) (lf 122058542596238)) (node (lf 1646665) (lf 1130533262801600592) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 9002902928456405270596) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 128104447385737) (lf 112161729380396) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436432455) (lf 9002902895471056437256) (lf 5436432455) (lf 5436432455)) (lf 139654017663206) (lf 3277173))) (node (node (node (lf 13758505101) (lf 85771570872336) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447573) (lf 9371864833728054919240) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1153055654958497812) (lf 135804116066455) (lf 135804116066455)) (lf 2105589)) (node (node (lf 10256777044238889312262) (lf 7527046284777389129752) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126004373065187498) (lf 17181925408) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114603743) (lf 1153022670682914852) (lf 17114603743) (lf 17114603743)) (lf 3326217)) (node (node (lf 11611218085) (lf 6641602578033813061672) (lf 11611218085) (lf 11611218085)) (node (lf 110514274869385) (lf 1130538762373087342) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 9076734941847163109446) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 663629) (lf 936825693675978764) (lf 663629) (lf 663629)) (lf 1657385143260479568) (lf 3506557)))) (node (node (node (node (lf 1220749) (lf 918826688060915747) (lf 1220749) (lf 1220749)) (node (lf 7449468943) (lf 138550545711156) (lf 7449468943) (lf 7449468943)) (node (lf 123709085524113) (lf 6051198666989325418510) (lf 123709085524113) (lf 123709085524113)) (lf 16443662549)) (node (node (lf 1140973577) (lf 7379481334988652527632) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418967) (lf 1130517864806744072) (lf 135801968418967) (lf 135801968418967)) (node (lf 761883) (lf 936838887815544864) (lf 761883) (lf 761883)) (lf 14020088513050138345532)) (node (node (lf 10330428900450345598984) (lf 123155503644696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17114325175) (lf 1130511270958104632) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 8707745999584586399782) (lf 1990885) (lf 1990885)) (lf 3277089)) (node (node (lf 2751782949) (lf 117659019165736) (lf 2751782949) (lf 2751782949)) (node (lf 614411) (lf 738665108095631368) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 1153055658985029712) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (node (lf 385041) (lf 123157516910646) (lf 385041) (lf 385041)) (node (lf 64327135043605) (lf 936830091722489876) (lf 64327135043605) (lf 64327135043605)) (lf 65428660084791)) (node (node (lf 114358941237384) (lf 139647641436176) (lf 114358941237384) (lf 114358941237384)) (node (lf 1405154423445192728) (lf 81366008160276) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510321749) (lf 1107993268392067104) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106302)) (node (node (lf 85837127663781805736280076) (lf 9297915703657241051164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295867589) (lf 140754334285892) (lf 14295867589) (lf 14295867589)) (node (lf 15906709733) (lf 8560226100085774745656) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 3825541129) (lf 6715398563727063498796) (lf 3825541129) (lf 3825541129)) (node (lf 130305886871749) (lf 1153012773199069192) (lf 130305886871749) (lf 130305886871749)) (lf 1067481769849749676) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 6641512492847125954576) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64325255864341) (lf 139651667968076) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672326) (lf 8707754996888236507156) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310192311)) (node (node (lf 117110136316053) (lf 9371648634557661675544) (lf 117110136316053) (lf 117110136316053)) (node (lf 516123) (lf 137999715434528) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 1108016358136594464) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 53328528744465) (lf 138548935098396) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729796874311) (lf 1130537660848177232) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 8707800059272789360708) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 1044928033423917192) (lf 138550008840236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5033746447) (lf 8707800026287440527368) (lf 5033746447) (lf 5033746447)) (lf 139654017630382) (lf 3211639))) (node (node (node (lf 11611119757) (lf 6346436645261274316816) (lf 11611119757) (lf 11611119757)) (node (lf 6936804533563976614036) (lf 9371900864724097204300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150809) (lf 891795194289324054) (lf 14430150809) (lf 14430150809)) (lf 2007225)) (node (node (lf 117659959230615) (lf 9371720692151699734552) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107765) (lf 1130512369127571492) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 8560181053094384680996) (lf 2089183) (lf 2089183)) (lf 3162383)) (node (node (lf 125906229502117) (lf 7822194198753371848744) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 140754334679156) (lf 15638012103) (lf 15638012103)) (node (lf 7047258185) (lf 9003056051943247773766) (lf 7047258185) (lf 7047258185)) (lf 3457359)) (node (node (lf 7315234829) (lf 138550143057966) (lf 7315234829) (lf 7315234829)) (node (lf 5436416017) (lf 7305649320498383061004) (lf 5436416017) (lf 5436416017)) (lf 16443662515) (lf 3408255)))) (node (node (node (node (lf 1613973) (lf 1008900880973979692) (lf 1613973) (lf 1613973)) (node (lf 131404458745999) (lf 9371846808334429126708) (lf 131404458745999) (lf 131404458745999)) (node (lf 123159329702032) (lf 8707745986390446866446) (lf 123159329702032) (lf 123159329702032)) (lf 16980549845)) (node (node (lf 2214731789) (lf 7822230214356251344912) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1130538755527983112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 828753594659684384) (lf 1827037) (lf 1827037)) (lf 9445872513900345131228)) (node (node (lf 101715094462601) (lf 7822338305145354944536) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 1130534360702631992) (lf 565315) (lf 565315)) (node (lf 133056612319460) (lf 8707908129171172032550) (lf 133056612319460) (lf 133056612319460)) (lf 3260709)) (node (node (lf 3825541159) (lf 7527172394363048755240) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 891787497707929608) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1153052362060709992) (lf 8389500973) (lf 8389500973)) (lf 3408225))) (node (node (node (lf 9740061028098951421958) (lf 16912449603) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 335889) (lf 9298077847537477845046) (lf 335889) (lf 335889)) (node (lf 14295916741) (lf 7305649324896429572116) (lf 14295916741) (lf 14295916741)) (lf 13798732086116386390102)) (node (node (lf 1220629) (lf 9298077826646756917264) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1130504671472320532) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 1107994367903711264) (lf 6241820749) (lf 6241820749)) (lf 17249067261)) (node (node (lf 120958896808084) (lf 7822203199355556839452) (lf 120958896808084) (lf 120958896808084)) (node (lf 6912925767) (lf 1130531063107223622) (lf 6912925767) (lf 6912925767)) (node (lf 16443613413) (lf 8707908139066776682552) (lf 16443613413) (lf 16443613413)) (lf 3178809)) (node (node (lf 101716168335525) (lf 98967589650476) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960662733) (lf 8560117987306438590472) (lf 130306960662733) (lf 130306960662733)) (lf 1957999) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 7822104113566684741648) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 139652204838996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134471) (lf 8781587009179482718228) (lf 14430134471) (lf 14430134471)) (lf 16577896681)) (node (node (lf 14295670933) (lf 92369177608216) (lf 14295670933) (lf 14295670933)) (node (lf 1548459) (lf 138001863180320) (lf 1548459) (lf 1548459)) (node (lf 9298167940976408625308) (lf 140753998102560) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3514795)) (node (node (lf 352291) (lf 7822338307344378200092) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 1130537662458789992) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8781713136357328388164) (lf 16040927463) (lf 16040927463)) (lf 3211591)) (node (node (lf 1400875) (lf 9298113870836938735660) (lf 1400875) (lf 1400875)) (node (lf 12322920488879407054918) (lf 8781713103371979554824) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 909421) (lf 3449251))) (node (node (node (lf 918828892453732493) (lf 7379454313390888255504) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857884217955877012) (lf 137998641618964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761433) (lf 1107967979624333334) (lf 1761433) (lf 1761433)) (lf 1908921)) (node (node (lf 31337759301653) (lf 7379508360984463310872) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 1130534359360454692) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348640) (lf 8707800041680603316260) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3277079)) (node (node (lf 88858040197222780681601030) (lf 7379481348182792060968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 7674476113383164837896) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257833) (lf 9076861042636729712710) (lf 15638257833) (lf 15638257833)) (lf 3424597)) (node (node (lf 130304812884133) (lf 7822338317239982850094) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 8707745985290935238668) (lf 53331750395977) (lf 53331750395977)) (lf 9224480056519836713138) (lf 3539327)))) (node (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 8265096207105371308084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1153049057485979662) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 5435957257) (lf 7822239221555506102288) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 1130512367516958732) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 140748628738080) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 12416393353) (lf 8265096191712208519192) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 1130512371275055172) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1153052357631524902) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 57728185999399) (lf 9298059825442386935848) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 1107960283042938888) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1153056760375722092) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 10268844169) (lf 1135019264605519939) (lf 10268844169) (lf 10268844169)) (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 7231952420594004721684) (lf 14832803989) (lf 14832803989)) (lf 16577880279)) (node (node (lf 29139004497941) (lf 9298167898639304491024) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973658265) (lf 1130533258775068692) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 1071971067906097184) (lf 6241755165) (lf 6241755165)) (lf 141304291885280)) (node (node (lf 12751913102) (lf 8264952078723155656732) (lf 12751913102) (lf 12751913102)) (node (lf 14362935495) (lf 140750776483867) (lf 14362935495) (lf 14362935495)) (node (lf 16443547813) (lf 7674737355146901635140) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 128105521160359) (lf 9371756731943835041836) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707800064226900869260) (lf 8707745983091911983112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 909359) (lf 3482023))) (node (node (node (lf 9887652997286160605194) (lf 6346382602065745772560) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430036119) (lf 9076861015148939018260) (lf 14430036119) (lf 14430036119)) (lf 17249001657)) (node (node (lf 47832446984199) (lf 7895963151853741735960) (lf 47832446984199) (lf 47832446984199)) (node (lf 2056383) (lf 138004682096672) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 1153012775078117412) (lf 8523620447) (lf 8523620447)) (lf 3211529)) (node (node (lf 10773348923201055662114) (lf 8265096193911231774748) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12101532530700077023240) (lf 1130537662727225452) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577847527) (lf 8560226107782356140102) (lf 16577847527) (lf 16577847527)) (lf 3457353)) (node (node (lf 11745468587) (lf 9372080991117006307372) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879004368910) (lf 666609712812425228) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 7315726417) (lf 3391869))) (node (node (node (lf 3154239495) (lf 6641602564839673528336) (lf 3154239495) (lf 3154239495)) (node (lf 65425170178103) (lf 1130485978969063432) (lf 65425170178103) (lf 65425170178103)) (node (lf 1745049) (lf 8707754997987748134934) (lf 1745049) (lf 1745049)) (lf 1040507)) (node (node (lf 18143619751945) (lf 8264952076524132401176) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091053) (lf 1130511269750145062) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 1153035864822644772) (lf 15101321425) (lf 15101321425)) (lf 3522841)) (node (node (lf 127005338443943) (lf 7527082322370501181480) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 7674512142180183867400) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 9003056057440805912656) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408215)) (node (node (lf 1062952877763674276) (lf 100067638165556) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395921) (lf 8707800028486463782924) (lf 53331750395921) (lf 53331750395921)) (lf 64329148440629) (lf 918813493921603600))))))
set_option maxRecDepth 524288 in
private def p27516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x237427088e1063e107425784330eea1f843cb84f29dc733d45d28ced06a63af40d980f1090a323c04d8e9d10ee147c058801319d13b8628e8e909dbf3aa446c4e7d8ace33de67a85e10bb633dc67f8cf90b0639f275eccf50ad63a840ea46e599ea06cc3d987930dca3af401c4edd9bce3a423dac7b50dcd099e67a83530632109c220826719d20c94736803a9db739cc01b443b887612aa233c46706851c8e01487229db3155c2bf47378206093c39b4ed78a5210bc3044737833a0a0c39b8e7a8ddf1f643774ebf805a3afa39fc7ed0e7e0b4276ac00d19d13a9e0aa81991d4d3b4e188813e9da314bc7594ecf8a2a172a766c42f13013b2e05980e086e7156c1b983409d93193414c46f18fa21bc40404ec78202323a75fcead1cf609ec75f8cfc9d8b133c09a4ebb8a1a172a37ac7d90de91d46140817a88871d6c3a8863a84cf11042218ebb19d1096e133825b05cd39ee0aa8e7a9d87156c1b78e9a9d8308240424ea386320a1c74f8ead1d461d6a75fc46101dd3af604d8c8e9d7714a467d4eb98c7a145a3a8c7930fa51b2e36587509d6f1f043e6c7d90f993ad60aa80211cf7154c73d4eb38b0616ba758c31706493abe2c185ca8227044c0774eab83c60b9a736ce6d0e9933d67558cf49d5b05542aa817a9c5315747144eab8ce233fa754c105191d3a9e10581789d4b0c5427781429d330a0412787371d313a8e3c987248a37146c2b94ea18cea33fa37bc20d02f1039618b802b0696113474f86f701c91d661438e9881c70c6419d80e30def1bdc3ac4e9f8aa2113419d4e9d9d22008c3d9803b05371e4c372429985320b6c14d4e5382a6394a74cc1551d311c860aa820b02f2020439087d10de13a6e22f83429d33152c014817a8e47055405980f7050205ec07287230def1edc37b4e9783920e14027427982d6035c13ac27905aa09d274ac45d0679388e3238e2299233a5474b8c910352328a74bc1ad036a323274acb9b172606ac5c745b58fb21f3431c45b18b6a14342d84e9385b20b4c35c86b29d2315242b94e8f85a63a3627481449d170c34188818a9d130c2c1494e878ec61f843b647b58e8e1ed2742c14f11e23a0e11388e49d03159c0c547f78fee1d1616887490e891cd614487f10fae1cd2720ce41029e05344624e7f884217da3e1c7db0f8539f635585c69cf70a0c0bd4e798412172a3e3c319005a0cea305c52b02c6182c38bc7170f6e1f1a73bc119009d39d62b185169ce7173c36e4e7188b21092737c563030d1c4e01c87131cdb1f6c36f4e6b8b9e1eb2734c35b069e2a32733cb1904962b0a732c4311cc71f8c3bbc7d70eed1f7e28b86850be212aa368c7df0da21e5c27b4e6189661a2a72fc317064539763ec87549cb7396c64d818f1921396e0d3819b19152616141898482bf054c0af4e59835e212a614c0ff01f20414614468b8cfa1a2a2f6c6850bd9395e18b851f06aa0c8a72ac6eb0e2917b62f684aa9ca7092c29081608e6f0ab438e87d90e6d3946311869a9c9f050c726c31506221732725c38b09620e8a724c4ef062a1aca6d9c30d1b65391e179859b0d1d391625784f29c871a0426686170d3d3906487814912991a76268869c9c7f0fc42dd8d8c8bd71a0434d869d0bd614dc28b4e3d91a2230471dc2fd02651b1600286c50d8538e62c483929c6f13e43538e358fd61e52719c7990dfb1f5c37e4e318aca0d12717c3130d6938b629983309c5714d40dd857e9c530a340df81889c4f14840af4e25861a050a6fec2151bfa15a407683449c470c3c3574e2184860b9a70fc4cb0781387611f82948e73384c39c4e1b8fb21eb235ac6830d6938663db873a9c2f385c2b946cb8d961f2270bce130f5d38563c987509c271f6c3894e1188be0da419f436b86d6156c1a0471b88be0da41a146cf8d9e1c6a707c5610ad2086a6d8c53b0b5d1dbe6d8876e9c1b160c2e34e0b9bf21f72704c6830316158c2b386b49c0f15a41a04e0589921c22701c2fd09f91dae3b587ed0f2938060ef821e89fb133c27e4dff9bde13e26fec569031537ee35d86b714bd107e20f84448dd71f443754df98fda1daa398c4c507791b6636c87309bef1a0434e4df58fb61d326f9c56903111df63f6877c9be31c0c3cb46d58daa1dba6f7cdad0f2d37b63be87ed0fb91e163cf87848da71b4c3c04deb8ea21e4c38c4da789a6369a6f4c72f0fae1c126f2c4d51bc91abe34186ae8003000428f83230ae6379e3a687db0f5d379618081389bc70c244f24de18b0616b26efc72f0fae1f8a6eec6d30e6a0a226edc55f0b8d37660ef821a9baf144c28a85c69bab142c28685c69ba71b5c3f347bd8daa1ef26dfc2f11b7d37463f587dc9b9f19fc27285bb0d45088e17082229b9b01c409c4dcb83be080a6e4c68105fe16a434f4db58cfa36d2381c7e10e05371e0b282f703f91cb63f0872c9b8b107421a4dc3883a114a6e0c07302da08126dfc4c10b2e1a3a6dec23f1b77077c17b82e69b73048c260812c9b6f0be406481369b6b13043464db381d2050a3d1c7110b9f1f6438e45cd8b9a14442e746c18d821e8c2844db18f7e1fca6d7c16b03a136b63f087de8fd71fb43f546db8fd61fcc36d86d50fba1dbc3478dab891a0f6a6d4c2f703fd369e03a870985fa04e236bc6d70e1136961f88da389ba13e227ec0cb026d13ee27e848909f5) (q (ReplayFast.packedGroup 6 0x14442d546ef8aae3aba040c6ef010136f62638696864b00a41924db58ac20d1267ec31519f313bc0a24cf58a3e15ca676c7ad1d2133a628e857299c70f2c0264ce18a523ac266ec20b02f1336625085068fa31f44671819b19b1336e2698134991f12941de4c7989d2050261cc51d0179304e0e0855d0afd2fc62778146974b14bc2bf4af3804a082c2a5817895e30e6c72b48e18af6198433585f70a2d1fb62ab857f0d7637523f0c30d1d191f5e26481348fa306c40cb8cdc8f7f15a41a147b78ab60d0a3d5c4b509ed1b6e33e86da8e430094390460b86a63a720a9c1530c1503962a580e48e6f008439b47a980423a9a3d3c02d1d451e7e18c8e9e8f3b054c71347938cfa391a3c8c6811ca11e3e1f28e4a825b048c096478d89a63732348c67d0d21058e0a9816282bb054c0ae416182a60582097c123025d04c609181308257048c0954327862e0c9a0bbc15502ed0cee18c833a82f305540bc46a98cfe1aa2352c67f0d491a8e33f86a28e9319f46df468d8cfa1a32347c67d0d1d1a9e33f86a68e171d2438546ff8e921bfa379c79f0de51dc63cf879c8ed31e7c3b847478f3e1da2366c7470d991cf63a3873c8dcf1d1c37346c98f261b223adc7930eb51d9e3df87668ebf1efc3af472f8fae1cba363c7e10d8d0b463f082d08ec71f843b147298fda1ca205ac7ed01691cce3f687328e1f1edc38741dd8fa20772386c7d10e1914263d585088f171ea428447898f4e142224ac79109291e1e3c584948e831e3424a47298f0e1252379c78f09291b1e3c4849485a31d0416841dd8e52077205ac6f30169001636380048d931b2400246cd8d9a001246fc5150b59235608f8e968fb700b475647d98d0a39fa3d8c4e71d251a76340869c8f4b06ac72947818aba38aa2fbc6850bed1ab634186ac8d631a0c35846b38d061aca2c6c6870b191a6e340869a8d331a0434c46978d021a5a34fc6810d3d1d5617a8db488cf159423347518d063922133c4d11b91081e17082dd052901363a88ced009a1d540168cdb19ea081c0d88ce1051a06340c485630f01081e13387a50086081a3d2c207068e099c3d8800d19d211d43d242078f62081c3a88ced009a009c609826719ea013c051800d0012323c5f88ce9187204a41a5892911b23b14099899905f2030c4be47b18f6211d4133804104ce1d446768cf5001a001c674834b1d511ec613380410ea233b4026802d19b61d541038027182602140be80ee8f4b323c103875119da01340168cdb19ea152413387550012001c0778c3917e20a340948ce102020004425805b1c79081e13381190ea905ee30b86be817b152c0aa80bd02f5080610082d7040d1d563d882670eaa31e401587a519d91ec61338755009a1e962b4837106811d5663c8cdb005201343a8c26719ea176c3a18cf88e9b111c19f474386e21cee2b083408e4f0dc473e471d8b0616aa191c5490646386c74846e5861636f2026c04d1872002413346c38ac6171a026cea1009a3b1c670444b8e8e1c9a192c19f0ea10c8e0aa83190e3a1d540bd833b04f609fe22380ee823b0c440a240e3852203ba026c04d19da33d408e834b01c633a208ec27f19b63a541918267023a33d42a4819f0ae61eb43ec871d0ea23afc63c427f9d42338413f8c79064633d42a48319036215cc3d687d90eaa3a7c46a427f864633d42a481b104fe15ca191c26719ea147c76a427f99ea06c4133811d0a920c643d687b10fb21edc3aa873b0676111c077827b055d0136750804c84fb13ac717424989be38da026c04d04ce33d4676834b1da9076e270838b092a1b9422940e5833e39ec05ece6b0ae5013661c8267009a31e408c80e319d2338467680bd19c233d40d888d6817b33d428f854906322bcc578818d01ca33f42b987af0f5a1ec43ed87d90f6e1e943a686c30eaa1cec1918325067612dc1c5842b089612543c7879f0e860abc158827d04fe18bc12480bd05a2055c00281db0a1103960c688e081c70034133404d99da013461c80b319c2099c67a81b1174a336c07188d906fa33a407288d481c7121467a8ce103622622026cc390166036c6708cf519da15240c6804d174a336c46f80e3089a33f42b38e819d1604fa46fc267187233840c68ba519b602cc67a890706fa237a5d2ccf51d463a645d28cfc91c333d428f854906323af42b948df99d223840728cfd11be3a0275ec7af0fb61d34192842f1749039614280e491c333d413d818101ca2382026c267009a011c61c8cf519da15ac0e68ebd191e304c04988a29d7b099c02380b31d7a3b2410a8cf90bb633d2764ccf50a923a0467e844d01c53af60be80849d53323c5f8809711453a567508ce09cfb159474a4cff8f2e1dd63f0877499f717b467bc42509551d460aa854b0ea12e9632c8cfa91c333dc67e48df842a1e0246ace7d19f9099e75082668def055437b426784ce3af45d28cf50366338446f847508ba117c23b8cfd18f203f414288d51c0e3b2246fc267068a33d42b087818bb633e2372c7810fae1e2a133cba519da099c0118cf506a606cc3378cfb0dca3b82133cba519da33d41a98ebd0366338477188df04ce11d476f48df99ea0d4c0d981031d3a147467d866719fd099e5d28ce11d52099a46ec0950071099e61c8ba51d7a33b4771802319ea0d4c0d9856b11b2237c1338481070e) (ReplayFast.packedGroup 6 0x2f641a3873b1aee0d4c6c9815d0aae25b21c2c15d00522f641c283470e7635dc1a98d930aae1c6e29a857e870b05741c28d770ac21cec376c47506890e1638d83850dd91c6e0ae808d1c5634740148bd90042005462f81c31a76040c01d86df1bea0e146c980191ab2394c37ac42f19c10e161c2851f003235621c2c1c300522f641c2860a876b38bc69d4385802a05de1c28c5e81231b543a0408d80522f641da8d1d012202340c980e7802a341a051c54b0ae50236046802917b2308c00e8d9f00721b742e783b51a3a028c13d820b02ed028e05180e70dea051438ac4ed01dd1bd6048811501cf04fc051ce4d02b90236611802917b202340ae802917b21c6c6ac83591b26155c1a68d77068e0cf42238ec3190e0ed468e8c23003a028c36e86f5199603e407382810e29028e38d8d5900522f641a68d7706b2364c7618c8718460074051471b802e02420e4ce7902f103862898ece8123317c0148bd9039234ec08183b51a3a0674611801d0e36361404880370dba173c66e8c2300522f6400e83b51a3a317c0e48d3b033a040c38d8d85012200dc0708c870aaa152c6bb8ec31b25038636e86f501c11c6e62f802917b2072469d8103076a34740ce8c23003a023c38d80371b261b742e78cdd0aaa3a9a0e4cc5f03921c6c6c94d9f9b3e308a714c45f06891c6e1da8d1d00522f640d08c23003a05740478af30e4a0a6c01b803901ea0d6c1a98c871b0a35dc2b0871a9b3f00a40468bd8876b0ed474b45ef8bde09125b1c1870dca06225b0c28d03110f462b18e80876b05742b183b51aee38f41b48340876b0f446ac802918460f2c6c283751b3e14142088417076a02aa1e8c54900522f641a981b31846023c00e8b6116c6147c01c86df0dba0f2c1e783d31bea39746c28e5f06760e541e880531b3e1414055841488cb11941a2458b8a423a620f2c58b03c925b60148bd9068e0d344b6857e9b330d4c748466d9bce397a22dce131d31028e051803688af116c22b84aa82bb0574735438580520e145ec45dd805202745ec43d18a3e3ab20aec02917b205740dfc09b199505760e1802917b217746bb8023037e39f41a68c091ab2005c62f83d10dbe384c00c8d0703d63a640ae852b049619b21e8c01718be00a45ec8385006d06fe6cc85dd1aee15340148bd90046070c0df8d1d041a0dde0bc8725053600e20dfc3d11ab236642ee8d7700522f6401181c3003206fc1e48d84837f0ddc0098c0900522f6468380390dbe384c10081eb02ba25ac0df8d3b0496005c62f43d19b3217746bb854d00522f6401181c316c22d8c01c83cd07a20f2436f86dd0dc637d470985cf1cba1bd470c854f067634747148d070a5a3a64756ceb11cbe12dc20e8ea9874a1d9c3a04e298aba00a45ec8023037600540c48c5f04f638a464380f51d9538a62ae81bb031209ec00a8c5f00522f647148d3b02060aba37bc52b1d31153e2a786f68bbb36641b585dd1b093a9e1b58d769b3b09346ce4e938a5a397a6cec52b02c119b66ce866d1a7516361c8858c9cff08fc14b42ad8e720ab273ec02917b20d340098d589c5f0414665409d813a332a4b6c5331ab1070e0e18d9300522f640d787158cee34ea1c2c0ff199507263398d9e838700a40d98bd8817b15a40c3408d811a332a051c0f9199500a6003802880bf028c0424029870a063405e8d3b037a347402f8c87005207246c9854b0386341c60481eb0f3a1c442e78cdd184605e410485e51b0a029c04246ed8cee364a1c2c3851b0a02f469d811f0702013c66580a71846021c02f8c871812002462f800b01e61bb46834385801a02f469d811f00be321c0048ccb18be002c0798e931a0d017e02f8381070a39f202fcc091c5e00346ac80bd1a76047c004804f18be021c0058d07040239fc0f5852d1d321c54375896d1b0a029c6118ccb00a204a402f496d87c20e6c1df896c9c5f02f469d818d038607240de8d071b263474290854b1d321c442e78af3184638f40538e2f1c2235da750c0a31c6d3a660f5815e817b02f474bce511b25394e3358d9c9c5f00b400580071a0e30240f5815f1c5e1c4205ec0bd1aee0dc472941b988be0cfa05ec0bd001a356205ec1b91a3a00b40cb851f069602f41408c8702320c8a0dcce990372341c74b824b1d413a8e3bb87869d43002462f4e979ca2364c0d88e969d33002462f8ea104963a62750ce511b2606c4750897a9d2f00340058d591d2e341a750cea11d4619ac6c94ea3801a356412381b11d2e3a660058d069d2f147c7258e971d313a8614f8e9f80163a7600482749d33381c6bb4e4b8696392a74bc34706e235dc725ce911c961eba74ac50b06811c3e17b8dca8ddb01440f5812900be1bb438781509d270f846ac8159181208041df81eb0736239a745c7530d9e058273fc1a7031e068c6c98d1d1c5234ea158c24b0f4a1ce41584e538bb6394a735ce6b1b2539f671e8d929cd7176c6cc4e5785ba080a070c28101c1394e39d8d989ca319c46cf4e4b9c260582724c30d05cd391e06482f909a604da71ec5e51b090f162a581a102f10efe1df849b078938de2aa802d1c5f173c760817895e3147c76e8af0831708542b1818a9c570854737443f8f5e37d41f48e56887710fc21d40e1816603dc0704e278c1a145a70dc4f70d8e1e5a6e6cdf51cbd37260f185169b7f))) (q (q (ReplayFast.packedGroup 6 0xc341494f878c321a627c2c2e105aa05940ff4c2385ee308c1384f83898204ba7c0c4d302713dfe2d4869c9d7301640974bf18c863ae21ddc31517e10ebe1d783bb09553cb6270841d1e5a11427bec5210c150f1601083c49ef714b47584f798b063dde2b085c69eeb0ecc2d54e8b8a5a1bd41288e8a8393155401685cf03913dce296815e909f3dcc42780c110c53dce06280c31091023e04780389ee3147c72f47a98aaa1ea26ffcdff0d1d3dbe33786750d353db63658ed69ed7157c2e54f6990fe017444a47138a5a1c4c0af4f67832600e27b2c28d03093d8e26082f50d1d3d862b08eae9bd714b40898deb1cbd3d7e32682969ebb1adc34d4f5b8c1a1a6a76dc0211db6153a7acc88d0452220a72ace5500c13d5e15b82729eab155c2e340378dbe00da2c5c1a70b150cee011833a9ea7160c73a4f518a2216ba7a7c5470ae53d360b681fc9e9714442d94f4984960a0c4bc4f47803e03d401b408b80a2022c0304f458a0a10427a1ce5f1cda00e2395ce130e553d0622e82968f23133417d87909e7f017409745898d0e16242554f3d896a332a79dcde5001e3c0279cc4df0cfe048c25a86c68c4312c477246138c26188428b4f37861a13b407681429e6b136c26f8a5c9e6712d40a68f189e630c34074813e9e5f13b407581409e5b0f64795c6d50f053ca627680eb02853c9e25a814d1e323c966f884f69e470fcc26e8f21896a053478fcf191e3b37c427c4f1b80e204ea78cc2f100ae04ba78bc417077d2f366a68bcd069a357a78ac3010d353bce26a8ef29e0313547804f0789aa3c1a789c3130443191427586b0843b088416e821c9e23032c7624ef985f23be23c9c4b11aee1e4a787c41d0e513c360be82989e1705f4103821a9e13139c35d83130d653c1e0648f009e0b01ac6f24f03898e139c35c85069e030c0409b4eff80d604d277ec05302653bee0ad82529dbf3b7c3f146db8b761b6a77cc0c9026537f605b8dfc9bbf12f434745f18be210920b9c53b02e509566ef82549def0c1c7294ef58b3612f43484ef3860237da778c4bd0f253bbe18084fc9ddb1f9c775c7711dd30fc42794ee7816e10ca772c38b07493b8e35e8bd89dbf1ddc21a4ed58fd6394e2728e529d9f1fd43b88ecb87ca13ca764c2ef0c061a32763c2ad08a53b0e20880b09d83131c17f84e70d720c3c6fb86b10d66167c73e4ebf9c560a6275ec16503953ab611f82729d4f12841e04e9985fe1af4263869a9d2f0e2c1d04e818c06321e1778c870d19394617e8e509cfb157c2f54e798fd61a9a735c70b0ef5394e2dd86a69ca3132410b4e4d85ea13042c7868e9c7b05941384e2f80d237926fec5f904e5373603481329b270e2c1ed41f383e63616173824502ef143c0bb46db8db61a9a6bbc7e70ee213ca2eec3110bb935662728d3b8716317a68ec0530b1e080a683c5c10d4d332e05f812c990f377c12b4c5f8d4e1dbc1ed4c2385c207fa604c0d5026d1d1e3a387f497b3186434d46f38de61fd24b6c77708611e1630b869a887310e425547538c661a92386c2eb096e0174370c0c5026117760418e8c870b0e941c281308a33020c10f43b59baa3b62083c1c3020d0e163b38706855b1e143fa428b8e8e1f9a10bc0690271070e38186fa837f07842d541778a2a16aa0aec17d043105462648138822714b474c40e79b3a093415640299ca200a204ec55502f1023674c80950e2500a6046815d00522f6404e801f0042008c6438d1d1bfa35da04ecd93013a35dc0ae873b0bca085a04ec02917b2364c1a981bf0dba173c2a48e5d06760274370870d01ce317c1458d0700522f64665809b02260044604411382520542073c28b01cd0276223828b1a0e02740148bd9070a321c08981b70769044e014809d038634740e987db04f6044c0bb4385813a070c0148bd901fa037469d87db036e34720dfc1c300522f640df8038851700a45ec8d93051635dc1a9802303860e14604845b812a1c4c2c54385805205646c9809d011a05740e78215010a029471e428b82b20274046815d005215841a281d5039e062c1b7828b09da050a1b7c0ed031502764b6802917b205740468e2b1a3a00840e183851a0e116c01c86df1c26027439d836f18123a642c5852d1b260d946ac436f8a320574046809d0e7602140528d850bca0dba28cc96d00522f640ae808d1c56347401081c308b600e436e85cf013a1cec10483c506df0dbc6c9445b82ba027439d85dd042f0da46c2409d88b60e1468381c3013a1c440af82350a31027628c80871aee116c10b815d011a38ac68e855512da00a45ec83851a0e00840e185cf02f2082404e8d8506ea35642e6831509de1ac42828415072a397c3a986cf0452057a04ec02917b2027428ccd7708b605740468e2b1a3a15544b6802917b20e146838021038600e436f86dd1c26173c0af822902f1116e1c28d070a42364c2958e52842f308c6c982171b0a05742ab808d1c5634744b6802917b200840e1857f0a3214cc6ac83f500720f9c6e686de842f05742ab808d0afe14642868dd508b6172c0438217082e1fb46cfc4e70d61308e71e83851a0e14840e1845b18461c44670c23502bd308e0148bd902ba02347158d1d0042173c11783c488b725b40148bd9070a341c0ae808d1c56347401081c310ee00e405286df08b630224b6c15d0052) (ReplayFast.packedGroup 6 0x28bc48782a51321051e24f8146833f067c5d750658516292a831c231132105c60b88274a0c314ec2d6505f8c661aa2755c6871d553f563428fd4a0bb003c0088274a0b713447aec2fb0c323d7273ec4d51de639f42c18750a0b3186435b8f14a0af134434e859d1cf93c663818f18a0330be40689018a0ab17e405b8dc4a04f0c34813505189c618cc3a9841d01ba3b1a822c01104dd40f6137853f04e5392611f8e48a06740cc3475017819a405a81bc4e11bf21df41ed849308a5409611f9024a06712243534fe589da03b40a346d78dae1fd2645cc8b052d328e81e8b93192e0684651463f9f7618fc0ef8fc29f97155c822463f929a18fc819858f1f96099c7e48165149612fc02c8fe50e1e02dc1608274a0673f2c7e482c102ca308a815c1df03fd406e2c78fb88387070c0884fe789763f9a62fc4e518bd3f9e060812c9f97186431f4e7d9f1a39f43a84fc385ee05b48144f8585ee05b481945c98ac61722387c059025518fe38783110c7d33e617a8eb896c706bc0d981991a1518fe3878315206e29822fbc2f51b71108e211863f0c2217da387cfbb1f962d8c3878cf920851c3e5b182b716c63f2c7dd81df0e1e158c7e185c68e1f29847dd81df043e28bc183870e96c7297c7dd8fcb1fce1a0c5b18dbb20563e144a64fe79f7640747dd81df14c228bc183870f043e3f2c52f8fc90ac6077c17b81651f0a07fc4a68583205640047f3470f9f76297c2dd83f50e1d3f2e7e5901aa0871d4432f8fc0a0373eec0ef8dd905ee4144341901b02de07fc0fe800f0a6e410a828cfbb1bb2077c10c83f50b6e297c5308dd50e1e0c1c517823f052a157c828470f89ca01e417b8e5318be1fbc1c5870f149625340688fe2a0a716ec6684fc38d0e160c7e150518dca404e34286870a2d3f9e7f38e7496c7077c341901316c5413e1a58bc28e1f0bd4387502b85c240aa7f0c2f51fc1413617b80d100de04ca825c007001204ca824c7dd0fd61d4a823c49f0285400e54281b115213e160b282f705ea3e140ee826f0bf202dc3aa8dd31b713e1626082f505c23e146e3858f200541162ac86b4a08705b413a504185c207f281fc9ed045626420cac195175d3ebe2678fae9917159c0c34191832206a40ce8c8a83232e440c88b8ea07b40f40cf819d173540f664d81b51721041e17a81071b7140ee17b816d01a209ba81cc23f0c8e0a5281bc9ed0b7a407e35f901ea06b10942c44d1d85ea3472819c00703f940c60b78c22a05f087c10c902d8ac606227f3c6851fcd40ae0378dc68df31ccc37c501b8626406a814c06f03f9409e326902581da0a5a811c0db02853efe2678fbe832b2ea40ca8bd4a03b08fc80086e50d0a40727f0cdb90eaa02dc7f047178e2e1822704c4ef062a3822810c64f0d69407e2e68cd0a03b08fc372830b0d0e3eaa067c61f019e09d27d4c2f71f5209ba7f2cfe50e0d406e2e285c31fcd40660b5826ea02f05ac13a50158b461a7a809c3130b8a086c808c5671f81403e2db86291f81341e2728d06a01b0c542778fd0a017046c0a150098cce3312803c499094a0f0a802c06f1df1400e029868f1ba63bd2387cdad0e06130477a868f00a6163c3874ea7892e3a9a68ecdad0e060bdc2608dfd1dea1a3c1708d1c9fdf1a1c7f7500185ee05bc30e82709fff17e413a4fe380ea3f8a7fec16f0c3a09d27fdc3ef066a0f627fbc4c105ea3fdc0964ff982da033413a4fbb845e27b2145cef105163eea7fbcdd30ea93fd62778db29fe701647f24fbb897a166c7dd4ebb8a163aea7f8c0531de93fbe0f082e69fdb0b8416b82708bef09042fb4cf9842a33e27b6cf6d0de93fae08181b50c153fa6138801504e527562cb89d484fb191413e4fe79b76090428b4fe58ece3ee27f1c4d3027509de00882769fc317e413b4fdf85f21e327eec18904353f6e6e482e69fb304e47ebc00f026d3f5612082e69fa73ea413b4fc385ee3f0a7e8c08502893f3e11a89cc9f9b10546624fcb85823f2611b89909f8f3e347b587509f8b0fd46624fc383fe096612c82e69f8313bc18a86b49f7f035409d4fbd8b8a145a7cfc4cf1f3d3eee02d8fb987d23b927dbc1e10b193ed617e807504053ece2e1858c9f63191c7c64af385f22bca7d7c2f701aa01d409d4ddf8b2a377a7d6c7490982374c78c4fab8a2e192c0c182949f530b84102425f84be0812325c6410c96145a7d3c2f9026d3e1e0b281d4811b069404642498cfe0922609c38318253b6e0cc8eda88b7069c22d4e4b8a5a392a578c34f15e13d5e30f8f569e9f0c246834f3d89b6370a71ec51d1e9d18861f2862099bb052c79e4ccb85da332a0eec2f71c7904960128cdc816b049405a415782ae077279fc2f11e7d1d4e18387529f070bec7c34ef585ea3e0a04ec02d01393b2625c8ec888cb15842324c0985e63bd210bc2fd042d2bce2678c088f3f066c579402b80561e7a131c2630bdd3c5626a8f149f4b0c4c2e2817f1bb13e8e2588fa187fa13e279fc4bf1e7d3e7e06981369f3b034c09d4f57847e03547ab4dfd85ea13043818dad025a37f43aa4f9b8972030417a812c8ea7138c3a94f9989ce0c3c3584f9789763c6275cc4bf1d713e560348ef89f27136c3d54ebf89de0c5435a82bd01d23afc1dd4f9189ee3e3e71a86a482bb0c2c0ae4f8d89de0c543584f8b871612dc24a4f8981d2)) (q (ReplayFast.packedGroup 6 0x12d425884af12ad3e4600c8fd281332dd404c8bb4975b137c7c84bab85f20344009813293bb42e405089dc96c72d8c5d6819b03622eaa5d6cb63175a065c5db4f4b8a163d2a4adc4b3096a12c44ad443d896612c445b4439887a10e2862c8a3029a2512861c875029a249a860c989114608ac4f24961896612d42578960a17f012c05745398e063cfa132c5390661006e066801a84b3099412c50bd938222747938940a17713c472088670296214a7e9c2f70026005c7e950b9a1722f9c04a8b98a173026404f8b729fa312cc2588a4c844b42e47e8822512d142e64d88975046222327c0c06b1f0142360cd809c844b08941138874a10712cc25884af14d941ce3b884faa0bf00cc202835ca053136c2274fd1845608944414fcf899e085a109c2bd008e15dc1094fc9808e02ba7ddc4cd21053e2600c817300220efa7bfcf4f1ba337446ef4e87847a3e92109c18103a5081e15d817d040e0572071d0731321024e049831509de050c67e80e30ea23e343418fbb1f9e084c17e82e7209a0a3a73ec167205127561808e7c8be701bc0638132851f0a3c2f940e39f92038c720809309de36cc3a88cfd03160c547c68fcf010e0b1431e89d5039605a47de8fd093bb026c04b8b7693ab038c0228e4081c7038c0c68fc88dc3169430a86988c37167484645f38be60912049c09314c1098e272807b1efd024e1318f3b0125098e0498fcf03e6292c20082ff0cfe098c720894d0246016425f861b145e0c1c7dd83111e5213942dd838b14b2417c3f787630d8e0e9420e858f14a613346fb43f585da0fd230dcf311b6601e424b84d91bee163c2dd8fb91d0e425a1fac4bb0dc1024e52f809307ea16ec0438fcf13ba369c4ea409384c6024c30d8e4093bb3f3c6d38a4a8c370b147e440939f923eec7e7826307ea27741888f2909ca077c04990b91f1205f416a861aa17316ec52c8a2f1dee1fcc36a83dd066a121452050b78b064252857c4d3018e42ba69dc30709ca16ec69d49dd84c6277472050b5800e04827f1c2fd1fc5098e1318fc89f3b133c17e806f1f3942ce183905e92bf02fc4af50b180a63792131c18d04c542be03881348fbf15943ef50ad89423f42855c0c31b893e960ec82eb05a13dfe2e090968d230bbc34842578546095a131c0e31efe3f3c7d28f15060213543408fbb0622077c1738263026d429623a84189f4b038c7bf8fcf0c7e28347798f150a6e17e418084d503e6292c2cf87851eb60aec3258a530a2e12dc2bb81810532036c07480ed121e29640618dc50ef61bfc084802f03a53dfe4ee80e294e736b46ef49dd9f9e297c53080870b760fd46d38a4b13ab10542ca8d8d0fb3361c6ea871c8d571aac539859913b91aae2ca89d483e70bfc7bf40e39f9242ac0f98dfb03e63eec7e780e32155186e0b390a481c718fc506894d20ee426c5258a531f4a077c07185c30d56183c30d85170fb20b546ecc1672055186e0b4857b0b4e186a071c31309de050c7e0827d1bb211fc0714f5b85fe3d6a855cfbb1f9e07cc3a885c31f1a33f45f8821502d215ec33181cca1530bfc1734f8982fa0ae47c450918232050a1e0c4cb078642441e050a78a7616aa838c2ed20e241e2851c6470d694246194841685130a8c1444de99bd2332a83bc2f520ed40ae03981fc83e707cc5304fc585fe16a410141f383e62642666c243052930060be830b1bb11cd6183905f0c66037439a4beb97ca026465041fb882e33120f9cfcf02ce3f3c7dd81f303f60c440ef820121563f3c7dd81f303f6080417f86bf062208246008dd90b063de42e38577193e2fac64a8cc9197242442c54c01842a414a34acd8d0bb6360a0fdc2ff03f61afc0438ccd0afa105c7e245ef87ea300404a8bd083e73eec7e781df03e6429c851831103be1a04173863f0bde37646eb82448beb199c13345ef8c7e0c440ef868105ce021c0bf8167205616a42cf85a5082a0fd428b85ef009a004c00785f5215a1a542228c2f198242a465550ad8f0a363c6a88c5b215310bc1288a1e83e707cc85450ab9c0208642c1817f0b8d42a67e78fbb03be429a0f9cfcf1f7642a435f8fbb1f9e18fc8558311010e10541fa816716a207cc81550ab80e63f3a666ccc90bc23332854c1df2146429e0b381fca14705f415d8167214542960fe90a3800e072a643c6030972030c64350a18b6e1a8a84fc2a304a5417e271905e8c2f185c133495f8186257a84ec2ef1bbd426e83c8dd31d91426602281d48f0b13343c2509787160fa41ed49fd8b7616fc4fe5071818a41c284ac16700e60802849c0dd20fd424638885cf0139423e15d8294a11b2fc4844c4d12111422e25f8fb8a113168c810c6150d2d389e18790208d3b134434e869b0b3a168c71350878ab6145a842c2d5052d420e30b8696a1031adc7d84fe5861a3f926dcc2f51b71079610981e4a0ff0c1c31987350ea53afe3238ebe991703a46458f88a0fb002c0fe4ff39fe61f9283dc535040136e63818dad1b72093c3aa461b865a150a307c61b0c1e3ef283cc2ed097603140964e8189820314740507799f2374c6ef5075835a34e2839ca2f05422832838cde904ad080e101801103fd2f6617d8bd8a0df18648354fbd8b863ef2836c52102c141ae17d8fe8a0d300240e5506785f6188c266869e894b132c1e184a5088918fe31f8fce975f) (ReplayFast.packedGroup 6 0x1822a9c1810032154a2b2c7591c222b2a2a9d13d22410a1e00c8a88830306041ac855305220d540058a830d0a1a1c28b85610946127425487df152e2a3c01e82df05c6384453f829d050e150654a8a8305ca0b7c10d819b0a81154e1a38e94830311740c0854d80162a4222ec535210d06061ab8347007a0b9416f8b450302198c5ac8e11159211746f98b03050e44f45aa821b03321506106897288bb198c16f82e31c0e0a720c0c3471c222c5401e82df05c62b240c08b03052606740fc8b590aa61c8a0fcc6850d06159422e41819be63d043df403d83f206ec01e8541166e060488f454183f215a4714912a8a37379c37a42af8bd23db2148c6870d0a43aa136c6830b8d00f6005803d03f206ec54886870d06176c3618a94836f29742e089ea807b0ccc0fc81bb001600f48a281f9037600f40db8023066609b436e86e31cba38640c08b5507aa2aac1488ac90056448a148cb15031a1a0c8a482af04f6062c5aa854d0676111c1488b59224e18cc242891284db07e40dd914d228d060634386830d8500f60fc818d0d0e1a142a48353007a150473a81810d0e1a0428d85e50bb62d347ba8b5c830309b40fc803d19ea06040c683530a921eb472e833b088e1ecc14d8023007600e407880fd012a004c0778a9c84db07e401e86870d0a150473a81b70bb62c5a01ec1f9036e063401e826d161e2c640b5865284db00f41a98549031a19ec2b3826d14f644d4081874c84db147c0c6865304da182c1a985490cf6040c53b874da2261ebc3d68df51cba16cc7b8833b096e107421a838b09c23a8a329c53f0d0a1a0431384272226379c2d94567807a2cac29f81f90d0a178459385db1ea62ca2148c6850d06159c1488652807b0d4c2a481f9036e06343a68ce90f660a6c46e803d01362b5a46ed13f161d1d360c681f9036e1d341a98549004616cc7b884291dc21eb43d98e5d05360cec89c8039087e237404d8ad291bb041404a8a790716138425b867b0e521d842f083a48e9b14741a98edc83f3002c0c69143229607e4541801915fe0d643378b090cc62c2c71e87af1bea1bd400a8ab483f307e400591430cea2a62134c34b0de907e68a59143229e1c7c6fa801904d2452c00c911b2296453c2e787ad031a36640fc42698d0a1a04134853f0c4e109c3348b2f0b67147c1ac8eb083f300648a7872505361c7c6fa914b031a07e42d9835b06b22c8a2d9c5b30bca2c8a2d9c0210d063dc401c84011666176c2f08b4d1ef22d1a0fcd1430cde453c2e787ad0e4a0a6c38f8df50042452c2a586870d021d341a38369163e23742f08f71153e2ce41ca853b03f216ca3a6d11b031a1d3458f873b2241453e010914b031a453c1a3835906a6153c00c8b1f0e762ca28a7d14b2286063400c91510cd2453c5975151a29600648a887b305360f141179102a2a3446c0c680a2a29f147c342868104d214fc31384271d62379c051514ba28607148a5514d81362b6a8a5c67516b5450e005914303a545260828adaa28f002c0c68039228b006488e51438aee14d480951418ce22d0a843c6870d0a421a89fc10515ad27d62dd89f48e9b0d642b94723802a2af43a68722a27b1a1c89dc6831eed44e61ac803a88bb1174329513786a60d6458f51358a3e182a899cb2f069a2a62596cb3d06962cb2898c5db169944be897834f06aa2c7a897cb3306962c8a896c0a7028944ae25182df028544a608c80eea24f2914483863301d628fa892c4a305be0512891cb590cba2d6a67ac6870d0a150428b45d184121742582c6870d0a2c1428b85450ac233d4890c5db16512d7e2ed8b5c960b14ec29f8b5f0a9617845824b5f8bc233a45af511f8bb62cea88ecb37164a0d34548511b8a3e14745954f738aaa063c09287a31ee544660f6815ea22f0ff42ca8dfea22b16642cb88b6a227147c1a58e909edb093c7b64c8f8996323c22251118b7a0922887c2f30b2e37fa771c2fb098e3b8a3d5c7710f554436060814b0bee37c47c9452b8a56058a885c2f71b763fbc2e55109810e104a883c42f1405441603583be91bb066446e51038042066401c47c78aaa1f1a64bc251188532366468c9703262e4a365c6cb064d440638190ff8f2e3692872c4df21c943f62018407116143ee03682009b8b12bc26d8dc519fe13d287cc4c109e637bc3aa5093847a424a873c61921cd43de25a88668c371adc7dd861b1f191abe18986ae8fef056c026458d8b3a16320ecc67f03b21fdc7a74edf9d92180c76f50f585da04b281cc2b720711c3e25f870e9efb06b47be46e185fe1b8280bc2bf202d3ece0f18fb29a0f0c246834f5785f23d5a66ec2ed19b90c8e016832291c315dc4704dff896637fa879c30713c540c629890309cf3137c73c84f6a1e30bcc34650dd85e24372067c2c3019d43be7788882a1db1e5c27c50eb8ad2145a5d9cbb106962eca874cd25069a34a2873c2fb0d3d43967c784f89cf339e43ca50e3844e2742870c2db05a609c286fc4d50d3d3f76170823f1fb9437617a89ce97fb31540948bfc9f7f0be47df5003a00606bc0d98b14a1b7034409b50d9896212bc52350d7938a0c844e450d59262434e113893497ff07b40f58bfea1a3006419880170a7a09d2867c5310a6a09c2866c4df0f25432e25984af14a9432600b8274a18f053444e50b992a2293c02c88ae9fa7)))) (q (q (ReplayFast.packedGroup 6 0xc3c81c473987fe13e2395ce3509e5196e32d8fc08ddb2d7c5a9423987aa3092089c1eb0472044a371c52722311b5e10a80848d8719543a8467b86223ca2154cd9d0e720aa211cc72b047118b63d1858a8bbf16ec65f45d583d63dca2d5c359209d15062a085f68acb1ef42f3456188561ca22acc311028515360b282008a83374c7b1453f8bf202dc7fb45258e163e2a22ec5830b0e087a1cdc50b1ea10a4606180bf12590a1e4c089250182234a136c2f30b2e12cc3474197810e38da0c0ca970506150201ec0190079022e36b8d06807b00f404585690dda381a045c08b007a117413681970302177c5928b030a4a0e6404f853f1cbd022e2a6803d08ba2d4c2f28196807b09b4017819707c219ec0458181007a2c7c1438b37070e004454f839b0366265a143c08b228109b6045826d08ba065c1f0867b0bc625dc59c426d832e022c1368b370a9a177c59c426d84da0a1c148854d0d0e44ec5ae454d832e0f8433d8976852317640cb428784da065c1f0867b03021a1c172868505be2d4c5928a91002214ec55082910a2e0e6c581856116aa086c106837113e509b613682870a9a1d0c5aa454d8bbe065a143c1970bbe2a42136c5d5032f022c2d581970a9a11742b241978b5609b4045862d166e065c3398b42832f022c14385750116065c34386830bae171c59d42878a6a060401e86870d0a145c58982df05c615642ae8b3d050e2c02316c45d0b5644f45aa826d0bae065a2d5c26d0bc2065a28dc20d0789065e045851b163e2ce40cb856580162a320cbc011153e065c59b81810d0e1a0c04a85db167625dc361839516023dc429fce6d2205065e0088a9f0a7606043438685032e2a3429f8b010aba145a29fc0950d0e1a0c0cc802122061b742e7854f1eaa2cea0cbc181007a0b9416f86830706304c76c8b011676086c3ac8197168619cc589451b83021a1c342845d0a362d4c008853b15420a4428b8b030a8a15845aa820d0a9a0dde0cc809500420dda28dc6870d063ddc28d853f052214ec703836d11b914fe0cd874c8a37060428d8b5f0a760a44582451b8f5a173c34384a9094612742ed8b5d0a760a443ef8b070aca2d9a136c6870d0219ec2d5808b166611744d0408b8116146c29f826d168a06cc0058a8e84db022c33d85350dc614fc0458b4704da175c5a6426d8d0e155c136453f8d0e1a0c29f8f55011619ec4bb862d0bc62d4a316c53f0c5a1a1c17282df0d06171c2e68563043118b628d803d1c5618b43a6c1b300162a0a316c19b0a3514fe1e4808b0cf625dc2f18b5c8a37022c28d867b0d0e1a0429f90a7164d14fe045851b164614fc2ef8b248a7f14d4045851b16461a1c34285d51652155c28b451b811619ec0c0803d0d0e1a1428d853f0a6a18b41cc874d132d18b629f808b13e914fe28d874f016e022c33d803d093a1a04253862d0a7e111440785df169e10bc4c3480f968a2d5c1cc842f134518b628d8525011619ec18c8181007a1a1c34286810d0624ac5a28399134a203c4d38e5f0b22145c3a585d50a8a173c5aa86c11cea157c5818b590c5a1f6a495c5e10a37022c33d86870d02146c2d5d0a7168d146e3a7808b0cf6267453b851b125625dc2d58b52925702dc01e82d9093a014c1cd813b134624ac21780c501822d5c4bf88db058625ca28dc74f14ee060457891130a3629e253bc6670cd62d6c578801115512676045867b030200f453b803d03020f9423d8479133929e60088aa68b5700442d54a7788f6265a4fac67116a126862f08b44930f26ac2ca89a292ef1a1c34090a68b5714d434386810b562a8a3a7c0150e9d25ce58c803d0d0e1a1416f82e30a6a145c2ae8559052a2c245b68283130d1d3e4b9874f0cea2b1a4b9c08b157619ec24e84a7088a14fc3358abd0d0e1a042ef85ab157d1d3e045867b157625cc3a78667158d1d3e0458abb0666060401e86870d0a0b6434082e3158609cc3a7800b0a2e0e1c1e48557158125ce01e82d9093a1a0417184a70a7614fc81e8abf158611141cc89a3134a180c4bf48dd83662a4a459c19b03622bf23a7c99f1332180c4be43cd879a1ca2375c14f09e9022e447808a850f0a540ce898481cb00b4072408b91660a1c5ad8b6b165e022c2f08b648117147c0c0803d0d0e1a0434180110a7616ac8308aa9072a079c72f874b0e9e173c375808b155a38ac2e68b0d04124232459c5db050e2d6c447c6830d021f1628286be86ff061c14a428786fe0a1a391c19d1d690a1e1438723007a14d476c818105ca0b7c341878104361d643e28237111d1f1634185bd046e22ca3acc9a10b7a25da391c723007a14d476c828703022b7c3438685013621dc0cc85170aba2c1a143c03d0a6a3b64391818105b2127489280a502720a1c2ae8759160e2a9456f8199125204a400a8ac08eb344940c086830b7e020c4fa472380160dfc29a8181007a0b9416f8ed90f022a54541821b041a25dc0cb87228e9b15d428b4723950a19cc54c46e38d0e1a042d54287807a1c6a0c0c019050e06048a08287001619c4899467b8952127400883bc850f0a1c00581812289194e89b8a8d06962a22305ce41217622aa2b3ce69151e0d4c59942878016159c1a9834b050d159e0c0800b151a0d6400c8b1e8aa72cdc5928349168906060c0845d0aa6006459240038f821f1436086eb0006) (q (ReplayFast.packedGroup 6 0x172634386830b91119e08f809d1c0e1a0434187c50acd04de08f81f9013a381c2b586810d0604dc23390030d7e00f417182d903f2047c3338271013a1a04282848308e211e42b388d9133626644be8aab133d16b620e854389723b7a233c2df026e047c17284a308ce087c34086830d7e120c041804e88cf38ac0a24137823e07e404e817f08ce0b9416f821f111e15ac01e81d502fa00240fc82d900f21a143438517007a0b8c08f866704e20274703849d04fe04dc006856b007a1a0434185430526163c50a8a17140224ec18382f509ca179436d4553823e1a0434186be88cf1a14343817f0a2e1a0c6ea4281807a2c4c0d58aee813b047c338809c84ff00f413f8aeb15f2093c559427f9cce09341288ab681cf14bc2d6409d83f2047c04e80e704fe0a0455e803d05c60b641378b1515b6040402288f48503002404e427f807a2bd458a809d0496002455e40e7807a2bd458a81a305b20b8c333827116ae09344bd409d807a2bd458a81a305b20b8c0ea866704e22d5c1268d9d12fa1c442e7809d01ce381c54940e7807a2bd413f896703d6154a04eca91007a2bd458a81a30d0e1a0c58180211cf6153c5ac8b5501ce157c59b85d10139039e581803d15ea2c540d48467159203f4140865501ce2d5a2a9c01315410c8e0108f66852744bc2a9427f807a0b9416c801303f907e633a811f852607e433187bf0e462d0c01e8afb16e2047c54c802306a609fc566802b0eae1d7470986e70f3a08d401c427f8e462d0c08f8a9906a61c9c01e8afb0f7e148413f8b0d1d220d4c01187ad0f66173c14d83c5007201ec0438e37155909fe3918b4303f20a341a9803d15f6148474883530a9209fc3d6411f8f7e07e417282df023e1e9c19181bd051a013c551818486471c8c5a18b0d03f21efc3ed811f007a2bec29083228fb71c8c3ed8b428f4f2dc43918b430946129c5668469089a25e458687db0f4d25e63918b4303f206f44cd87db86962dea3dfc03d034e2bea393c1f909460b7c80547238e461c9c7088acc8e4f128c16f90228e472d44149cb5b0cee07e658d872715320a4c3df8b5b0e4607e401e8afb0a4206a41a98e910f5e384c4bc4723807a2bec3df8b5b0a420a4c58d8727153206a45b885470e46381c5a183531efa3a4407880fd0f5a2b3413fce5d04fe0cea391c7bf16e22d6c58d803d15f61c9c54c81a9161a074439189850e3e0d647098b2f0f4a005c56347bf96ce0a4c58d803d15f61c9c54c81a90d0e0b8c253866b16de367438885cf0e462c342ae88e103110a4e14987db16861efc2b482df05c63a6c7af47db85261c9c58d803d15f61a1c172868505b20b8c3ed8b5b0aba145c29885330a5e433c5b7913316ca07fc12681ed137125e65b581608fb700f457d872715322c6c7be810515cd0a4e13d8b1b007a2bec3938a9903520b7c1718b0d052a0a4c2338b430fb61c7c7098d9d16de195c5b5906d16b507e60fc8b428e4f2c6c3938979007a2bec126866b16dd25e6393803d15f62c6c0d182d9093a0b8c253866b16de09c44bc8009001a2b1c59784451d9925e634382e3094e2382393cb1b16b625e43938b6d16852dae01e8afb049a19645b74b518bca2d424bccb5b163625e40068b2f16d600f457d81a30496392c7038b4292f32dc401e8afb1636068c16c82df05c62c340e6829505060024563826f049625e25b6c03d15f6068c5b68e130f5e444c5bdc00d165d2db601e8afb0f4a2dae0048ac696cf19845b8498585be0b8c314829513092d7e1f98da2825703040954b5d82ce07fa5a9c2e105ae09ba148c29118d62e4c07a8c2c852330a45bd80f3170d0a1e1488286969f14ec7a94b4d969a2e6c0cc8c9a969b06cc0cd8b908beb17d40f94b47861a03a415a8e7e968b3b9c7804b3d81063cc259cc7770ec90f36271867f083a12bc27987950fd61df435286a3089e0b3c1e64b33880e13ea595c0830622380228cc3110a312ca63268a82964f137c592c40316092c8e276811c8d5b139c3564b1f8d7e414a58bc5bb1cf12c2e2e08e78961337c45604b079dd61fd2582c72b1e9d2c0626f8f4e95ff0c24888473989be1ce257ec0b7025906b61788fe6834b069467281af174d06960d181a51771064e0ca8193035a3462578cf190f2d2b7e0da81ab17511f463e881a3034e063c6854ad7890a105a0ecc30903b12b2e6bb826c9583052c7f34abf8da21a3a55dc3090b8201ec62f4aab897210740618ede9553020c7f24aa79a06066c66f4249860e092254bcbc1152e2f2a08ec08302392a8e041902e953f1aec2834a9d9efa325254bc34b17a92a566a88d690696360a549c65322392a3e01e82e505b207fa546c08319f92a2625a899c95070aec786465b8cb61d4253fcf1d20f129ee3a8865d1f8129e61fe90fc94ef0d4c5de49f58ce219847c641c39fce03040e149f38f2a13ca4d3c33507ad26963b584f28a7314e43cb49a3892e11124cec14b1339088618a822093430e1c243499d89ea37c466e4997861a03a473f498782fa0aec0e64981a0f239ac21a48dd91ba43a45db497f87ce3b924bbc321195525ce180813a925b0c54794492b89a63bfa492c2fb04e523765d9835306b23482469c34d1735203e3cb87630c411f7e26e87a387ca1e4a3acc2c102ca09d23a7cdf109f506460c88c8c8e9b1e5c6d68ec88e87) (ReplayFast.packedGroup 6 0x330c22d85db17d2333c05286d682bf023464e8cc702f215a410a8eae803b063c00e8b9f06ce0de40ba401d831e0d1c00c8c93024a331c00e845b02bd0ac609281c98bc2331a0c7c01919260494663800d173e00740098be908b6176c1a98ccf0e7632da0baccb70796330a092c67119ad040e1b68178811b02340ba8cc2811b040c5cf808d024a32da0bac103173e02340ba8cb682f3176c667417586da333c1b585db198d04962f28373198d040e0468cb7024a32bc0818cc702ea0d5c1b58cc282eb040c6638125195e14b4010808d196e063c1b58cc3013e2afc1588713199e0e541cc81e71da200a2081c125195e023465b85e10206176c01482091ec2333a092c021011a32dc0c78125198e05d42a78ccf0e760d842f28cc282eb1c7c709858b02bf004c5f44125811a32dc1b2855b0042063c1b5873b1986333c04f854f0e4a005c74d829b18663d1c63b41038042063c1ac83c50b9e2b42046c159039202341a38125173e0d3465780130a66005c5f48c33012a19dc5cf8175194a072c0818ed91db6333a092c08d03921554016818f001a32bc1a48cc3159a235465281250e3e384c6ce8ac2824b05e40928209010a3042046c08d173e2b240e4808d173e063c563408d8392155401683231986057c5f4808d012a0ddc29382df041200a43778cce864707242aa802d031e0f2404f8ccf0646155c36f86dd1c26173c371817900520824757415f831e004c657852d072e1b74388874b011e1b8c0af8e93182200a40f3839515790e5e2aa85cf024a30440528e36839300b4663852115a607245cf85e5011a1ea466141c9998e2b4c2ed818f15c22b8c0e48cc3159e162c38887190b9e397470a879f0f8e00342708caf1bd63dec1ce83970eae2b6e20e809095a7331c1a9834b15922e7a567ccc717d21ea41a98007173d1ea65f4802d031e2b3c5cf8ad10b9e1ea41e28c11041202940424ad18a421b743888ce100712b3e290818f19da173c750879f18211bde2f28cc6839307240038be883930f2466785e5198e155c0c785e30052335c2c186650392334c38886f6959b02a40538be9182207ac7b98ac9801a32ba563c00918663a2c561c66b19a52afe04f82df864639cc16f4abd814a16c479d80768c8319041218296957312ec0628434886f0c0486f43b187620ea421b84aa956f33746f88ab08953019417f86810616077c71084a8956b440483c4ab386160b84121821e83e300f40f84ab182963e4a095c4bb025516ae1aa85aa955b0a8c84942df80420b7a0b1c52d02c514ae128852a83571aec0d54aa58b423eda1b6c36d0e752a861328f90953f0be486d4a9985b63f72549c4e11ff52a4615b901c950b14bc8184259807a0962540c6b70f0907e635c81f894fb1a048544a178b7e334250ace5502bd28060c781a71a3126e60538c7892ef0fe44bb499f8c32099a4cdc4b51e3d26661768eb8930b10dc7384981880e44424bec4b51b4925e6331865904e907de20e81f68e4f0acc393497389d2050a4b3c4b316bd236611e8c869167137c353488f8ee22d7a442c4d512e51f6e11e81d88f8b020c10c47bf99ca07ac5fa47b5985a19d461a47a782860c44042475d8d760882144c23d05111d5e1f38d92808b01140b381ca8e4f05f470e4723a22a22142ca8888843f087c7a982188ddb16a47da46e78cfa12e436346db89d2047a368c3111d191a1e27083ef0d0b0cd41ee458d83c61632329c57703a117ae1888083027d17462738a9e8b93136c0c043c78cfe0f1c1e486c70fde1a8a2b5c30109aa034c78d456789be12bc3688ec88aa733fc21a449383be124a254c1df1c02124e10c8dcb169e07f2233c33508a1110e2c78e4285cb124c22841f989ce131c35881f90d6507de25d80c5130107c60f881f705cd0b8e34d849717e21ac216fc1990a9d0ac61ab80211e850aa628882b7047e144c2858faa85270bfc7ad86e11bee09fe2cf851683f3157c6fb85830bd506ae3238f98811f00740474181895e13da09bc41d09b6114208fc4c5081a141a01dc03b0f6a38f2015c02b089a110a04ec5850725000e001860880bf047c04e81370cba199c0d5805f05262cb202fc1ab026e02740fc805f03020ac413f82930ca509fe459827f001218a417182df052a0aa213fc03d05c60b64138849d094e2c645878009088a09fc7668ab6856315ac01e81cc855300f417182d904e222cc24e84a7088a09fc1588ab3156a2b0c14182a8856300f408082b115d22bb457c8283220d06ae00681f9013a04dc0c0912b002e06e40d54293837244aa0c0c11f0cba04dc0fc809d00be22cc2b5803d05b20b7c1718295039a0a4c5688181001209bc5588acf15a63d2457241818ace1cec0c0835b2261060601e856b039a0b8c16f829503022a12149c88f023d0a0625984df157d04de02f809d0ad607e401e81cd026d061e48388a30292251209bc1f9013a017c459898880bf02742b581f9007a0a4c02f900303aa262202fc4a305be42441498137013a17247038187031a44942ed803d16762bdc2908e910f5e384c2c5805f1549061e25182df030e013c0068007225a0b9416c803d03fa15ac254849d0d020ef47a585e10dd906ae01e81ab06a62c4c57782811572041415841ab807a2a045428a7d03560404158429388ce047c04e8e070ad6154c282800d0525))) (q (q (ReplayFast.packedGroup 6 0xc6c09a81330366125c16980db028a01e41f28f2c8e3f136c18e831900c63be409982fd0e3e1dfc22880db03651c7e18b831d0eea36b4218860310423bc440843a7862e0c6c1d345cf895e12c441d452786ee210429388228a5b42bc1b144b989721b5a293c67d062e0c7418d84b90c06149a1b1c363100d0dee03185d886c7202c223837d09b614b41bd80db105a3a9441c867f0e2e20dc2598363029e1ff47e786e31026034c41485cf0f250d8e18b831d06320c6c70d8ad515b20d8c19f471786023e7a389c5f904cd14b61bd837d10160c6418e84db08a21dfc6d68763062e0c6c389814f0e2e3794029852d09620ff41d14717905a20dc3fe8fcf10263bc437188288e270df426d8319063a114436987990d730fc427d45d981a63b122adc6bf01250f26009801711090dee1bd837d86ee20ca1bdc713084e111c1bb831706320f241bd8b1d090e0dc41be8a8686f7109c223837706f6121a1bec37d0e710dee38983c90d7212bc1b1837a86fb12bc18b831d063203e407f855b026d0dee18c837d059e0dec59a85d9167e39e433a810516210df61b1837d15150f2625784e30cfe0c5c18e831b0e3e0f243b9843301e6386a35cc4af0e26138c33f8317063a1d3c35c871f07921dcc38b46b9884e111c1bb831706321ae45908b1d06d2121a35cc427088e0ddc18c87790d722cc23bcc375084e111c1bb84868e9f1c4c25784e3084e111c27a87950e721c7a246c2b709191ce61bb831706322b6435c8ad48e270ddc3898847101a33f403c8ea501b60ddc18c831b1e76211479684b90dae208c7ef83e710791c4e38988388e2f03cc2194713895e136c18b831d06323a9406d81370efe1b4c3ba8799086613cc05b85cf10151ae61b184868b9f0fcc1f287fd125620a225dc317063a0c6c38b43978a5a20da1bbc3770906201a1bbc47110621c4c40581230e7212ec0608317063a10cc3b9831b06ee20dc33e84e10e510dde23888310e26202c09187390976030418b8481104e0c7421987730e3e20e43bc875f01e2109c78186b907c2173c3fe81ab1dc60e5c2068825103e03641bb82a3187d1c7e18e831b0cfe138c39447138e7212044138317063a049c3a7871f0efe1e0c3ba875f086612dc25c88370a5a1c4c2e7471f88e220c43c3883909c60c7418c845101b60374274871e8f0f1d3c39c847110620c5c18e83191d4a3cec06d8837097210cc3b9877d09c211423a7c4c90e7202dc0618fa7103d1ce623c882c8e3f38944124717896e0e8c59c84328e2712041f788268def0e4428b43c9863a0c641e446e381a624aa36fc6bd03e51b7675b86088acb19fc18e831b0ac91b5e18b831d1d92180c73245cf862e0c64019835c8b67132417e8fd71c09166e3818ff08b1708fc813456987ce317a2b2cd0709ca1bca1e4c3c90efe11421d3cef10b361f943b383a68ab71dfc2a7c7750865152e27484c90a0d100620083a287d30c6418d83e907b11526403882d1dde202a22ac31d063218cc22a45378b2a3d8a296c8290ffa3c14405452792da1e1a088c031054e044213bc62304ed067669c8bd5033a346228dc51b1aaa0d346b9451b86b20d4c6a5448d847e249221fc125091a2aea1e9c2db079f37c44cc43cb897a1ce21e4c31b063a1b1a1e2c30b1e150e7617a8dfe87333b242a187e709221dc40c043978d72131c33786630d360b4c6cf43798a3a3faa0f0c57702ca36a45428c2303c2184428b4377898e0dcc810833086e70ecc13243678e9e3e6a16dc4b10e71088e16d822286cb020c10e43618aca1f92191c6bb0d590b7e3dc87bb0fd636b481942b185620b7c46380c512290b7e05f80c312a50ac649d88f70182284a0e4c1a71c2e07220b0c2510e2e058214dc5370b0a145a0e4c1a702c106ce099813505a6065e24b8142832b19147e04193881602c20c7c2f91f0105e60288a1482eb33f435f415f8326065466f81a11a05049618489808207101c88740a3896635dc764408f87e63312046c31114f900e635e8dbc8047074c00581cc804319c4662401d824a331c00e8caf00420d645cf835519860d2c0818cb68043008464e8125198e176c6678563056200a42c18023042a172a011c125198e008c2f28cc306d232dc2a48cd70a0a0ac400e8caf01462e7c0468ae115c6304404786df0dba37d472e83d3079e16cc7b8833b072a12dc20e84151d52014c0554021824a331c2f28cc3004600841b48cb68043028c5cf8021024a331c046815f0f5a1ecc2e7829b0f3e00e40cb8c1082bf0494663808d02f1028e0928cc70bca330c1c08022811b049466381b3034e2e7c0058c928047028c5cf8023024a06cc6634023811a1eb42e78023196e028c5cf8125198e1cec1a08ccf0ad2146c64e4023803a32bc0518b9f024a331c01191130f5e1ecc6fa829b1ee200e41ca8087087e05d2046c01d195e0494663851f1d2215cc65b8125198e152c04640a3801230cc0c780a3196e0494663801d195e444c3d78df50dea057a0c7c125198e002c0d38c92814702340928cc7033600746578125198e063c608851f0f3e173c3d680a2831f063c66180a7082e141466b418f824a1bda0bcc01d195e147c05141758826330a0afccd30cce335a046ce071939007600e80191925007600e8c11024a00340e48029173e023464e8cc702be32dc1a985e50046) (ReplayFast.packedGroup 6 0x3ef47ed8e2304891a7618086b71e2a422434e860d0d5d1e1e35b86e105263d6c357cfbd0c861aba200c8a90802149a376c63d1f791b26061810a8803296445486ed0f16041c3d9878714ba22a479a86ed0d92041c3c5831d14920b6c3ca87eb1bf2292477b840114591e1e45484070f161e1c08347b387e61a04486894b096a1ecc52e85bb16be09243cb8a2d0e061b9466e8a0a8f673a9484080ee8f5300c4153810e84ff169413f478b94b2053c4864789856608fc81d47878d6e07cc7e647799e76041a3b7c4dd00f6055e2df8756820f296c0ab8483020d1b2611b898e8797053467c8df10795055e454823513961dbc3768a59129605340ab86c88edf16e4083412f85da04ba3b2c50f11bd1d162c790068d8b0bd426085951fe6377a352c0e91d7e191c54145f386560efa2dcc2fd0be511562b286c482af296445481570a5a272a0abc1071b4e252c0ab82c31416426c3b24157820e369c4a58a591152101c259845514ba3cd427c87970e0636b477a80550ede12cc27c87971b5a1d543ca87eb073a16442c987a105ea048c0f3882f041219f454882f7145a37f4183824904761a943a285b90bd2055a22acda7129629644548407096613745af839d0f2e163c3818dad1f6617dc05b84550edf282c764876588fe294222ac1df06220bdc7ea8ffd1f7a11523b0c4b309f237bc77846c99152292452c907712960ffc083841509ba1d8488b900505de282a0dac0190785055e0ab86c8833f06d40cf47618b6232f42ca859713a5041e0838a5a8e9f077c7da40918902104a002c09100091b3604886cc8d9302443c446c581221e2a284c0910a111b0604886c08acb0244364412581221b12083c90d024a22a43a7894b0ec2292438f85651396120427483110286036c0a484c1147e017c01985cf141602fc66581070e160a9c3f4898f1ec6163c84a4761829241da3a7c125115216cc293c2351395049652c890d14b6149c0924741860a0a22293c8a9029e13741f9871f0a4e272c0ef89670f2a1e5c3b18dad0e9e282c17787408e9f1374259867d1fbe29242ca91170716188434583a10592014c3948fbf085229423a0cdff222e163c7da8a488e3f22a4376c22f13d5149e0a7852c824b243452d88a91c8204943418ea50a4e252c2b2896713961e5c3818cdd0daf282c2e7c6e501dd149e4548a5b201a049672086bf15ce04941f985270966252c4e58f3514ba173c2dd8cdd0492282c3728a2c824b12cc52e812513d5173e2598f248acb05247d6426384c61dbc6834549848a3fba29cc2ef222d14b626e81028a4f053c08184df1f5a259221fc3f3087d090e6e581fd0926090c0f844bb8b820f946ac44b99d9e341a0fcc2ff03f111565f88fc08803077c600815d0b6e01e43ab417b83e605ec13343df8abe3abc7c143a786122c2a1bec59705e60fc46ff431d83be1bb2065c5391f45024604880cb10710c6e26e9116863314f419840cb86fa032c25a8319063a0c6c79c90fe8633032c1be814d0ffa032c1be84b50246024441c83190aca206218cc31d06360df40658f390efe137c0a588070bd62c8c59e80db10621154412409186fa137406584b502460c7418c831b19fa01e404887511f1a16dc32183df0daa1d041108345168102461be84dd0d42032c25a8123063a0c6c25d883707e219f4048840087470e6c75743978d6e08821bbc0b711090c5e29e8bab0c4d03ae06380ea8197032c405837706fa0c5c418839708ee201a0d9c2fd1b9903ae075806303650e5e1cb84b90746053c40f87fd05f23e0441483a70887034409943a78966014c03483a710250e8e259831d09be0c6c33f8e1b05920a0416785d71cf10e5e416846d10610c5e41b837706fa202c1cb882909620c0426f831706360ff41d184f3105a1e5c3b1844307410e5e4058de5072a202c1cb8075046a204a1f4c3150c9e40921bbc80b01960ddc2938839106e20cc418864509663f0467e85b700f213741f445278976275441c44bb8d6e20e21d1c4b1062e0c6c25d90b1074512ee18b831d0eca1ddc5a2440186320c6c26e83d887d30c6418d83df07e22692065c0cb10150d8e31486b71f19032e1b183770a5a149c36b84bb1006032c77785ce81970ddc41e831d0632032c6fc877d09c20fa4228807900f6036c769881a8197135418b831b0ec21dcc065874f0801032e1bb8317063a02dc0658433108112ee1b1852d0a4e1b5c25d8f010e3e136c18b831d016e032c2e7883b08661dd43cb83f309e512ee1b1852d0a4e1c7c36b80f107fe3c0405b8de500a612ec2a4471f8dae1ffc1f28f01016e032c40090b109751b5e41b871f0dae0df426d87870ffe0f9418b831b09e61e4c3cb87790ff11e1e26d871f062e0c6c41483ff09e61e4c3cb88130ef31d8c17e8efd07451d3e1bb805300b604ec17e88168daf20dc06480cb06ee1d3c06580c90ef202dc38f882d09b60c5c18e84330eea1e5c36b84f307fe1fea3bcc83b097220823a7c74f1081149e1b1852700c63c4238fc377096612f441e452786c614b479d85268b9f0ddc2e78841096e20f2293c3770e3e12b4244848f210636dc29388448e3f031c38f474f8972208a38fc377063a0c6438f8841108620ec26d8063026606cc17e80db102a11446f68ef08e3f0ddc38f88328e7310c47318c088e3f1c7c41f80630632)) (q (ReplayFast.packedGroup 6 0x371a19dc4b30962246a0cccd1503322f4212bc65d08d1095617782ed129d094e25a8a7e840b095434841ff847a02fc12b41f3818610ac27a416384a61b643d040e592a2298c85c8ef4811f11b404740bd8f963322047c0bd02c63c4c20280e5093a023c87b88af07e216ec124858b1139023e04781630ac210120b1c0e5093a058c433888d03e622bc26f845f160107ce05e822082c702f40b181f301ca12741108477080e258427d87970e0605bc57f893513d227bc7cd88f082df295c4a88a631f36244a0b1c0bd0f1d023e24e80bd09e2023a05ec46d02c6039443390f7017a077c20282f7093a13c421181ff133e1afc456827d0b8a3ef46d285a102de1e5c2cd820483ff11d40b188a5114e101424e84f1114614f4403416382c6101c23a84f1080a1afc30c899f0d120cea0b1c475080a02f413e84231f7a18740b781df05ee127427883f3082e01340b185a703fd058e32286a1048e079c223853d003a330465585e902c61c443e686370a8e19c465d445f8f561fd218dc1811be23e6a05ec0bd09e210144cf900d0d7d02f6072849d017a43dc433888d114a0ff457f88af0d6e22b417a831a817b101c2788405017a11b435f86890c3211d419d44198c323fa219dc405048e127422384f1083214f46608cab0a52197433a8671003a328465d85e90a8e117c30340bd88ea101c2788419093a191400e86a1080a091c07281e7088e11b433386750ce213ec29e8cc119761e5c65585e90a8e147438186370f9e1f4c6fa8e130f861d6c0b18ed70c0e0cec02685f71966059400580bd124d1f0617b8dc08ac3077c17b85608c770fc483941fb89e20fc40fd445f8f821f2472e87cd1c2a0cec31d8cb3050a117c63840bd817a328a411c27f1f051e3e24e84f1082a0fc4662453d866214f4550456182da40aa1ecc4dd07160f941ec455192823bdc4a8440588ea1012015c551005511be25a812309ba3ae402c838b0e1e0b2c2b0878e880b039424e840521ee228c449886707d6137427c87970e0641e466e88a708de214a400c4b3096a253a3eac4b5095e25223e5c34b1971112e52b8a1120f22542202c46d07e613c420b80e5093a10141cb844a880b13c43ea87cb0d7e11dc20247cb8c8a3f0439d89f50f95112e23b85f5089502360ef808c8fff293c508899912a1101606c8cc5080a30d23eaca3d128a281484d8a428f9732cc65d834b06a632ac0068b98880b101415847a590ce41e444946cf838e080224cc4990d9e0d2c46946cf996a0d645cb4499995232b41a98b9488970364278844714f210644008c2f0cba1afc33886670cea0ac400e86891976330465085470a3a17a412786070f821f2c3e686cf0c761e94142804d18e20064005845f0b550c96427886910ae02fc44b40e581ca1ffc6d384f1082a13ac350849d088e191400e847507e231c466286670ce219d46608cbb194217a42a386370faa112c1928c991c0e1264234442f89ba1d5a072c7ff0c8a1274278822108ea27d433a83f1082e208c004845f1f8203b418a801701ca20942d580151c1210ba412c1df101a40ba411c06f1c7510be0e890c0811f1054047433b869609a419d8c2f00122e620b0cd811afe31546a6842f0a5217a40b040e586de32cc00e8cbb194232ac64c851f01c9208637781d08fff1ffc45787ff1b4e229426f849d1f461e543f58df91dee22747f280790b761d5a40fcef71139162e15b858a9037229c4568ec91125097e170825e853b08fc14e45a18b4e168428b419f833e067240cc2c90dcd205e26f8f8f16bd16ae5e685ab14ee34fa2bcc30921e515d62ba85790a2d205607a80f717a234d415d804e8733030c1cc451b8a362a5a406c1df1019204e004888490230aec0e5480d85fa39f23fec4af0ff9126624c880b80de1c22403c41912ed200e5268a471d92281a400d0a519891ffe6d3849d09e2101c79d86bf1f991ff62588a6e8ff70fc405147f987ee39123e3c3e511711eb626e87c68f1737e43b7449d9e6e1e2c17e8da70f5a0c440ef8f3b00de41340998709002a12746c28204837f07f4100852f037d124624885428f8f0ff405147bb861212ea3dcc40701451eb63d684770f16214c79b889d1f3a229c79d904d115a224c3d9c2a311b11eb623b814f045e23c2131c26312111e2e23b90ba8ef318a4850821c8e4b05946e382010d263fb2360ce3516011a7626a869c81cb0d2c072442b9c660442133c267085622a43bc84831296052448645278b3a192a215c42b04ce041c45486bd03e6149a357c2ff0f09159636087ac885722a45248267020e3cec4a584bf00b2131c35e8ee31416266438387671f72163c2cc8df705fe272a200c5650e49099e52c84011152099c0a6894b0b72149a133c8a9080e1abc3c581071152252c79a84b5133613e44e5879705fe1c0c2158a490b52099c721861914a241e4505442b8f16252c454842b020d1e2e45485270b7210023c3c6b70ea23e3484486ec8e3f1adc37087510dda3e32357c8a90ef2252c3578f2313950e962cc83a48d5f1de4357871e885712d45af87950f2e1c0c3b1842a8d5f041c4a584b511522d7c3ca87970e061d8c2158a4909a21e1a215c4dd096a048c02c8eb913321c3c310878f07160b2c505858f0e52419c2158a508d3b1e1c18983010d02416435b869d1e2a3bcc30686150736) (ReplayFast.packedGroup 6 0x112416786c6894704cc52e84b10266137c4a583fd0296032c27c8aff13961e5c4f58703023a17ac66584a30dad1f4e1868145092e1f4a41ec4b1097120be1f2863307991f4e03180ab001204d2099c133105e023c3e988a4907715c401a835e9073440466e48379996281a36cc947149e271c52384df0db1209e1f8826d09ba35da407c031054a043a364caf109f5169e47388551e422322217ce0100ca0bfc6eb849284fb0a8c364413384fa20bc099823510a509f6417808f02662392107c85305162442099c42f026620bc047839704fa16dc2d3814f19fa209c03c820e8b4f10bc099827d0b6e33f403c84dd0b4e3e8a217c3e509da04cc188842f028a01e479b814f029620bc04784f1082a203c79d85b10e461afc6c3480f90ca34ec436442f87e220bc2588837085e016c2cc880f1b45207e0768b28885f12c445784df09f21e543f58df9085e207a41bc08f1106274416d87950fd637e421788339dee2702217c42f1fc920be276811d026520b602580b083a305f40e8442f8b7610ba414c05b0b323ee2413d0ef1159090e18582fd03be01a41218e00885f01e421748259bf21d5a107c20f0fb9208e5838d06900f16fc41747cb85ea3dfa3e4c0790f751f1e26f872b0d451eae02081ce8f431c0c0d64761854a042a393c3090cfe3a1a36cc1811be206b2312c4750821169e3ca820f9bf210ba106c5a7041e083460a41718c4a035c0b846498b2a166447645a79a26082c60d431b82960c6a1e4c3f30f550c5e1e4831686cf052c1b343d3829a0f4a08bc11701dd09de17d827683c30b040f041ff85da07fa12fc2f704bd12ee26e837c8853023c13343c786161c9a154c30b05510e8627283c685c71adc171428781e20a1a199c3f30f8d0b2e1f9885484af241c0a5894482670fc4099417587ca24220b7ca311de227020a9c4b1095e245a099c1531fa204cc199816f0596279a0b7c33304ae13740a9813302de1e844568761110505be0b7833302a63f4425d813308da05d2199c25702de054c25d87c905931b647ac425782de054c25d8133011e3f3c22187c904ae293c5268a470ace281a12bc1331fa205d679b844309ba3e840ba87950af23b520b7c1531fa212ec09984dd04ae05bc1648a4d221e271a165caff149d0b2626e8fa10f2e1c0c23684dd0596253c1be893084af13744f389ef0c6e24d20b7c153097604cc0b78947149a13747e884f50f2e1c0c7cd846d148d05be23681331fa2095c26e84f50f2e1c0c57f816e84af137427a87951bf20e2c0ca82571c1216dc2d380790776036c23684f50f2e36b43b18333129e25246ef8595059239841d084290dcd0cce27a87990dfa1e5c6d6899d0a6e283c52a8a310182042c084829f054a00bc75e89928597437479f8fe71391095e2768e271fca16dc3e541539e76054c4a384b513ce04cc57f8397149d054e099839702a627c425885bb04923cdc4f14153872e12c4099815315fe25420a9c133072e12c479b815304522bfc4e84153872e173425d84ed0266095c1cb85bf05fe1e1426e8123096213d44ce87950f2e1c0c3b1815315fe112a0a9c4b10d12108c30c8f831046163c74b8649071613740f384b109e211d42088b4b1b12362c0b687290bd20134214815284af0e2c26e812309623e843ca87970f321fac6fc87030dfa16fc6838ccb07ae2844519833308da295c060812b1fce014c16587290836095c06d810b053e0a9439289948f1f030450444bb8266242425d8825122213741be853911ca23d4221808e8977231426e89090266209431b891082eb28cc3c78a62826720a441384f1097605d422181330d7e1f262218f371fa2065467e85b700f2018c2ec88311452293450387b3148d04ce4848911026623d426e819519fa0bbc2db80791bbe382c3ab44bb904e20a41108133029e3f443e48221097611b422184df100e27bc4f480a313c112ee0a78f37115e28cc531844314221ecc2368a568887018c22141339e6e13b448488f1120624444898305071613742e086a7157612ec3f7885300f236b40a282d300c611b4099890b01a23b2447a4829904e3f44414819519fa16dc03c882d0296251c418c4dd105f26943ab482d9212244446285a705ea29cc3b64829904e3f44414814b12a2201c49a4829921223c44888913118a341c17a8dd0904f3cec1cb8825029625444a38813126920961cb890911e2244c409c4b1100f137458247cb80f2169a3c7ca570f662842221c2f9088505d63c7808f1d0a0fcc0ba46d9845e08d44d84175811e05d436c82350f951e8636c843f0f4105d60ba8079011e1adc0ca8fd10b6e2d7c3ca8df90b4e1f4e11a89c68f431e844f747cf896243923d0c9b10f42279a3e5c43f13611f2604788a5115a22bc86688828f570f9445247a189ba1d8236cd0e313e105d62788415011e0fc436c8f3b02e91e3e0478f588eb702545c9471b802a00444424711800e204a0bac4f102e91b6685d807717ce3d6486a805700b2271a29ec53d1699194600586508d2305947c3865180122d4c7c2463785ea445a0c8cca30e3606422e2cadf17a9169e26e8d928b37093464b419f8306067a29ec00b1cb513ae297907a834313ac713419f8ca20a620cec19d033e2eec0d08d0c81fb03f45bc449d892e12841e144698a1636fa215c50f0a2615fa202c1651fda))))) (q (q (q (ReplayFast.packedGroup 6 0xc8e8248ef083f32424487832309d207e4429843d12221b142d988c4887b131c35841f9921e0c8c2ee8e5111e2231425f81f9122619fc1c584e5087a1f2c488443d82463a6435e8ee30d5e17e423888f51216243420e843d0ee62ae22c3c2f509c63dfa0fcce51118a12fc09185dd11e233f418a875d00f207e423c890d1222242c270838b0cfa161a2b4c38b0b7615a221ec4e11e1d0c8e48787b106461a2421e89088f63243c2ee841886470c8c3d8891088ab06ac22a47b1898e13a4358c6bd0122141a191c9090bba23944888323122619fc79d8ee3118a11c423c88f5121a242c27185248abf08a447243238d76139c19182d30f621ac42af86591d5e00e2191c4c70d7637dc34d839b0cb23abc19143e389c20e2c1f189a68a4b048c386841d0a49215e4bf87670fca3d8a42ac217109b125c08e46e7861605f415d864b1999114e37384528a7f05946e384050a7e2d4a424c2d71fb104e6031813888331064472483785fe080a40ac8c51216031447a47a991e21b6611788528d1708b446b46238c46016c02c88c28c47212402e884c8b0f2b6c0ab44558eba1352107c20f121110f610788e4883308a4478427184e21a2c01e4271819609c420c814f087a110c452443d8832053c06588a504e23cec065813306f629245268a071556291a20cc03d04e2106482c827108322bcc8418133007a110c13388130f2e36b40658a4d01ca115220cc2711e7609c40658133087a106484188130f2e36b4401441986f610643cb8dad149a3e7422a443d820e29c450d837b073229aa20cc81309f6101c21e4271819609c40a5894684e300f4840827087bf0f7c49e80c312ad0f7e05f80c1143109c6065894712b604cc065803d04e2204c1ef8a4d0f2e36b420c845584da271a19bc3370672115220cc23f02da0bdc20c43df92b604cc065803d04e2204c3cb8703106d09c64ad8a7112b220e450d80e50976274a072c6471f821d0c2b1823f061e1a0c885403d8196293c065813309be00f40728271029629245148947155a20f47808a07083a03545234271819604cc5248a2903e3137c1838633107a122c5d640e5819600f4072814b1e76251a072c03d1e7609c401e868101960c341ef82fb047e392415b80e503e21b621efc0cb07be12d44a343df90261e5c38183de84e3032c0998a4883e3419c311858704e207c46d8403d819604cc01e814b029e29247e88947149a229426f837b148e0fc455584f3140e1e5413787eb1602279a095cb070ea500f67e880cb026613c452488130f2a1fac3a9803d0d7e28a40658a4d0196204c3ca87eb0f2e36b458087990dfa09b44e389e702562a4406588a5080e13c45038803082a20344c5847b0f522054088403d8266032c52488130f2a1fac3a98797149a28a46d68703160209b44a383df13ce271c11f86e505ee00f420c483d8ea6037441e484f9a0e279a423c8470e010f7e41b8946851f1c7c18a87511f1a3a941ef8f6b051e3fba423c77d1b85114e3bf8452908b0cd4513483181ba18cc6e1481985ee0adc11f8fe88f13191c3c487431cde3f02409c4db09ed1ffe1598eac8e8303743a0478b882a1adc66246eb9556229a171c2f70d6e18647c186e10b3e0b8a348c9f516c50dde03c815681970ddc065868b826613560778ea4877703bc1dd44199b5a1c0c7f043778196191c7e085b7019612c41f88cfd00f220c2137c11d092e2a7a121c23f05660594137905503b904ae041824281cb08fc17b8418819704cc06582671e6a204c45780e506ee04ac26a8573846a274226ac4d505f612c41338f35115e0ffc37587990dfa053c30c90e70ae628cc407899502ca0b048708fed1faa09fc2bb86908ae7053c40c412b819604cc1338f35102603941bb84b1115e0ffc37587970ec61c0c0a790b90256295c80d906686ef032c09982671e6a204c07284b1115e0ffc37587970ec61c0c0a787ff14220ddc41489d086ef12c479a88af07fe1bac3cc86fd029e15cc4f88377101a26522b9c4b107fe1bac3c587948acb15942b940e5896222bc1ff86eb0f321bf43cb8dad0e061e543be814f09e21afc53180e50f2642742ca89d114221a2c2fc881914660374407899502ca0b0413a80b701aa042452b8dc3006618a4421ca450afa19e240cc23f056e00c40ee89948257254485c812a85b70b6c3ca87970fd637e440c4377822201bc1bb448d8c321232018c30d056e08fc80082f71fde192c73f80db0062042405b816d04dd203e06e880e90831e543cb87eb1b5a1d4c4408ef1114120f63198ec68bbf17342ef481381960ff440984df09621b5a40cc4b1059d204e0998266819704cc06588131e6a297425883fd09e61e5c3b1838b103227442cc87930c4242c453148199b5a38bc7e78a6314ae377c20e88189027032c258813309be20f41fe86d7145a204c4f5811d092e3bdc10b87ef13961d8c6d685991de218848588a5a90270ff4409483d89be032c258813307e21b5c26f883d094627aa3bcc17d0ef2081a251c0830fa5106615b8418819704cc25184db10822544091814b1562032c1fe879713a22a246d68a110a6e298c34088430b9e17aa421c9f107fa136c25884f10b9a16fc1c58add197e386c208841d08f6295a420c4a309b612c441fc3fd0daf13cc3ca87970fd637e4167c67f071616ec6e78e5307ae) (q (ReplayFast.packedGroup 6 0x1e455887950f2e37e46d6847b11aa09b44358a4291ab2714435c5bf0d0906b6421814b03591da629f844308da210c3ea814b21fe210c86e814b0e0636b47f384dd0ed22952084c0e51c12042242cc22d1319208658481808fe70b941eb41ad89b61f5440987970e0636b43b4894f14aa06b44e7476990860c6c13689c88e8b08a44b446ef9dea3d8c0298744889f2d8c00587d0850b258440980dd0f2a1e5c3be8dad1e7a21a444387491175098e806807a83c3023c164410982ca0b040e6865b0dde0782017c27b1c12037479e81090c5200bc4108fc080f7098c03d8831089e254425a847714ba0bcc5198f350b9a16fc1f88285149e27cc6fc83e3090a2912142c3f10b7e13c414288590d7d0a1652e8f35058611fc6c68d3d14ae102c20e8a4509e60cd43ca877d026e0a1481444fd8452272223ec2291395113e17983f108ee11fc418844f096a3cd4582444f9282252c46c8948874312d4091841d079a0e84227407b84c601ec11788ae80f7245403d40c98ee21da46d584f280f703244a8886709fa023c4a5864b12821d4c3f986d50c6617041f9807b079a1a1c4a4847d128913f611389308193401406490e3115d032623b8f351c8e3c1c8028477020e03247d384971b6605bc17c84fd1c8e436436cc3c909e505be3ca87970fd636b43a9816f1451098e46a82630db22314826855e8db300f436c818f133e210e11489308db300f40c7894f096600f40c78951087f137c411426391aa1b641388263133e0b22131c43f118a244c429826310a6369c741443f908621ac138843f115a2c043f78dad1b4e09b4441486b887e219a421c27112a222bc0a78a631086023c296c52d13a1210e457840709e21afc53184b3029e041c79a881302061e543cb879913a21df43ba86fd1fc63ebc05b8a571b8a10742fc8433103228cc06e880f1b8604dc084810b132a18a41a6829f108510fe0a7843e90bf21ac136885e91ab235449284b5029609c41d388598452216246ac8d5124b244c48acd070fea1dc447bc4dd096a3ba246ac14b11a923ae0a587031b5a23ac53a81ad13bd23ae25a82f506361a3c2cb89d890b3267c4e847a1896a1d1e0a58da48d33041c26d8f931e4e1e5c45d87a110b1135e35b84d10e8d0b8e23f88310d0613bc1718a7b09ae038471c8cf68c9f12d488045f39e7e23aa1d1c04101610bce186823f056a03a41798c8a85c70bec18a86190d6e0b8c1d1453f85f6186435b83a38d321d4482b83a287d30b0429f429d8816019c2f941a1862a3f940d083e90c9e03b414e82b31c55237e4ac894312ae236631983f10799235627888b98d7e173450b486589ba0c6a418c0631df10ab63198753055a3cf2412c3fd0c664392325c2f705860c3411f899720023fbc32547cb917a1d4c44f4735a0ba3be237bc31505c51ac62688bd88c4f011c07480c7024105ce0088172880b3abc2858de0865b0efc70f832d0ded084e0708ebb0c4d038e07185f501c60bfc109840503be146404183111faa18960328492885f1ac415690b2880b1bcc10980e30c320b0403284048427038c109871f085d084e5068825145e08f410982a3149627b407887cb129a02fc4188a610b7a1cd452c85cd07ce189423680d88c4b189462b4831851e038a412c0e3104a27b45258e2f1e6e139452c838b129a12fc09185bd0cfe3d3c3f787f30d8e1b5420e83e314a611ec5204825a1022982109c0e30bea084a3e5ce2f01c51ac62718830870b102c85f42c589ca2092071c9cd070a03c410984d1058a0e140788213141a038c43246a988160cac1de4385870a21942cccb2301de17aa1dcc7270fde3bda1c2c3c3117229842dd8f3714b2243c4e68a0d070a292c2688f05129a02fc4328083023a17ac2508067040e26440b9815b077211ec0dc8a41066a00d461b800917450ee606c8c3b181e11942438c370816338a1c2c9cd141a0bac487859907160f9c79d894d0d6202fc25f8384858b439c3e5808307720b12071c083151a2c8c08e85eb167a298452c84d901b628bc3198067047a0c1c2dd86a9024a1fc40718ddc91a71b9c28b477380961dca3a3cf8d0ea218f47b5847f2069081e041817d02ba081c1b281e31bb50f0e15b874682e700640b983c2918701243b9c40b01591a161f6868487733f241dc81248e8f186411f906a8e7b0b84120821e85e7011c06681208427292c0fc87730426297c1798ddf0fba1fac2728f7f13da19ec59e8a590ea628ba179c2ef05ea0bcc506894d1f2a2732349c0c70269084e3b986a104261a4c21786f3932208b44f64693939a0b16119899084271dcc35081f90d2610bc0fc87730d2638bc4a684bf024627b42de838b09ca084c517847f14a60b1423b8a588d3f1cf42844693939a166434989ed1186253435884bf0cf62cf452c8a2f0b7625fc3a390b28d2708a44e642c58cfe107437990b284ff1a4c7f44213858a0bfc1098db301d20c3424b8641052609fc333869e9187018c6f2477394c21dcc4c8822d151a27b23b9c1f911861dcc53048c782ae382c84e48c394c222e65468865939a1f2e11489ec8f63077c59e831101062a8c03281248ee72a34022c2c500890c3e18790a2808b3fd470480448ebb1214208442f8622020c217428f8d6e0bfc1474125808e02aa01bc125006d1ac64e6805d129910f617a82f31185) (ReplayFast.packedGroup 6 0x14f40d3821104b23252096c001048e006c35881ad03c23f7c09641e183be0bdc6ec412d89e204b40418b23070a121a096c18d072a07ec1a3857d199211d413381e107e633141ba8369196204b465c41e1850a214a0eec66b04e906b6123801b0b32091c00d80010ac21ac47ef81ac835f0c4481741ad994e03dc0c8c1a3035e32540058ba0828b051438a813e827b0b8416b8fe88003091c00d84f100020f0c35f84ef19fa1d0c10a830e8003091c00d80010d06416c5468cfd1d4a3f7c09e8191058219cc152853d01ed064600089f50002416c123801b1fbe03f40c88247003603f41f48247003633f40e9821514f50646123801b0d062a3475284ef027a33f418882a501ee113c32d8fcb0b863a7c0c88575084603ba09ec08f0b9d03f630e86110caa0b8a000c00109e21afc26890e70b46167430c82fb058203f42bb851704823fa207ec4f10d7e186416083e905820782000c2470036166400040f784860772000c675048e006c18884f10d7e0bec26890e704fe16742d182e10482145c000855d0aae086a000c4f1048e006c35f86190622134487382fb04fe168c39e8e9f20ba0b84340859d0482145c707813d028613b413384f1090e13c435f861920ba1344873859d0b46267c17d827f0482145c2a28395068e0cac35c80f7002a32440ee800101ba260a000cc7318d22f8c5c28c6d0002116a07bc7950fd603dc0d681dc81ef0a441d780f701f90ebe63a8c7318de2e141bc8c26827b13c409e80ef08ea1164027841707e20ebc4ee85ab1145124e15b823f0d7e0bec268827f21cd117e471875311dd0fa60b58e9c850b258440987971b5a136c223885f050a117c4758633221a227a0d6c23707d206b2142c96110261e5c6d68285114209b44404367a05e0b847f4424387e20b94121825f1e460d9c4b8448d80ee169c3118be688bf1a644444443a08e111221ecc831a6a03dc62d43a19182236c79f88d0856705f40ae82b307410ff61388443087a0ff2221c27106760fc427c87971b5a0ff46ef84bb11cd0ff6138891087d31d4c42842cb87fa0b2a1ddc23f07750e860b5906916a50df6439875310f909ce1888eab0c2609ca172c92f0976248a171cfbd1f810a9610a90110311097e4d584bb12dd090e43d887906ce21720f0c16b03a90776425823511a106b6119888a8327020c18881df05ee2cac0368fd5092504b628f866d222504ae472837d1221043e1388918817709c448640498092064a022c41d017617ec19b86cd205218d42844031896609b42018d76805f12d4257893680370114017803113c211dc1798831126a278c4f584b5003627c4085c4db025503d63958752803711dc4f584db09e2006c67e82e3136201e482d89ef14f609b41f885b701921f9a018c045005e2784018888d13ce12c41ff900d13e203d4047864b200a099c4f18579126a18cc0a690e481eb40344f884df111a00c44f383ff136203d4790893481eb40344f884df111a00c44f383ff1e0e1e4c4f740e58ea618cc3f886d3074100c6723888d126a053401889f109be3c8c4d8864b0852278c065c45f0ea500c6161888d1c8e24d40a684b520b627bc018842909b606b2018c88d1e4626c2017c045005e27840658030819f137477640cb831e23c449a814b019627bc07289f109be0c6c4f4861f019e26c440c89e308da07c44f540cf819e27ba072c8f1031e24d40a580cb13de033c4d8806d01ca0fa44f18975054a03d44f4846d13d625f406e87990dfa043c23d803513c903d643288f0819f23c40a584ba8197063c49a84b509a2267c7ae89b113e20bc42dd83f11b4a09243cb89e30e062bf4246402f808a2784017803191e2032c4f3402f91e200c40f0826709b62234203814f09f600bc49a8ea51e4e110c4d8402f8f321bf43ca877d11e2099c26d888d080e053c79d89ef020626c47f180751f5e1e2405b89e913c6371406e880f0bf2042c4ba829f03ba0594017825e806323c44f8803d09be2234203814f03c2099c0f884fb13c61e5c15b8031126a3c9c4d8899f1a3a27ba018c88d080e053c0f0826709f61e6437e87970eea07c44f182f91eae27a425782c90062090c4ba407b89de135a022c0cf00f61d1c11489b7008a08b44bd40cf8e8e033c03d88f50ec215246d38939029612d4036828f141e0bd426e83f10b7e369418d8dff0f2a1e5c3cd8a090b1e37e43be87031b5a1d7c096868d08da02dc2fc8a0b08f61294502831f066a0d741eb80f505c91d8647a80cb140d1d1e03d8747142208a44db85b9122a24e23a3c07b14222c043fa87710fde36b447a803d0ec2283c259826d136e369c3a389388ec301ec47a803d14222c043fa8771019e3c143d089388e8b1f2479746f7846a26da2a4c229136d015e02c80571375098e2a48fc682130cd482f40cf80f608bc449407b80f6042406782628a7f38c46da8fc0819f13c429f801b807e05b418a84ef00ca006c0668f290d060b0c17180cf1ff23ea43088425075d14fe01f82f31c120b0c4fa8daf16c61d120d6c3f31a3a43b20d0c7970b91042603d8263034206b4084868a834306b475281a10887039407741a1835a1bdc75280db0886068423681090faa14fc0a584dd1b4a1e6437e876914aa28c44c980c10ec11da618d88588a7f08b449341ad8abe14fc3b4844308fa210c0d684db19fa))) (q (q (ReplayFast.packedGroup 6 0x6b6136894e82d705ac84c41a984da298a0ccc307162d06064b48f23124d04ae09585c5177504ae095907519cd04ae0d48adf1a0500b6016812b0002020c09280671f92051e278875c8257000401682c3167a0c44041812b05f618641b3412b800200b401f82c30bd62cf4546808301e213c4242811503721afc5d08cb9025619ac0a38a9d199104ae61a8ca719aa04ac1bc801d0cc233220a3c26b04c24114055412b986a329c66a82750bd21cdc00c8c9f196237cc7b6834d197100b6000812b02e20004161812b007633f406682750e6a051c53d8787005a170c6d8403b8c2200ea0a3c12b00020b0c27880cd08ee27d453d848504ce14fc10a83f1082e136c5b181d3028e060417285ab21f200647ff4181925e25c4791887a82e30464752414790ee25ac793892882570c44123800102563be4794800700222eac161905d0cce19ac2428cb1192a3324648833f1c9632e2090c0e9168e0ad40668121001625e2095c001025613c424286bf03f5051651c875314e904ae00082fb025608fc07482b51d12060c066827282571a2400084f10c3211dc0a2812b08fe10542428a79048e00040c682c3198a330424290d1195614a432e8671003a32ec2f486070f861ebc889833f196504ae1f884f1082a331400082c31942099c26d847f1fa613e43cb87030f2a1fac242867121a20cfc65d8cab196606c41a5837d025625aa0a2c6190d62000423b82c3062213c483782e10322033413a80190016121432e8671082e0fc400e8499194230bc65582af198104f65278753145104ae7998926821f13740c040fd860e12bc58b40d78266043c2f988ca803f28045534001848e006c000801f01fa04cc54882f703be187c188812b04b207f406b80ef0026050c24f89a282570bdc0ef905d1e9903f6123801b003e0004188861f1522132c19780d7083e11140779046804712d425888c8803f008c123801b003e000457980fd09b609c40418311027a0fc409582b7058240bc16b8a81067613e43cb8703074204fe11988e48257000430f82790046091c00d80010c3e007c5798083027a04cc1dd906b0b6209c419d80fd09b613c41f884f90f2e1c0c6d683a10256192423d89f5082235f40d88d30827b008c123801b003e000457980fd09b6020c30f831107fa0bec83384cd08ba0e6c2d78e0d0a7614647b78fec81ab132c19780d7088a127c08e4023848e006c000801f00460adc188846d0106187c265832f01ae03bc0a384448047091c00d8001003e020c30f831109960cbc06b8171027a03542228421043d007e011813f026609c4165810709b6007c5798000827f000409f8675028904fe00084f1027d05fe35f814588f607ea09fc61f065e035c82e847b082e323a06ac32f01ae4174252402385f6000454090670c3e091c00d80231f7e03547ef839b1c1a051454c8276804713c409f82710596105426e8022827f000430f824700360f0c236813e828b0b0413c413f899a0c44077832f01ae110a07ec133017500ee30e80fc804709c4246401f84e20cec27c87970ec6169c31186490c410006123801b003e000418881df05ee3f54041862516550006123801b003e020c18880010266008c159813e8047091c00d801f004609bc00084dd00760ff2095c8e712361d24464403b81061a0417d8e49035d008e123801b003e000409984f100460b0409e82c10c3a18446e4803b0096121a011c2470036007c5468022805b1adc7c14023803e008c00084dd048e006c01682b70256142c6ea818906c904ae0f185af109a439a011c001004604f2016c26f07f9008e30c827109ba04aa00fc01f048e006c0a2802303be001c6e34023828a000413884dd0596007c16083e9003e00041388247003617e430e86190c220cec27c87950fd6008c01680fd81fa3ef43a84023858205f41e38657004500b60008133020e09c4016845e828b0004123801b0266007c2788415058200ec1a281450afa121a0a2c13309e2075400c89a0807705fc2bb81d2805b04cc13384db04e20cec27c87971b5a43c4488401f800204cc2788487000200b413882cb048e13c41a3801f082a002c026803b0cea198c33b8d911b06363c2a3851d039100ee278800104e20b2c01684150cd2331200fc001026600b413882cb048e006c2788145082a19bc15b80ef0cee0d1c33a801f042a1a5200fc6750cc62f446c88d831b1e0664641801f0075051601682b7000204cc123801b062204fe077813e805b000409984f1090e000413884dd09e21054165802d000e002c3288e9f009a17e430c833b0b6213e45ff879711ce23b46d686491cc100b600084f1048e006c20a8271059604cc188802d027a41740a28191070e19c45e88d350bde39620c8ce0f0689051600c90c8805b000413884f1059610548044001800200b411080f79f621352016c0010d62091c00d84f101ee2a442c582a91fbe0d1465c802d025b047424b84a100ce1aa4243402d856e329c13d8247003607ec1a3812d031a05f41e3857d193e1964664802d18723352096c19109ba097c172818121ba1e5c3818ac111ad03de123801b0b3204b400081fb028a3f7c07b4145868e2b9c123801b0622079c0ef8dbb04b2096c12e8c95186a335429587191c2a1bd41958cb081ef0004123801b025a0b043588311028a03dc33b83111992) (ReplayFast.packedGroup 6 0x99c25784dd005601ec27b87950fd602b4074893110ce25441f983cd0c522a0c1188180815b25443a9894080f701ec0568a8d048101ee056802b00f62a34072407b815a24b44a584af015a33f4752892d01b60c547fa8a8d0d0600ac01682150b921e543be8f3d0c523f040f280e1048a0b9c03d8302815b02b406a84b5019102b6056894881ab02b4015802d0cf600fc0418b3d09ba252425a80d5021e02bc05583e100a613e46f8812e821f280c5118a1d14320c1c41240f587ca4392066ca5703a628aa056c02b015a0334072c01b019f41e43818797021d033609b80ad815a020c01f84af03120392056c67b167a020c01f84af0056048426e8067015a0f8406684f8805704540158197022a06bc015c02b1d4a036c67e8079125a04540678fd301ea053445484db041e229207ac223005700ac08a81c901ea065e0a688a681eb08d4434402b822a00ac0678fd3029a00b40f088831126229426f870d0e061e5c36c402b822a00ac86a88668057045433d826709ba04540678fd3128e107403b81e110ce24c41e4867f00b60e2c1e684f301ea18cc31587951e6203a46fc872900f22a4c1ec802b153504560cb8a8d022a09064e4822913d104560cb8a8d125a033c7e98241022a272c121c22913d504565468ea519fa036c03c84db041e3fd4752801b018a10742a1812301b628a44e389e7149a08f418286b71f1a18a479e877f1f4a04545624241832e088e49680cf1fa6252c10ac4dd1d4a036c67e8079128e083e1f2838b09e61e546fc877d07b6403c79e4197819e065c1078a57148e2944797867b00f21eec4f4420f832e033c7e98a57041e136c41f420f89b6083c41189f6841f136c01f8083167a28d4057875307c21caa0cbc0cf1fa603940cb41b78452276a072c0e5042a137c10781b71e623cdc03c8a490f7627aa0dbc02d0446048c12081b713961d144d841b78af21c3438087eb116611dc0db42419452271c1dc89e6841f00b4111867b1492083c4e54223803619ec505421581ca297433d81e383c627c2072c215044600b4072867f09b6208c4f385251361088e01680e50cfe136c2f58b3d01b60ab451485251381039626d801b167a03944ff421589b600b452789d11422083e38687030f2e3b2a0cbc137019e19ec59e8121929613747e983f109e61e543cb87eb1bf2254416788de819f1f540678197029a229c0678197029a0484496802d1152107444980c50a8622b43c3807a83d33cdc1334121832e05340678121114d060e1f885bb0f8d04860678197024200b40a681e1112622b426f87fa8243033c0cb814d024600b40f088831126137c178812104ce3cdc33d889d0fb62232090c4df005a224c268841d02421d4c7a790bd111a3cc4074830d07e2060a0cbc0cf032e06be1088868835b101c5654197832e033c49681ad125a041c26d802d12721fec4a741ad9d4a036c13384db06c63cf4369879909e6101c4334197819e065c43482351265065e067819704ce19ec09b4197819e065a0c1c3cd0c52060a0cbc1e109be0fc427980f50f2a1e5c6d98f3101d20c343f58dad092e0f3431481630306341c49a4183857a04fa0b1c1ad126104fe3208f0d05320a5c715818305aa163428b86152029048606287ef0fea1c0c3ba8f390ee20fd4219838909e6014c18f83e10779033e090801b027e033c27e84dd04521fec4e740cf803627bc4f480cf1d9104fe090813f02c6032626e81971e623cdc064882303c5032603c84dd13e227ac1f885bb09e603243ca87f51bf2394c34284851bc5065e00d8197035e078e11489d0835f10fc0cbc2ed024627c44f189b113d219fc2bc823d1dee1fbc38182d103d20fd20b1c92d00f504fe0908137926208a449a4121805a19ec01f8a8d0bd6020c59e80db00ce06a4056812507c2048409b8a09131a295c5288a2b047a0a8483f413789ba04fc4f987eb0efa074c09b8a2c827f00b450889951466274411e80c505d6056c15081631c89048626e84f3019b1e543f58550805b033425a84af096204fc016827111922bcc48b402d832e2bcc06684b50966253c123813f003600b40908b23151a065c57980cd096a122c24484f10f22124c4a088c512a220f44a54197827e00b406687d5031e048209fc47f019a12b46db87d481ab00fc0418188819b00b406680d52176048413888e51e76083a090cfdf217502ee13883f1026613743ca87970fd637e405d8909059e244a06ac0cd01aa09c4123801b01060484159813f11ad035612380cd0036020c0d48b23032e187c06a41a980ce102c02180ac832f13c42434121848e03342cc801a819b091c066801b007e020c090818980ce02aa0b7c26d14b504de422813682d73bdc513412b90662742090c4f1019a091c00d812b167a2a341888f2909ba0fc42798797024236b40d4816f035e296a095c2c3023a125c59e8083151a1864873839b1c1a1d747e4906b0312088a090c9d102de272a066c0cd1df236dc57982c3048e006c188819720ba001c30883170022121433381b90cd6146c095816b13110336161802d048e006c09081e3007633f480b80cd21860a9413a800b0d2108460a6894883c700b4123801b06223ca409081e104ce0fc407ac4db01ea42f20f0c8af029a25420e9c3070b7622ca0e4c933029a221a0d7c7a3149100b6123802d0035)) (q (ReplayFast.packedGroup 6 0x33471f4157809223120a3c14702ae0124488415789de111c05d84d10f0e186c35b8fc70ea2145481a415380da16a417f8dca828f02ec02481471e0a24420a3c0491222244c02483f1019a231425a824709b602ec2798183160a1e5431988f10fd6240c04184a90ef223947c487f711ad033602488c5096a136c05d83e10816241c2dd8b27066a13cc47887950bd637e43be80db0fe5032678280bb819a032408e84d9151a012413081530175032606680c8826323cc11488e881cb13bc18740c9809209840a9813311e2242448684db019233f40ba8079100d0326024826111e2054c1308133121a136c48484b9019103360728049151a098408e84d9019a09c405d40cd823a1364546871700920332072c01b009204c467e807904c21374478890901ca231c4884131826201247e78261083104c6024813304c2243402484db019b008c13080bb817609dc27940c984c2244a05aca55019e283a03fc01b213627a203dc5cd1c7e27c2024c02b0f6201fc0ab84b50056096467e892d051e01e4032803f01620f8426e814708fe012406480b50b7e01ea05ac4dd02ae031405a81b70b5a28fa03dca3d00f62942064c9ef014627a203fc02b00fe01b40ab84b509e20964024847709ba17d435f825f0192033452281b708fe295a066c3090b821a9c3fa877111ee055a064c5cd13e227944f583350b760cfc6bd407f890a11dc098804709e210441f884dd00fe06140ab84b508fe27cc26e85cd0fd637e415080cd01920ddc106413189e210441f884dd00fe00ac12c8157016202bc029807908fe0a6406483f50e021c0c3f5879716020a843fc8a4480ff055c015825905da12d4798847f00f213cc14c8797018a1c0c0988053007e02c203eca630c6e293a01bc07d00fe00da150c84f149d0a6652b89e90f76291a12dc47f1291055e01582590b721ec412d8947126a137414c8cfd00f2055c3b68dad213a0a3c4a74299805616e43d8893509ba12c425c895084b70e540158da704b6096426e847f0ff6252214bc4e10d09080e1708202850b16e426a427f8a1e1b9a13cc2cb03f109de1f881f882a7054c0fc402384c2008a139cb3d05e509c619d81f884df03c4000426b848e006a01ec0f100790986078827084bb053423741f3895e07ca12dc02b04ba12d405a8a4d04b60a3c527425b80561ec421f89e6816b12d4015825904b61ec44f783f10b7e097c4968ff519fa3a94518807901b611fc11e8a5b09ba20d425a8a55018a107427987950f2e37e481b80b50eea0f6c1ee862f086a0e3c1c68605066d097e1f884dd00561ec44f78b0514c509764a3894f04b717d401542598f62006a122c4db006109061ff8f1c8463137405142278922028a111c14d0d91085606285ac83cb1d342e4413b85aa04ea0e4cec9111e1f9a0dbc3eb014506be52a84bb1391065e00d907913d106263b5814483031e1c3c540eb87fe03aa08ac02d0229051626e8ee88273134432e86592112149c34b41218242183c7e041218c1e1b0a087c883097622b2075c3cf09f1039635b87511f8e160c7dd407b934a1a12015c47f00563cec857807b14aa291c3ef89c880f700ac03d8f3b125a42bc072801b01d6043c26e81b7090a1eb405183eb14c9043e4fc87ad13f503ae26d802b00f63a9467e80e5003612bc85780db00f23cec10783f101462932072c02b00f624b45468267215e3cec1f88ea501b612bc26d84f30f2e36b467e8079005a083c401407b80f603ac072810e80f703ac072807b110e08a4448410f93d2089c4e440eb81ca00ac857807b0cf6099c0168f3b01d604e40878181024205140c487530fde36b484e41898516270a0a2d0af148d04e6090807b01ca00ac79d867b04ce275c8578a6d00b60e2c1f99083030205143f787630749048603d80e5005642bc79d867b04ce221c45a88bb1de21f743f581810f95043e44b89bd14320a2c51040eb917a29d44ec828b14dd039603d82c901d6039403d810f005619ec133831109be12bc090813903020fc427980a30f2a1e5c3f58df90ea60b3c51b41819b6603a415e8497018e42d409a413989be0fcc27987971b5a00b450788031de226da090c12107ca0fac24288b08243048426f84af09e6028c45b8841079a36cc07482bd0c52125c8428fd8824300b443f88950fbe2262087cf3b005503ae857802a81cb01ec015802d09ba3cec4578a110f72298a064c9eb021e278a03dc0c9139200ac064822900f627a2064c02b019201ec07584dd215e04844e584af01ca274425c89c6824300ac090813901d611f209cc07b01d627aa090c2290056032403d89e3005601ec857810f93e220bc4f340e5936a26cc41789ae819301ec6d9830d057a125c3138c8b05aa04e203dc11d092e018c349402b8056272403d802b114e3c8c4a4402b88ee01ec01580c904ce136c2e487970e0641e408740c99262032486980e481930394064807b005624c40168939095e099c2e487970ec636b4764894f0f0e20a44a340e580f600ac01688a90b921e5c38187a48193039406481211e462722090c0c900f6229a072c949019301ec01584af01922ad407284df021d045679189b6821f00b44498f27136d039601680e50e061e5c2578b5f115d039683c889b1f2e26fa064c0c900f600ac86a84af10da0e9c43040d585723c32064c07b0cf6) (ReplayFast.packedGroup 6 0x15602284b5095e258a022c0750d060114051802d00363a9454686e5011e015407740a380ea028c546801a814702e403a80a3019e00ac449814f11e9033e67e80791d4a036c03a8da7011e0bf42dc826104ce13747cf827111f2083c47d40b980ea006c5468f3b014724e40a68892808b028c022802d00020156161803b1ff1011605184ef023a01d405c8a0f014613c44498407019e13744b384bb0f2a1e5c4db8df90efa1c0c6d6842901ee24e41ce8ef50eaa17dc2c785930b22014c02a85f9016e01140db8cfd0782129403c838906522a4c502404580ea283c40e86a513fe011423f8a08808b137420e80450672037c22840f780ea02e45078893019e12ec6d389b6819f01d41308a0711ea41dc01585b9127102e6051878700ea098447a871f0055028e00d8075817203c403a80cf021e052c67e8a8d07e201e449a84dd0b7e03dc400894f014625242368185129503de08780b901e201d40a586a10d6e0e5c07b410f8172043c090c64f19b9043e06780b904c201d4087878707e209544a784dd09760e646ff89311292163c0908194821f01d406780b9126a043c12a8801129e0e644a483f1108613746d28dff0f2e163c6d6868d0bf202e4130819580da0cbc252818b802a0802087c0b901e201d435086b7072e09644a540cf80ea02e407890bb04c2043c3c38801019e01d405c8261021e1e1c12a80f12176219c1f8894f09ba12ec6ff89310b1e08dc84a8926821f02e40878ab708520b22087c0750301033e55b8cdd08521c0c3cb8b5f021d02e603a84ef017233f406790bb023a00dc4868645032a0e5c79b818b08da240c11e88c51222091c0cb890b01b2084c3018e8118ca0a0c61e40cf809202e40f2814d125a099c03a82470056089c067821508fe229a0f2c07501720124123802b044e033c4338407046211fc108418190ce08bc49a40cf929e053445640b9817201d446284b505da096c42981e5080e0604067891109ba259c4858dff055e1e5c090858f0e0643d409780b700a6098e19784a484b701d405c88c5006e24341cb8911213611b448541e58f5202e623f825b009200ac214826303ca01d4123822704aa200426d808f055220ac1f989671bfe1e543cb85930b2237e43818dad1b7243d4097868d017201542fe833719fa01e41ee853f0b6e174c821865b1a5101fe23f8049005610a4154822f00fd096e024802b0852098c0f2807504b5098e03a82470056089c4a7847f0169089e18a86b721020bfc38f8f8d0c7a098a0c0c4f107e20602110c4af0b9210742a941cb88da099a0d7ce03005501d603a80bb035e11b479d8ea519fa08840ca892b06de02dc004801507e219d40e589f50fa2264c113898c835f01d405d804909e213bc79d86e3023a3a946d380ef01ca101414e848680eb01d40d7808f026600ac79d8f37039201c42ec802b056a214c45387b3113906be03a8f3b056607240d78f9f05fa097c15ac14f054308d4472425f8966209c44141af84ce136c12f814f07e606ba12fc6eb10a50726456814f122106be051890a80eb01d42368f3b00ea023c08790cb035e072479d82b8821322b44298399114d01d6165826709b60acc79d84f1055e01d42038f9d05420bbc08189671bfe23943cd858f0ebe097c18f83290212271212fc07104bd0a8679d82cb00ea3e7415c407580ea3cec13384db05660abc456810f05de0fc46ff858f0e9d01d61648f3b04ce136c15982af059613c47f180750542101c15a82ef1bfe163c00b825e8543136c27888ad111a12cc17785bf07e236946ff87950b1e37e41e0838907ae097c19a82a08597099c79d84db05520acc1578da7035e079415cc235139d0ad611789ee856716e401542af84c2242429c8910855b369c01542a9915a079445342a59b4e09820d0c70303410a8619488a2853323144cc8908826704cc047802a851f00ac4728f2711890a263d288a684fb0b0c7fc427789b6137c49041f792a207dc52b425f88f63c5a09acda71105004600880150269094e5378a6709ba100c129425984d6231449a8951127209847d88f8d0c362504314894901ba0c1413e86f9051103de07b895084a310741f183210a9e1db2106c4af07ee0c8427a87970eea10cc2188251009a006465541b7902a064c3c74197902a064c0a58938832702fc061894882b724c449c815b124d06260cb893482af180c39c41479e0a00f209bc03700362adc4a7803700362adc05d8617026d00de0248037003623d4098c0bb032600b201bc0bb0092051c06684ef006e369c371811d125602dc2d68130806f0334546814702ae00dc10a8049121500de0ab8189028e033417784b309b6111c05d804907e236946ff87970f36163c3818dad0ebe3bd42fb868d00a602dc05c85f9094a0c7c19484d507e20334277814709660124043830f100a23c448385b7066a08b40ba803706b906260668cfd00f2051c259804911e216fc0c2c1b702eb062414b40cd828e02ec02480cd125602dc2d6890b019a1b8c05d40cd80920334462814703ca0bbc25984db0176012448583f1097636942658dff11ca1e5c2c7806d0e0636b410085f70d1a006405b85f90dde1112066c1470d12055c10a8185023a17ac02484f112261afc1f8890b019a05d42328d69066a06de23d8256830b051c2e6868902eb012427889130d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x8c00e804509e205fa051c0751281008e05680a309be01d401180b9096a13dc3cb870319ba0a3c25a84df09ee1e5c3818cdd10a502e605c802300ea08d44984023815a028c26f801d00ea03dc130802309ee1e5c381829904c2214a05cc07510cd02b623f801c8147007402a80a301a601d42148ab701ee03aa051c02b032a136c03a80f701bd0156022807512a1007603a801d12c203f402a84df09ee1e543cb87eb0e0602b405190790171040e03a8185118903f603a801d12c2015426f84f70f2e1c0c0568cdd21ea205403a801d12c2015426f84f70f2e1c0c05690791b5a206c52a8db9057a0fcc06bc04509e21afc56b8d34815b01d400e8055129201d42b3894e803b01d402a801d015a065406c84df014610a406b8075217a064c15187b481af01d446240ad815a043c7c987950fd602e63a98a2a815b01d402280b9015a1e5205cc0750b922ccc43440ad8fd602b2051c429032a01d425a84f70f2e1c0c66e90f520f20c9479388e8803b07a406b801d156e043c485401d80ea035c06c80550172111c26f867f00ea13c43ea8809118a219c4a484f70326028c20e87970f3230d455786050bfe1b1c37e8487027219c41c68111068e007461886310ac9035e05c802b005e077c7e2405580aa10a4069c075008a25444578f2313a1015603a8055008a136c27b87970e06112a05cc0b900ea3f4c26f84f70f2e1c0c069826100ea065421480d681a702e403a8fd309be13dc3cb87030f2a37e43f5828902f6101c08782cf128d02e6022807504c203ac0ca812f1fa6136c27b87970e0613c420a84850172034c4cc825281a7098403a80eb032a136c022896312ba107410640b980ea01144aa810f14d101d605c807504de034c50784b3008a284426f84f70f2e36b4152826d136d034e03a80d301fa01d413780b9005e040c26f84070212283c88789b7101a08dc4bd410981fa01d413780b9005e011401e831d0ded040e022803d1b4e08d44df40fd817201d4137889281a701140a340b98172137c07e8075021200bc022803d05de0a042c784b309ee04b43a787950fd6034c02281030255034e26f84b30206011403a803d005e060c31480d3046e25a2096c0b909be03f417782810b1e042403a8399008a00f401781030e9e2722084c0b901fa0bbc140810906f603f417780b9050201d4022803d0b2e04d2084c58f00ea03f41cc8689008a00f4078802f0212165c03589c905fa372a07ec12d01fa021c0998429008a1ae43ca87eb046a04aa099c12d01fa02e40228075007a00bc5568a31063a08d44e0412d825a03f405c804500ea00f40178133080e13ec3ca87eb1b9e18a406982371325034e18584d302fa423c03880d3027504ce03a80450ad600f2096c0fd010e01d4022803d005e04b4214826705723f94076830b09a60c043268f6f027d04b607e80b909be01d4017812d14aa101c0f98993101a0ae2096c02f00ea011401e831d025a3c542fc80a3046a2722096c075005e011401e86b90f321bf418e871b025a02dc0888189086e168c2ce8133034308d44b44189805e01d42fc86690cca028c4c6871103a104b603a8045007a01c444240fd808a01d401e802f025a03f40d081ca81fb062409680b9008a01d401e802f01fa068678281a081fb227407e88a6831304b403a802f03123cec0d0cb2314b50626022803d115a0c7444188a9103e06220cbc2a71df504b605c804500ea00f4556812d14623c1444e412d80ea011401e812d06f615ac4564189846621d2096c075008a00f4017812d114e028c2fc8188825b01d42238045007a03c401784f102590626456831d0e3610dc44185a30b3a08cc43a813382fa0aec46987110ca502e602280b9026622bc0c484290a59062602288af096601d401e84db035a369c4e84133808a01d405c839906f6295a05cc0b9008a01d401e802f14c60c742b940b9819e01d4022803d00d63794531407580ea0acc03f84df026602e4488810311c902e66d380b8826700bc03a82b301720c7415040b9856601d4043827900ea021c099826700fe137c15982db121101fe15980b880eb01fc03a8049005e2c8c48641219646248203fc03700eb0acc429402f80ea00bc03f801b024224d203ac0450b9a00bc01e84f1031201d47828b1e80eb0b240228075005f01fc01788f1032b00ac0248428805f01fc4788189032a00dc03f802f1119065603f8195055a23c20cac189006e0fc42788415008a177a0c4c07f008a27c2017c47f00fe00bc26f840709f21e5c3818188830b1e5c3818cdd12920e644a7407f80fe0c242e088b30c761fd20bdca4707a6252207bc04509e205ea051c0c3044101fe117807f0146011400d812112a1028e022807f007a13c40678f05117101fe05c80f70146011400d89510d1201fa06fc0450176037c45740f7808a028c07b8913030a00ac022861714c5061600d8049005610a40228a630e2607da097c045117a21b4087c1a120f103de00d80a3021e03ae07b8045017604cc467891d10b609dc075410f8176006c015842909b6037c06740f7808a12d4258895c81bf011405d89512172293c25a8241025d033e02288ae8173011448940a3808a028c0d789128147028c0228da70056244a051c0450ffa02ec099826709b60ccc27c87951bf2011405d8a4f0ede22ba03acda70079) (ReplayFast.packedGroup 6 0x4741888497028a1e5c6d680d302c50076011801b005e000485d801d127201144a884df09663d3c3f78dad1d92252423d8b2504ad006e0228031007a369c00d80230d1201545918083005a29744e5816f0fba1fac77b87d3145900b60228031007a369c0168023096601d441389b680eb008c0228031007a369c02a801b01062aac1bd8023139209140d48a3c80ab00040228031007a369c0a7825f004500c600d802f006200de5918037121900c601788530062369c1504031805e0fc4278804500461a2435f8913121210542ca87d91c7d006e03a804500aa02ec26e8da700461a2427886bf003601ec4d8840b0062279200dc0bb1256006c17784b30612170445987ef1b5a1a3c2c7807d07c2005c882407d8612170445987f50ee2137425984f280eb015405d8da7008a078a02ac02f00ea008c00d82ef00aa369c164407580020114457814f1225015626f802f004609844848f7f11e100be01184b3008a0acc4a8818300460acc02486890056023c0838867008a2544000802f0c5218cc4a080e901aa08dc861402f80920acc0c04023805e008c4a78001010e0acc0e44023805e021c0008f3b217600ac02a80230bea251a011c02f010e000485d802b011e099c203802309be1b5a02ac4b10faa03dc4a3402f804600bc4a78023005e137c4338049118a007449c805512822ab44a58b23126a1b0458087ef00ea24c4393848f1dd101d605d80f70faa3ba202ac0010092007405d84d10046011479b894b07e216ec02a81530106047425081a904ae0cfc19a8207124e056c0b9857119e60ed467740558046137c49a81370faa2c12017cf3b09be011427886bf115a012405d8f81031e24446d382e9141e273c1f885bb005e28c4556823d14b62c8c4f785cd16d20762017c0bb009224ac05b8da7139e063c5078f8105ae0ba448884df06f6432c2798b050f2a1e5c4f787eb0e5a020c0ae88b313260b340cb40238002008c043804503c2008c000814f00fd008e0228a63019e01140648950803b04c4135400383be0bdc7a64001803a000c000819500fa12cc03a80a30046007403a807d000600b4000802f01460f2c0ef864b032a136c02a8a288147000c01680010092192c0ca84db0196227203ac07d09660074001802d00020124325819500ea2504011886680fb0074001802d0002192c0ca807d096a028c0568023146102b6051807d096a0074001802d0002192c0ca84db008a267c20384f90f2a1e5c3f58df9059e04f2051c07d096a0074001802d000201243258195115a22744cf83070c6603d4452407d803a000c01680010092192c0ca8075129e2504433899f060e18cc20387cf128d007600e8689000600b4000802f03be01240ca84db00ea01144a888af00fa0156203839d0b1e1f0200ec055096a000c01680010092065426d804514c622bc4cf8407149e13e43cb87030e1e02dc30c8759046e2652001c0ad014600bc00180b5155202e425a801d01bd02d600e8a0a800702e405684df01ae0bd405a8821014602ec1ca8087003a00bc55882810f2a1e5c2cb85930b221fac3818dad019a3bd43aa8b2b0b6e1a8c40e86310c56000a06bc01d141e02b405c84b50146007401780d71552037e1f885bb049227fa06bc0b9016a02b426f802f014602ec0a980cd05e2208425a801d008a13dc3ca879b0fd61d7c5048a0b03a60fc44ff847b040e28144bd83351075033600e89b6816b028c024801d005e00dc59188fc8147028c2598689016a007402284f10d7e033405684df01720bd43b084f705021e5c2c787031b5a17dc77a8755016e014c2fc84a5065207ea066c0ad0172028c06683cb05ea065426d84b3016a00742038dff09f2281c2c787970e0636b42fb8ef50eaa02dc02985f904c5028e05c80b5003a028c06b84df019a3c9c3b089b701ee283a06bc4b5008a226c5128901080e00f411180f7137d028e05c80b5003a06547c987950f2e028c0668a0f1bf21fac0ca84db005612d400e80f7080e0b3c50340b5817202d405684df003a282418d88f5016a02e425980ad09be13dc3cb870305ea0a042fb8dad0eaa0074504842d1e72160429187950fd606543a983f113fe28242fd84df063612cc344881d057a060c06b86310d3e0aaa066c01d112502d605c80b5096a02b426f84f70f2e1c0c022803d003a01d41448a0f0bea045205ac0b5003a23d205ac0ad01720334017802b03be3f1405a40cd896a137c27b87970ec61c0c3ca801d00ea0a24504825d140d02e600e8075127102b600e80a3808a2842011c3070c66205a00ec02f003a008c056867f09be028c09184b505da13dc3ca87970e06337405c8049008a0334591890481730c1c11e8e790e7e16dc0eb85188147007401180ad017201d406f80a303e203ac23687d481d701d44a540df80ea06644a040ad80aa12d441c801d009200bc02280cd0241008e00e802309be02b425a84f70f2e1c0c66e8049005e01140668aa9121902e60248075005e01140668b23119502b600e80bb0172132c017830b008a081c05680d3810601b40ef8b2b0432375c6ea8e751ea60e440da90fa817302e401184df003a012403a8961020613da05cc01d017600bc0a98045040e02b603a89310466249a011c055096a20e4056801d004600ba056c01d00aa2adc01b4023809201145548920803b)) (q (ReplayFast.packedGroup 6 0x4fe1b08f6282530dc419f412589020cc208ec6b50cbe1aca08dc59510ad040e75d871c815f16ec2df89f08147126c66c403f8d7a1e12014cf3700c23ec433a86710cce05941f6864701ca00fc2438129084e018439d827b09de1a0c35081650052040c20880ab072a0ec405780a31ae235042f485290d961822051c56d0ade028c5e483591a91028e2f480a28207359c6af8d650bd215b42b780a280531cec13d80291a4e3594127824d1896005402640298102018427786830d42059420883b101562374057824f049a00a4626801519dd00a6300856d0bc200a2057cd471ade0d645e340ab814e33f2014c3b10bfa02bc21d80ab07561d2c2da8028815f02bc3a587cd0c7234ac1278c50815f0e542138327188a093c69040ab872a109c21d844107560c9c6a140a38dba18e2040c0e30255018607181650d7e01840a585cd01d6040c0a38da707da3634040858f076e0eac09580f7024a35ec02f8457067d0206552806d01c61afc6cd80ad21f617840b48d970f02071468f8d3d0cc215dc6d085170506333409a406181c61afc0b282090622020c0578dd51bae02ac0ef8219043e381c03086bf025610441f68d870b2a0482030c1e702ca021c1ca806d21f6002c3c080a3183e35cc602802700a2020403040ab81c61afc0578165027e038c6ea8de10106047403380ab001a1272057c0e30d7e0594595851906ca04fc16b8e071f022cac07186bf023635ec07b80af155204a619a812e815f04ac35f81070b2e02bc2f281259b1a3d8c6cd87e507661ef46ae834b0bcd046e2dd80d281d703ac08341038822040a075c229012502be09580f701a604d417a859707da0c1c16f85e68103020437440a38bc235e42f0835317b500fe24180e3014602bc13980eb0b9a00fc2f5811b0d7e04941da902d033a03f2081c3ed1b1903ae01f80ea815f00fc24180a301d61734041867b015e01ec857841081d7028c24180eb0296020c0578173015503ae051848301c61afc0b28bdd01d635741ab8359069a36346cb836b1af503ae051848301c61afc668801718c6004c0588c0d082204a485780f68147120c4968171014601ec85780631d85028e67e8ea501b601e42778315201605c45468ff51c1224b40b2848308fe29ec4fa85b71b5e2d8c08180a301d5049604181251f9205ce0338410827f04fc2d8841107da361a0b2c1150906045422a811501d22914184817b061a3a3403c8173022a03a42068067074605920bdc11501d229142de8a2708f228f40ba8a3f085e120c483417588e204520b9c569147505be270875682cb08b44c440e981d2177423c89e88147028c795829681d31774274816f061a3cdc0a18e8d13d6036c03c81ab13e2173433f85bb02ca279c206848113ca06e40744165883a138425b83e707161d5c796876d066a0594363416f8906177447889e302e63a940b741738bba278c24188f102de17740b986db13ce3e341f3838b19fa01e42ee80db08c227ac7968481066a27920b9c6bb0bba278c24188f102df27c4238905113d505964f2840f1691058e437859710f5057611b80fc82b7369c3054153847a02fc84f414f847e03c409d90191c81053616a9040800300044af414b800227f20a3c0010de5038e00080e2828b00040fc413f80021aaa09ec001175d04ee000863e8273000481f4137800237ea09ac001145d04ce000891e82630004529412f80022962096c001121d04ae0008a5e82430004525411580022902088c00111fd043e0008a1e82170004506410980022332083c0011399040e00089ac81fb00044c840f78002253207ac001127d03ae00089a881a7000453040cf81a6300407580cf02ce0802075c167130d037e6238c550696312a069c17d01a607d4003881081a730040be81df000e2d740b3871d0a5e073a061c00114be034c00080eb149a297c2ee89ef01be290c23c8a55018612dc2df82508187000452f847914aa120c48880b70182030c4a7807d141d03ae0008a5f0db610342ee89ef088e037c52186bb14c616f42e6833f01d30cd41f68d6281bf00042408a5e81af12fc1f3838b07ae112424a40d587da16aa069c47114b5033e297871c819b004c0068b76819308bc06440cb846e249a064c23712e902e635d80b9017500c6263803081770c4c6cf40b98dda3c2205ac75b17c902b61698e56812700044f6408f80020afc325808f0126405c0b2803b0cca38240e640a389c21074233408f8002024c15f80750c324174392407f8f7e07b40f78bec80fb13247d3407b800229640718a5f141a253423f821514a501d6000855a80ab00044e6906514bd012600089cd20c622aa022c001141a297c51782ef047a0812016c483005900f60008092805b00042dc88ab005a42bc01bc00120ca2732016c001005a1a8479d855b117d00b6016800114be1a7453040318d7a0a4a017c14305a63f62016c483000227b4015c001045e22aa011c001115500762cb8595138d006e000809311550006011802b003a000400d814b006d00ae00e80010036049c85d40238002006c0a5801d096a0114478843f12250076024800100360534093804503c200ac04788a9096a007408590c6803b00040228127009207842dd814d0056023c45484b51e6201e40ba84852189006e00d802f004612cc3448001008a42ec05d801d126a) (ReplayFast.packedGroup 6 0x36623185f081af03a400a402b9dc600aa06ac0430b5d034e23c850309fe33da019c033005102661f7802880ef1a1c014405780ee0262029c05700a5033e2388080818b08b44f340818fc203ba021c0c501c6010c206808105fe1a0428284ff1bee1a6c2cf8393095610e42f68424818b11c4071404381c63b8c35e86af09061b7c0a284711d321b843358e51024a010c240833e808703c406c8043090200a2060c3f90051010e02183df07f22a52015c0e3005502f601480bd1961025619a802880c303c4030408b81162fbc0f68bfa811707ac0f78cf080ef027c04a8bf2806b00d40144075870e0354014405b845e016a015c02b00b7006c0494037864200a60148175147d00a60148483022900a648381150052291435d805b128a00dc52182f500ee13840d58a2701ba3e34314808b00ea28f2045c8471fcd01de08a8029148a1aec0148a45022a139c02d80771476047c241818680ef00a45228f8d1d4a118451f862901b6045427380371486016c4a2812300ee141c2618a3d083a0e2c270845280ef04540148a4509ce1d441ca8e391f1a3a942308a3f0c52036c02d8945006e290c260867d0d06048c28184ab0836076a01bc07500ed00a603a8115090600dc51f8a3d120e00a48288a268053241c02d8165030e0454451808b0052290a045c05b128a28f40608037147e05944518aab1fee3eb450285f91032271201bc03700ef016c0b288a3022a00a601486df046a271201bc1651146016c01b81870cf608bc4f2403780b6251452182f5147a00dc1888f29120e3f9c38087eb213628142c5816a806f2794521805b128a0bd451e8077006e241a03bc473022901d623c811480b30164845405b82ca228c02d82351b4e271202dc115147601d4521805b0b660a2c4e240758d7a0594209854a806f022c7f34031851a086a014c9451dc6120c0a282b101b2281451e8a3b00b6059425b814913320164382877700ea279401b805b02923b8c5028e99006202342fc823b005242ac8388a27147e0a7c076819e80eb08bc02dc1651145014e43180531279015e02b8f688087010c06f400181b2000402d405d854e224a02dc145185a03f4153810a800300040848111018a04ca000c00100b603d2021c043189a0d246244043869e0d54622403d8bba005201dc13b004500de03b8bde805337a40ff401b802a00a401b8689026e006a014c029020e00dc2fa812101a600dc79d8029020e005401180f700b200f401d8e4102762664085403b8076042c30c827c807b048c2dd84e50cfe005401187010e161fac6fc8ef70d46425c09a80d700f23f94097403b87ea11fc09840378052041c00a803701ee01544054037802a008c03a8029020e049c01b813b007609f47204037802a008c0958029020e1b140908127021600dc021847f025a02fc2a0858f046e425407e4037862200dc794812f005a03dc085812b08fe03e201bc10b004604b4720805d1e6e04bc0678131007a01d47ce8036819f2aac095405d825a01747cf82fd011f00a40834055804601d404780e5099e134c075812d00aa008c02e822f046e08d404980fd019e041a02ad04d00a903ae0118075011e00b4072c0e5125a3902072c13b01d5023e0118075025e03940858029020e023c07fc15d00450396011812b01ca00b407b80ff0d8a048207fc4cb01f3085409840eb81ee04ac83b804309960482072c12d155604c426784cb01ee390483b8120811f0b04047812d029e1352041ce0f0681020626380e280f701ec0d181b11a0101ee69b81a719c901a607f80f91855019e5c180f3171901860db819312710176085812b02621ecc09a405b8182043a029c05900b624c2025caf30c15011609c80228087042c07b8131213604aa01bc5d9026e01c401b4029802a08d4011401580ba03ac02e80810106011400a802901260484069812f0b0e03da00ac0150053011423a8060802b017402285b90106051407186bf002a01840a585cd203e051c0258bdd01f203bc644401580d20bf40d9808300ba038c0148043002a051c0df82bb03a90116041805d0102038c0908595008a11a40298eaf01c9014e071813500a614ec38e8fc10c521914097828501ee3d8c3ee873302da024c085807b0e8204b2029ce0909de0c540a38053023a196c0e6405381c6040a022c04500d203dc02980830242020425e811a808b0174033805d012601ec09685bf008901ee2dc892d00f50116040810b05de08040ac8083024212f42ca80e302ce04d415180450c0604c47e780f702a61cbc3f1853682cf02040418121213a1f746fc8cfd1e6e01e40b7812e810701b402e814702d201840b38fc10c7a190c2d0808282cf01740a380e11d7642dc2e58e750aae059a0b4c40b1059020e02e9095028d019e2a6814680bb0174546831101060204069810710aa077c07b8067026a018477b87ef1b5a14dc090806d0ee640ba033c05d020e2aa40978b2b0622077c3e285630102215407b84c10f6204b40718a8d0d7e01846ea8dd71c1a404c372810b155602fc09880670242165408d8c6100a6062a033c06d08160cb202eca8d01060204591806101a604bc033812d02d204d425180f700ba06a4090416981020c8c77b8aad02421fbc0858dad031e1d2407b40679e6204d4191812100ce230a02ec4c100ba046a0b3c1670f55))) (q (q (ReplayFast.packedGroup 6 0x3c66d82d3002e0c0416b806b00aa369c269847100f5003e0078023005a031c03187d68047011c007c00f0046014400a803a8047003c068807c801f00040a2800f005e00d4011402f80c600ba007c02f00c6008c2d9802300aa003c79d85b10e462e72017c00f005e00cc70284c900aa0044000806916e62e3c0f5888280d3051401ac481006a21d2019c0ff005f00546f28e51099216c400884710fae0024058840f1ca2022a007c00f00a21324008802f006637940a887d705a625cc00480b1081e16c40348f370117033419f80d7045a022a034c47101dd00ce031802f801e014401780db00aa13240a2811d044a3cec18888490902020c03482670066004c2d887230826021e07c81068067047402e87d70bb202dc0198035021a1bec6d6881a80d3003c08e80510992015479d80111e6e0b1c043405d80ba21d2019c0690065021e2d88723034a21d2017c4c909d200ba034c98d006e262a019c98d083a262c25b84330ef61bfc086803310de21ec034887080f70efc1de839101ce42b40c8807480ab002400387d680a3023c007c2fd0b660054023800f1e7601547eb4047802a00b2002c015000a26e2013c557008d001600283830aae005401380478afe0ed43f6866101f9009e00a80a7008e033a002c02506da029c002802700a230740748c1880a30db402880a9001601ec6018d6b0baa340203dc0e90f3e2fec3168cf080a3345c0748d108083103400a40278152029c0904005800a02a405380870ac6002c013807b00a2010460b8bf719d614840f58179072a3d146ad40418016158c013807b06da02a404380e917f633c40898209008239ba028c0150a0a3652013c1bd16c100161b680a707a202a40538005004b103c00a4005824200940048004804b009407480271839009660c80251a21001604381210246300c60e8d17190a3174028820b02aa02cc3788004824703a460c8bfb189e344463f879f00a2055405984008243021c60b8bf71a86343c6a980510aaa066c390411b9aba35ec0758bdc821f0514082810117860024625404b80963542083cd4f1ac203ac5e740fd8d5a02ec75d40f981f203940788bbe81f3350c07c8bc481bf141402b40cd8992085c4e5803d048501ae206806b1256002405840cb806e3542064cb8101da2df2061c0c9018603e407b8bb68193348c5da81091a5d030e5d880e31a4902fe0758d72816b19dc0ee409f813e03940788bc0813f2f2c07c8d4a81372e8465880eb1971025e5ed8d7901d6356a049c0951af100fe27484c70d7a00fc6fb869b0736183414d8cfa803b0074061408d82462e62039c2d31c3901be009800d0161015e02b806f195a039465a406f81ee03b465440599a5e348c0748d2680af32cc65580e91975012e5e880eb1ad101265fe8cba808b0054011402b8b9a358a014c91308aa04b200dc0951971003e30587091bca0152001c2a110a5000611b80cd02ba003c0648003000204742d989270036264c7cd870b0fd200ac02282f7005101160ef830d05ce3934547402b847e00a684d897a803716cc4938681011a1b944bd90790e0e1d9c06f81df1f8a01644c5400f846e03240018001001e03f44c986811e76249c08e81df011a3b0437288371f8a26544bd85a513160bb45598eb900f21c0408d82c4801f03f4064800301260004043812f131a11b4133811d0b662a44493897b0982332c05f87070a821d7c2f185e108f600cc04a80288007024c0438003027208942d981210292025a001c01b012604bc0a4811d0b66032a000c02b0902000c0498049001e027c000400f810e056c20a4001810e00ec0248093027a000c015804500020e0405a4001827a001c039800f028a0004148846b01dd011617e806f209602d2001c0870136011402481df0126000c163809f1f86182a001c0930006001c04d813d0095000e049809b0092021c02281df027a021c02b800b000607f416382fd0c162faa066c093025d026e240802a8097012c04d8ca08143092c62c409f810e024c01d82c6812f235c11588f08097027c0508b9300561204092402b8126049c0958131028a00cc09981350056041c09b402b819a025c04982c70056012c09881450256291c4c58a4d128e0bd408741378126049c0998097026205140198b98819b0574099813a812f024c0ae804b024e04cc09881450066025c0508149019a2ef409b813b8cea152a09bc949006e251a025c093010e11e409b82c7009600ea09bc133012604c40a280330256049c09ac09b172504ce09891088137026c0508bb482630474064812b024e024c0398003058e02d404d809716e9015e02b8003058d04ae049812b025f08dc46b412b810e024c092847104ce00cc093833f012a2e5c07d80ef1711049e0438093009d0496049813c80b3163c02c4123997604246554121924e08ac49a411f800e002c0a640938906047c1178092823f120c00d411d846e068208dc5bb1329022e4b48095011504561d6839282231204081410f806a070a085c2dd20f900a61af802882130d64014410787f600a2081c3ed005103e61ab802881ef0d5401440f586a600a2078c351005103b61a7802881d70d3401440e9869600a2072c3490051038e1ad802880d312dc0ab406780d2019a030c06110290126043804880cb01941d140df85aa080a06ec51504fd) (ReplayFast.packedGroup 6 0x16c025801d00da01bc034c0ef00c90076036806900de00ec00e406980760144338806b1c590076006806d061a050c0458019003a0744042405590f221ec30188708063000c018401f91ae05240008926803b012c00e40058cea001200ec05b00a2007c02a80170032007404383190cce00f602e8068803b014401e8267011a007c0dc8017001a004c4ee8325003a0254626408d803e005c009807e810f0adc13a4027895633ec06c8678803b009c00e80e318950156025805b01dd00f6037801f810e023408c800900aa05140dc803f00ae040402c803d1eca000400580510cea007c15b804b022d007e00f828680ab04640dc808d00ae0264004803f0056040433a8058807f00fc02a408d9cee021e0dc8074800b0234002808701e22f52046cd831ad203d45e8408781da0012034c06d00d1016602c808701ca03dc69440879a4a03b4690406b80ba01a2024c06b0082012404380511c5a01740098ea700d219c4035c049008201ac5e28bcf01da2f4a035c06b01c603c46b5406b9afa03d46b040498082018c001804b0126099a023c05f00e20cc4287850d130a0272021c1b900e2000c032404180960cfa01fc03f01da03dc622403f989a0394624402781922dfa012c04b067e000c035401d81ea03b45bf40059ae6038c5e5400380a2001400180411c72017c03880630cc2020c03e80a11bad00160028041008e007401285170b0a017c038807d01050096020808c800b018c0028025008200741988003007e010c2eb811b181a357405381ef073e009c36789c6808700140128041003a0cc402180971af2029c11c4043800a0094020801d0662000c01f8d751aae301c0758bd7014e308401381c1038e346c2ea8d04800b0dac001c0050086000c03180a50155000e0218005004a010400e833100c602ac054800317a6354c0758d6a80870104023809f004a010400e83310086012400280bb1b2d00160128041003a0cc40028049008e010c04f85db016d010e020871d00863aca002c025017217840028063014a01ea05cc5e100c6176c6cd40ab815a365200ec0ab1baa018c00e80ad0a16009405c8d971b2a0dcc04f80bb80f635cc05383d5183d02e62ed80ab1baa018c00e80ad0a1600946cd8373013e02de6ae80e91af502b62f085d71b2d0076031803f0a5e14c427580bb003a14bc0318025007e13ac29a8533008234246ad8c0b03d6435c4e3401d80820072055ca7b007a3aea054c03d01561732052c0250e75027e0128340813b0e4c041403f80e2017c012803f022a144404e804b0679027601f80250152004c03180411c72027c001809c80f701ec6b98d4b02122f2a04ec0a9008200fc04e80630026029204fc0630cc2027c00980a9004a02b201fc083007e004c054802500c6012c33087b700fa144c28a80a10b8e02b601e80af023500fe025803e814b009404b403f814a018c01f80130152009404b80250152004c001c5e100050296012833e8143027c05680e080f701ec07480f51781023628a80d502ed01f602584a7016d00fe0208083014a00fc021817702820144738403f8106129c02085b1014a0104025807d007d020e01a84aa80f72f540758d5480d7040c6b48095013201440378a510196292202ac05518a901963d38082809301ec03585b108d20194016808d001a079c02d804b0cea19c432e8667009e06341a180b90012002c02681610f3a1c6470a8049188634cc69182691a4d01260a281010092043a046c065005a01ac234806300b6014433a8671028a099403a808d01863a6c08280fb171501ee209806580c601ac234834100de01ac2d884690096016c33a867100f6197403a8065000e047c050814301de00f41bf40a185a6042a02acc4b009303a462340378b360282013c04900aa00dc4c580c5046608744e387810401008e0138022807f00fc01140bb9b7a008a05cc0df004502060408022816f034c01140b38e62008a051c0a3004502c605c8022815b02ec011409f8d5a008a01cc0390045026636d802281231b44011408f82a2008a045ce8d0045020e63c802280ff1f5c011407d9d1e008a03dc501004501c627f802280db13a4011406b8d7a008a034c5070045018e282802280bf140c011405d898a008a02dc483004501564c68233045a27244f480ad1c0101265d280478736010c234402b80460514206802b016201b42af80d6808b16ec014402b80461204025833f008a008c0238145081a13142ed803d121a02542e8802a808b016c2c7802300aa011c0a2840d007a035c02284190d1643ec4628009038e012202dc055008e00f406b84190086231448885bf027d0156011806b0289014623c8022809711c401140478222008a022c14500da106201dc481004500d6011848100bd00ce03a8671002900c60488022805f31ec63e80e9190100b604c80c11149008e02d8044802b027c0254011820a04045e5800918a5003e2dd8d7a8007355405f8bd48003000400a80ff0003003c035802d001e1e340078071001e01ac17c8cdb05a613a40a180171d1e02142ec80230812134c6d3801106020b6416b8055010600bc00182c7051a06ac01883b5000214140af8163012d000e00784d309d2369c03582d906020b4c0a182f9004617640178011000500be1d587651ce212aa001c0030002017403f88828047)) (q (ReplayFast.packedGroup 5 0x7c02a4011800219d433b803b00f5003e00086750cee00ec00b807a8017000c02582670076000433a801a800f000401d804b00b6013c15d91288003002c000800700c6007401d804b067e02f2005c0070006012c133803b012a0044003800b00b600a435085cd0002012c001826700e20f8401d80511216393c04880db004201e41c480328017012c003800304ce00ec04a804b0076001c021800100c60074005800f002300ec003806300860044696400f80b60112005c00b1ada04246a2400b9af604a45ee4001800219840118fc1009600ec00387b70006099c03180af1af6002c644844d1b41002e00080070006012c02d808501010006025803b000e01c402d800108560374077855880031984011804b0076001c3db800300c6007402d80310002026c02783c52251000601880db000e002c02d804b00761edc011802d005e00ac1c883890006099c03183e100a2024403c8001006a00a404a800e806b00d401988a6806b05244a48033812a3cb2000c001011e0b544704031800e01c42ac402f80960144212402d8096002c0038051075a1094015c07100ba020a011c00b000e01c402e85570046171c1c88083000e008c6eb807100a239c472740238076002c00380230af6155c330807100c6017405880a10b960e4403e8588800f001c338803d0015001e01d804b003a001c19f8074800f001c00e803b009604a402c800900d9001e02d804b00760074094805700522434271805112161074016809508a21e0c36a802b020616ec003885317f2022403b402d800e00b4005801d0076012c02d805101660cfc051866700560024027803f19b60fa4030402d803a00ec025812900b203ec02b400b8016005601d8040801700bc01d801d006219c400a802f00b605143388031001600ec0128009005a10f2017c031003a00ec02b803b003a00c402c800b00b6051407d8027820600ba005c0310015008601a805f00e2018c0258051004d002e02d8145003a00ec025803300d2013c8948009000e002c186807f00d601b43358661008e07040168295009a008408f803700a62f82036c03f0202015a010c05b028a00ec080802100ad01ae01d805b009e0074028805900da011c03040698066002400e803b00d601a402c406d988630fc0728c4080d7007401d806b00d2015a035c05b028a007401d8101007e01a6338803b004900ce01d801d0065011e330866b016a1ffc0dd8072803b007401a805f00e2018c01d804b00a201a41868143011601ac02383a9004d01ae01a805f00e2000c01d80511c5a14cc1d48085095639c428980dd0afd01a600e80710006012c02d8068803b) (ReplayFast.packedGroup 3 0x803b00960cfc0024001801a002c00180010cea19dc01d804b00b6004400a8009000e004c0074015800200ec33a8024802704a401380f3007d004600080030cee005403a400f807a0512002c0030076000433b80048017000c00086750cee00ec6628cc901ee038c658800d1741000e00a80030016001c03880648017002c03880010cea19dc01d804b00b60144007801100320dcc0248013002e03bc72780ac802f01c400180010cea19dc02d82bb061a050c146815f003e212a009c00100a200ec009807f0cde0dcc01c8019000619d433b804b00b6019c077828d056e0aec030815f18ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27516 : (runProg 6 (evenMask 217) (s27516,get4 s27516 0) p27516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h24 h32 h39 h56 h64 h66 h79 h80 h96 h103 h108 h120 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27516 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4023,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1144 u88 88),Z5588,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2046 56),(R Z7015 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2964⟩,⟨⟨(R Z321 u15 15),Z4801,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1368,Z5976,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7371,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z577,Z4990,Z577,Z577⟩,⟨(R u93 Z1536 93),Z6416,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2467 108),Z7552,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3451⟩,⟨⟨Z971,Z5345,Z971,Z971⟩,⟨(R u108 Z1862 108),Z6758,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2687 49),Z7806,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4435,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z5636,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z7163,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2990⟩,⟨⟨(R u24 Z373 24),Z4847,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1415,Z6080,Z1415,Z1415⟩,⟨(R u109 Z2319 109),(R Z7436 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R Z612 u80 80),Z5046,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1723,Z6537,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z7688,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩,⟨⟨Z999,Z5381,Z999,Z999⟩,⟨Z1945,(R (R Z6792 u64 64) u80 80),Z1945,Z1945⟩,⟨Z2770,(R Z7851 u64 64),Z2770,Z2770⟩,Z3764⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4655,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u93 Z1287 93),(R (R Z5712 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2177 108),Z7239,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u124 Z3029 124)⟩,⟨⟨Z472,Z4905,Z472,Z472⟩,⟨(R u124 Z1454 124),Z6220,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2339 45),(R Z7465 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3318⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z5127 u32 32) u96 96),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z6599 u64 64),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2558 113),Z7735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨Z1025,(R (R Z5443 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1974,(R Z6847 u64 64),Z1974,Z1974⟩,(R u39 Z2807 39),Z3842⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4754,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1342,(R (R Z5746 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u108 Z2225 108),(R Z7286 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R Z533 u15 15),Z4947,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1493 93),(R Z6341 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7514,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3353⟩,⟨⟨(R Z907 u2 2),Z5176,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1845,Z6681,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z7771,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3671⟩,⟨⟨(R u93 Z1077 93),(R (R Z5510 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,Z6909,Z2030,Z2030⟩,(R u56 (R u24 Z2853 24) 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z4145 u32 32) u96 96),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1148,(R (R Z5601 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2067,Z7029,Z2067,Z2067⟩,(R Z2970 u60 60)⟩,⟨⟨Z355,Z4811,Z355,Z355⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z7394 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3158⟩,⟨⟨(R Z587 u44 44),(R (R Z5003 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1568 29),Z6440,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z7560 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z5363 u32 32) u96 96),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1871,Z6770,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7812,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4519 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5654 u32 32) u96 96),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2144,Z7177,Z2144,Z2144⟩,Z2999⟩,⟨⟨Z392,(R (R Z4853 u32 32) u96 96),Z392,Z392⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z6100 u64 64),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2325 109),(R Z7444 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3237⟩,⟨⟨Z682,Z5078,Z682,Z682⟩,⟨Z1749,Z6556,Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z7699,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩,⟨⟨Z1003,Z5398,Z1003,Z1003⟩,⟨Z1951,(R Z6805 u64 64),Z1951,Z1951⟩,Z2780,Z3773⟩⟩,⟨⟨⟨Z185,Z4733,Z185,Z185⟩,⟨Z1319,(R (R Z5719 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2203,Z7251,Z2203,Z2203⟩,(R u124 Z3033 124)⟩,⟨⟨Z497,Z4912,Z497,Z497⟩,⟨(R u29 Z1471 29),Z6272,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3325⟩,⟨⟨Z788,(R (R Z5141 u32 32) u96 96),Z788,Z788⟩,⟨Z1819,Z6613,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z7739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩,⟨⟨Z1035,(R (R Z5457 u32 32) u96 96),Z1035,Z1035⟩,⟨(R u39 Z1983 39),Z6854,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2835 u120 120),Z3848⟩⟩,⟨⟨⟨Z287,Z4761,Z287,Z287⟩,⟨Z1348,Z5773,Z1348,Z1348⟩,⟨Z2241,(R Z7293 u80 80),Z2241,Z2241⟩,(R u124 Z3091 124)⟩,⟨⟨(R u79 Z544 79),Z4959,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,Z6352,Z1500,Z1500⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7523,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3372⟩,⟨⟨Z922,(R (R Z5316 u32 32) u96 96),Z922,Z922⟩,⟨(R u108 Z1849 108),(R Z6697 u64 64),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2617 113),(R Z7775 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨(R u24 Z1098 24),(R (R Z5535 u32 32) u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u39 Z2034 39),(R Z6944 u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u49 Z2895 49),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4319,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1186,(R (R Z5607 u32 32) u96 96),Z1186,Z1186⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7080 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z2976 124)⟩,⟨⟨Z360,Z4819,Z360,Z360⟩,⟨Z1406,Z6008,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R Z7405 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3183⟩,⟨⟨(R Z591 u44 44),(R (R Z5010 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6497,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2511 113),Z7600,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨Z991,(R (R Z5368 u32 32) u96 96),Z991,Z991⟩,⟨(R u109 Z1905 109),(R Z6780 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2736 56),(R Z7817 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3741⟩⟩,⟨⟨⟨Z158,(R (R Z4531 u32 32) u96 96),Z158,Z158⟩,⟨(R u24 Z1213 24),(R (R Z5661 u32 32) u96 96),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2157 u44 44),(R Z7196 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3016⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4859,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z6176 u80 80),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 Z2331 45),(R (R Z7452 u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨Z696,(R (R Z5091 u32 32) u96 96),Z696,Z696⟩,⟨(R Z1759 u97 97),Z6569,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2550 113),Z7707,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3570⟩,⟨⟨(R u24 Z1007 24),(R (R Z5420 u32 32) u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1961,Z6829,Z1961,Z1961⟩,(R Z2784 u120 120),Z3797⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5732 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2211 u44 44),Z7263,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3045⟩,⟨⟨(R u66 Z502 66),Z4937,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u29 Z1483 29),(R Z6300 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R (R Z7485 u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3331⟩,⟨⟨(R (R Z798 u15 15) u32 32),(R (R Z5147 u32 32) u96 96),(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,⟨Z1825,(R Z6628 u64 64),Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R Z7747 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩,⟨⟨Z1039,(R (R Z5463 u32 32) u96 96),Z1039,Z1039⟩,⟨(R u39 Z1994 39),(R Z6862 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R Z2839 u103 103),Z3854⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4786,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1355,Z5805,Z1355,Z1355⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z7299 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z565,(R (R Z4968 u32 32) u96 96),Z565,Z565⟩,⟨(R u29 Z1508 29),Z6369,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z7534,Z2435,Z2435⟩,Z3385⟩,⟨⟨(R u66 Z929 66),Z5325,(R u66 Z929 66),(R u66 Z929 66)⟩,⟨(R u108 Z1853 108),(R Z6712 u64 64),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2647 56),Z7785,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3686⟩,⟨⟨Z1128,(R (R Z5541 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6951,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u113 Z2933 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z4379 u32 32) u96 96),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1195 u88 88),Z5618,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2082 u120 120),Z7140,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u24 Z369 24),Z4836,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1410,(R Z6028 u64 64),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R Z7415 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3206⟩,⟨⟨(R u108 Z600 108),Z5023,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6524,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z7622 u64 64),Z2522,Z2522⟩,Z3495⟩,⟨⟨(R u24 Z995 24),Z5375,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1936,(R Z6785 u80 80),Z1936,Z1936⟩,⟨(R u56 Z2750 56),Z7844,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4551 u32 32) u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R u24 Z1222 24) u32 32),Z5691,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u108 Z2165 108),Z7207,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3021 u60 60)⟩,⟨⟨Z465,Z4875,Z465,Z465⟩,⟨Z1447,Z6200,Z1447,Z1447⟩,⟨(R u45 Z2335 45),(R (R Z7460 u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3293⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5116 u32 32) u96 96),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u39 Z1783 39),Z6584,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),(R Z7722 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3582⟩,⟨⟨Z1018,Z5433,Z1018,Z1018⟩,⟨Z1966,Z6834,Z1966,Z1966⟩,(R u56 Z2792 56),Z3826⟩⟩,⟨⟨⟨Z262,Z4749,Z262,Z262⟩,⟨Z1335,(R (R Z5738 u32 32) u96 96),Z1335,Z1335⟩,⟨(R u108 Z2219 108),Z7269,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z508 u73 73),Z4942,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u93 Z1488 93),(R Z6313 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z7490,Z2382,Z2382⟩,Z3339⟩,⟨⟨Z883,Z5159,Z883,Z883⟩,⟨Z1834,Z6668,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z7761,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3647⟩,⟨⟨(R u29 Z1044 29),Z5493,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1999 39),Z6876,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u56 Z2846 56),Z3866⟩⟩,⟨⟨⟨Z300,Z4792,Z300,Z300⟩,⟨Z1359,(R Z5894 u80 80),Z1359,Z1359⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7312,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u124 Z3100 124)⟩,⟨⟨Z570,Z4982,Z570,Z570⟩,⟨(R u93 Z1532 93),Z6392,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2459 u64 64),Z7542,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3432⟩,⟨⟨Z959,Z5340,Z959,Z959⟩,⟨Z1857,(R Z6749 u80 80),Z1857,Z1857⟩,⟨(R u124 Z2668 124),(R Z7790 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3712⟩,⟨⟨Z1140,Z5553,Z1140,Z1140⟩,⟨(R u56 Z2042 56),Z7001,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2946,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4031,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1145 u88 88),Z5591,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2047 56),Z7022,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2965⟩,⟨⟨(R u79 Z334 79),(R (R Z4802 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5980,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7376 u64 64),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z579,(R (R Z4991 u32 32) u96 96),Z579,Z579⟩,⟨(R Z1552 u96 96),Z6428,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u108 Z2472 108),(R Z7556 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3452⟩,⟨⟨Z980,(R (R Z5352 u32 32) u96 96),Z980,Z980⟩,⟨Z1863,(R Z6763 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z7807 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z5637,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z7165,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2991⟩,⟨⟨Z380,(R (R Z4849 u32 32) u96 96),Z380,Z380⟩,⟨Z1416,Z6084,Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z7438 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5073,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1735 u2 2),Z6540,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2527 49),Z7689,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3503⟩,⟨⟨(R u24 Z1000 24),Z5383,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1946,Z6797,Z1946,Z1946⟩,Z2777,Z3765⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4667,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u93 Z1293 93),(R (R Z5715 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2178 108),Z7240,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 Z3030 124)⟩,⟨⟨Z475,Z4906,Z475,Z475⟩,⟨(R u124 Z1455 124),Z6224,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2356 109),(R Z7466 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5129,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6600 u64 64),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2574,Z7736,Z2574,Z2574⟩,Z3595⟩,⟨⟨Z1029,Z5447,Z1029,Z1029⟩,⟨Z1975,Z6848,Z1975,Z1975⟩,Z2828,Z3843⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4755,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1343,(R (R Z5752 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2231,(R Z7289 u64 64),Z2231,Z2231⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R Z534 u15 15),Z4954,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1495 93),(R Z6343 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z7516,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3355⟩,⟨⟨(R Z908 u2 2),Z5177,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u108 Z1846 108),Z6683,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),Z7772,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩,⟨⟨(R u93 Z1083 93),(R (R Z5521 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2031 39),(R Z6917 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u56 (R u24 Z2856 24) 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z4147 u32 32) u96 96),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u24 Z1154 24),(R (R Z5602 u32 32) u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2069,(R Z7030 u64 64),Z2069,Z2069⟩,Z2971⟩,⟨⟨(R u24 Z356 24),Z4812,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1391,Z5993,Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R Z7398 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z588 u44 44),(R (R Z5005 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1590 93),Z6444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z7582,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z5364 u32 32) u96 96),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6771,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z7813,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4525 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1207 24),(R (R Z5656 u32 32) u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2145,(R Z7187 u64 64),Z2145,Z2145⟩,Z3011⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4854 u32 32) u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1436 u32 32) u60 60),Z6148,(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7445 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3242⟩,⟨⟨Z693,Z5079,Z693,Z693⟩,⟨(R u66 Z1751 66),Z6560,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u49 Z2531 49),Z7703,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3546⟩,⟨⟨Z1004,Z5401,Z1004,Z1004⟩,⟨Z1953,Z6807,Z1953,Z1953⟩,(R Z2781 u120 120),Z3774⟩⟩,⟨⟨⟨Z186,Z4735,Z186,Z186⟩,⟨Z1321,(R (R Z5720 u32 32) u96 96),Z1321,Z1321⟩,⟨Z2206,Z7257,Z2206,Z2206⟩,(R u124 Z3034 124)⟩,⟨⟨Z498,Z4915,Z498,Z498⟩,⟨(R u29 Z1472 29),Z6280,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R Z7481 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩,⟨⟨Z790,(R (R Z5142 u32 32) u96 96),Z790,Z790⟩,⟨Z1821,Z6615,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z7740 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩,⟨⟨(R Z1036 u88 88),(R (R Z5458 u32 32) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1984 39),(R Z6855 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R Z2836 u103 103) u120 120),Z3849⟩⟩,⟨⟨⟨Z288,Z4766,Z288,Z288⟩,⟨Z1351,Z5796,Z1351,Z1351⟩,⟨(R u108 Z2270 108),(R Z7296 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u79 Z545 79),Z4960,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1505 29),Z6360,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z7526,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3375⟩,⟨⟨(R u66 Z923 66),Z5317,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1850,(R Z6700 u64 64),Z1850,Z1850⟩,⟨Z2628,Z7782,Z2628,Z2628⟩,Z3680⟩,⟨⟨(R u24 Z1107 24),(R (R Z5536 u32 32) u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z2035 39),(R (R Z6945 u64 64) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u113 Z2921 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z4327 u32 32) u96 96),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1190,Z5610,Z1190,Z1190⟩,⟨(R (R Z2079 u103 103) u120 120),Z7087,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z2979⟩,⟨⟨(R u24 Z361 24),(R (R Z4827 u32 32) u96 96),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1407,Z6012,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z7409 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3195⟩,⟨⟨Z594,(R (R Z5011 u32 32) u96 96),Z594,Z594⟩,⟨(R u93 Z1594 93),Z6500,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z7608,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨Z992,(R (R Z5371 u32 32) u96 96),Z992,Z992⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z6782 u80 80),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u56 Z2745 56),Z7835,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3756⟩⟩,⟨⟨⟨Z159,(R (R Z4535 u32 32) u96 96),Z159,Z159⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5662 u32 32) u96 96),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2158 u44 44),(R Z7200 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3018⟩,⟨⟨(R u1 Z408 1),Z4867,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1441,Z6180,Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R Z7453 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5095,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z7709,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩,⟨⟨(R u24 Z1008 24),Z5422,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1962,Z6830,Z1962,Z1962⟩,Z2785,Z3799⟩⟩,⟨⟨⟨Z247,(R (R Z4740 u32 32) u96 96),Z247,Z247⟩,⟨Z1328,(R (R Z5733 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2212 u44 44),(R Z7264 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3051⟩,⟨⟨(R u66 Z503 66),Z4939,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u93 Z1484 93),(R Z6308 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z7486 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5150,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z6656,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z7754,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3641⟩,⟨⟨(R Z1040 u88 88),Z5475,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z1995 39),Z6869,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u56 Z2841 56),Z3856⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4787,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1356,Z5809,Z1356,Z1356⟩,⟨(R u108 Z2275 108),(R Z7301 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z566,Z4972,Z566,Z566⟩,⟨(R u29 Z1509 29),Z6371,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7535,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3401⟩,⟨⟨(R Z931 u81 81),Z5328,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1854,(R Z6716 u80 80),Z1854,Z1854⟩,⟨(R Z2652 u60 60),(R Z7786 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3707⟩,⟨⟨Z1131,Z5542,Z1131,Z1131⟩,⟨(R u39 Z2039 39),Z6984,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u113 Z2934 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4403,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1196 u88 88),Z5619,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z7148,Z2083,Z2083⟩,(R u124 Z2986 124)⟩,⟨⟨(R u24 Z370 24),Z4837,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1411,Z6037,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z7417 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3207⟩,⟨⟨(R u108 Z601 108),Z5027,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6532 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z7623,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩,⟨⟨(R u24 Z996 24),Z5376,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1937,(R Z6787 u80 80),Z1937,Z1937⟩,⟨Z2754,(R Z7845 u64 64),Z2754,Z2754⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4595,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1254,(R (R Z5708 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u108 Z2166 108),Z7211,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z466,Z4887,Z466,Z466⟩,⟨(R u124 Z1448 124),Z6204,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2336 45),(R Z7462 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z722 u77 77),Z5117,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1789,Z6588,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z7725,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩,⟨⟨Z1019,Z5434,Z1019,Z1019⟩,⟨Z1967,(R Z6838 u64 64),Z1967,Z1967⟩,(R u56 (R u39 Z2795 39) 56),Z3827⟩⟩,⟨⟨⟨Z263,Z4750,Z263,Z263⟩,⟨Z1336,(R (R Z5741 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u108 Z2220 108),(R Z7271 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3083 124)⟩,⟨⟨Z512,Z4943,Z512,Z512⟩,⟨(R u93 Z1489 93),(R Z6328 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z7493,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3341⟩,⟨⟨Z894,Z5163,Z894,Z894⟩,⟨Z1837,(R Z6672 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7762 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3649⟩,⟨⟨(R u29 Z1062 29),Z5497,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R u39 Z2001 39),(R Z6877 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u56 (R u24 Z2847 24) 56),Z3868⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4797,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1360,Z5942,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7354,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3105⟩,⟨⟨Z571,Z4984,Z571,Z571⟩,⟨(R u93 Z1533 93),(R Z6400 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z7543,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3433⟩,⟨⟨Z960,(R (R Z5341 u32 32) u96 96),Z960,Z960⟩,⟨(R u108 Z1858 108),Z6753,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 Z2669 124),(R Z7793 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3715⟩,⟨⟨Z1141,Z5575,Z1141,Z1141⟩,⟨Z2043,Z7004,Z2043,Z2043⟩,Z2952,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4077 u32 32) u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1146,(R (R Z5598 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2048,(R Z7026 u64 64),Z2048,Z2048⟩,Z2966⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4804,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨Z1370,Z5988,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7383,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z582,Z4996,Z582,Z582⟩,⟨(R u29 Z1564 29),Z6432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2478 108),Z7557,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3454⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5353,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u108 Z1864 108),(R Z6764 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),Z7810,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4471 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1202 24),Z5652,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7166 u64 64),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2992⟩,⟨⟨Z383,(R (R Z4850 u32 32) u96 96),Z383,Z383⟩,⟨Z1421,Z6088,Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R Z7442 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5075,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1736 u2 2),Z6548,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2528 49),Z7691,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨(R u24 Z1001 24),Z5388,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1948,Z6798,Z1948,Z1948⟩,Z2778,Z3767⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4703,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z5716 u32 32) u96 96),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2187,Z7248,Z2187,Z2187⟩,(R u124 Z3031 124)⟩,⟨⟨Z478,(R (R Z4910 u32 32) u96 96),Z478,Z478⟩,⟨(R u124 Z1459 124),(R Z6231 u64 64),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2357 109),(R (R Z7467 u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3320⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z5138 u32 32) u96 96),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6608,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2575,Z7737,Z2575,Z2575⟩,Z3596⟩,⟨⟨Z1030,(R (R Z5454 u32 32) u96 96),Z1030,Z1030⟩,⟨Z1976,Z6851,Z1976,Z1976⟩,Z2831,Z3845⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4756,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1344,Z5755,Z1344,Z1344⟩,⟨Z2233,Z7290,Z2233,Z2233⟩,(R u124 Z3089 124)⟩,⟨⟨Z536,(R (R Z4955 u32 32) u96 96),Z536,Z536⟩,⟨(R u93 Z1497 93),(R Z6344 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7517,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3357⟩,⟨⟨Z920,Z5182,Z920,Z920⟩,⟨Z1847,(R Z6688 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z7773,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3674⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z5532 u32 32) u96 96),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u39 Z2032 39),(R Z6935 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u56 (R u24 Z2859 24) 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4171,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u24 Z1155 24),(R (R Z5603 u32 32) u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2071,(R Z7033 u64 64),Z2071,Z2071⟩,(R u124 Z2973 124)⟩,⟨⟨Z358,(R (R Z4815 u32 32) u96 96),Z358,Z358⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z7400 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z589 u44 44),(R (R Z5006 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6448 u64 64),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2507 113),(R Z7587 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3471⟩,⟨⟨Z989,(R (R Z5366 u32 32) u96 96),Z989,Z989⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6778 u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,(R Z7814 u64 64),Z2731,Z2731⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4527 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5657 u32 32) u96 96),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2146,(R Z7191 u80 80),Z2146,Z2146⟩,Z3012⟩,⟨⟨(R Z401 u80 80),(R (R Z4857 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1437 u60 60),(R Z6168 u64 64),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2329,(R Z7447 u80 80),Z2329,Z2329⟩,Z3258⟩,⟨⟨Z694,Z5081,Z694,Z694⟩,⟨Z1755,Z6564,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z7704 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩,⟨⟨Z1005,Z5403,Z1005,Z1005⟩,⟨Z1954,Z6812,Z1954,Z1954⟩,(R Z2782 u120 120),Z3793⟩⟩,⟨⟨⟨Z187,Z4736,Z187,Z187⟩,⟨Z1322,(R (R Z5723 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2209,Z7259,Z2209,Z2209⟩,(R u124 Z3035 124)⟩,⟨⟨(R u66 Z499 66),Z4916,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u29 Z1473 29),(R Z6292 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R (R Z7482 u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3327⟩,⟨⟨Z792,(R (R Z5143 u32 32) u96 96),Z792,Z792⟩,⟨Z1822,Z6616,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z7742,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨(R Z1037 u88 88),(R (R Z5459 u32 32) u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1989 39),Z6857,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R Z2837 u103 103) u120 120),Z3850⟩⟩,⟨⟨⟨Z289,Z4767,Z289,Z289⟩,⟨Z1353,Z5800,Z1353,Z1353⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7297 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u79 Z557 79),Z4964,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1506 29),Z6364,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7531,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3376⟩,⟨⟨(R u66 Z926 66),Z5318,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1851,Z6704,Z1851,Z1851⟩,⟨(R u56 Z2634 56),Z7783,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3682⟩,⟨⟨(R u24 Z1108 24),(R (R Z5537 u32 32) u96 96),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6948,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u113 Z2927 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4343,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1193,Z5615,Z1193,Z1193⟩,⟨(R (R Z2080 u103 103) u120 120),Z7099,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u24 Z365 24),Z4829,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1408,Z6016,Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R (R Z7410 u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3198⟩,⟨⟨(R u108 Z595 108),Z5014,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6512,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2515 113),(R Z7611 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩,⟨⟨Z993,(R (R Z5372 u32 32) u96 96),Z993,Z993⟩,⟨Z1924,(R Z6783 u80 80),Z1924,Z1924⟩,⟨(R u56 Z2748 56),(R Z7836 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3758⟩⟩,⟨⟨⟨Z161,(R (R Z4545 u32 32) u96 96),Z161,Z161⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5673,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z2159 u44 44),(R (R Z7201 u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3019⟩,⟨⟨Z429,Z4869,Z429,Z429⟩,⟨Z1442,Z6184,Z1442,Z1442⟩,⟨(R u45 Z2333 45),(R Z7455 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5104 u32 32) u96 96),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u39 Z1770 39),Z6577,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),(R Z7711 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩,⟨⟨Z1009,Z5430,Z1009,Z1009⟩,⟨Z1963,Z6831,Z1963,Z1963⟩,(R Z2786 u120 120),Z3800⟩⟩,⟨⟨⟨Z249,Z4742,Z249,Z249⟩,⟨Z1329,(R (R Z5736 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2215,Z7266,Z2215,Z2215⟩,(R u124 Z3079 124)⟩,⟨⟨Z504,Z4940,Z504,Z504⟩,⟨(R u93 Z1485 93),(R Z6309 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R (R Z7487 u64 64) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5156,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z6660,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R Z7758 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩,⟨⟨(R Z1041 u88 88),Z5476,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z1996 39),(R Z6873 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u56 Z2843 56),Z3857⟩⟩,⟨⟨⟨Z293,(R (R Z4788 u32 32) u96 96),Z293,Z293⟩,⟨Z1357,Z5852,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7304 u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z567,(R (R Z4980 u32 32) u96 96),Z567,Z567⟩,⟨(R u29 Z1510 29),Z6380,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u44 44),Z7540,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3422⟩,⟨⟨Z936,(R (R Z5329 u32 32) u96 96),Z936,Z936⟩,⟨(R u108 Z1855 108),Z6720,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2662 124),Z7787,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3708⟩,⟨⟨Z1138,Z5550,Z1138,Z1138⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6987,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R u113 Z2939 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4425 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z5632,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z7158,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2987 124)⟩,⟨⟨Z371,(R (R Z4838 u32 32) u96 96),Z371,Z371⟩,⟨Z1412,Z6040,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z7421 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3208⟩,⟨⟨(R u108 Z606 108),Z5028,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z7625,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨Z997,Z5377,Z997,Z997⟩,⟨Z1942,(R Z6788 u80 80),Z1942,Z1942⟩,⟨Z2768,Z7846,Z2768,Z2768⟩,Z3762⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4603,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R u29 Z1255 29),(R (R Z5710 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2174 108),Z7224,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u124 Z3026 124)⟩,⟨⟨Z469,Z4888,Z469,Z469⟩,⟨(R u124 Z1449 124),Z6212,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2337 45),(R Z7463 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z768 79),Z5118,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6596,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2556 113),(R Z7729 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3587⟩,⟨⟨Z1023,Z5436,Z1023,Z1023⟩,⟨Z1972,Z6840,Z1972,Z1972⟩,(R u56 Z2796 56),Z3829⟩⟩,⟨⟨⟨Z267,Z4752,Z267,Z267⟩,⟨Z1337,(R (R Z5742 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u108 Z2223 108),Z7278,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z522,Z4945,Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z6335 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7495,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3351⟩,⟨⟨(R Z904 u2 2),Z5164,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1840 u44 44),Z6676,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2605 113),(R Z7765 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3651⟩,⟨⟨Z1065,Z5501,Z1065,Z1065⟩,⟨(R u39 Z2002 39),(R Z6880 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u56 (R u24 Z2850 24) 56),Z3873⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4798,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1364,Z5964,Z1364,Z1364⟩,⟨(R u108 Z2283 108),Z7362,(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z573,Z4985,Z573,Z573⟩,⟨(R u93 Z1534 93),Z6408,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7544,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3434⟩,⟨⟨Z967,Z5342,Z967,Z967⟩,⟨(R u108 Z1859 108),Z6755,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 Z2674 124),Z7803,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3716⟩,⟨⟨(R Z1142 u88 88),Z5580,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2044 56),Z7010,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2953,(R (R Z4007 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4079 u32 32) u96 96),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1147 u88 88),(R (R Z5599 u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2050 56),Z7027,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R Z2968 u60 60)⟩,⟨⟨Z353,Z4806,Z353,Z353⟩,⟨Z1380,Z5989,Z1380,Z1380⟩,⟨(R u108 Z2290 108),Z7390,(R u108 Z2290 108),(R u108 Z2290 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z586,(R (R Z5002 u32 32) u96 96),Z586,Z586⟩,⟨(R u29 Z1566 29),Z6436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2485 u80 80),Z7559,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3455⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5354,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1867,Z6768,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z7811 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4515 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1204 24),(R (R Z5653 u32 32) u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2136,(R Z7173 u80 80),Z2136,Z2136⟩,Z2997⟩,⟨⟨Z386,(R (R Z4852 u32 32) u96 96),Z386,Z386⟩,⟨Z1427,Z6092,Z1427,Z1427⟩,⟨(R u109 Z2323 109),(R (R Z7443 u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z671,(R (R Z5077 u32 32) u96 96),Z671,Z671⟩,⟨(R Z1737 u2 2),Z6552,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u49 Z2529 49),Z7697,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨(R u24 Z1002 24),Z5389,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1949,Z6801,Z1949,Z1949⟩,Z2779,Z3769⟩⟩,⟨⟨⟨Z184,Z4707,Z184,Z184⟩,⟨Z1307,(R (R Z5718 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2189,Z7249,Z2189,Z2189⟩,(R u124 Z3032 124)⟩,⟨⟨(R u66 Z496 66),Z4911,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R Z1460 u96 96),(R Z6232 u64 64),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2358 109),(R Z7477 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3321⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5139 u32 32) u96 96),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1818,Z6612,Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z7738,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩,⟨⟨Z1031,(R (R Z5455 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u39 Z1978 39),Z6853,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R Z2834 u103 103) u120 120),Z3847⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z4757 u32 32) u96 96),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1345,Z5760,Z1345,Z1345⟩,⟨Z2235,(R Z7291 u64 64),Z2235,Z2235⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R Z537 u15 15),Z4957,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6348 u64 64) u80 80),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2411 109),(R Z7521 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3359⟩,⟨⟨(R u66 Z921 66),Z5314,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1848,Z6696,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z7774,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨Z1095,(R (R Z5533 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6938 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R (R u56 Z2861 56) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4277,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u24 Z1158 24),(R (R Z5606 u32 32) u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2074,Z7039,Z2074,Z2074⟩,(R u124 Z2975 124)⟩,⟨⟨(R u24 Z359 24),Z4816,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1402,Z6000,Z1402,Z1402⟩,⟨(R u45 Z2301 45),(R Z7403 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z590 u44 44),(R (R Z5007 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1592 93),Z6496,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z7592,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3472⟩,⟨⟨(R u24 Z990 24),(R (R Z5367 u32 32) u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6779 u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,(R Z7816 u64 64),Z2734,Z2734⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4529 u32 32) u96 96),Z141,Z141⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5658 u32 32) u96 96),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2156,(R Z7194 u80 80),Z2156,Z2156⟩,Z3015⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4858 u32 32) u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z6173 u80 80),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u45 Z2330 45),(R Z7451 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3259⟩,⟨⟨Z695,Z5086,Z695,Z695⟩,⟨(R u66 Z1756 66),(R Z6568 u64 64),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2549 113),Z7706,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨(R u24 Z1006 24),Z5419,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1956,(R Z6817 u64 64),Z1956,Z1956⟩,(R Z2783 u120 120),Z3794⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4738,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1323,(R (R Z5724 u32 32) u96 96),Z1323,Z1323⟩,⟨(R Z2210 u44 44),Z7260,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3044⟩,⟨⟨Z501,Z4920,Z501,Z501⟩,⟨(R u29 Z1475 29),(R Z6296 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R Z7484 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3328⟩,⟨⟨Z795,(R (R Z5146 u32 32) u96 96),Z795,Z795⟩,⟨Z1824,Z6620,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z7743,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨(R Z1038 u88 88),(R (R Z5462 u32 32) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1990 39),Z6858,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R Z2838 u103 103) u120 120),Z3852⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4784,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1354,Z5801,Z1354,Z1354⟩,⟨(R u108 Z2272 108),(R Z7298 u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4965,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u29 Z1507 29),Z6368,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7533,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3382⟩,⟨⟨Z927,Z5320,Z927,Z927⟩,⟨(R u108 Z1852 108),(R Z6708 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2640 56),Z7784,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3684⟩,⟨⟨(R u24 Z1111 24),(R (R Z5540 u32 32) u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z2037 39),Z6950,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u113 Z2928 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4351,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1194,Z5616,Z1194,Z1194⟩,⟨(R (R Z2081 u103 103) u120 120),Z7132,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u24 Z367 24),Z4831,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1409,Z6024,Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z7412 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3205⟩,⟨⟨Z599,Z5022,Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6520,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7618,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3493⟩,⟨⟨(R u24 Z994 24),Z5373,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1931,(R Z6784 u80 80),Z1931,Z1931⟩,⟨(R u56 Z2749 56),(R Z7839 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3759⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z4547 u32 32) u96 96),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5678,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u108 Z2164 108),Z7206,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3020 u60 60)⟩,⟨⟨Z459,Z4874,Z459,Z459⟩,⟨(R u124 Z1443 124),Z6192,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2334 45),(R Z7459 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5108,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u39 Z1782 39),Z6580,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2553 113),Z7718,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3581⟩,⟨⟨Z1017,(R (R Z5432 u32 32) u96 96),Z1017,Z1017⟩,⟨Z1964,Z6833,Z1964,Z1964⟩,Z2787,Z3823⟩⟩,⟨⟨⟨Z261,Z4744,Z261,Z261⟩,⟨Z1330,(R (R Z5737 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u108 Z2217 108),Z7268,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u66 Z505 66),(R (R Z4941 u32 32) u96 96),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u93 Z1486 93),(R Z6312 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2381,(R (R Z7488 u64 64) u80 80),Z2381,Z2381⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5158,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,Z6664,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z7759,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩,⟨⟨Z1042,Z5492,Z1042,Z1042⟩,⟨(R u39 Z1998 39),Z6874,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u56 (R u24 Z2844 24) 56),Z3861⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4789,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1358,Z5886,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7305 u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z568,Z4981,Z568,Z568⟩,⟨(R u93 Z1531 93),Z6388,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z7541,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3427⟩,⟨⟨Z957,Z5330,Z957,Z957⟩,⟨Z1856,Z6723,Z1856,Z1856⟩,⟨(R u124 Z2663 124),Z7789,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3710⟩,⟨⟨Z1139,Z5552,Z1139,Z1139⟩,⟨Z2041,Z6996,Z2041,Z2041⟩,Z2942,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z4427 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),Z5633,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R Z7162 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u24 Z372 24),Z4842,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1413,Z6068,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨(R u108 Z611 108),Z5037,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z7629 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨Z998,Z5380,Z998,Z998⟩,⟨Z1943,(R Z6791 u80 80),Z1943,Z1943⟩,⟨Z2769,(R Z7848 u64 64),Z2769,Z2769⟩,Z3763⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4615,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u93 Z1281 93),(R (R Z5711 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2175 108),Z7238,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z471,Z4896,Z471,Z471⟩,⟨Z1453,Z6216,Z1453,Z1453⟩,⟨(R u45 Z2338 45),(R Z7464 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5122,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z6597 u64 64),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2557 113),Z7733,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨Z1024,Z5442,Z1024,Z1024⟩,⟨Z1973,Z6843,Z1973,Z1973⟩,(R u56 (R u39 Z2797 39) 56),Z3830⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4753,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1341,(R (R Z5745 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u108 Z2224 108),Z7285,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3085 124)⟩,⟨⟨Z532,Z4946,Z532,Z532⟩,⟨(R u93 Z1492 93),(R Z6336 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),(R Z7500 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩,⟨⟨(R Z906 u2 2),Z5173,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R Z1843 u44 44),Z6680,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2612 113),Z7770,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩,⟨⟨(R u93 Z1070 93),Z5508,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2003 39),(R Z6902 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u56 Z2852 56),Z3874⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4800,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1367,Z5968,Z1367,Z1367⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7365,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z576,Z4986,Z576,Z576⟩,⟨(R u93 Z1535 93),Z6412,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2466 108),(R Z7545 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3439⟩,⟨⟨Z969,Z5343,Z969,Z969⟩,⟨(R u108 Z1861 108),Z6756,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),Z7805,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3718⟩,⟨⟨(R Z1143 u88 88),(R (R Z5587 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2045,Z7011,Z2045,Z2045⟩,Z2956,Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27516 ok27516)
