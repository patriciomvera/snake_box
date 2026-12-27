import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s22165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426211) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 8855337967672552390696) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 130856380121176) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129722695761)) (node (node (lf 110510650499205) (lf 1144009971319988270) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633258023) (lf 16845553686) (lf 65424633258023) (lf 65424633258023)) (lf 118211661586583) (lf 1693418338862825528)) (node (node (lf 10035389073414974177288) (lf 7084306408210998558736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389107757) (lf 140754334580840) (lf 8389107757) (lf 8389107757)) (lf 1990885) (lf 3293449)) (node (node (lf 29140078370853) (lf 112162266251316) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430052551) (lf 17181032462) (lf 14430052551) (lf 14430052551)) (lf 132506789388457) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 16107044931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 7379562419573154644020) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 8707746009480191049784) (lf 53331750395921) (lf 53331750395921)) (lf 16577880275)) (node (node (lf 24740957921293) (lf 1008906383028650038) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653868811560468630) (lf 140754334040102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123159866687688) (lf 141304224653533)) (node (node (lf 29139004465157) (lf 9298239956233342550032) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228309039) (lf 107761266884616) (lf 4228309039) (lf 4228309039)) (lf 7047258181) (lf 3359023)) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 127554355527716) (lf 57730333745223) (lf 57730333745223)) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 13221601413) (lf 900827138327379996) (lf 13221601413) (lf 13221601413)) (node (lf 12148170899) (lf 8855446073854818779212) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 972886377069412422) (lf 14564352149) (lf 14564352149)) (lf 1135041812513980596)) (node (node (lf 112710479093893) (lf 918844288233209928) (lf 112710479093893) (lf 112710479093893)) (node (lf 105565532897460) (lf 138001057972280) (lf 105565532897460) (lf 105565532897460)) (lf 6510321741) (lf 1153061709118619838)) (node (node (lf 237595) (lf 100066832859176) (lf 237595) (lf 237595)) (node (lf 141300197728441) (lf 7969885227341442498568) (lf 141300197728441) (lf 141300197728441)) (lf 1892455) (lf 3547567)) (node (node (lf 57728185999399) (lf 131955757547606) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 9002839861568947552294) (lf 110514274869385) (lf 110514274869385)) (lf 132507057627309) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 819749701120606252) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 1130538755527983112) (lf 101716973625493) (lf 101716973625493)) (lf 1098999269451923604) (lf 1144050111280365750)) (node (node (lf 11745239183) (lf 94567664025616) (lf 11745239183) (lf 11745239183)) (node (lf 1564851) (lf 1130531063107223622) (lf 1564851) (lf 1564851)) (lf 6510338135) (lf 9482770506746634698944)) (node (node (lf 1228942) (lf 131952938975276) (lf 1228942) (lf 1228942)) (node (lf 11953832472922519257092) (lf 9395896332) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040911015) (lf 3244369)) (node (node (lf 1044936279962468516) (lf 7527136358968959959068) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663115) (lf 13153992772) (lf 1663115) (lf 1663115)) (lf 140203907735787) (lf 1135014318145765392)))) (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 9371864816135868874792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097415308) (lf 134155988795496) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1657386792527921232)) (node (node (lf 900799099506311300) (lf 918833290969448500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855638) (lf 16845668388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 972895731106496662) (lf 1024123)) (node (node (lf 9731948684) (lf 6641602564839673528336) (lf 9731948684) (lf 9731948684)) (node (lf 12953559197) (lf 1130538762373087342) (lf 12953559197) (lf 12953559197)) (lf 1990887) (lf 3490077)) (node (node (lf 88255274414894044026257412) (lf 138550545711156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 8560262105793049591822) (lf 118210990497927) (lf 118210990497927)) (lf 1049465172316979368) (lf 3211625))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 9371846809433940754486) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 1098979471933440056) (lf 62127843385361) (lf 62127843385361)) (lf 2007157)) (node (node (lf 86321394720907) (lf 918839882200670272) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655861) (lf 2056272) (lf 3825655861) (lf 3825655861)) (lf 778315) (lf 9445872513899808129212)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575599) (lf 127552476479496) (lf 12953575599) (lf 12953575599)) (lf 7852564549) (lf 3359031)) (node (node (lf 88859811120682653817520134) (lf 139650862661696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8560262117887677497380) (lf 57729796874309) (lf 57729796874309)) (lf 110016824881924623630630988) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 1135014318951071772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638579237) (lf 1130484879457419272) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482329) (lf 140750776565830) (lf 16443482329) (lf 16443482329)) (lf 8523800679)) (node (node (lf 7526974222789667537028) (lf 1144024267454660680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516157) (lf 1130538758749208632) (lf 516157) (lf 516157)) (lf 6241755165) (lf 141304359002337)) (node (node (lf 1946329101) (lf 123156577386536) (lf 1946329101) (lf 1946329101)) (node (lf 140750441922748) (lf 972852292208951304) (lf 140750441922748) (lf 140750441922748)) (lf 7047274535) (lf 3293509)) (node (node (lf 57727112224777) (lf 138553498501216) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 9076770953051996094502) (lf 128107668906181) (lf 128107668906181)) (lf 9298240007368016167116) (lf 774708755769425936))) (node (node (node (lf 13355901063) (lf 1008900885470511148) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 16845471756) (lf 134702322458773) (lf 134702322458773)) (lf 48934106488855) (lf 9372058511608756486326)) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 138004279394384) (lf 2056371) (lf 2056371)) (lf 6510288977) (lf 3187075)) (node (node (lf 4362313745) (lf 100067235512366) (lf 4362313745) (lf 4362313745)) (node (lf 13758963909) (lf 130851279847436) (lf 13758963909) (lf 13758963909)) (lf 9076870068535266164902) (lf 3490135)) (node (node (lf 1044936279962452104) (lf 9371810766343270563868) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 118760544075846) (lf 59928820162573) (lf 59928820162573)) (lf 17114734831) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 8855446056262632734764) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 135255768875116) (lf 16040648847) (lf 16040648847)) (lf 141303419347177)) (node (node (lf 900812294115631236) (lf 1080962877555081268) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101717107859607) (lf 1130504672680280102) (lf 101717107859607) (lf 101717107859607)) (lf 53332287348809) (lf 2056435)) (node (node (lf 10134659219) (lf 7527055287578597376016) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 6124994647185017716744) (lf 16980091061) (lf 16980091061)) (lf 1925315) (lf 3309861)) (node (node (lf 125906229469349) (lf 112162400469046) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1153051256911921172) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 3408241))) (node (node (node (lf 4630683653) (lf 756694358065217564) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 9371954895824997842998) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 891820483728162884) (lf 1761491) (lf 1761491)) (lf 8389566517)) (node (node (lf 112710479093899) (lf 1008913531800387648) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737953542185) (lf 16846258284) (lf 35737953542185) (lf 35737953542185)) (lf 1810643) (lf 14093884496544902529086)) (node (node (lf 810733704834072708) (lf 112160655638556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114325175) (lf 828737103596027912) (lf 17114325175) (lf 17114325175)) (lf 15638241477) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 138551887888456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 127554489745446) (lf 57729259970569) (lf 57729259970569)) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 4764852231) (lf 900827139132686376) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 1130504670667014152) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449493) (lf 1098997064119550032) (lf 16443449493) (lf 16443449493)) (lf 69826975260727)) (node (node (lf 7527046286980976582788) (lf 1144031961552699459) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 516139) (lf 972885277557686299) (lf 516139) (lf 516139)) (lf 16980386013) (lf 141304358772929)) (node (node (lf 121508719730829) (lf 95669054717996) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 140746615816200) (lf 581699) (lf 581699)) (lf 7986798631) (lf 3293511)) (node (node (lf 128104447402149) (lf 139654889193596) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258756) (lf 118759604551736) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9298226494919463764140) (lf 900809545336029200))) (node (node (node (lf 9740205138888510980100) (lf 1144021519279570988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002839869819446395028) (lf 1130538755796418572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 103367511432038939215151126) (lf 7986815065)) (node (node (lf 1140973581) (lf 123154966773776) (lf 1140973581) (lf 1140973581)) (node (lf 4362575925) (lf 17181925456) (lf 4362575925) (lf 4362575925)) (lf 140752589652184) (lf 3350935)) (node (node (lf 158336117374992) (lf 117659421818926) (lf 158336117374992) (lf 158336117374992)) (node (lf 125907571875973) (lf 8707691942095406694412) (lf 125907571875973) (lf 125907571875973)) (lf 7584161865) (lf 3440987)) (node (node (lf 7181033515) (lf 7379508369780556333096) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939107644646129676) (lf 15570108496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114718439) (lf 11543273516)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 8264961095818015064110) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973531790) (lf 17181868148) (lf 15973531790) (lf 15973531790)) (lf 140753663525096)) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 1130533259983028262) (lf 135801968320663) (lf 135801968320663)) (lf 15101272279) (lf 14020088513050675347516)) (node (node (lf 14161207443) (lf 7896125277042280857616) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 91268592222216) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3309863)) (node (node (lf 8412526040113757855906) (lf 138550679928886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 6789149506826970382372) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 3375481))) (node (node (node (lf 11074084997) (lf 878297595318222876) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 9371909865326282195008) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1044942872669454404) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 95118293082253) (lf 1135014321366990912) (lf 95118293082253) (lf 95118293082253)) (node (lf 106115288719541) (lf 16846340214) (lf 106115288719541) (lf 106115288719541)) (lf 2056403) (lf 141304358953199)) (node (node (lf 12282159239) (lf 138548935098396) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 7969876220142187741192) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 3408193)) (node (node (lf 31338833174565) (lf 131955086458956) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745161) (lf 17181229094) (lf 57730333745161) (lf 57730333745161)) (lf 132507057823949) (lf 3441023))) (node (node (node (lf 9597689991) (lf 1008898686447255592) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 1130522262853320712) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 140753998102608) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 140204310323415)) (node (node (lf 9731956871) (lf 1144037461594194016) (lf 9731956871) (lf 9731956871)) (node (lf 1564861) (lf 1130538759554515012) (lf 1564861) (lf 1564861)) (lf 1810589) (lf 141303419248833)) (node (node (lf 120958896808076) (lf 109962706092076) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630403) (lf 1153002877862707212) (lf 1630403) (lf 1630403)) (lf 15638257863) (lf 3457357)) (node (node (lf 128105521160357) (lf 7084333436405832597532) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 134152767569976) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856897071) (lf 918841536031588368))) (node (node (node (lf 9740205152083120300036) (lf 864786790463569966) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772796967) (lf 1130504671472320532) (lf 31339772796967) (lf 31339772796967)) (lf 119311441748119) (lf 7852597305)) (node (node (lf 1140957193) (lf 6198808649475800924176) (lf 1140957193) (lf 1140957193)) (node (lf 4094074925) (lf 1130533264412213352) (lf 4094074925) (lf 4094074925)) (lf 876647) (lf 3514795)) (node (node (lf 1368227) (lf 139649654702126) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 118756785979406) (lf 1630279) (lf 1630279)) (lf 132506789404873) (lf 3440993)) (node (node (lf 11745452171) (lf 9371765736944066543656) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 16509747280) (lf 130306960629957) (lf 130306960629957)) (lf 1974385) (lf 12080930868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 7896125290236420390952) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 134154915053656) (lf 990904631520952460) (lf 990904631520952460)) (lf 1657386792662171752)) (node (node (lf 110512261111941) (lf 1144021519413788718) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424633159703) (lf 1130504671606538262) (lf 65424633159703) (lf 65424633159703)) (lf 135804116164759) (lf 1693418338862694456)) (node (node (lf 79724190736521) (lf 7379454313390888255504) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107741) (lf 1130534364192292972) (lf 8389107741) (lf 8389107741)) (lf 1876163) (lf 3326217)) (node (node (lf 88255274414894044227608610) (lf 117659824472116) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503794375) (lf 7969822180245194080270) (lf 15503794375) (lf 15503794375)) (lf 132506789159081) (lf 3309923))) (node (node (node (lf 872488965) (lf 16912449571) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 7527172400960118521908) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 972878680488017976) (lf 62127843418129) (lf 62127843418129)) (lf 16577880243)) (node (node (lf 42333143965709) (lf 1144014369366499382) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 16845832248) (lf 1515577) (lf 1515577)) (lf 778333) (lf 141304224653501)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341879) (lf 108860778528776) (lf 8523341879) (lf 8523341879)) (lf 7047258149) (lf 3457327)) (node (node (lf 30239724199943) (lf 123158187999296) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 134151425392676) (lf 48933166964745) (lf 48933166964745)) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 11074183301) (lf 918841536836894748) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 9298167931624653324364) (lf 16308936883) (lf 16308936883)) (node (lf 16443400389) (lf 1044943972181082182) (lf 16443400389) (lf 16443400389)) (lf 2023543)) (node (node (lf 112711552835717) (lf 963880277192015939) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717040857256) (lf 1130522266074546232) (lf 101717040857256) (lf 101717040857256)) (lf 8389402717) (lf 1153061709118554302)) (node (node (lf 221203) (lf 105564391079976) (lf 221203) (lf 221203)) (node (lf 106115624304824) (lf 8560181037701221892104) (lf 106115624304824) (lf 106115624304824)) (lf 7449944167) (lf 3178821)) (node (node (lf 57727112241161) (lf 138552827412566) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 9076626837863919976486) (lf 128107668906183) (lf 128107668906183)) (lf 139104127590605) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 140754333794312) (lf 134702591025317) (lf 134702591025317)) (lf 1098999269854576788) (lf 1144050111280234678)) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 1564843) (lf 1130537660177088582) (lf 1564843) (lf 1564843)) (lf 8523620447) (lf 1157564758318907584)) (node (node (lf 1556630) (lf 138550008840236) (lf 1556630) (lf 1556630)) (node (lf 97926681079912863791333380) (lf 118756651761676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781959) (lf 3359063)) (node (node (lf 1044928033423917192) (lf 7896071240443822080028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 118760409858116) (lf 1679437) (lf 1679437)) (lf 16175194347) (lf 1143993478645571600)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856010252) (lf 9371909852132142661672) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040681671) (lf 135255500439656) (lf 16040681671) (lf 16040681671)) (lf 132507192107241)) (node (node (lf 7379454313395251101828) (lf 918841538447507508) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93696104703966975552176150) (lf 1130504672546062372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1108004270019068054) (lf 1040507)) (node (node (lf 9731948680) (lf 7527046280379342618640) (lf 9731948680) (lf 9731948680)) (node (lf 16980123837) (lf 1130538762775740532) (lf 16980123837) (lf 16980123837)) (lf 1892547) (lf 3211553)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 9002983963562884136974) (lf 15503909063) (lf 15503909063)) (lf 1080992019110232232) (lf 3309929))) (node (node (node (lf 2483134469) (lf 17046986878) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 8265105215404137693238) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192721) (lf 1107986671322398776) (lf 62128917192721) (lf 62128917192721)) (lf 8389566579)) (node (node (lf 95117487743115) (lf 918841539252813888) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737953558569) (lf 16846094424) (lf 35737953558569) (lf 35737953558569)) (lf 778267) (lf 9335178535360133824700)) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 134149546344456) (lf 1581247) (lf 1581247)) (lf 6778560549) (lf 3424567)) (node (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 101166210285606) (lf 44535120437257) (lf 44535120437257)) (lf 110016382146554406048989228) (lf 3441021))) (node (node (node (lf 1543577607) (lf 1144000075715338268) (lf 1543577607) (lf 1543577607)) (node (lf 31339638464533) (lf 1130493675550572552) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836757) (lf 8560262136579375169606) (lf 14832836757) (lf 14832836757)) (lf 8523800663)) (node (node (lf 7527046280383705464964) (lf 1144024269602144328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499763) (lf 891820483057057819) (lf 499763) (lf 499763)) (lf 8389369885) (lf 141304359002305)) (node (node (lf 85837127663780156267462668) (lf 131952670539816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922744) (lf 1044909887320621064) (lf 140750441922744) (lf 140750441922744)) (lf 7449927751) (lf 3342661)) (node (node (lf 57728185999369) (lf 139653010145376) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 107764488110136) (lf 119310502109321) (lf 119310502109321)) (lf 9298240007368016167084) (lf 774698305241579536))) (node (node (node (lf 13356032135) (lf 1080958479508570156) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 1130504670935449612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 65426780905495) (lf 7986913385)) (node (node (lf 1171591) (lf 109960827043856) (lf 1171591) (lf 1171591)) (node (lf 2056363) (lf 138004547862608) (lf 2056363) (lf 2056363)) (lf 12986944728738600517712) (lf 3195139)) (node (node (lf 6509797393) (lf 105564793733166) (lf 6509797393) (lf 6509797393)) (node (lf 112713432342661) (lf 134149814779916) (lf 112713432342661) (lf 112713432342661)) (lf 1908841) (lf 3539287)) (node (node (lf 1400875) (lf 9298077833243826683932) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 134153707094086) (lf 59928551661581) (lf 59928551661581)) (lf 140203907735727) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 9298167914032467279916) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973564614) (lf 17181802604) (lf 15973564614) (lf 15973564614)) (lf 1153054011731837160)) (node (node (lf 9597722763) (lf 1135006073083625524) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 1130511269750145062) (lf 135802102669479) (lf 135802102669479)) (lf 6510288983) (lf 2056427)) (node (node (lf 12013707411) (lf 7527091316375616405520) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 7305586267904576503816) (lf 12684992669) (lf 12684992669)) (lf 1925283) (lf 3326245)) (node (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 7305658333195195957270) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059) (lf 3457393))) (node (node (node (lf 4630814725) (lf 774708756574732316) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 8265042170506912530496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990867) (lf 8560181070686570725444) (lf 1990867) (lf 1990867)) (lf 16980549875)) (node (node (lf 86321394720901) (lf 1080969474624847936) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362543157) (lf 16846274670) (lf 4362543157) (lf 4362543157)) (lf 1810635) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 8560117987306438590472) (lf 1564847) (lf 1564847)) (lf 15638241445) (lf 3522875)) (node (node (lf 8486322021408760414342) (lf 139651399532616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 129753513033766) (lf 57730333810761) (lf 57730333810761)) (lf 139104127639757) (lf 3359103))) (node (node (node (lf 2617434119) (lf 918826688060915747) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337380) (lf 1130511267736879112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482309) (lf 1099005860212703312) (lf 16443482309) (lf 16443482309)) (lf 69826975031351)) (node (node (lf 1171471) (lf 1080987068958376032) (lf 1171471) (lf 1171471)) (node (lf 516123) (lf 1130522266879852612) (lf 516123) (lf 516123)) (lf 15101304989) (lf 141304224686305)) (node (node (lf 103364630315148) (lf 98967589650476) (lf 103364630315148) (lf 103364630315148)) (node (lf 614467) (lf 8560262102494514708488) (lf 614467) (lf 614467)) (lf 6912794663) (lf 3342663)) (node (node (lf 101716168335497) (lf 7084306414808068325404) (lf 101716168335497) (lf 101716168335497)) (node (lf 972888033719779464) (lf 127555697705016) (lf 972888033719779464) (lf 972888033719779464)) (lf 9298240007367613317292) (lf 900799095143686160))) (node (node (node (lf 79791760605864921497911300) (lf 810743601377476654) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9002857884217955877012) (lf 16845488142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 103367511432038939215052822) (lf 7986815033)) (node (node (lf 44531361898509) (lf 131951059927056) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575917) (lf 1130533263338471512) (lf 4362575917) (lf 4362575917)) (lf 17181712604) (lf 3416479)) (node (node (lf 303139) (lf 123156980039726) (lf 303139) (lf 303139)) (node (lf 15369609413) (lf 1153051256375050252) (lf 15369609413) (lf 15369609413)) (lf 7584161833) (lf 3318163)) (node (node (lf 11745468587) (lf 7896017203845363302440) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 15838576720) (lf 130305886871749) (lf 130305886871749)) (lf 16040911023) (lf 13087637548)))) (node (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 9371765740242601426990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 17181884534) (lf 53331750395977) (lf 53331750395977)) (lf 16577896691)) (node (node (lf 909820592747806859) (lf 900819985864613942) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7010591510958326464662) (lf 1130534359494672422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14564384969) (lf 14020088513050675216444)) (node (node (lf 945853788350218387) (lf 8855355968876922372112) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362592311) (lf 7305658325498614562824) (lf 4362592311) (lf 4362592311)) (lf 1876069) (lf 3326247)) (node (node (lf 8412490009117514285188) (lf 139650191573046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 7969741127546529169444) (lf 48933703852103) (lf 48933703852103)) (lf 68727060930667) (lf 3424633))) (node (node (node (lf 13221568645) (lf 819740898585133084) (lf 13221568645) (lf 13221568645)) (node (lf 3691405331) (lf 9371954901322555981888) (lf 3691405331) (lf 3691405331)) (node (lf 16309182611) (lf 1107993268392165444) (lf 16309182611) (lf 16309182611)) (lf 139104664461493)) (node (node (lf 112710479126669) (lf 1144019869408149568) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107974313) (lf 2097403) (lf 101717107974313) (lf 101717107974313)) (lf 2056395) (lf 141304358887615)) (node (node (lf 14429642887) (lf 139648446742556) (lf 14429642887) (lf 14429642887)) (node (lf 4362575929) (lf 8560172030501967134728) (lf 4362575929) (lf 4362575929)) (lf 16443547845) (lf 3440961)) (node (node (lf 22542605918217) (lf 138552156323916) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 7231952430489609371686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507057823917) (lf 3473791))) (node (node (node (lf 10134560903) (lf 1144021519011135528) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 1130531058946473992) (lf 134702591025331) (lf 134702591025331)) (node (lf 990910679371776148) (lf 1153056759033544792) (lf 990910679371776148) (lf 990910679371776148)) (lf 140204310323383)) (node (node (lf 9731956871) (lf 1135039058432458864) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 138001997496390) (lf 1548467) (lf 1548467)) (lf 16980353229) (lf 1157564759124345056)) (node (node (lf 990895282651824268) (lf 112161729380396) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1663171) (lf 90169349013516) (lf 1663171) (lf 1663171)) (lf 15638257831) (lf 3490125)) (node (node (lf 128104447385737) (lf 7895990175650529263644) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 135252279214136) (lf 1679563) (lf 1679563)) (lf 69826572574767) (lf 963849490866397200))) (node (node (node (lf 92918464454791) (lf 878307492130979886) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339772698647) (lf 1130533258775068692) (lf 31339772698647) (lf 31339772698647)) (lf 135804250415303) (lf 7852466233)) (node (node (lf 44531361882121) (lf 6715317483540607893520) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074909) (lf 1130534363923857512) (lf 4094074909) (lf 4094074909)) (lf 106994141370981130044981282) (lf 3547567)) (node (node (lf 1400995) (lf 100067638165556) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 127552879132686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132506789404841) (lf 3490145)) (node (node (lf 8633859947400709554314) (lf 8265006128515753967656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 2097232) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946281) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 8855355982071061905448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464460) (lf 135254426697816) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1657386792662171728)) (node (node (lf 110512261177481) (lf 864790095440904244) (lf 110512261177481) (lf 110512261177481)) (node (lf 93694038668630720082395158) (lf 137998776270870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 135804116066455) (lf 1693418338057388088)) (node (node (lf 79724123619464) (lf 7527028265980833103888) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559221) (lf 1130537662727225452) (lf 12953559221) (lf 12953559221)) (lf 1876131) (lf 3457297)) (node (node (lf 88255274378863047984037892) (lf 123157382692916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 8560117990604973473806) (lf 13490512007) (lf 13490512007)) (lf 1080992019110461640) (lf 3342691))) (node (node (node (lf 1409359877) (lf 16912769148) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 9371864822732938641460) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 1044936275599687736) (lf 62128917192777) (lf 62128917192777)) (lf 16309182643)) (node (node (lf 42334217707533) (lf 1144021519950659638) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558581) (lf 16845930564) (lf 35737953558581) (lf 35737953558581)) (lf 761939) (lf 9445872513900345131228)) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 8523341871) (lf 9127460872) (lf 8523341871) (lf 8523341871)) (lf 7315693637) (lf 3391797)) (node (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 17181212708) (lf 57729259986953) (lf 57729259986953)) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 13221666949) (lf 963856087936163868) (lf 13221666949) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 9371954913417183887446) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14161584277) (lf 1098987168514834502) (lf 14161584277) (lf 14161584277)) (lf 8523800691)) (node (node (lf 112711552966797) (lf 963880284506996808) (lf 112711552966797) (lf 112711552966797)) (node (lf 105565532897448) (lf 1130533261190987832) (lf 105565532897448) (lf 105565532897448)) (lf 6510321693) (lf 1148555360443678910)) (node (node (lf 221195) (lf 109962437656616) (lf 221195) (lf 221195)) (node (lf 1153027620231151800) (lf 9002902895471056437256) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986815079) (lf 3195205)) (node (node (lf 31338833158153) (lf 139652339056726) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 140748629082150) (lf 119310502125705) (lf 119310502125705)) (lf 130307497500845) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 1130484879725854732) (lf 134702591025301) (lf 134702591025301)) (lf 1761367) (lf 1112522164304265398)) (node (node (lf 1171595) (lf 98965710602256) (lf 1171595) (lf 1171595)) (node (lf 2056383) (lf 1130538759688732742) (lf 2056383) (lf 2056383)) (lf 8523604055) (lf 1157563658807279808)) (node (node (lf 1556622) (lf 139649520484396) (lf 1556622) (lf 1556622)) (node (lf 11953940559313576148996) (lf 127552744914956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577781927) (lf 3408215)) (node (node (lf 8560118005452542083208) (lf 8855301932278463594524) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 17181474884) (lf 59928820162629) (lf 59928820162629)) (lf 140203907735783) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 13691543628) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 17181769832) (lf 13624729743) (lf 13624729743)) (lf 141303419363565)) (node (node (lf 900812293645844612) (lf 963869287243235380) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407757334) (lf 1130537657895387172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1108003719927611542) (lf 2072827)) (node (node (lf 9731932296) (lf 8855211853688846254096) (lf 9731932296) (lf 9731932296)) (node (lf 12685058221) (lf 140754334695542) (lf 12685058221) (lf 12685058221)) (lf 1892515) (lf 3178789)) (node (node (lf 95119098552453) (lf 105565330604086) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 9003056021156922195982) (lf 14430036103) (lf 14430036103)) (lf 1080992018976014504) (lf 3244397))) (node (node (node (lf 4630618117) (lf 17046683715) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 8855401025763917086774) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226405969936) (lf 9003074058645175894072) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 68727329415221)) (node (node (lf 112709673787531) (lf 963875879145463872) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362543159) (lf 16846225512) (lf 4362543159) (lf 4362543159)) (lf 680011) (lf 2089087)) (node (node (lf 12147990677) (lf 105563585773596) (lf 12147990677) (lf 12147990677)) (node (lf 17114341567) (lf 17180983304) (lf 17114341567) (lf 17114341567)) (lf 15906709733) (lf 3473719)) (node (node (lf 6715398561535624495238) (lf 123158724870216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 11140726822) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 2617319431) (lf 1144021518205829148) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 1130494775062216712) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449541) (lf 9003056051943247773766) (lf 16443449541) (lf 16443449541)) (lf 8523800631)) (node (node (lf 7527046286980976582794) (lf 1008918479804039244) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 499755) (lf 1130512371275055172) (lf 499755) (lf 499755)) (lf 1843421) (lf 141304358904033)) (node (node (lf 103914386137229) (lf 138549740404776) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 1098953083654373384) (lf 140750441906360) (lf 140750441906360)) (lf 7449927719) (lf 3162439)) (node (node (lf 101716168335525) (lf 138554572243056) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 108863999754296) (lf 128106595131529) (lf 128106595131529)) (lf 8855504637150434525356) (lf 810737552788455440))) (node (node (node (lf 1122313) (lf 1135001675037114412) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 1130531059214909452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 103367511432038939215151174) (lf 7986913369)) (node (node (lf 1433743) (lf 112159850332176) (lf 1433743) (lf 1433743)) (node (lf 1126004373065187498) (lf 138005084799056) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 141302345474265) (lf 3219847)) (node (node (lf 6510092317) (lf 109962840309806) (lf 6510092317) (lf 6510092317)) (node (lf 15369576645) (lf 135249326424076) (lf 15369576645) (lf 15369576645)) (lf 7584161895) (lf 3359067)) (node (node (lf 3154485291) (lf 9298167905236374257692) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 17181491270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194287) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 7527091332868290822190) (lf 130304812884109) (lf 130304812884109)) (node (lf 13557612686) (lf 135255903092846) (lf 13557612686) (lf 13557612686)) (lf 132507124990184)) (node (node (lf 13624254603) (lf 1144013272338382900) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669463) (lf 1130512369261789222) (lf 135802102669463) (lf 135802102669463)) (lf 5973401673) (lf 2072701)) (node (node (lf 14161191059) (lf 7379562399781945344016) (lf 14161191059) (lf 14161191059)) (node (lf 16980091053) (lf 90169080578056) (lf 16980091053) (lf 16980091053)) (lf 1990851) (lf 3162407)) (node (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 17181098006) (lf 48933166964805) (lf 48933166964805)) (lf 16040943787) (lf 3482023))) (node (node (node (lf 9463472261) (lf 878296495806578716) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 8855355995265201438784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 9076689904751377694788) (lf 1728659) (lf 1728659)) (lf 139104664576181)) (node (node (lf 95117487743109) (lf 1080969471201927232) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825639465) (lf 16846323828) (lf 3825639465) (lf 3825639465)) (lf 2056413) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 7305793433487435923464) (lf 17114325167) (lf 17114325167)) (lf 16443613413) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 117661435084876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 134151559610406) (lf 48933703852041) (lf 48933703852041)) (lf 130307900154029) (lf 3383707))) (node (node (node (lf 4764917767) (lf 918841537642201128) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 1108013059601662032) (lf 14832672917) (lf 14832672917)) (lf 140204310421719)) (node (node (lf 9731956875) (lf 1135030262339436640) (lf 9731956875) (lf 9731956875)) (node (lf 417835) (lf 1130531062973005892) (lf 417835) (lf 417835)) (lf 1810637) (lf 141304224686273)) (node (node (lf 120956816359564) (lf 100067101294636) (lf 120956816359564) (lf 120956816359564)) (node (lf 680003) (lf 9003056017858387312648) (lf 680003) (lf 680003)) (lf 16040927463) (lf 3375433)) (node (node (lf 128105521160359) (lf 7379454319987958022172) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044945627757707400) (lf 129754720993336) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1957999) (lf 900827137522073616))) (node (node (node (lf 9740205152082650513412) (lf 878301994572759086) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424645268) (lf 1130493676355878932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 103367511432038389123694614) (lf 7986683961)) (node (node (lf 44531361898505) (lf 138548129792016) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575901) (lf 1130537661385048152) (lf 4362575901) (lf 4362575901)) (lf 17181712600) (lf 3449251)) (node (node (lf 319523) (lf 131953073193006) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 101164599672846) (lf 13758931077) (lf 13758931077)) (lf 7047028777) (lf 3375457)) (node (node (lf 11611234443) (lf 9371756729744811786280) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 15972810832) (lf 112713566560397) (lf 112713566560397)) (lf 17114718383) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 9371954891426951331886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843418185) (lf 882806687403638840) (lf 62127843418185) (lf 62127843418185)) (lf 16443662547)) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 1130537658029604902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709622509769) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 9298077826646756917264) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 7969741112153366380552) (lf 4362592303) (lf 4362592303)) (lf 7315726437) (lf 3375405)) (node (node (lf 8412526037914533249156) (lf 109964048269376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 101166076067876) (lf 57729796874311) (lf 57729796874311)) (lf 68726792478797) (lf 3449251))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 7717969971) (lf 8855355999663247949896) (lf 7717969971) (lf 7717969971)) (node (lf 14564352197) (lf 8560262135479863541828) (lf 14564352197) (lf 14564352197)) (lf 16980549813)) (node (node (lf 112711552868493) (lf 1144019866924638272) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115288719529) (lf 1130511270958104632) (lf 106115288719529) (lf 106115288719529)) (lf 137453719142602) (lf 140204310388927)) (node (node (lf 14429905047) (lf 95668786282536) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047702584) (lf 9076680864566774104072) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547813) (lf 3473729)) (node (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 8560118003799113007142) (lf 119310502125765) (lf 119310502125765)) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 1130534357481406472) (lf 134702322573461) (lf 134702322573461)) (lf 1098999269854691476) (lf 140204310192311)) (node (node (lf 11745239183) (lf 85771570872336) (lf 11745239183) (lf 11745239183)) (node (lf 1548459) (lf 972886377069330459) (lf 1548459) (lf 1548459)) (lf 14832738461) (lf 1157564759124345024)) (node (node (lf 12819030159) (lf 117659287601196) (lf 12819030159) (lf 12819030159)) (node (lf 1728707) (lf 91268860657676) (lf 1728707) (lf 1728707)) (lf 16577847527) (lf 3178833)) (node (node (lf 128105521160329) (lf 7084360458003596869660) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 17181376568) (lf 13758980235) (lf 13758980235)) (lf 69826438324271) (lf 1134996725959720976))) (node (node (node (lf 110512261111943) (lf 918841538044854318) (lf 110512261111943) (lf 110512261111943)) (node (lf 65424767508519) (lf 1130537656821645332) (lf 65424767508519) (lf 65424767508519)) (lf 119311441649815) (lf 7047159865)) (node (node (lf 5435957261) (lf 9371648630159615164432) (lf 5435957261) (lf 5435957261)) (node (lf 8389107765) (lf 1130537662458789992) (lf 8389107765) (lf 8389107765)) (lf 1892581) (lf 3178761)) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 134149948997646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108608430249) (lf 3514795)) (node (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 127557845188696) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946257) (lf 12215148598))))) (node (node (node (node (node (lf 1138821) (lf 13087801408) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 9298077839840896450600) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 17181638744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657386792662138960)) (node (node (lf 756683911430455428) (lf 900818886352986164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93696104730989123407855654) (lf 1130538756467507222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1108004270019068102) (lf 1693417238545760312)) (node (node (lf 79724123619464) (lf 9371702673355143708688) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559213) (lf 140754334613612) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3391773)) (node (node (lf 88255274414891845003001860) (lf 131953475846196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 9002839848374808018958) (lf 127008023060679) (lf 127008023060679)) (lf 1080992019110461608) (lf 3178857))) (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 7379562420672666271798) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 1071957873766563896) (lf 53331750363153) (lf 53331750363153)) (lf 9224480056519836713138)) (node (node (lf 42334217805837) (lf 900825483422752832) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772813353) (lf 16845946950) (lf 31339772813353) (lf 31339772813353)) (lf 761883) (lf 9445872513900345000124)) (node (node (lf 12147925139) (lf 95667980976156) (lf 12147925139) (lf 12147925139)) (node (lf 12953575607) (lf 118756383326216) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3424565)) (node (node (lf 88859811084653856798556166) (lf 138551351017536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 9002839860469435924516) (lf 48933703852101) (lf 48933703852101)) (lf 68726792233005) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1134996726765027356) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 9298240000213807661152) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 1107994367903793222) (lf 14832836805) (lf 14832836805)) (lf 7986896951)) (node (node (lf 6346382602072256233604) (lf 1080973869248479299) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105565532881064) (lf 1130537659237564472) (lf 105565532881064) (lf 105565532881064)) (lf 8389369933) (lf 141304359002353)) (node (node (lf 1286173) (lf 112161460944936) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 9076689871766028861448) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274567) (lf 3227973)) (node (node (lf 57728185999397) (lf 131956428636256) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 8560262118987189125158) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965) (lf 702640711203520528))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460757) (lf 1130494775330652172) (lf 134702859460757) (lf 134702859460757)) (lf 65426915254343) (lf 1144050110474928310)) (node (node (lf 11745222795) (lf 100065222246416) (lf 11745222795) (lf 11745222795)) (node (lf 1466539) (lf 138003205521488) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3162371)) (node (node (lf 12751913102) (lf 98967723868206) (lf 12751913102) (lf 12751913102)) (node (lf 11953940561512599404548) (lf 129751768203276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15503777959) (lf 3424599)) (node (node (lf 1044936279962468488) (lf 9298023790048298139676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 13288210502) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343) (lf 10940022812)))) (node (node (node (node (lf 1138823) (lf 13690830915) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 8265060173910305767468) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681615) (lf 134156257230956) (lf 16040681615) (lf 16040681615)) (lf 141303419363561)) (node (node (lf 900812294115631238) (lf 1008905283517022260) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101717107957911) (lf 16845684774) (lf 101717107957911) (lf 101717107957911)) (lf 1777753) (lf 2089211)) (node (node (lf 1204243) (lf 9297933711458680799248) (lf 1204243) (lf 1204243)) (node (lf 12685058205) (lf 76974940848136) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 3195173)) (node (node (lf 99517145063557) (lf 109963377180726) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 101165002326036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 3375473))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 9371909859828724056118) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 1153056756886061112) (lf 1728595) (lf 1728595)) (lf 8389566565)) (node (node (lf 95118293049483) (lf 1008911880586788928) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655849) (lf 15838576667) (lf 3825655849) (lf 3825655849)) (lf 104576584825608356753915930) (lf 14093884496544902529118)) (node (node (lf 12147925125) (lf 109961632350236) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 7231952413996934955016) (lf 1564855) (lf 1564855)) (lf 16443580645) (lf 3522871)) (node (node (lf 8486322024707362447522) (lf 131954818023496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166948361) (lf 118758396592166) (lf 48933166948361) (lf 48933166948361)) (lf 132507057873101) (lf 3506557))) (node (node (node (lf 4764803079) (lf 774711505823563816) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 16845438984) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564237461) (lf 1044953867785797712) (lf 14564237461) (lf 14564237461)) (lf 7986667575)) (node (node (lf 7527046286980775231620) (lf 1135019269370642508) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516147) (lf 138001863278660) (lf 516147) (lf 516147)) (lf 15101305037) (lf 141304358904001)) (node (node (lf 121508719730837) (lf 139649252048936) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 1107960283043332104) (lf 565315) (lf 565315)) (lf 7986798663) (lf 3211591)) (node (node (lf 92919941079177) (lf 139654083887216) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 12348686392) (lf 128107668906121) (lf 128107668906121)) (lf 9298240007368015970476) (lf 864780748316999696))) (node (node (node (lf 40134926016521) (lf 1144008874291871788) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857885867424759956) (lf 1130537656284774412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 103366625961301253300994070) (lf 7986913337)) (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 138005219033168) (lf 1548349) (lf 1548349)) (lf 15101296856) (lf 3293443)) (node (node (lf 6510092305) (lf 112161863598126) (lf 6510092305) (lf 6510092305)) (node (lf 13490495621) (lf 17181016076) (lf 13490495621) (lf 13490495621)) (lf 7584161893) (lf 3391835)) (node (node (lf 3154468875) (lf 6715425583125804515368) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 14496235600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718443) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 15033172003) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 7896026214343152943150) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15973564558) (lf 17181818990) (lf 15973564558) (lf 15973564558)) (lf 140753663541484)) (node (node (lf 11476787339) (lf 1144013269854871604) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 1130531060959739942) (lf 135801968418967) (lf 135801968418967)) (lf 6510288969) (lf 14020088513050675347548)) (node (node (lf 12013723795) (lf 9298023783451228373008) (lf 12013723795) (lf 12013723795)) (node (lf 16980091037) (lf 7969732104954111623176) (lf 16980091037) (lf 16980091037)) (lf 1990819) (lf 3211559)) (node (node (lf 6641602578041397330052) (lf 131953610063926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 91270471270436) (lf 57729259987013) (lf 57729259987013)) (lf 9224444023324234301610) (lf 3252619))) (node (node (node (lf 10000343173) (lf 783712101566103580) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 9298077853035035983936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 972885277557784644) (lf 16309215443) (lf 16309215443)) (lf 16443662517)) (node (node (lf 112709673787525) (lf 1135012667535679552) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362543145) (lf 16509747227) (lf 4362543145) (lf 4362543145)) (lf 1728715) (lf 115457101795695841518534718)) (node (node (lf 14429642899) (lf 131951865233436) (lf 14429642899) (lf 14429642899)) (node (lf 2089151) (lf 882780299124572168) (lf 2089151) (lf 2089151)) (lf 15906676933) (lf 3375425)) (node (node (lf 1384489) (lf 123158993305676) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 135251071254566) (lf 57729796874249) (lf 57729796874249)) (lf 139104396091621) (lf 3408255))) (node (node (node (lf 4765048839) (lf 963877533915988008) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 137997836746760) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 1108016358136594512) (lf 16443285653) (lf 16443285653)) (lf 140204310421687)) (node (node (lf 9731956875) (lf 1135030264486920288) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558540946620442) (lf 1130537660042870852) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2072797) (lf 141304224555201)) (node (node (lf 120958896808084) (lf 105564659515436) (lf 120958896808084) (lf 120958896808084)) (node (lf 1614019) (lf 78074720927756) (lf 1614019) (lf 1614019)) (lf 16577798375) (lf 3391821)) (node (node (lf 101716168319113) (lf 8264916049926136627228) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296258696) (lf 130854232637496) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856929839) (lf 918813493921603600))) (node (node (node (lf 9740205152083120300038) (lf 864786796906020910) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499191) (lf 16845537300) (lf 1499191) (lf 1499191)) (lf 119311441748167) (lf 7852597337)) (node (node (lf 5435957263) (lf 139647641436176) (lf 5435957263) (lf 5435957263)) (node (lf 8389140541) (lf 1130538760896692312) (lf 8389140541) (lf 8389140541)) (lf 843877) (lf 3482023)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 9530114062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807456308923179341512744) (lf 3408225)) (node (node (lf 15772000427) (lf 7896026211044618059816) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 16375513168) (lf 130305886871693) (lf 130305886871693)) (lf 9372026984762366017710) (lf 11677491246)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 7379517383576880857140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192781) (lf 8560172056890246201400) (lf 62128917192781) (lf 62128917192781)) (lf 16443662515)) (node (node (lf 24740957888523) (lf 963877534855512118) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076653869361651925142) (lf 1130538757541249062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101272265) (lf 141304224719085)) (node (node (lf 29139004465171) (lf 9371864802941729341456) (lf 29139004465171) (lf 29139004465171)) (node (lf 8523358271) (lf 101164197019656) (lf 8523358271) (lf 8523358271)) (lf 7852597349) (lf 3457325)) (node (node (lf 8412526040113556504708) (lf 112163071557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 11006509092) (lf 44535120453641) (lf 44535120453641)) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 11074117765) (lf 900805692213452828) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 9298239987019668127816) (lf 12282405043) (lf 12282405043)) (node (lf 16443449555) (lf 1153056757691367492) (lf 16443449555) (lf 16443449555)) (lf 16443547829)) (node (node (lf 95118293049477) (lf 1144021520621748288) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288703145) (lf 1130512370469748792) (lf 106115288703145) (lf 106115288703145)) (lf 1810525) (lf 9445881521099734106302)) (node (node (lf 963870385950048390) (lf 98967321215016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197744825) (lf 891787498379329544) (lf 141300197744825) (lf 141300197744825)) (lf 15369543845) (lf 3522881)) (node (node (lf 31338833174537) (lf 123159664394326) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 8707691956389057855526) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091565) (lf 3539327))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 1130537656016338952) (lf 103916265447589) (lf 103916265447589)) (lf 1098997070428668052) (lf 1144050111280365782)) (node (node (lf 1187983) (lf 92368640737296) (lf 1187983) (lf 1187983)) (node (lf 2056381) (lf 1130522267014070342) (lf 2056381) (lf 2056381)) (lf 16980353181) (lf 1157564759124213952)) (node (node (lf 12751913102) (lf 123156845821996) (lf 12751913102) (lf 12751913102)) (node (lf 11953940561512800755778) (lf 101164465455116) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16040911047) (lf 3211601)) (node (node (lf 828755251310133384) (lf 7084369465202851627036) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925323) (lf 108864805060676) (lf 1925323) (lf 1925323)) (lf 69826438291503) (lf 1134986279256612880))) (node (node (node (lf 92918464454789) (lf 1008901984982138926) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424767508503) (lf 1130494776001740822) (lf 65424767508503) (lf 65424767508503)) (lf 135804250415255) (lf 1693418338862825560)) (node (node (lf 5435957257) (lf 6715371526736136437776) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 1130538761970434152) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3211529)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 135249460641806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132506789388489) (lf 3162467)) (node (node (lf 24741897609229) (lf 8265042157312772997160) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 129756868477016) (lf 130306960629901) (lf 130306960629901)) (lf 62129856913489) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p22165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc65d474d933e10844d14211842203dc5be8b7b0cd62dfa376c4d9099a1a8a35dc4ef0d471bb40b7816b12591a860788b608c47024c06441d58c1a14dc1e583c1079a0d5c03e8083010a08540ea85c90d421a8c3a681d70c4614342ae84ef0d461a84346860d0d763024602820f086a339420784bc99cb2d5c108c21117e12d5e07b80fd16ad3026346821705da30240648093012a1052604c0af02ae044c01046238d1a13bc35d8c9b0a3210cc22e86230c4e0b9c0898259042e008405781308c471ae43118cfd0bed1d365ed855d0d721d325edcbdb19c930160bd81f500412fae0278d1e8d771aec19f86e297b309f40d4474d8bee13bc371832906851ba637e86e90e9a0dea38ac4330c4d19d62a9837b86a20dea337c16502c20cbc09f420d86a2015c1be41d5980a0ff429b82150c1a08342aa8d150b0a345c0db83bf079a19bc5958bf716d62fac60180f90046153c02786750e2a2f640ea8bb48cdf06dc337866d17a22fa45f78b63164e07542a7804f01fa008c38a8bae841b301410683f907e608546048aad0cda346c5fe4d2382f2158428c4d2198f21bf238ac39f0e2933ee34784bc981701640844c058c1a0d5c29b85c707fa0fcc1fc8cfb041a302c5b68bf90aaa161407e8d17079a301408684e909de23c2106c3f907e60ff42e3853706ae08543068cfb041a0fe41f985c70c1a17c436d84ef1a32346e21e84bc8e2b1c5468d80729a3f0d441bd80731a3b1d3468dc7a10df9346655a8cd18cd62ae2639c66b15dd29f61db839d14a9092e563824b14f908361fc83f307fa171c29b860d041a334434786bb18e612f464d83070dca10f42774cd18dba17dc1838cd098e70d5c28c8691086612f2636c059082918963448c6c84232fdc3358bf8841b0fe41f985c70a6e0d5c30681770422083428c869118e61aec3124c738d2217dc639862585da189425e4cfb8d72157436e85f7060e07cc10b81770c431464348862109791c561a881750e2a1d340d4864f06f9085629a860d0d3e172410a83f919f611342774d178792161267dc69f0c1a1b6c3478cfa9a2b15542c34d138f6a1cc210ac5350c1a1a7c2e482151a0106260b987110311344618e833c9a1f193c686c7ab0f371a0c37ac6f50f35342e26a840286c70d3c1b14d098f421d32683c16b124d06160b981849a0705a44d246998d121a621fbc05b011103e607c80ff16c10856681868f042a14d4306869f0b920fdc1ff843f887e12f234bc6890d2d341634482fd0d31340e10a860d0a6a1a7c2e585c90d3e183436d84ed0dba333c1838535017a084c1fb820f19ea190421f84bd05ca340c1a14cf58d2233d2681c25b18ca0bb424f808f0b162ab45548a89154a293c1d480ff0392240a10ac60d0a6a1a7c2e482150db6133c67b461d84b60bb210ac6bb0d1e183429a869f0b96172468183f707fe083c10a84ef097a0bb4372861d0686096c3204d038a6a183434f85c91a0313546664cff869e14841d4836299fb07cc1764cfb87e60fe467cc443097933de27786da99eb187425e40d18c7a1a9a066c3370d85001e066800701a133ce26a8369080533c631c86330a3133be18085a70d3933b6263859f18d933ae34786d119d30cb436146ed926a05a44d146a989b61aa21a6c68d0d4e1aa430d85350a310d2e0bb80390a7a098c0eb819c81230d3416c834a811f0244002808e8dd71bfc00186ed0dd5120e00b8095027e120c25e4ce798ce1dd2672cbfd17a619d46054bdb97b62f443398c0497b719f43388bda99c705e414881d503653386291818499bf110c22984bc99bb13542024cdb847e0a7266cc111027d1b1634786c499af0d5c0bb80470041335621884bc99a7135425e4cd183e6085a389c53f008e0dda387c7a30e1d199630d86648de31bc43894ccf899e33361ed8402831b06340104ccb8d1e06d42b085650d8933260bc81b4998f134c3844cc58256330e09280209983063410b4cbf8a1e190265ec4d508b532ee0768164997305e42b381b4996f0c2c1a4478d8f2e1e3265ac68d0d5132ce3d187449963159c0d947638f6a1d8a3b4c77d0ed132be37a8766995b13743a4c30902b11c463a487730e21031626e80c49953137c65446bf8d1e1afa655c7450f461e2233fc68704fa19fa654c31702b1329e31882fd0d3532962c885ca8f671ecc302458d8e4e1e743d5458b8b1613f42c64ca38aba1982379c7a70b421bcc3c886088f671ecc3da878e990f04bc1ba84628f270bfc2d087ad0c0a1bde37b879285ff0bfc6434ca18d66327e63387a4992b0bec64a4c9d8182056264dc17b02fa0bb264cc68d062a171c3554c978ae6181a63dc68918f5325634484cb0c621a6a63ec31b18f91c1e3d487069927320c19e4c9181d20592647c11902c5323639c87258f521c92645c35b06ba12f2635cc6b0c1132262d08208990f132c2d0869c990b1a241598631067a1a64641cc690e713206159897e98ff23ac0b4892e98fb08e41444c7b89961a6a63cc7a10e291cfe3df833d0df71bec39f477f8dd21dfc27d4c778d6a31d63dd87238f2a1c8a639c33506521b72638c22d0f1e1c863da872098df04440104c6d8c0a1a74635c79118d31ea43d34c678f6a1eca632c2bf18c70c141a14c61861a086262fc7b30f6a1cda062c0c50e130c4c0ac46f98df21c2262ec3df0825) (ReplayFast.packedGroup 6 0x102626a84089a7b10d408d4d3b865a1b3c1a44d398c36197a69bc4f706f534d601b808888c705e4158445f88be12c42314d2b860e085a3a4c4d90e91349e01a808c8f4704fc3a2c32f02c915463a287a300ae15425ecc3cd17b1347e20684bc9a370a5409f4d1384f606a265dc357008232ea671c3db082d01de0ba80768b57163c2d547a788ca11521e1c55906b20f0c3d34cc386a20a0c5c68ca118a331443a84cbb87fa0dda1fdc3fb19751e063d1878109f506ce0bc81b2877f15641df8bd98a6216222a8c74f0ce901e60ba804d00ef15445ec400180ee000403c4cb1869e32c265dc3f5097932c60148364994305d42a981a88a9f156c671446786a2153c233837c98ef0cdc0b14bdb8862123238dcbdb0e3531463b987188a1f143c2fb4c2988f212f2611cd090f0d2f6e39a875306f52e362a7846b06f91c063b987009717016c0464b898ac6017c1c74b87806a040c5fa4b858a5e16225c1c13f0012037c04447a788fa0e3a13ac18f025e09c613a82db04e11c7e1c08486856301ac658419782ee00fc0cb42a7854e0ac44c6467b856e25f22e9c3db0829173e26684ff893e13ba1f9c5d309fe173a108c6d309e5075634484c7014a33bc2d3820902a31eb40a7c7950e3d020e31886990f4e1eb43d487950f221c7c30280fd041101f610881d507960f3403e8083010a19ec1f986a31a6e0b7c16c835702c605940a78b8302a2024c01080cb07ea323a5c1c6a30bf713640aa414f86ae04440a780990041053e16f814f088a12f21f9c2d906120fcc0b280e5018e0da42fd8b6e87e70c24182830b06820fca350c5910bed0fce5ed8b6d07e61a8435dc093018d19ee10881d507960f34041808509ea19ec36b8341060a2f6c35d8b6d8c3614ec32046bb87e61aec350467b879619ea5b2c2d902c92d5e07280208d77024c3a680ca836b0cbc19981b484230f2c1fc82108cf734cc35d43f387e603dc33d8b568d77133435d4b6389fa13fc2fb4b5797062e1433b8b868cf719ec33e8679171519ee5c4867b17191bb619581648cc708b43458c768bf717ec0b58925014a24c22fdc9350142257a1f9c3f318a6313c33d8c2487e70fcc628867918450fce33e8677185108461e583cd042217ec1f984d902b10fce351832b069231941a182bd0d462fc45f786ed0ce214ec5fc861b0c82349c34f86d507e6346a2fdc0fd16ca2d8c33186a306560d246328343057a19dc3388b6b16da14ec30d86411a4e1a7c5b48b670bf62d943518d1b0656185430c8343057a19dc3388b6b16da186c693466381fa2d8c5b28d1f0cc51a8637680fd16ca2d8c331c67716d5120e5ab86a116ed08460ea83cd00fa020c042866305ca0d5c19586a31a6e0cbc1088093019600841ed83fb097a04540ab421186ae13640ab8d1f0422058408884830041198e0ea8083010a198a5fac0930195199e347868d0dbd198e1b480cb0b2b024c0b244558cc6142433343f397e62fd42fd8bf083ab0f2c1e083cd06ae01f4041808503aa16541838cc306560d24632834303ae0af465083f308aa32ec10c8c050d7a34d21f9cd131a5610ac2fc8357042e087c1758c050b2614dc35e83f30b921a7c3764d138bf20d5c69c8217043e0bac60285930a6e1af41f985c91a2626da69cc357197634e410c83f507f60bac6478c049a570da469c43f387e6323a689c69f08461bb2650c30706560d246958cbb08aa085c0f581f31a36170436a86cf194225cc4e589c9126a26144ca868b064a05041818c9504720b5c68987a49943341c0b58931127224a4495893b09821a2465383210c9a138c6504d2b86ae185410c8c050d7a34d468dc9c702d624da647cc8f097930260928c0899770d5c1fe8d3909b234ac65d8d1a9a73188c0b24d2b86ae13640ab8d1b088a049428b850d0cc234aa22ac15308aa0562692c17919cb15940da4cc387960fe23a6c4cf09dd1bb65fb8bf10cee2fba2cac3cb0b2a07541e086bd09dd1656041807d078216540ea86bd8966104a2cac6a3062634dc1ab86bc83ab0f2c1ab807d01060754289859507f21a8c18984d90d7b05640578cc302ad16560ea85910b2a0c1c67243f9899a13ba0eac3cb078201f404181d507f233f427a86a31a6e1bb41898d1f0aba0d5c0ac81571a3602bc19786bd0042044408a8d25091219a21fcc3cb03aa13d41ab807d01060fe467e874d0d460cbc68d8d37903205bc4014d3598b2055a3a6c3cb09ea0f041ab807d010633f435180c5062605640ab80af0e9a346c00e8c9b097234ae243813f02c5346e1898159015e055c0108c598222058a3a6c3370d461d340b7881919851d364c6874d1352193462c4cfd860e2df6195834887f307545be86ed079a020c04283070122075c10c821707f2136422980c9012608425bec6ed05ba0b8c1a441d586ae01f4041808503aa2df41838cfd05c630141a181d71a56346a699c4d309dd34c63df873385ae1d043994d2f851234b63dc872b8f3a1caa695c16302223022694c64f0c96266a693c55d0d721982692c43b09b2049422e4d1f89b2115c0ab4d1b860e0da45bd4cfd96fa0c1c0ea8ce58432075c66bc32b0685302626c815696fb07541e5807d01061bb435d831302ae05640578b7d1812086265dc68f193530260928cd696fb1aec189815706ae04946024b7b8432087c0fa80c896c3)) (q (ReplayFast.packedGroup 6 0xf8404d450f8a72066a284c5090a1d385e263869c9a631a2c32682391a621aca278c45109e1385626886d709e5384e18283469c23343463d4e0f8da213ca706c067035906665d28c130a720662705c4cf0e6138263dc87ab1b6a128c34e4e078bb61ac2702ccb9083132b605d8cac9c0707b41044e01862e32d26ffc4c70f0937f61ed84008edb0cf416782548ddf1bbc3b645b18b7616c428c4dfb863e37962728de49bf30c7c3594dc98f321a126e3c0e104651e463b484708953372430284a91b8e1e426fbc2bd068537ce2718db49b9b0c546e640b5816a37ca6fac5db0d6937ce05580209927324c34d4df1867a320c34e47358e6a0fb26f7c5730d0937b611c8ddf85fa377a6e6c4d11b99378e1898de29bd7319c35a4de983762ec26e6c6d31b99379e36984f49bcb192c3594de389a62c4a6f0c7a50e81377e12a87270f561a6a34bcc6b0d2d1a7e0c58ddd0d3e08626eec18b04d9376e21884889bb302e46544dd783420a1a6eac0b902a5374e2ed8dc89ba3108c3da4dcf8e461cb26e6c5bf1969372e3d7875b09d537263d986b49b8f1d5c1f74dc58db213ca6b3c3331acd16362c682549b871edc63487409b8309cc17382189b7f02740a54dbd825a055a6ddc6f50f710ca619483489b73134c6bb4db78ca61aca6dac3230c9a1aca6d9c23905ad359e06e81648ed31da43de47358e6a1eba5c9c7ab16371bd43434b1381720562022c459008a355a588c3270572318a029c4d302b1012e025805300ae0154588405380962c6c0298b128097012c026804f172535961e38d6698df0184637423180c608c264ec0631939187e2958d64848b187c122419d808614f4134819c9b6307ec1764d1d805201d223bc4770979308e2a18c2297d709840ce454b8a560d8a1bdc54b004603ec5f541a7847e0a7a07ac54d009a03d411280731a42069a038c54b009e008c07d837b1a3a01c2655c363195615da6d7c059020602226d6c53d033936ae01c808c9b53040c0b04da7872202226d2c035011135c62aa8d709b4700e410d47118a56061438883649b4314fc0ce4d9f9a621ac26cec53f0335366e23e81609b33016c0434d9780be0f1c0454d95826605826c9c03b079a022a6c8c103010d359601983649a9301340e18d48846308c42b08cc8993b08c464e4d37865e058a3afc1350041112e6b28d588883112c220446980aa11a23aec02d07ce10b43af875d1966342469b4d8f847e09aa6c6c4b7082d046e08d80209b17141c2e44d8996c225ca6c3c3e519fd35ae6b5842c851f0a3c09f4ce580a633926c2c49311dd308e1bd85ff1845360e26784009b03049c08d4d59805a35626bfc61b0d7135f601d853106ed35ee11f826c9af3155c2c44d778612055a6bac32f02bd35ce120811a9ae3183c2c24d398aae34e2653cca7173935be26e81549adb12dc2014d6b8ec21d1a6b4c5371a99359e02f8b8c87bb0f7404d4d379a6e0d8a6b2ccab1abd358e6af852100621e2465983649ac3124c4d54d5f8a4215da6aec55f071d356e6288ca09ab30f9c67f4d578a6e0dda68bc4b7082933be054802099db1b640484ce182221e8a665c4d302a9330e1f08414994f2e840e08b96993b15840d84c91899a13ca644c33702c9321e49b816d134931f62b3838e971b15641c74b8380c22e0a3dac68919d91e4e344879283ab0c040ea42158b2208523d4c17919951e861808c888f3b015c661479786a22e323cac17319c11e163448cee81a31a3406847838a62345a3bec4d5190d1dee26e8c9c830705cc0c1418782e6061a0a5c14102950d7e1a7835e86c30d3c1b04367869e0d9a3b9c2a518f90df61a8837c834f05d40d3476f86663242358c68b0d611ade34586b68d671a2c35946af8d161aba17fc68905fd1d063448ca68d371a2434d437f86a20dfa34ec6890d391ad634586b48e5f1d04397475b8efa1dea39ac77d0eb51c0e39a87028ddf1dcc37747518ee61d423acc7950eb11c163ca87048e4f1e7439346e78f521b9a3abc7a90ead12be3da84ae8e531ed439447618f2e1d82001c7a1000513ee3c284fa8edb1e0c27d44af8eda12ba373c76f095d000e37380028ddf1bbc0014d4189320fe2650c057194106d60bc81b48e2b1a4438a467580ae19d2354c68d0d5133a63478ce88c4f1a4431341fb82f607ea360c68f0d811b0e34786c2836305e40d841af82f206ba0cfc177033d06760bb819c833305dc0cc419b82ee066a0d6c1790359165e34985968d4f1a3435346a58d1a1a921c7c359071d09160be82448d571a343554c7b860631ea1bbc35706ed32e62b18d408a9f019c2a740cd8d1e033264cc06b19711c4e1ab871285bb136c64c421f85860c14162421b84360b7410f4d558966105a5c4c3c506b211ec5c44d5380760f426a8c4b3082932ee29b8cba99cb07046724d4f87ba10126a6c3db08091ae62ae86b89a9700ec1e58b8a8e37151c38d4c23984615da689c3db082511a61a8846886cb0d3c1b241a982ea06a2672c1750a92344a374c5470dd11ae635c865e8533019c0bc829919c90ac60bc82b09a93009403a40e781ce0082234c46906f91dc62368767895e1d9c3ce877085630a441584d47812a12f26a2c06102c9350e1df845e878701a41e14441888212f26a0c35900d212141c74d3f89aa1172398c6cd09e50b5e3da873105ad) (q (ReplayFast.packedGroup 6 0x120468b4f41865e0a7279ec5db1e7a2d8c60b4f3f80d204fa791c3db082e178c7914f3d8b42176c6098ca5182d3a7e11f8e9e9e7704747144207814a169c1034f3983c207a402e8cc89e6f135c2de86aa9e6b1a3473c4d49864a1c846a446ef834a068c3774edd8642319c3948edd05ad3cce093826e9e0b0cb47824f319a9a100402086ba8a970f942a54f2f864a3cb62ed822c9e570f6c75e4f298ae21822793c63f0c6e39ca631c32b18c53c96190832514611bae3758074838f071c5d84db1897602641ef8db093db284c05089ec9e47105c2f385191c9e14ec2004f21897212d422d4f058d9e3b5a756c5551e0937a6756816297432e8476d479b8f361cea5d0c03d16f512a621183250bb612a25cbc4df1c5209943554b15962a2e846f48b28962b2c540e181c9172d3bbe2bc861493f73bbc79089fa836717cc0d982329db31a343c880cd0aba3b623d4c7a91345381e1908e06965b2cb45dc81bb17492c5658a81bd16313c8615789949e3f15842fb4f1d8d861b042f786569e371b540684f19815e026a78bc2d502c13c561c184189e27078430880909d7f16c475f85189457192c5154f11872e2cfa1f7c42307dd3c3e0d08b189a8b35140b14f0d861a04a405f81529e171e946338db69a1f343c63d4f09949e2a8c0e58aac9e0f15ec28c4f058aae1b12110c27904413c0e1c084129e03155c3304eff8ae2181a774c3251bc9367e2ed859f08461ed430282cd0f1e05943908ee884430c8413e82211b3d3bf602d813e9df71cac1454ef9801204fa77bc32b18c93bd62728df49de704cc0b1415b89b2056a778cd1709113bb6776813e9ddf2654155894880c70cdc0314eed848204441354eeb85ce09ca774c0d304593b9e17b869a9dcb17a43624ee389561aca770c2e104823b7e16a81649c0f19347034edd81d21ac276dc18b04353aee75d84889db3322c1a6418f831e09aa76ac4d706223b522ebc1f10bae08b276bc5e90d851aa62de86a89dab18f43554ed38bda3b4a203c4b1096e101a769c0ed19c53b460be865a9d171a4c0fb82ec9a933a2c11442058b4207b41024b578c52352216ac0eb16ad03a616a8223050d039e07480e696eb2dd40d68baa8c47064c3114ecf98ba025c20c4ecd86d2390a0d8c06703613b2e091812900413b2615689948d0718a43414ec789aa3aaa762c36908111ea615b894880c71ea403181649d87058c647813e9d83090c3134a0f8b42283a75fc3df0b2d196e12080208caf196c32b4ebd89aa100275dc4b708253ae60ab8159007a032a5fac15902ae00f45fa4eb799b209ca75ac24305d93ace1768c9b03ee1462730c35b1cc13aa61868ea8825b04b473f4eb1802e04fa757c2d504513ab609982889d570da42004097812e07ea754c2191d4f095c1764ea5866e1b120adc12d02b5195e32b85189d2713647494ea38baa181a750c0d302c93a7e19782ec9d3b053c7194c85861e321273fc30d031639fc1394e9b8b3e108c6358e169d3312dc2004e178b3e385a0c8c19103d139ce2f185e70a31399618781569ba70c946e9475d87261d72724c39d1ce5386e2a48e6498470e74611444b8752112a6fac3251be935a61ed8d689bbb05bc7244d49861a3772388c3b91a9101c61cf8070851f00cc3884117822e0a3a6b0c4971ac136de1918db68a9700cc2a54dbd8616386a589c3131625321626c8dbc8f2f01543cb425d85ee32120cfc539033d044e12e81129b3b011c6ce4e3589be38d26bec3cd1af931f60358c7c9d2f1c4c65d82169d2b056472580ca9d27055c0ac809319893a46095815a9b6f13946db4e8f86621b02746c33301da059a6b4cd69080535d609e8d749d17319c35a86b109560a0416b4e8981be041a743c6d5196d3a1606f81649d070c7c6e94791866e1b02252c4a509460c7c32587910d653a062f480cc9cff0b9c16d818b043139f60318d249cf713740ac428d8b8e1aa2109c33702cd067e01f8213033d0a2e14682cf051509160da81628227044c1224e7989aa0f6c66a4e7780b6336273ac47b08a939ce02b8c229ce302f42e44e6f8a420d8a736c03f1cd939762968e5c9cdb14e4109819a9cd718f41394e69837601ca733c54d0bfe0ea40de844a9ccb14740e185769cc7132c181869c8e7b053c39e437b873e0dea730c3590825397e1bc84129cbb18442c34e5b8ab6161a65fccbf0b953966027837c9caf09f44f74e558a7a1182729c47b053d394604281e281a3135c18880d09c9f16bc2dc85189c9b136404c8093097a0b7c0ac4e4b995200f47144e4982da2372723c13702760082722c4e30d16050426286e69c8710c424d845a8c770d5c1ad84008b6f16dc2d685188c6b18d431d85189c830cbc09e8162947313842718a3899f30cbc09c815e870f0c5c26f868d0b7a0f6c3558cf90801082e2bc838707a1081e10582cd040d38fe19583370dc538f61ed84069c7730e45a58399188538e606d838d083138de23b84149a4334840d44e35862e1a9a700c4df1c0138a626f8e289c670bcc70147858982372c3c24e318b7a1002717c6430539287e15982ad143d38b605d8ca89c57134436484f29c530c5c0ab421189a20842713c09d023a332a0aac0bb02a9389626187409c4707b40ea4e21871a174a0d6c0630359387e26884f29c3b32e463e829c9c370cb436583469c33) (ReplayFast.packedGroup 6 0x248a48fcbef164e2ff45d780ff076e070c481491981da03ac0b18413022e36c2489c6f50d0923f618680eb0656301432d46878d0e23dc47388f511f71934708468791fa1a1c47d428d862218d435540f9851a03e407e8b0e920f136c200443b8876146247fc90711fe1a1e6f98dbb0d0d244648f89131232244432981a117910a6614c848684c309846c042458aca0a641224ba982ee2ea2753ccb71d4d3c9605b80209d6f0f6c75e83bf082536063898eb6848309046c04f0f8a0a144c2e849d58ab20efc2c485050c7e117c09789d49dd718dc2d8445388a6110c68f4ed980760dda75bc26308c13a461308e9093d7130c26284c113d53ace31b871493ab049c010436d87b20da41b685d0889312cc25b863f0a62116221fc449087d274e0e48eb311a5240623f84a091f323e4480816b13a523e60b7816d11f1234e481816b13a9099e25984b708b61164097812704ce234a759c90517353ac675283371972058a753c6cf1b83321458c4c41861a3aca5e3c08502152ea60bc81de9737310462783a516912c761868dc08117017c01c808a84bf097c7534b1792820ab44a14905884e106c48241c997522c5c0de81c916392c5e58b81c317352ea65d48b5303762f1a594c49712892c662738ddd0d4623a20e5c5430aed06fe0df8bab1762072c58c41bf837e2ca40e08b1e837f070c0df8bd29d5f2dec10d8219007a3baa748c71304c6117a51bc4c3098228da741c30f0cb7326c32d82ec980308946004e7b817639ea6f0c42113f92ffe2d38bfe80df01bc7874dd789c211b2007c00f1d61373e1ed80bd19b936d620e8f289b5b0c7c39f8de493af275c7014d2d865e3a1265bc0df1911275e792871c91af37d464f8e16916318c46d6429589b22c4a0cbc32b1d09063e29e86408107020c5098197031e0cdc0b1879111621ea414a8bdc831f063c458c083142629045ee8297990a0b020c7c0831426065c4668791066e058c14b8135052a322406685d50d1e22c45ee89d7061e063c469cc9b05a9233619b868f062e326c76c48b1919a235c4698db511612df614a82c093af3d844c24665852a391c77086651d6d020e04186a2851b03e45924083832e0a3404143298456373c145428d865a3d92008c0111df908be01c8086843f10441e840838d46065c1968cb70d46065c196879102c62724117821f138e257c0cb832d12e6020c748422f9392257c4e385a1032e0cb44eb89850c6208ba041c0cd0baa07b42d083010105087e1948091052a087a0cbc9cb1bc22df40cb86a3138e38d47008ca90a6a166404e8b6112e634b414689b7084612a42518e829a5b271c2ed809d0b320c7c4af82f31c0607b460b871d0b2217dc39085cd0abe3cb406985d28d6f0c8c32986b71a5a375a6f0cb7d1345367e0d082af1d5e375a5bec197143b0c2c5be44ab8956378250cc73f1b6d065e4e489c7143a065c3518f3d018a26dc5b0859f098e108c4b98a190bb63d6250ec9c7032e1a8c79e80c5136e0cbc5b08973143a367a79ecb6112be3cf44b94c83990634427acc4a91ba2181407882cd18e1065e67e81969e7336ec3424c7598ea08aa124cc851309065e4e3824914260cac0cb8e91930a384e1828348832f25244af8247032d09261958249130a275e15f8e128493284c4e389c913ae024415182491b11275e15e809084930bf44ca8f6713ae092434c49ed9eb21d02399c4d9062602fc748424989561e920ccc32b02c5065e0c08199032e16844f6422f983208bc60941ff85f207fc12682490e651a662d086989dc708945dc4edd85e209526dac2f71ba13296633868b1dc63b72523c2f70d3912ae17e8c671ec612ac6da46218ac61882521c3db19ea39ca509c30916f91a663188698942313f429c8f388f671ecc7034a0f994a16447b445f58bea290c50985a3148d17d62fa859f141d17d62fa8a109eef326c26e877b07b6323c76f428d862a0a32783c31505d916062c08f069eeb17a475245d98a7217222b6c5d90ada181a7b9c4d5097a0fd61fa84609b670c846d946278472094a21dc43b0c4d3dc626b8cb49bef0c9c6fb46b789ca1ada7b1c2391ec53dbe68f84889edb0bf470b462d8c5a1e027b5c17702f207827b4c4fd0bed3d9e17d8141132a08e464a8f630f493d9618383489ec71a2c3268edc9ec30acc4d1461b8c3619827afc5590a313d763638e809e4b319c6fa4a3b81a635d250ec31d064a28ea50ccf2514320c8c50e4cbf8646194c6978db68e671ccc3d88698845f14d465f419796de065c5d2422b845e0b441154f5b992a3d6664f8de49eaf0da42cc84089b43011c6d04f558a5e1902008c0090022021a6d6c4cb1bbd291601f8dac9463006400580c8945729145158a30948b19343278a449ea71b8c0684ef99ea23be4065420985e608227a8c00f000a032a617c455185d290676489a28beb169c52043dd81da0f6c2fa841683f307e405883dc8403080434c4cbd86d232f23cfc72f0f3d1ade32986b68ebf10c424d84d506d211620d9c5070b9504e609c875e80cf03b474681b300ce08ca75ac6911d6906ce0d982369e9f0f6c6794f4d89b616f46a64ed989be380476c859101993d2e1ed85e9082d3d26218846108ba126c65d4f478ed211b27a2c4390979063e1878129031d3b7e6458ede919b322c26e88cc9e87327c7744d17897a)))) (q (q (ReplayFast.packedGroup 6 0xba402d8ac319720a740ed847d123e357410741db83ae24641c88ac31972076c3e88ac312320e440eb8cb911f2076a561c1db13a62462522ca45073a0ea45664a4595b60e5c5674a4395de27563398ac08fa31f4456149d3954e0e7455441db83b62ab248cc1db12322ab248dc2e502c524660db81cf03ae246c48c49218ce619c4561491b98f2246c547491f878a11f45c1491d8ce62ae248dcaa319ca2a043478673157219f45558b8908fe2a9c32d84549233075c0ed8743155a2a8c33c8ab50cfa2aac2268aa50a420d94228803114ed244655985ff155124162ff8aa711ff157c55948fd8d261a440bb83570a7e146247cc67d0ce22b22469c66b158d1df63be87d18ce62bda3bec44d0ce62c2a38fc5210a3e2b5a1bfc37f1242169c48d437f8b46168448e405580aa11ac1bf471589aa35b4230469f899e13ca30bc5c10c2d1a1e1ed8cd2831314ac0c4466584c6291232dc277194118fe0dc8bb88c6f09dc63c8ca08c4701640444367804e39a2106c553041906260c483668c3b343477345bb86161b5435445b9854a0cf22d7c5f10825143e1598dac88a7170c31c86aa888f192c239443b864634c21c2c30d0d3d0db60348e1c85cf11f408b4273863e0c7418d8a1a84e32ce41d48b5284db2de46008bae80830104133c0df0215096e2278ebc84b32ea42c4420f8976105a0fbc60f0831045e034838e80df159c28c40458a3207dc75f404180823a9c27380450c1a3b5408b40458082011403784e70832366c2504045808201bc0228ea709ce045e37686de808b3b5431e84d70b7a183420b84b7008a045a037c0411d4e139c0374117896e12cc22e406f8dda1b7c76a863d09ae183420b8419096e0e041c2806f08ba0ef4230406f824e19ba024c4e31bf1005e00b80090195010608b830d041e0cac1a1820f065603ac07280410c1a045c18682610bce103c75382b902c6012426a8ebd06e618ec52183751ce63b4403786650e290126020820f0656058c15c8231057e3a9c08b860d061a321407585e70822103c2f6860f04b60bac1368049061a098412c82671e4d09b61eb83d50936111c76142599d220962133c01f1bc204fa130c1771b75097e3e2816f100d096e18682190c46087212cc30d1d5d095e26f86aa822f01043068ea7022e318c76a84e70dbd06fe0df8904822f083c15f833f060a01043068ea71daa321412c84110c1e03ac0b1811704ad083e020860d09ce3a9c1074259881e13547984257800e03e42c9836c822f0f5c1ea849b1b3a113c226811704e5090e58a825f155a293c120c1c3151d04be25d8412812f0c3404b826d04e205f40978ee0812f0c3407580e502ee064c16a8ed11e6501060208c63190a03b40208ea709ce1b7c33383111daa18f426b8f290b5a322c30880971d3e090c5d48240848706b40df88f8848309d4796415b861e056a107ced50dbd032621a82408093032403780490f89032610d8b7b043200f4175843f163901be0ca8256808303b475384e71cc209641868f290dbe0cfc15c82bf02c606b4020806f0c220324250847d08fe104c2b484bb193616c41218eb2819316ec18680eb0936115409f8cd9022e0074064825704cd03261c1856880df010424784e71d4e096479486df057203b415f81ad067e058c1868e61190a039415186150ad63adc1e1825b0d7a104c25084b7097604dc1308ea911fa0b9c09782730c521a1c024c16b164e24ac493806f125d01062738ea704b23ca436f833f02c60afc15c830d1cc2321407280410c22170421d8049019200f465d820f1e42187422f40499d2203b40d6830d1cc2321407580e501f2085c17382eb02f6143c723812f009209cc22989d30b27125c475450f854604fc66c8d61001209cc0e48d570c52384446988ff169211261d88c36887716ec18680eb07ae0e0c1c08257027e336408b801d04cf3bac1394041861a398407580e50c2a3adc12d89d51d22104c10d8b7b09760104133425b861a15e42bf825704362dec10c803d05ce0bac58e86371881095e18680e502ee064c12b82631c8e0b547458455087509667308c8501d6039407684e71b820c1436a833f05720afc0b1825b0892143c250847d1d9e104c62e84bb07b636c42e8865b04be001c12c85370091143e0b18c8501d6126c09f891919b2045c004840d0d76143c67982730c7e10fc34985d08893096c2478dc1057e0cfc0b186d5060a321475386151d6e0f0c003891901f2126c1b6c8ed11ee23ac47a84e308361e14470425b9b820ae407682bf035a0cfc0b186d5060a398407580e5089218441b685930b7216bc04b871f04ca096c1768f2119760dd407c891f1ac2125c3e88e468e3f321407580e50efa1aec768819b01f209cc09387c105a9164e748891f162a2ca21b6c3d906da0dbc34985930cb511266e082b901da0afc0d6833f0daa0c1464280eb01ca0a8c75386150ad63adc00380f90892361422a8d430c5223fc48888e117fe23d2224ce6108621c7c4ea8413090e11246bc471f8af21c7a6a1c16301d6246466c8d428e3f10c41c0871f1d9e3ad43304f2d81d6039416a865b086a05741204f298b7e3b52708c4e9039224123ecc7d908361f526f0c35d0a2a142c33084869b7705ec10c4d818a721742482c9051bc2240a5fec4df1952024c74a4bc98a5e14cc1364b2782d6) (q (ReplayFast.packedGroup 6 0x2be23cec04b160a39b453745298a4214a457e477d8dfe012c38cca691cda2ac237fc53300f2012c34986910d1a1a3c0bb83e513fa2154504849b093e146450185570af2192c36d8b0c84f700b413d46498c222bc20a2c67914d9050e1bc812e8007050c0a280028b53010c5f541d98cda2ad20e8c04b033a3c8203cc39103a2076438980790b520e7c1cc8ace8b53295c1c98a5280f307441c881d90e2601e452a889d159907660ec8391009615946ce88fd0aaa162c2e08eb68acb012c25d84b5080639b420041d98aca074403c81d914b5159603c81d1068915163518b1911e10d1653e8a57074a2b6a0e8c2e503a2016402d816684ff2b8456a839315d107461c8804b1b5501e61c8807903a20646025819080f301e40e6c18f155901e60e683b7077201e41a286730cd609fc2be8aec868b0d640bb84b50d2612ec29f862115dd01e6348868f15a60a0c03c8ad8850719cc3358abd0afa2b5a0e8c177039a294c29f8359096a1a4c25d862114c2063c52d8a570766296422681cf8cd6297a0e6c1cd07520ec41c8804b0322295a0e6c04b031e0d1452d83910323017c6d5418f82ee14cc33440558d221a3c2b1805480ef118c7298c7c8097073c02581d100ee15142b388fd031e06441a28a5a83230ec41d48a56831f294c56a83b7159d01de0c7807715b6012c0e881cd031e05dc037853d15d20a0c560418f809601dc0bb818f0a7a01bc553418f8f3a012c0e881b702ee063c0c885450ace01bc47e851b155a18042bb8789196613e4552454580ee2a9a27cc0291b0d06460c884f78a722ac20edc7190f1106460c88077009607340bb81db00df1a4c348835900dd064603b804b03a21a4c348817715c22be41ac85670a7214620c7c04b03a2073403b879d0a8223f40e78177031e01dc34984bb096a05dc2b28545154e2ae455883590a7218820c7c18f0c022ab20c7c4bb096a166420085410d261a4413483e5031e064428c835907aa2302134cabd15aa19e456b418f897612d42cc840109ee13e401483e506c61d1c3c685a9155a15140c78ae3158e2c2c462867d08f62bd20c7c631096a1a3c25c8a251446192422c849b118a2bfc33c8ac880ef01dc0e7877d14a61bfc02581d114b6151c0e68a51036e1a44346867914be298c0c78269150e29242fc8d628efb012c1bc869309761a441ab853f0e23348c20946ff809607440e7807714b60de4388407780ee159602581d1155901de025807711fa159437f86790cfa1df2465c5ff15651bfe025807711fa15940e6827f159101de552804f036e01dc37f871999661c62462c6910d1e159432f404b80962a3a38fc6910d1e01e238dc35702ee14fc25a86930976188454f857d0cd62a72025c1cf0096293a388ca7d14ad01e62b1847b0cbd012e03c871100960e94026871a8e331484462404b8e2231e43c380790a92012c0db81770afa1c641ab853f11fa1c7c28fc51f15691c7e38f83b7120a15da38fc693097612d456d8aed0c4231ca38cc04b0afa1c4463c87870e321c0438b8cb300f206dc38f88cb076e24661d88ace91972a942a48577009a00a4737807308462aa2462c3b119611c460db804b00f2152402681a904ee1a44347857d156a19ac33b8ab91556198473a88c5154d15f6348868d0af91ba647e804d154e231455a86e90e21231628f866b157215745598c2315511c4622b844d14ee1c4455547a78dfa34243d3820c8afb098c0c7434587562ba20eccae1073e2ba203cc04b03b22ab2025c04b039e079a025c79d15460b7c17282e9009615ec2ab857d053a01e45438345114b263c156899c913f287c51382a9144101e60bb85330cd22a9c1cf8a8715e1012e0bb85330cd21e74551804b039e1a4c34888fd0a3201e4553489d87562b6a03cc0790732227c55c82e905ca0a740db868f114a23142c188cb0c9a2272462ca871541229613e88a50c961d4244fc079073206dc34882df05ca1a34347865f0cc2119413b87511016160c4628aa08ea3356c1064079836e1a443478a930aa601e456c865f0cc2119423f8277123232846288e5880f32a4c2a981b705ca0ba4321807904fa0a7438c87510d1e2294027864b06fa0e7c567479d839e293a334c6930d220d647af446b8d2612ec25a8ad9159a0d6431043eb8046009453242838cf22bb213fc66b12421134563427b87d60d8a03bc3b11a39015623d866880970ba4172829b039e06dc25c81e711a609ec2a0857b0aaa1564246804b150e2c32025c04b05ca0ba414d8aa3154e0bac17282350d1e015453f8a9b04fe11ac1418a2f0bb628b202ac0770e321d4402a8a808507285c3258a1a84f705dc17482e50536073c0f3853311a61a4c34888fd0a32079c25c8359091a0ba4172829b0f3a09ec548828314c22b941cc8ad885071a3c44f827d05062a0a548ca4d152a0e64549479d86b20ba4172829b036e0e442c1879d150e2a8425c8359091a1a3c586827d113f2294325889e950f0b7c172868d0d1e23161a186dc8f3b2a445418abf0f3a2b2213dc4b906b2123417482e505361a3c44e88c51196194c5648a9f04f62a1a48cc91914b22b7c1cc8ad29233246452983a3159924661ca83af14a9234e348868f1e01076e0ed8abe841f083c56486791615083e33988d283b719e457141d78ce62af20e7c91b12320e440eb81cf05ca) (ReplayFast.packedGroup 6 0x22e01488fd0aba012c6d08a610ce6294413181ce805b00b4527804b005236742cc82eb05be087404580290096011c25d82830829022e02580291b3a0f0404580bd0e25050e2ae812e805b16640a1802c833729b4538867314d5050e01488fd0286063c2af8614828700a447e8145005214fc1ab869102ee39cc30a402d805a01b42cc802911fa050c0e6819d028a0f5c0cd419d8bfa2ab42aa8ab2828700b403685990ad618040a1819b805214fc03c804b097612d425c87131402101478486650b5234fa0a1c56b005a01b401488fd07060f5a028c5a908b900b601488fd00a2158401683bd079215040258da100f2050c300851d01e615dc3c38d09154e19d45474143805200b41e48aac81e701b417582e504863c22028c029005a0ef4097402d80da166401488fd0096368429f807905d612ec16f82e505d205dc389825b089a09bc016818f039a01bc2af86150c02090c500402d825e0b7c014844d0096368417484bb0b321c4c12d826f1b3a12d420280bd00da23f403c82eb05ca15542b080ff0486240a014c22f031e2ab40bb822f005a01bc29e804b08c600a40c780f300da01442b2807902860f9455a819b1e120a4c668419b93fa19ac1ec871f1571050e0bb822f005a01bc29e818f04d208bc016804b08c60a4c0cd402d954a0144014807901e608bc0c78aad0c0213e465987891c362a3a014cab1005201440258e6d005a0f9c534402d82ee08bc29c818f005a050c56a4029954a08bc0c78aad01e600a4036822f031e014421683d90aca01e4025868f0a4233fc3a18cb318f21e240e18a09033a0d840e885f9039506760e1822f01e6067454c8549009a06a413b864d00aa30420cec22f02ee01bc29e819c885b159403c804b13fa070e117818f01e605dc5568ab1038614e40378a8e81e700b4079818f154d03ce079822e850701646c8422f805a2a9a079c22f155a03cc52741d186b21a4c34881770a7223fc28c40f385060d642b2869102ee074421686770ce22c14585836101e6158c2d8442d86b21a4c25d84b502ee2bcc57a85390cd6188457b42838072012c17283c51716058a117c22f050610b41b18afa86cb017c1b2442d80720d6402586930d2205dc559855f0a3214f402f8ab50cee2aac1b2c3c501190d8e172841102c90a0e11783590d261a440bb8a5b14ba157c28c853d14be09ee335867714c21c7c52c422f949e01442b28079045e14f42fe85d50b3212d425c8aa50c2a0f9451e83c508b108be02885fd0baa16641ac856500f21a4c34881770a322a9430a83e5070628f20cecb050cd61c7c6084143850611aa028c02d15b6063c5748051005a2b6c0c78ae906b21a4c25d84b502ee14f4310857d148503ce349868d1b010146576866b0cee2bbc38f8ae6805b2aa40258143005a14cc68a860f157500b6552804b005a0f941f3805115f239b4536405182862a9401683e701e500b6556856500a20d840a18aa506f201e4025819d193a00b46ac87430e8e34243b080fd0cea10b43008a9880a32ab40a1805101e70de425d8415005b012c64e8a69151e00b402581c3149e0164117405182862a9401680f30c3217e4028807900961a445588aad14e6149413d8c9d0e862a3c68481c3038208345278aa308ca0d2c35c8d1881e7050c3068aba80a30144079875c86c31a4c34685d8845f040c117419d897610520cdc28315b105162aa812e805b00b455240318c1e04ba016c56506a201e402586930d221a343478177005a00c40a28525033614cc0ce83e513fa281c42a885314120d8c28c87430a8215542ab8579140a17f42cd8b090c8a1dfa0cec19b0a660514292802d0062047403c804b1e420d943a1874b1a121c0c0ce8a5700720f3c5c58d79150a1e5c577419d809e01d20cdc02d023a12d425c8e55028a149401680310aca0d4403c804b0d261a44346868f02ee066c0ce8ae907ca281c42a885314120d8c502859b0a321d0c2fe854118f22bec3bf8d230aba2a5c57f8651194106760cd81450aca012c55483e50c0228120cdc02d00f217e40ce85f9028a149401680310aca0de403c804b0d2205dc57483e513fa21541b183d50e8e00e43c6819b03fa16ac7398afa828b00b42b280790d261a340a28aeb0a7217242fc864915d206762a38d62828b00b408e8f21005a04742b28079096a12e4230853d0afa05140bb869109761a4c025807906f214f40ce849b093221444fe89ff0a32107c50085e7082506762be853d06f2012c34984bb0d220b9434782e9033a190c1b08857141619344fb871105390d8632186930d220b9434782e90c96193c42d89f9053a0d7e691812e833b2ae43478d3915590516349868d0d1e151c6b185f90bfe17245838ac516061b6c3398d411afe3042016c56500f2012c25a868d0d1e12e453b819d08b22aa40a2802d07ce27f442a8a0906c2126c24f87431966280c63c87890c9613dc294835f0a8e112c2fc86db157514a634986910d1a05dc29985190aae15e42e48c1089ef01e427b86ff06bf1a3c57f88c508aa196c54b41459552012c53b819d097212d422c856500f21a44346868f0efa14a40a2859907ca27f4504835f0936127c6598a030f12192c27b8b0115fe1b6c35c861489ef151c3008d5e828b012c0a284f70b510516025819d0f3a1df433c8e6d028a29aa33ccac50cf2))) (q (ReplayFast.packedGroup 6 0x1d42a7816280eb2aec34982eb05ca1a3c1f380750ab2104430782330bed01d62ac84b509720f0c1f583c3096a1a3434783f703ba06dc011868f15562a3c5548a891566293c558854d009a0ed4013858f0a4e03d45398065171a01d465c8ab903b206a4336864d156a23242978668835305d40d4889b14521c5c322878083b31a4434682bb1eaa076203ac0231512009c02684b90916234c13b8d2100e90f0e1e1891a87cf0f9c55d4029951e2aa455880291549112e0118a8f151206ec52743e780621a4c25d868f082615541f3442d8062162a1fbc61119ed0fae1df8b8508b10f4e01b83f6877b13f432f4115822a323c16c8156872f00347258e4686f7084c2428418831b003410e8219012606321b0c68d0d1e1b72056c00d015a3c921adc00d016633ba1acc943056624fa1abc2b919b50c8e2718df484bf2e047718c1683a32dfc5db82251829071e1578bc2838302e410b4191833a37ca0c7c6cb19d101e665380790372071a0a1c4c301171d042498dca80e7168c6e9401f872e32aa00dc39d076e2cd2006c00d1cc1005664f8dfe801b005440e801f09a6322c2798015103a007c26982df02b2022c01182eb00e6003400d860d0432050c065401f80e6005440e801f028b1b64648401f900e022c00f4079975606f45e9401f8f8a05a43f540158116097c04581d10382138c0c7807300f21754285801f002a003428a801b06560d5c1de816306b20d6c0658f6507d6183c0c882bd0cc204fc0a2848f09d61dd463386b5064a0c8c43a4191811607440c8435b8e920d6604583d286af17b4039434b86563a1a0e8c08b0f8a063c21081d102de22aa0e8c421031e070403985ed10fa175427183250d6a1edc63481d106b200341ab835b05060c241a588cf0656058c1f583490c1e0f546cc8741057e222a1adc421031e05ac42141d18fb2108421388c0838301cc03c882e832300541ac800d06ae021c1bd83d51015063e1ad83571d7a022c03981910b3217040c781c10c1a284c1b081d10fc205bc45c41d18986074434e436186ae0d6c03981910b3217040c781c109ba100c04e860d142601e43d287ad18ce053c1b08871117e38cc769888286c301cc2ea84e30d6a0c7c19285ed10f5074617b830110c9070603980790baa2134424883509c6130c18085ed0d3a20e43d283251bd5063e0b5808b0f8901ce216807306c2063c26680730d1e0d6c26c844103a213540e0436186c210b40c7807309da135c372436186c210b40cb83d3103a133403943d387a61faa1b0c36108590d7671a84511c5107461ad835706ba110421f81d0885b144428583e6877b0ef4346834a880b008c17582df0431063e2858511031e0f9e5b085f687a705ac3e2418f831e0cdc1fc881d0a16140c1ac835707a60f442c381dd010a0f9c12f83eb86120d0a1f3c33707f2207400f800d0a2a0d5c58c8dbd18ca04c47aa845e831f0fe440e818f00e61364420816b196e1f521e4c2f71c2d0ef625f8c8a86f70d641ab837b1c760e5c1cac3a5166d0dee1ac8357186203ec621436189b201ca1afc3150b7e3dc21a5c4c30982233a03cc35906b601e2141c6d5142509ee1568d0e848739ec6ec824284df02e4084426989be0c5c70086a904b5098e09884608323136c0c8425b8b7e3a520adc0bb02b5090e2e68e0083870c140e1415589ba0552117c63d03a3135c23041cf8dc6020a0e6c2f71925072e26b845a838708fc15c826e83831444281800d003620440e087eb0292070c06785d116e61fcc2d38828838320442888503038221240e585d1106a169c5c841c19022003400d81c3019e07045ac41cb8fd6070e40e816d19fa201a0e0c0a70fe5067667384ea83230d6c1ab8e30831f063c0ce839b03220d5c5f0419d86ae06441ac8bde8323063c1ca83a706b22f9a0c7c357031e06420cdc1dd012106461ac8be8831f2fbc1c98be283130c1c69d4033806606220a2c35906ba121a0a1c4cf0c7503ee1d88f1081e7132c39a8e6281170d641ad80df082901e62f4841280e71a3c645404b89fa141c2e640478a4615da016c3010b42130c34e4029872615442a54023955200a40258d9d008e008c01683cb0e260234047805900e302f4084402d805223f40168563028501467a18e62809f2a3c0e08aa2805b00b402788f9005a1f44027c023005214fc02584b509720d2c028402d804600a401683cd155900b60148023005a012c02384bb18da0232016c02907820642011c02300e2008c5538177005214fc037804f0e3600a447e855f1196012c6d0808b02ee14fc037856b01e603ec1ab84b50d2612ec310804f04c600b42a08079009a066c03987010f16147c2bb408b809600a46d0804f04c6008c52a8a5f031e09ec52d404f8046013c038c1cd154d013e0118aa7005214fc1ab8693097612d40bb8621123a2a8a011c3790d2600a41ab86910a7e0d7c016802911fa012c011804f15622ab4736855514d201c4559404f86f2051452d40238116293c2b58379005223f42b4802d0096368403c868f009e03cc0ce81c301f601cc011871881f700b402580fb0e31070e37e86370f4d0676016804b15322a6c736837b14cd022e0458a8f009600a46d0856b01e60de403c86e8833715ac014853f009600940cd8e6d182229ec33985a91589066e014853f0096008c1f585a90335) (q (ReplayFast.packedGroup 6 0x2c00e84d506d2100425b826288f70d045d487ec88c72e8c5da81bb16550d8e09f8198833705dc5d2401f803e065c3e0407d80f21fb2018cb1f03762eaa00fcc9b0612002c00c80ef018e118c64d83090016006407780c70a2614140bc801302ee172c787803101fa03e45cf8bad003e2f840cd8bf1037a0d8c03e80888337144c28280130336364a00fc177173e00ac00580ef1e1e0f8c28985050b9617e400f847b1b2e066e023819a88f705dc5cf852b005605e45d680ef0016004c5f88549037a369c655401f82ee2e7c2958179175a0f8c2fc8be70aa6344c3058bf1037a007a018c50d0a0a120c07c847b1a2600c42068d0a88f718345b7446b8db21a7a231cb6701fa2fca22ec631108d116e0bd817d060e0bb2229c8910c62236a221c88f0c622352216c7dd0c621f321fbc32b05a30c2c64d42098f5a1ec40a786fb04120b4419e43eb8626032a1f4c80302d21f9a1f3c133197d0f0e2898505018a0c4c2e4826087831fe41528802877f1a3418b8c9a86ff1b8c65a437790be18c4436436b8ff218c44124367863a09721b2c81f0b4220921b1c84f014220c21b0c5ad0d860b641718cb50966165a1aec5eb0d890d361bf890b121a167c487434583c201e442742eb8702174a174c0df02c10b9e19b8c8903720f6c64742d586660942158c2f10a1d017602e86c0853f0c2426980530522055a14ec1651a8a061a14dc6590caa0152148c19904821bb2146c4db08a61a34343843307b6105c2e9828d0462110c355428d87b6105c2e982311d7909fe1958f7684d70e0424442598b323b52128c165001a058a127c4d10d820174361424d8c620acc30e424b8be217bc02a4241812600f4006423782ca0b640ac423389a20c5c0ab80531c9605940b18093001901762ae8cb50b220172118c5910abe015210ac68f066e323a107c36b0182100a006c00d18dd01160068044841b00341464097801a025a0f2c00d1d05076e0068eca8273003409c41d9801a3c5a0ebc00d1e45074e0068e72838b003478e41b9801a0b52073c00d01cd06ae0068656830f00347494173801a391a097c00d0b6d046e0068e4e81ff003431a40e1801a331205ac00d016901de0068c0480d70034678405d801a0d3202ac00d0a3100860068020809f1b6c04140318076017c1e0838f1cf20dda013c6d306ba379a011cabb004e00c40dc805d00d6013c2b5802309760b7c172868f05d201dc02a8cb905ce11f414e855f082e247c0f28187089e09ac22680ff13de05cc4fa89f3076e194c577405580ee0b94174829b00aa0384226811b15de0ea456c411b82360ea44ea411b889a075a070c07705ca0ba414d8055041d01de01182e905be0d142b58233089a0b9434781e10686352c333829b041e350422a406b80ba00c42b5802700460784035407598fe2672035c02700620174027894480bb01dc070807700ba2aec0138031037201ac011869305d612ec16f84b50d1e04bc78f860d0432105408d8d4d00ea28345588aa907d229a2097c06b025d046e01a8dae80ef2aec013803100ee06e202ecabb004e00c40dc806b00ba0d1402e80e1806215ac013802303d23c244a2405d9576009c0dc803100460b7c17282e900ba01dc1a18d671a6a09ac04781ab113e2a8a03bc06b13a501be0068d4b0076046a035c1c50ace31f403582e905ca0b9c03b847b053e32642b581d902f201bc0e9853700460bac25a84b903d208dc0708d3508c107660bc806f0a6a07140e9c615150d07161748c7d08f60b942b382e7053e32642f68a86837300c40138aa30cfa2aaa0b9ca610046292c52882e505d2293414e81b91cad00c6556802715761a4c348868d0062074c7aa8a8703b6008c5518a8902e6293c55481c503b1076e0068ba90b0107664f883ab073e2a941df8aa683a7003401186930d220b7c1748bc903a619a428c855b03b2077c2c541d98af610b20e9c50d04b100c65568abb004e0b9416f834306c21a3434786df006235046b241a980b604446a0813e82e7008c5518a89049a2ad207fc02301fe2a2c546824f14e903fe125824d04a229e203ac023151229a41018ab0805300a455340478c22172a013c0230352009c2918a88804f074c55d802700ea011c0b981a904822a3c0ec878b0e0201340118aa9151203fc1b341d98a9224442bb41d3949e06a455d8075004e011c25d841700b2037c0118089151e2aa45448ab3007600d45528e6714d106a603a8aac82e701d4556807502e62aa41d98aaa830f061c1db83a914a5061e48c8a5682e72aa40d483a902e5011e5568aa9008e06a41d983a9155605ce552871f089a3462023caad00462a2454781bd0a922aa43488363154e05cc650875118f211943c386b9008e2ae4300866b1562085455a4173955a2aa41b18aa700462a2454786910d1e09dc6518ab90ce219ac3278aab156a08343a78215089a32cc558854b1549009e01382e502ca0b94118829102c5009e03a802712222ab2013c075025e008c544817315662ab42a1852303b205e4346806f04fe06dc0e98047149e1e2438781db004e061c552853b0a6e2ad455886150b1e28fc463862c83b7008c54481db008d09fe17282b102c507660ec8aad15520ea45524233948a09fa0eccaad155206a41db83b3149e2aac01d81d306c906a64e98aac81eb1834507407585ca) (ReplayFast.packedGroup 6 0x1f3c29283fc826314a43f68505001605ec009801d0a2e05dc10b83c1003e148c183821914620ffc29582bd057e04c43208f4906c514ae29482170782007c1838cd6842f1fb40bc81770a56007c291832b08b60c1c67e8405042e1bb4308810303c514ae40185298672110c1fe45279d4e3a02292c211037a3a12291c17b02ee34ac00f4521904a1fbc2d3880c8a3f07b4797451d8176137428cc0df046d145615a867a8a231684312450b8626326a1f5c4d3001600640ab83eb1995141e3d587b10e4e1bec3b6450385660bdc12e8d05059e163227fc2b3039913e61998242806305e40bb80311739111e1f2854b0bfa35aa1e1c4330d0d095e26186311a1a1d02004c31704ad00160048005027d0d86272844686bb05f41e1420f89ba083a07dc3a901f50d5e3638360866b00dc6cc4233877e08ca112c33506b9080e193835683ff080c0ff4221844a08820bac1750ddd13de6a28ec289e30c846cf448b8d163522243c00f1df101160e9804488bf0be434c426b8a5a2842033c33300cd0816180820481d30c8407441c58662071202ec30b065a01720c7c431093609aa02ec6cb00ba063a1fbc6c70d51093e364824e82fb0fdc0be43fb87f6200a1fbc31509150fa62e7808887830fa43e7417d82f605f40de824286930b6474242438d1a3c1a0e0c3130381085e289850502f605dc10b8e7104c106f61e083370692144c28685f707820fdc0de86e309a2004c00e86e309de0cbc17480df027e11f420c41bd85b2090c1fb8e1f07f9066e0bc819b177206f460643fd87fa200a22dc45b003d090e1e085130a0a090a1e0c07d0f81096e5cb82c084ab16643718e0080fb117c1df832f00fa0fdc1e088af08be0efc12d888504aa1edc199833710ee22ec19188b3070e13c212dcc8508bd0956392825b0c5201f41e0845f077e09542438e3f1c01121e03e83f7078222bc22f83bf0b32121a12ac3f7113208e422f8e29023a13c4062886305f20aa412a44f188be0c5c26f80ef0032122c75c425b88be0c5c26f80ef00321aac2788f3704b513c622f84df062e1aac2cc807d07ee0f0445783bf090f22cc2158333066e121a1e0c07d078112fe3268ca489730a9411c8edc891716fc1304487917621dc459848389c6374a03ec0ef0032134422f831700fa373436986a91d2901f622f83bf065e117c2418c8500f9121624e84ee80fb0ce407782c100fa0bb62e782ec80fb1434282817902ee161c03e4483890a1b5c36488bb0da6117c1df85130a1a145c1978333113219842fb84830c9a3052132c2650581121622f8e3509a2200c2788db8890722cc43b85db1175117e1f483f78d1a0fda22ec64d03a1116615b8dac8123098472e80908887350422187e702d232dc3e041bb814206ea221c7e70886145c286865f02f205f422c82a31e811166415881308a70bd46d6444388860ab43fe444390560c7c2218de51025110e3f382f5063e1cfa200c6cd1d010ff63f3816d10310fee3e083c182de20621bbc61103c50d961128bac869305e40bd83331b8d0d1627186b486831a2c0f685db1a910bb6286850502f2002c0098177011216140f142d18d1e0cdc64d425f8802303a11ac3c10ff906060bc8177174a18fc5ee40478baa097a00fc32b003d00a621e83fa803f007c3468825003e00a428285170d1a19043478ab50c62225400f80290a0a145c3468641008e0b7c1a4868f05a21b6c55a8631068606042618301004612ec25a84b905da3c3c11a8cf285db18c401184bb096a2ac42d38eab111108d60bc817b0b323c3c306869d07fa08d43d2845910e6319c24d8ee91119060628285170d1a1904347850d02ee223c22188d9151a060442c82bd0cc222843268b0a85a3007c131c023096a13fa023c0290a0a145c00f868d0c820ddc55a402998ca098c3f6801f0a1a14142c4868d0a2605e40bb8a8908962aec5ec83c7008e00a2131c2d104c6007a168c2bf1ed5098e3f6809182f205dc5568a89037a2a3a00fc2d10a0a145c00f826301220bb464d830506120d043208453068a166430c8364868b143428281dd0b122f641e7845e85db05ec0be8345060a0bb21a2c09102f605f41a282ec88a7002c00e8130868b0d0428285170c820ddc60c409184c6007c2cc850d0a0a002c00c83430612114c4368345012221ac2cf88670b0a120c2c34091860a217c4368309106602441a2c17902ee0d12048c17902f605f40488ced0d9e183c4348c9510de08d43d284e310ba319c1928df30d6638bc430445386860c2418282ef02f205ec28b817708a601e40488f55090e33b4367860f046a11744498181056a2e7222ec7f9030205dc15a848508ba2e9a243c17702f201e40db850d0a0a161a229c263003e0bbc1828309012220943f685a10a2e3dac7aa84870a1a141400581770032114c2c28401010a031a243cf6b02f205ec67686cf0c1e08d43f387f9090b206441584e3028205e40be836b0fea31ec0f683250f4a10ec63387fd1c5e1aca241c085079a031c204440196d6080c5d1426384c6120c20041bb82f205dc5ae8b0f03762d6a241c30508f7141428b864108c70dac60c44018692098e00f817b02fa0bb400580190612098c07780c701f1098e1a08309060a16640bc851702ee11ec03c8f5502ee05e4231807917521434282800b00321624216810d019e))))) (q (q (q (ReplayFast.packedGroup 6 0xd441a984e50c961dc2118c48f099205046a081990266205434584e506aa0d44118424b89321d320cdc74d0d3e0f6c36e84411c5103ce16a80f3105a0c7c6a0824b102903ce0cd80f3101d066e2e782e70336344a148cead0b09066e2e782e705aa0b442b88e0b099e1a3c1a783510e9a0f6c65b82910be2066c176842918621e0c62142ed8f8e11040608d6e85cf32242088eb0852332dc0a382910f850b7e06a803102a90b467058820853b021c0b040ed87b6133c74680ed19c6174c2f981170902008c25e424b892a0a32079c0f307f106361898cc7015e055c05f818c81e703cc125882c81e703cc740829c81e703cc3668820853b03cc410424b8932092a148c1690fd1092e247824a84ff04cc17442518a761a92125c291102903ce12580f30b9e094441f841d1c56212c5b088370bb615c4303878f18ce381c77a883b1c822112128c24b04660cdc416824b195208cc19783191c9638a426883e30b9e0d3c1a8825104fe13bc05482e9026604440438f3f053a113c461841d186109fe7258e2919520c5c3468f51002e074c75c813119c20f8466a4251849608cc19985cf1bc609fc3fb8233065e173c128427f883a108c3e942518ffe32142ed82ad1c0e1eec3df86f70df6181c688857105e2221a125c82701e6173c1a783530b3e131c17b8e1704fe1eb43ac83ed07e2107404e883f0fa6134c28c40f382d203cc1688cb7049638ac3ef40f3905a173c12888270b3e03cc4044251863e0d3c1a884d109de123c16a841d04a215c41dd42518eaa319c6a0825085ab173c40442d18b9e107465b87d284970d3c1a9824a81e70d3c1a9841d01e50a7e24e848509ea134436e429d89ca37943b4825a8537134c1898cc7038a055a13fc2f7098e09fa14bc36f1c850a4618f828d86aa0d443258de509ca3d1a13fc34f06a6108c2cf87351c2d087e1c084891d763bc421b84390c1e087c08d837101c108c6118876508dd09866ff85a70f5a1d641f8425f8db23d9212dc35506a2192c23a42519bca2052127c59f1cc5092e2cf80f2848316fc3638e00846b0c840d0822684630d4c1aa86e6842f0ab4154897c841b134435541e58272058a0efc2f30679076e2618dc31be507662698730801b0f6c26e80e1022a0b9416f8163001a055a08ac1150979075e184827e83a70c5c5fe405d81be1062005c00b00b9071600582408383002c14641bb801608c20dcc00b049506ae005829a8337002c173418d80160b520c3c00b04a10606005824e82fb002c148417b80160a720bcc00b053d01be005806e82ef002c1cb4173801606320acc00b06b502b600580ac801b002c0064045801601120a6c00b0419052600581da8273002c09c413180160762097c00b03ad046e00581d281ff002c76f40e780160712070c00b0371031e00580e6816b002c0d540918016061a043c00b02e501f6005812e80d7002c08d4055801603fa018c00b01c1008600580b4803f002c035401d8016015200cc00b0041004e0b4892680170064009817b001605e403e81b7003e02440188131010e112c16383fb065e0794286807d036e007400f817702f2002c0098131010e2c5472e817b01220b1c6308443018d04c66968031803e024403e81b70589007e0bc807d02ee01e400e850d036e14142c3861102f600c415b82b50ff2007c40140318016004c03e81b70062021c077817902ee01e428685050b120f341c8801d0b0e183c3088b9d17aa2f3c5eb84471795007e630801e818f002c00c80c700fa218c3e781bb1079024600e807d036e143400f83070122007419f845a80af05245af401d80fa05e40bb8b2d0302066c5dc8ba5036e14342828013003a16245ec8391079e0f1c5f28c0717da187c02b85530e863424234837d08ce2e542328d1b183501f60ef814d02fa1fb403e817b02ee07042898505026211ec1878e7b0ba21484609413189ce04c428285170dbe1b941688c7702b20c3c320836b042e3dac1608e4109423584601421789ce183c752890117ee13a460141df829a139c3f6807d02620fea0d4c3250cc505660bc81770b0639420a6c7ed00fa05e4005801302ee2064269821702b2053469984f303520fa40f141a980fa055c00c844f0c2209846fe8eb8829b14140be85170fda01f418786410626056410b84d302f2002c009817709e606a40a685cf0112078c07c86110f9210b412f41a98a0a145c187864109a6332c1f581a9096e0fd20d4c4d309e634cc16f81790016004c0bb84bd0b9e10f404483771d7905661a487ed00fa085c269817b02ee07040bc81591cf6055c12d832f046a077c0d48da884b705e40bb8c9b02ca008c5c3858303c508d63f6807d02620cbc14b42178fda01f40be813109a613cc36e8cb705da1fb20dec6e5182505f63f6807d026205e4005801302ee0efc18b8ca91c5205f419b832f0666085c700825b00121b4c0f081df0b06183c0448451020608d409887f506ba13a40de8bce86bb05e413642178fda01f40be83bf065e04c41088217052e3daa11ac50d0a2e19840bc887f11b21174450421782fa38a409886111c6a11441328bdd17f6301c2748a40837b321411a417d837a0efa098c505003e05f428b835d02620afc32084630a0a145c320801f067e142c1b58ab48263007c183826102f205dc789407d8a5204c403e817d003e) (ReplayFast.packedGroup 6 0x6842158573178a24dc36589391762162c7568e5d0b0e2ecc297859f0ebe24c21ffc30709020d0c15188f711ce237c471864d07fe37ca240c16b164e249c49d892b0c9a12046f943ff83420ffa26cc5db18ea0c8a1f8c19b05921b5c1f844af8846374a208c2c909be066c346832b1aee392c132cc5901fd066e47784af059210441328ca90422066c0e980171ea219ba132c8ef04ca12be4d08169126509961648411062a23bc714828d007a268422a8dcd093203144e089b512e2264c4e284230bb6381c32682ad0f761bdc3028599001209946154383870616ba0cdc68d04660cdc0cd4499866608ca208c41111dd04be1ed8cf5025d104620889be85bb030c16e44898c8619c47518ea48903068415783ff9df61ee21dfc68f07860efa17fc2ff02a305443d043f5859a06a2164c9c307e223bc12f82c9136a05a4499874d093e115a164c4c702d224cc1fa895d031a0b241f683fe87eb388c1fa418d89a6063222bc3db099e008c22b811502ae332c05880eb16c9024e1ed84cf022a115c6a280b11995000e049800288f7024c3754175812605d223ac0930f0111be04984fa88cf034c6ca42c9863a0c6c4ed8a17062600f212fcb6113420fc4164846b11de25c44da832b04be388c4ae42c991de0fc44d0897113820b24267817912661bb470789c50bb6173c4d5846708521e4c4ae446788ce1d32164c97111de26d437680d3059211742ea8ceb138911a621e868687df167c1f7446787b6133c01184bd06b610f40618cce88c71b4434f445d8bb60b262cf84230f6a181416682c918e1116e1868e7f03162e8222bc3db08821d32225c331088f1b3476b44438a5a0a42216c30f0079085610a868f066e322407f8d4501ca0fea1f8c9bf07e223bc208c16f13410ffe642898282f70c4c19b817a87fb0f8478c43fb81820cfa1facb6112e10fc64df88ef02d60b4c4994033977a3ab42c3852d0a5e14c42998bbf17822eec5cc859f0c6200ca1f6c63109fd0fae0538b70807b134c0298157007a0fa6197859503c90f3e64f8df283030c540c043cd83420aac5d542dd89b60b741ed85c7097a337c20343cb884a3bfa1aac5bf0d1a0b741ed8cdf120d0d4e2738f5284630bdc3da40f3866219741cb4093812603cc0b688050796024c079816b065608c474287e2846308c4079835506a6024c72287b71be61ffc72088148463024c07984c5092608c21e5ccb7012603cc0b587c2803f135c00f86a4878f037c67143c186de05921abc5e106ad0dc6752843106e2084a1dfc37306ea06e41ad8ce287770e0468943898dca020a049c09301e50d760438166869f323425c42eb88620bac1ed8cbd038a33ca049c0930fd102c605880c10031024e1a788270126125c1ae848f10120e24714435d8926205214bc4d90276021c0188296869f024c1a783530986136464287fb0776125c24987410bf6055c40488150f5a02741898ecd0eb21fc41ae880e8777123c24b8493101220541c4c431024a04ac1a88e4d010e00641c48dda86a310c426c816102ca08dc04382e51a8d075e107800d81ca0032049c1d70fd2024c07983bb102a0d443e1816f05a620121a8c3bf06a21fc41898dd486a30efc0aa880f0986138c345834f06aa0d441a98dff0b4e1e143d287ad083612bc3ac880907e20e0404e8add1596037c1e58106877f1364092812b04c30dbc0b08261046d0eee0eb8815104e024c07987e907763cd4271868b069e0d541a983bf101e130427587750eee12bc3ab83ed0b32002422b845115a10efe407842106121f0a1ddce290fd1082e73c83db0d22008c763806b09360da4105437188221232049c1d70fd2024c41387e9051a20b2184c4df01be058411b8e4b04c302a404340938126098416988ac84c323441b88cb70fb5024e0798093098609843f1816f05a622f2130ce411146359c4408321032e22f41568c85112e18c40e6409381e60c2465b84c3069e0d4c63b8c89077602740498087018202fc3eb82610f950eee2fd83371a8a32242188e4d00610c261b88805066e0c240bd43978d821b142f486e4844b089437240f381e6206a1c8cc831bfd0df621c8137024635ca1bbc16106df036406a801883af1fa4079881b06de130c41384c1101e38b4079881b06de130440784c3104e1a343e1837103ae20121b8c0f302de206a1b7c0f310360d541a883710c86375c118882d0ed61cbc3218c770266321416987fb100a1dcc1b787fe86e308c44168c7702660cdc079881b09c20d541a8846f195e1de42758cb71dca1f0c215882086df03cc40d816f1a5a1f0a1b5c0d919f10d8e1978ef286b70d6c343435d8b4e0fc2168c31705a10d6e21a80e08693135c005433f806217ea176c31705bf0cbc0bd42d581b20b7a169c30905a30cac0bd428b83420a2a146cc77195238a40e28c8884630b44169828c81e703cc4028231105a096e2668e0e846308c417682d51a8206640bc8133108a096c65787b916c23ba441b42ed81e6201216acd4109ca05e44224231828203cc2e7835506a208c419f84e50c960b5445382ed11521254265846d116e32bc3dc8211116a37d4076887885ab0cfc0a0819902660b542658e15104d0cfe6a088148463050426482ed099a08c427742ed9a8203cc2e788a7115a125416842d58d160d541a984e50ece096a168c68b06aa)) (q (ReplayFast.packedGroup 6 0x21e7c4e3033a1aba1e1c001032e00ca1cbc2d312610d1e36d834686cb0d945bb439580f6042a0d8c56103610e4634184608703167c2d1896283232d8c6b84037883e10844794001800200dc0b7816d11da0644498437d87b60e52175c49b05d50dee26383ee80030f8c00041bb8a1206ea0f2c32f03c90d4634883c2869b0bc42584269864212fa0ffc68903fd0886345822084130bcc1044261880a3aa2117c0d30351072e18a85bf0d5506ae18e831b1429000601b816d0002108420d81ab125e23ac7208039196e0c244c7897f1366076c4d841ab845e000420d8421083e00dc0b6826109d239040d581ca845f000420d8421083e00dc0b682611eba3904134835d006608bc471426991ee0c2449d4261935e24dc13088f28357126c0d58c068103106c4ce40378002020401b8268853b0f3c6ff426181be0ba427c8237026e02cc13042699c82267c4d389a901e626346f980df05d21edc09b813b18d202246ff895681e7267c21088e8806f020400084e701e632dc1348033006e0ff41f9834d182509a627380f3053a00dc7404081933e39041a880010836108404080331632245401b826903a60e04661408181be0ba4040899c86bb0ba406f8081870210541f0810b0102021a02ac31100aa1a9a1a8c001133e107c4d2429d866e037c2f4837b1dc908be473822f11c10a66492822f12550a1614a89ea84d7249c4bb824f12e908be1568df3035b317c10f4001835a3904000816f0322072c0198e4b03a60d420d6c00102da2c6465b893b05d204cc4938e4112560c741568df3035a1efc165815c843f0bcc68841cb8066238c47388e111da23d415681bf85ee0e420aec6fb1a210226010810880730df401c80b301520dbc14e403986fa04a41bb808706de00e2000ce410112000465b89a882530c3c09481528003022400084c5098228dc18489e080031ab427380010dc626340ae848f092e26740d5c38101be087c0fb83d0800303bc4b5898d02ba123c24b899d031e10c41c0829918922f1433a81a10ea6250c381808500022d420c8c0df02ef3a1417482e3026e04ec0ac8e19067d022604488e882bb138c0c84089963200cc4ab808900f2392c1a8414d8c9a2632044cb1902de074c4ab8079933e25ac71189a680c70ab44b4403982ca0b8c1428236806f00e401b838109ce057475386df0902183c3088579029900e61608217006e139c019803901a6057403180890dbd018e1c085e900c63a9462e81ab0a3615fc30a826b0a722dd403c8bd3179a2f3c7248bd682bb00e427380330dca02260e98b188073058401b838109ce14140fb841507c2021c24d83d0806f142c273815d02ee3a9c02086df062205840758089007200dc286816282ef057428581cb02ee18440df86c7163200241ae84b7081a120c24641bf82ba139c63b86de82ef072c075815d02ee06fc73e8bda839705740b0417799320e340df415d8a16139c09b84ff01c2057475380410dbe0f4c01d81cb08f208ba0aec4ff01ca05dc160821709fe057427386df072e11fc5e784e917a113fe09d850b09ce13fc75380410dbe02241e9803906220594286c2e11cd513fe273850b0a1a1b7c09d803309f606fc30784171aaa0f8458c83171d7113ee64c8cc90bce10620dfc2c109fe13ec04781be8a1b17a419b837b0d89142e2738e3f02c6139c372850501ca05de0bb8b188a0b322437144ff842e0b045e741bb96c606ea27dc1e103ce00e40444371827a19741b8429999320a6210cc7131d2e08621aec68d09ae33520e5c4310395026e0af813706ba0f8404d44818936120227cc3811aa10e561ca8ec6897713f46c544b389763c0c01144b185fa0bec4f343ad87720eb459b43d187a200ec1eb448989623a62241c5570c3512061c080411aa6087a23bc42b0905053662e86bd029910e672088e6882707cc27c421f8702087c04380e51985102e01d8d56843b102c23b421b87b6104c6b481b88087087410d804300ed0ffe14686e4842f0ffc10b843888df062c6304439856625ea150cc9d05410ffe10b898c87fb10ac2108a3487eb0c4c04842a1847e0a821cac5c50b6a0072194ce3b01f60e54618409b8276021c03b809a856b02bc15a42c381c210e47b742b5817e021a142c4b30135031e199816502c604dc06342238c9a13c20f8c2b50ae62e4a019c03303e20c4c075809083e31ccc1a8411f86fa3c3409880e10276021c03b83fc80672d8472081fd006606dc58c83070dda0cac0698d4502c631941a18133026e0a8c08f816b0fca249c4958929064208e40d6893b03120d2449b89390856130c3a0863105fa1e943d587ad1bbe1c8439487270dea1bdc2eb8289050a094c2b68647091219fc017856f0f2a0486378846e823f237418388e511ce238c11c8321035a23dc1a488f5023e0624479411f847222c408f81210d120c8417d8141192a1e943d6872905ae1bdc144828503d607bc0f882230c8e05cc0ba85990ade180a0d6c64d1a5e37ca066c5db07ea3442019cb191c821bb419580d3035a35140b18133026e0ffc0c4848111ce237c47182af034200cc3c880cd0c861754194403391be23cc2b988e7055e1a3c0fe86cb11ea00cc1618bb11d5a39742c38bb31d5214cc2cf80770436030c47644819c820cac376816302660ffc0c481ad02d62c9c493892b126e) (q (ReplayFast.packedGroup 6 0x34b417480df019638ac2778113008e3504090c455001e001460880cf1daa142410b82c107d5029e242802e808f0bcc49d899b014e0ab40238e028227012c350841708320f8423e8117078a001406781068197134427780df05d2359c71583091c523384034841508320f7c5b185cd08a20022023c73d043d005e6428938800726dc0018017008e2724065818913963624195830706860a8c263832502ca058c06981330226265432684ab130a31944a4828b0e5a1cac391823503d60b3413085991c11044e7208b11137e27b44c240cb808e27244db895f0196044c47840cb832e005a023c01706563a1c0014017936e005c4e484c7008e151406589a3132a0c6c4e483ed0491032e47884c71c8226fc09089cb0226032c4af4121865e23c46448d4502260fd44af41139c463622023c047136e005c4e484c71a5a32dc0894089826e04ec0444113934627244e58995063607f417b88170dbe290432683ed17ba12040e6833d058a18bc3158737036e062c6338d67174a1ac44b981830bbe177409040cb93460c7c17b8dad1bca0fb415187a90f6e2614634823f16ae3b9a023c017139226dc4af80471ace25ca023c5a713460bdc263869d0f5a053c719809d0969005e4d18003002e16fc02385450482392c7148009139618a417689951d92044c2098973023a057439b873918ce1c946db84b9137e047c4c2404793460d7c36389cb063e376449a82f51a5a2654764864d067a36b439b89bf18ce1ac42ea82e901be38e409b8088805f003c03940178d1a00bc2a281d31952392c26f80171ea2032c04a81611a2e1e8a017cb6112be000c65b89cb027a268c4b981ed05e600bc0338d2d132a3b24326821f18361cdc692848b01be011a09ec9a312e607b417986c7139600bc0338d2d132a3b243268dad043e26fc39b848b0baa0ba406f835d09f638140e8406781b60e52017c9a312921ea410f87370e5234b44ca864d04fe0a2a001c9b700ce08c40e788f10106271c6c488f108460c1c0fe8817027a272434484c701e2272c19683ff129237dc6328343132a2614151832105fa3db431882391ba23a6c3d287ab1bda17542b787290e4e1b143138643005e061407482870e1a0b5c0d1800281e3131c2cf845d01e212a21ffc57307fe3a6a09ec6cb1396176c21d8949192e1e3c633832b027910ee36589cb064a0c1c6fb89951c0e19343dc872b06560c1c6fb8995068631941518985047237a209ecef51c0e04f40b143ff85fa0c0c4c28c851269088e3dd87230f721cac111423196c2271c4db895f0b46019c4b981cf11e2020c21180a51c46272436584ff1395073e0cb806796c2019c2a288f102a7054c0e7415d9a220b2c1788985023e048c4df83e70261054e1ff808280cf268c4e38973087626dc65b89cb046224d417a806702a61ec437d8d111a5a2902033c9a3138e25cc4e58231138e272c4b989a3126a0bd46968067148205743df42318bb6376458989c905ee235c11884e5083a26fc4d680df09f110ee5b089a312be0bcc4e389b712e607b4285850d1396176c21d848b11e234b44ca450d92e6257c4db8cb70a8a23c41468e231391142e4d182f3138e168c38e87a51c06054c04e80a7195224d2284c92b0ca624ca15ec2bd19d9141632589708947192c499445b92560aac491412d990a24ea03bc12d08b500e601c8076827b26fc09e8994887702942d184a313ad0bee17d843a80cf268c18f8de5137e019c72089731c0e265227fcdd30947128c25444e98e42319c0f685db0916379428f8991147626d225fcd2d131912d606f8108896326a424dc93b092f05a447b43af9872313c1d78b4a891b107421188ea890725ac15b893c86b314541ac4481842e0b045ee406380c625aa009c96b0026238a1e4cc8512a50dbe1b780a5014624921b7c8dd014e238216dc1a113210a8618788e480f32d8403c41599ace25c20a9c9c713920f244d14149866e31dc6a28eec8253193c12b41058986291a05cc0df05d2355420c800f1cca01a40a4409186d61d1406a8091067e00c416d80b302b204e469e4077862602e403b812902a6048c1b7810484270c1c0c982b91b1d07d61838193057235ea0c9c18b0d1e0c3474f81f5066208fc7458195032602d409c8ea50542084a03bc0b906263c34384815306d612d409180771d3d0b7e18982de84cb1a3426f8e4b04ca38a2202c0e5027104160b08e77020907ce06f8d2d1d0a0ba416c81f28667321410b41f38216302477e416796c2276204dcca9015238a41b5803080cf0ccc06e8167027604dc6ba81f30042026c18a8cc100cd0f46470816f12ad0e5e17982f1121100065b0800080e704240858035019d0006000839700e600041e882d30692101401983c307a6130418085a70d3a388c3d688dd029e029c70144799e0a1202039c07300020e5e1e888ed02d60e5a206c2a3051501ce039840c853b27344798e2312c101ce00082d3000211e414e84e307a200cc1e18073090324dc0b588f288f324ec0b5819711ed10c618188d680e7107c039429d853a103600083d105a6101668388e287fb2c9c46f43ef925205ac472429d80020d2c14e43e3927605ac47b43c391c205ac492429d80020f0c720819705a60f4c14e89651c4623da1e9c93902d623d214ec29d02d6388c492429d91ce0a7447043d1832e) (ReplayFast.packedGroup 6 0x350417480df1a5a021c099800f00e6129405240678006001c0448dcd099a1cc403384c701490086197836b02ca058c06a8135027200846d1810c814b0fe424785cf1a8213346f18e8505d2037c696826705b20b8c18c805b1cee1e8c10c811908c218a477387a518ce02946f2893313260ab447d40a5938a266c13d893a80cf35046b38de3127225dc4e189d105ea0c7422c864b1bca25343dc86f507f2123c2e78d41099a3a1417480df1a5a099c03382d905c639dc3d189990432046415683908113000c04382e901be34b46a0802e810f134c74282e901be34b416c823702ae02cc0548111010e3bf413340638c9a264a025c4c71bfe1a6c31883c880273a743d640078006001c00989b9133e012c47681691262267c2698cc7031a25bc189803d1322055c05780bf030e0cdc4de81ab0245012e4dc8d6712de0c7465b8d2d137a048c4c840138006001c0098063134a012c4d488e908462d844b585db0112066c720898d1c0e1eec37b86070ae20a7c4ce408993520c944d285db084637943dd86f70c0e15c42e7899c809726946448c77066e0a6c0c0892d134e167c025824e80c7004c00180071bc624b465b89a51352359c4b58e8505d2037c69682e5026626340a68e070f6e31a412789a709a2387c2778063053e38dc23e847f133a0f7c20c841d0ae217dc2aa8c5480c7123c4d289a912d6263470387b9195e05344d0845506c2127c1bc80a71339004e0018007014a022400988f3139e05a449b84d3031a331c189815712ea02fc01e8997055a018c4e0811f130e0bc411c8d1104d21cda031c2ad1b5a0b2c1788cbf019a261a009cb6100c6066c08980cb0025044e5b08e4104e6044c2ed81210276048e1568e070f7e1bec3dd87230f721cac3268d11059a0b2c79784670511048672084d3198e047c15a80bf042e0b040b0816302620b9408a82c3081e12742468c268227126c065ccc706260ad405f8c090261018e5b080cb12f2004c2698cc7062602fc01e815712d2018c6d682cb05e232fc4b380cd8266048c09840cb863a032c6f284e50f7e1bec0898121019a0ab409dc8e7026f05a449540cd863a37943df86fb09ca36b406682cb05ea034c49583e702c10486199831d1bca1efc37d84e51b5a033416582f101a605840998cbf190a25ea089c5db065e05940b180d3053603340d4833b056607ac46b80470d1a0c5474f88e502d224a2065c49b062600f44cd864f08ca115447b842317f102260528003000e02244e780cb1a822702065cd2d132e0ab46f18453126d0226052800305d2037c04486dd09e613d46aa8d510abe11f42e781168113000c26884ef000e387c742831905c60b8469680df05d202946f18d670b9e04dc08980cb05ea02244bc896902b225b4326847d08fe029e20e8571014e1062044cd2d01be0ba4688873718ce02244e28e071325032e499847f0195044e2478de31ace119422a80cb05ea044c2b88120826f0a8c15682b7042e0e144a041219b5a0cf44cd873b0c9e244a089c9b3114a36b2065c927125e24ac49d841d0ae219342ed8c57014f064462a40a58006001c6448c7705360cdc74280a511e605a449b40a5991231dc14d833703023a1402382f70b3e385c025c7ad0dee36d42e78074808f24e40b488f4800f000c0038047009626e404ac695053a2d844ba404b800e1a54025895700f301e4474406d96c225aa025c0070d2a0fcc025895b11da16840b4893100da1b74609406d89a6256c2d08c8917ea0c3c4c0836716c225ba025c00700da012c4b288e101e22d844a8404b8d2a0fcc0258b610b3e1a541f988e308462fca036c00705ee385c3d686f70f561c9c2cf869507e6322463b806d11c205a474d8dd1124a17542698bf51d4a0c3c4a98b7d0c6209746da8573056630b41678b6d04a60a3c610406d9912034c0258b6105ee385c3d6814f0e0a167c4718423014a3a6c0808207041215ac036817f09060a8c0f4404b85ee385c3d6814f0b3e0c7471181bf1c66081404e836f155e014c0ff82a0808f000c0038cb70d2a1b746484007800e26944e6804711e605a404a8936808f26940658d671c56273c4ba84d112c234b474282e901be13bc089899705b2123c10682ad0c9a18a43cd821e800f011c003899f12b626ec47682f302d224c424c8233051a25bc18c832f137a13a40908990800f011c003838111ea108c1f98bf2800f001c4ab88e90b46029471589a916c225ac21184fe800f2d8400388e102d202544924007814e001c04a8012800f168c04a800706de12c45b385db00961a845b4409589a21a34119831703a632a40b0832f1d72121c04a8c291a65029e36488cd000e0dbc5b740479ace011c4cf895b137625bc1798e2b063a07b44de85db014e264424581218e6e0ab40ef40a79ace25bc720832f136a0594272822e808f011c4d389570b46359c71589a909a2255c69682e901be032c2778113029a304423f8120808f011c2cc83810b46359c4a88e2b12ca13446968e8505d2037c06584ef014e255416c848f12b2381c156820d0ae21ee43148b1a808f359c023896312ee34b465b899913a2381c15681ac808f359c71584d11a5a0ba406f80cb014e011c4ac896512a2255420e85db0f65011e6b384d11a5a0ba406f80cb1c5613bc089804712f225a4090864d08fe3042023cd6709a2)))) (q (q (ReplayFast.packedGroup 6 0x269c1e383030baa1ad43db8c690d3a16646e7803512ae00b44d24041832e26a201ac055078d00462628147006a00040b58b1911de23dc47684e1002223d46c28ee90f7a1d6c2758f1b006d00460a38b190656058c192816b11de138418188d711e6019c1e18cfd18ca01045888010806b051c273803502d62c6447b88f306560c1419285db064605943dd80d30e46147c1e18c6507fa13640d0822d11ce07ac11f82b904860d1a088c1c309ed034673c802305d6063a01ac147006a05ac58c88f70656058c099820b0592361477487b9195e01541b080bd86f2344a01ac3550069005e2ea83c6802b005400b8966802b034400a409b8926192c1e74015802e044419c816d017a00044c0898b1252260c00a8ee913121efc04d8dd90df6085c10f8952820b037c7a540d1996e044200ac0df1a5a25ec1378db7002a254a05ec51d1251005e00b816d190a249a05cc68f1cf101562f383db06a2046c03583731d79005e00b81108073124c4994017996e0ce427380171ea6005c794816d025a00e40b68001002e0ba4696829909be02e471485e30bce39dc020805480fb037c188868d09ce18f40688ed50b5a183420c8d8d082e0f840fd8e9f08aa3264760807d1e2a3584250826c8073005c188812e802f00e405e816d025a05b4271801705ee321409340bd8072047c0528dce80730ce427386df063a047c01c80bd050a00040b68931127224ec49982f71bca138c22c84930f6e1ef44918c690eb604142758599083618642c1892e817b02f42e0861708123b6c30c855517b23a2208fc31d023e00040b68c85126224e449d892500ce24ca08fc15b02da24ec08f8924819304d4064412f89b63cdc06f812e8263136c0978f36824f24dc46b8930822724ac089892280e3037c038411f83da0bcc271816d063a147406f8ce31a5a0ba42e985d512560d1424581a90f761cdc3918d110452116c110827d178e32e455b4111823e0442091c68d05b904862158421137100d626d83110d523d3479b8041025e00d435d411f990a3772089c2ab004104460b788e4821f02ec084410184720be439c81010e4a189a02bc057171d040634487370e720b5c634820081e3166412e40bf817e033606683ad075d03361d383b3076a2cea065cb4b17360e8459f40bf84e22d2205ac4d70c66072a025c04b1c0d02be05e85c7015d007e2de86c706ae0fdc00f82d90bca1afc2ab861281673d1405640a7865e0dac0af80a7021102be26d8d4c81530ae411f8bc90b0e396c2ab8202814f04d405640a581be028e67181bb0ba5025e188837e812b000c74280df05b20702043c3db1e8a021a044c0d701b6006405683750805021e67185d303760e34012407789b61a341ed8ce30ba63d141c680ad1ad206e421b8cfa80e709446fe404d8b66170c05a4025815a3532010c31f1431001e1988cdb034e06c436240038006001c0108d41028a38541648025137226ec12d89bd09ca1bb4069832b02f224c45b0896f0bb63bd40d487b70f7607b4634872312b6325463d822b130218a46328097128e0ae416d40259c2a0b2401288f3139a131c12d89cf02f224dc05180950c96066409986ed06560c0c5b089751dd21edc3dc870718d21cac0a58c9518f604744c3862918ca070c04b894b081a265a012c4cd1c2a021c0bc8025059201340788199026613945b0892704d6141405187a50f5a1d8c3ac837b095a11c424784ee809b13945b08076804b0b24272893906561bb46a28b6101a623d405184c90846208c4bb80730bb637d40d4859907021edc3dd81eb059a07bc18387070e0a1c8c37b814b020208ac64b8607004a01344a6857108f6043c0b9408782f2096c4e8893b0b3e0c0c70b87ad0dee36d42e789b280ef237421888e280e723d425789768097176c1114047823a36fa021c30306022492013c2fd060624a2010c197000f000c00380270042350420089a9008637344d3819b0c96267c26384e511d22d844b58ee90f6e1ee43838c69195e1d044be8c85125a028c181814b18f6398c08e86290b32012a021c957042201e2010c0031a82009c0018007133e011c4968211134e03bc4d081710e1601cc6b3896b0992268420089a9064a0c0c4008de50c961edc3838c691cc6325463d85990b4a16744be86290c56010c01084751cfe263422a82c50a8206944a181af038d01ce6b3896b133e10044d4832512ae019e00a8de480972c740ca84cd09de173c247804b085e12dc219846d0236397a021c30d023a049c0a5809d021a302c021404b88c21c4c58e4047933e07644d48211134e35044d08d6712d60c946f18957060237943db8c690095009e003800300ce011c4768169126210044de8027137601cc6a089b480e70bdc642850f1301011e03980470802126c03b8d41033501de18f84c705ee37943db8c691bfe1d047738a470c521664043808902d224a422c807712450226472845900ee237a043c92502d22382039c04708023214043831f190a131c17b84cd16c213bc6a0848f0336379432587b70f7e093463486fb12ce01cc68882df042d021e26382f713160acc3a087b10df634445b08978808f100404380890422011a044cc851a82066c01382b11311021e4e88027093501ce2638dff0e82254a033c0070006019c10889bb099a350439889b5137a0fe424784cd0e62) (q (ReplayFast.packedGroup 6 0x37f402d8375015d01ae68984dd07b612cc7a2838b097a02c421b806a8073001c47489a7012e037c01c89a0815f008c1ad4039815e00e2054c2d502ee271204fc015010e0cac13289d0810f00544d440798416104200ac015020d00b603c83d0802b32dc0168015163100b6146802d02f6005465b8b18805b32dc04384c3002a139c58c83d118ee322404f816f1c4a0acc3d886fb043e238c07480e30c86093401682971b09027e00a83d1163201e41ed84dd0429021e00a89a702de322406f88f4802b2d8400a402d91ea164c12b401586920052013c3db06a20e0c1be4015832e0b4c00a803308f2009c21580a905921384003816b0235009e23c8007002a23d401982c9060e3614094802711ce37dc1fe40279c4a18c40f8401585a60054493816b01b900560cb8007020a02d4090802701520f0c043836f002a05ac2158931023e027c1ed85d50ae224bc78182c909c2046a00ac087013a00b43d281ed0d12237447681411b66239c72082c9002a3d3c47540b58242009c3448f0512c224dc0f6814102d623cc05389c11c82265c05a8c94820b065c1e940dd832e238a06dccad005d02d66d987a48167390416440af89b61a347a683db01b602ca053c02f0a3a025c09080a7032e25f2053c097024205b44944097996e091c0cb801f08ca044a040ce2d005d007e00f8197005e001c06e810f02420202024c0bb021e016408640458a3a00ba00fc197003e00bc0aa80bb08ca04ac092809105aa025c1bb401f803e0414017401f803e01241238465005e139c36f80af008a037405380b4815f05340b689a9064a3d6a00fc02f1c5a007c6b38044803f00bc71680af0292007c27081ed029a05040b689a905f612fa0a6c92d056224ea024c93902da269a017cb61000e00bc0cb80488237022c49c4049996e00040f9811b190e107c024414992ae05b44924127934205b4499411389ce34b4089411b926205b44cf41138dc602d616082171a5230ba017cb61005d0206494816d12f900be65b802e808b249c0b6896a805f0114017800103e500be00080df1a5a00bc1744049816a0122022c0070102065c14a8001008a037c69682e9069a2f1c099811302da26a40a4898d128608e41538cbe822724ec4998113125902d605a816d135205244b580df1a5a0ba45e3898d1c1a250c11c8365054e1ada05ac001127624cc49682f101be34b45e3811281030a5405a8197023605b4040899e823724c420d892e816b0a540cb8049817a0004024816d133a052451c812709d61dd46338d2d00cd012605e8001127624cc497892d09c61244275877518ce34b402440458b7e135c05a81cb0c72011408d8eee829300044d0402589aa00920a2c6310a0504e61788138806f00dc00140cd891e033206dc0db1c4104f61788506802b138400a413b869e04e618d85b882630b240cd83f1143900562488014825b3d0c712402185e20082094c49302510086152802082530aa4094404982da04b4024893a825f124c4d0412d82da142449d412789222682090c247020d047e1808510820f2d8400340e9844a1e42031c063138902f626284c1126102ae1cf8c4a80cf019c4d44037806e048447640a98986131449c408989aa0f6c044406b80d6353204fc6f30059021e0f68151005901de18883f680731a3426d8077010d0056261802d084a372a003c007032e0052003c00712ce238c6428d06802b001c00a896a800f00e40cb8006812f3bf40834007800e00544be405b87b63b1a01cc00707de005400382d312f900ae2cc86968023193c02d4007802232dc00883371b820c14293802b006631dc6a28c65026600e44778d8511be23cc2b98097000e239a04bc64f055e0a2c3cf868480733224069833718ca351463b80330a4e0c14642816b07fa00e449b89330ae6025c49580078572064c10981f5000e02a42288335048a072204bc64f055e016c6e44043855e37ba015c0110a4e37041a48c8901a63214588809711e623d446e88e111ce00b43448043028207b419087a50f561eb439082d70dea053c2eb8227047a08ec13c82050f420a04015809f02ea15bc3178680812f00446e083491622321404b816b1271025e64480d30a4e0c142618043078605ac0f681d5126e24ac498842b005a16843d287ad0c4a1c840a786f70baa08d41028609164e05fc2b882bf02920eec497407d800a0d6a02dc7290e420abc27880e90469004600a801100b6065c642892c80b7004400a805b00fa0cac04b82651275025e03e805b09c60b4446e8097000224c449984c108423ba401c819c812f16ec49b825908ed01f602d84e7125a23a44d484df00fa0e1c4d280970b3211da03ec4e311d200044cf819b09821084249819d1dd1016e02d8dc080df168423b405b825a016c068800080b70cac64282c9064a138c46e89390946379401c84c30f721ef4657875b09d610842158931126e058c099847300aa02f2023c4d51d8e0da476284b7008e1182008c01100b60c440cb80df06a604c40008f2900f9016e0088015023e016a033cdb71319016e020832509c6000426284e7032e1b7c4d3899f1342037c03383031bca192c24989570f6e1ef4634875b04ce042434e84eb1d0a34b41748efd015616641f282e105c6115402d8e77023211bc61f806f18b5047e008801500820c9427184c5032e) (ReplayFast.packedGroup 6 0x6e1ea801b004900d634a80348087021c34a8017006b17e41768038805f1a54043802f007217e401a803d802e1a8a01ac695007217e404186cb016602bc5b080c700963bdc045402f805e392c5888544805f0cbc0b2840502c500a621e8488804b00a4012899c8053026c0cb811f1c2a0b241958029125e000c4d8846b0e9a26bc247802f0f321e9464a8c7b1cc625fc3148599022e31940e18945131e118c06e8042805f385408f82c918ce32443688b6113663ba44b6402d865610fc088402985a6009405f84570005009604d8025005a1004014402d804a0ce401e8075051a026c029897f0c6226c2014c03d004a322404d833900ea01bc0298c81051a26bc4bf89b112b200bc22f4025806a026c19c8075000626cc014869f012a00b44d8898f1c8200944d540359366026c01a868d001a000a03cc3bf1c7900f60008d2d005a263a012c695006a0c7c6f287b718d21a544978e631eb6000c2cc897f18fe00b44c780c906d6009201ac02d131e390418f8339190a02440cd8de51902026c3df803d0df60bbc19e402d806a0ce403a8c85005900d6001803501f500b64bf831b055a000c4d880c50c6200b44ac400d9a66134c04983db00f2003208bc4cf02fa113c71e40dd8c96193c5144077823e0b22030cc7700c2322201cc0a9022e03bc04f80030b7603040048077020a037405780cd05e636b408f80b48013000c2dd80c1017a02cc2de811b014e00243148f3b0071046e00185bb02d2030208bc121013d032e04282668133026422040ab8196045c055811b168104a60118686824f1024227874c824b14041de41218002021a08fc0d10005038665b8086814b038465b819716c201c408f80010bf21b840528c130b420332070c071032e00042fc80e107e600040de407180e2000a08fc001013d046e08b839d16a5045e06580ab07660e6c5a140ab876e0ed405540cb81962e6c1dc83a3188503ee01489ae8037045c19480fb0035045e194811707560e4c5a1411796760e7c619411582b6000a02dc76906c1014e187805300b632240e28c7682271b6c7094029813632dc2fc80031ace0294014404f8d5a013a087cc6b1cc500a62e7874d07b6337475e80230051041e26685cf1a26045c04b84fd0365001e06380af000e0332082c0c50a89040606082b3017a03de642854481e7321435140e98a6214dc30c40e385ee37c204ac9af0da6026a000c0010129000e0008002809f000402740838002020a070c0010be903760008a4081b700044fd40cd8002257a063c00112e5030600089a2817f000451940bd8002261205ac001137d02ce0008994815f00044e540a98002271a053c0011269027e00089c8813700044d6408b80022522043c00111e1020624e874c80d305947268186801b34cc26983db001a008c2348441199a055c060835b16c900361ed84d3041e00340b08b650ba601a4670815680f3045471b82d90ef60382037c29b18ed00763488693003901ae02f838e80b7134c7324045888a101a020c0bf019a01041d783ab187901061db844880730bc409d403780020e22019c31b005900be2d082091c4e04f2016c2fd067a07342538100803f3c2c34d40178002054a00ac0011455001e0f681a88003007c000802f002a0c7c003873718ce005c1a24007803e05b40168007126604844948e41027224aa016c045000100560038001005e007c0b68015015224ea003c0a70003007c0b783391632001c2088001005a238c06380af0ede0fea016c01f02de0ce458c8007082200046e088e51c82239c1528033072e0f4400a88f703da087c39b8341091623cc2ea806a800f2d8400f816f000e005415888f6803f007c6b38036803f001c01b80390082065c016801f028e049c72081db131901060538036807300dc00a8040806f2d8400f816b11c6051c003801507c600b409681db0872097a016c01f005a359c01b801f032e00b201bc01f005a00bc0b58038805b051c1e98b61028e2c641958e8702d6238c00a814707c623cc19187bb0e46176c58c832b005a3a8406e402d828e2c64185801507c605ac262803311de026c01b84db0b8e025c0e0401f80b600b400f8b61032e001c00a893b124e1a540ed812d016624aa00fc02d02ce016c0168b190242277400a89e900de007c4f18e4103b6277a037c05b005a04844ee801513d2138c26189e51b8637d2016cb6105a601144b5802d01e6031404384e311d20f4407b842703da06a44ce85d507b6075c671402d810e001c02d869500de0204016807909c6050a040c08709c6016c26186950066022c164406f92d6016c00382fd010e0204062805b11d20f4403789a48103138c02d899f12d6235c4d2405b813e0204077805b016a0f4c04f808100b602d4273834b0d4502d605a8283070e00044cf80ef0822138c00a84c10842099419780670f7a1d6c09784ea80b70204077805b07a602d616989a680b7020404f80db16c224dc49383230bb611dc3dd85990dee02d41e5805b125d02d62ed842b016a02f404d40db85a20204077809f163201b44d2801509ce095423b40818102036c0cb88dc81b724b4040c08101c6036c47a40e38102011448b408185a2020206ec8f30a3e2382040c08111d1027e00a809f127502d60008932815f038c0fc405589aa015404b8ce280d7344c1c6806a812f))) (q (ReplayFast.packedGroup 6 0x20602f821d1ab900b602f802c802b00545a38097188d01f60978139022e032461a40098ab2002203cc555001101de0da8164801f0d640074075886a347a039c32f026a0f02038c5fb01320cfa034cc7d03c5007e32580128003007c000403180620002030c44b0001015e15e800080ab03b4000405384220002028cc910001013e34f8000809b371400040498e620002023ce0b000101162e7800080871334000403d8d9a000201cc6d9000100de2768000806b134c0004033899e0002017c74d000100b600080230e9a11a4667802b02063574671402b8002133c66681030ba5009e00b802308d1008621a8686802f0fe40004015817e03745a7400b893e0002004c0110b0900160748ed88003047c004802108aa005400580390002128407d8c5a8003000400280cb010d00160058009058a036c0008121000a005a010c00101c1002e000800a802f00e45ee4001805a005c0048001000a02bc05980ef018203dc05e802100ed005e001803d01a2001a006c01105210026004800d06e2001a006c009001a0244013800d0122005a004c02b001100b608f80068013004c060802d020239040cd8003020a0024066402d832e02440064017802e021a015ce41000d009e0438005006a00340004025802235c2007c2c7001d007e2678d4e803300645f040118022000a00ccb2501562f9a008c5310a5a3caa007c011001e045c0888b328023307459880251849003e5978097183d003669685448017065c043400580160cdc00183db07ba00340028f05088e17a47a58f750182047c06383c71a2603ac2b1831d010e0e3c07980bd01e23b1a006c0030bf202e4003800d006e0294043400d800617e419b868f099e1a1c65b83f91a8a173c173802906a20efc10d84431b4a006a005c68f0006027c2678cb707b6335400389a7000e1a3c001800d1c5623d40b4800a801b1514021809e8017003449c4007801602d400380030b76027c78280af05a63b4c02a80a7018e1664028400b80061a7c36c80078332001400780a50006003c05a83db000a004434684db001602bc272832b16c2031c0b28d45191e176c06980e50032048c0034011801e027c04380b5000a0cac1698b61014e031c0b283030996034c01380cd003e3194045802b005a004c01787a50f5e004437c80b302960474109402f8d1e0b4c053800318f618a40fa807c805b013c043402b8656021c04f82d3014e3194045809d01fa00ac35681128057001400180130ae6043c2cc84d500f1007e05e8005010e027c16980a7018e009c0668083003e1ab436d401f8996000c009868f0c620d6c34383bf003d009e050813a803f009c0618093023600ac203400f84c6000c1ed84cf001e0cac27b400f80060c9c34f8e15099e13bc70786ed026a2d8407f868708d200a466780c301ea041a002c003015200140098463000a004c00789371a0632dc479400f800a004c0308c77066e26940548003051a014c06289cd130e258415986310066265c09a80b11ade04740a28599008a01a2002c02f11e602a40018005134a340c49b800f1382020422b400f800603144b080a9056200244c382ad085a265a002c00301521d340548005132e39042e78023015238544e689c102f224dc00184cf07b62d842208975005a0c947ad8986800b02a4001824b04ee02a40bc8937005e38544e684cb06060cac6a281990dda23cc00189c1000a003c09f801f030e046431485cf0046188c7b980f8805f065c05480030d3e1ab436e868d16c2037c01740318d92133c747804d00e6039a009c031000602bc00984571275004e03a89a90026125a018c5cf015d00be1ed868701461d3421e8d82802701d44d48b6112f200bc009894f1a5a037c4cd82c502c238341e6402f81be01d44d48165065e0ab44cd4013815e000c00989cf005e01d40578003135201c44b282f316c225e46888d2d0e761bd426784ef091e1a146a08062802700c405780030d3e1b4c4e88b6112f201d44d4807112ca0bcc18e84cf09de027405d80b707d224ec4cd84cb055a004c68881cd0b321ce43148707008e00a40a58023023a3dca018c0af00061a7c36989d116c225e403a89a9063a042408680d50062262c08a893b0996015c0718f570091015e03a89a9056e0ab44a7899b00fe0792024c0af00061a7c36989d102120354018898b022a24ec26580d901a604345b0897900e225940f6807513520bcc18e8d1101c61cdc2cc87210812049c1ba822d00ae02342ea81dd0c2900c605780030d3e1b4c4e88b6112f201d44d4831d07da132c49d8155009200c2017c56b0126127c1b48085005d04ee0f682fe80eb02bc001846b139e065c47b8179127638544e886ed0e9a04ec08d809300ea1664087413b893e02ba09ccb3d01362d1a097cc3b188e02ac5a7412d8d0e000a095cb5518a6032462640639a52018a009c0130d3903ee07d80b4824b04946bc40258762009208dc4290049045e1d5802482230ea401240fb892a009206ec3a5004903261cf8024817f0e7401240ab8732009204dc3930049025e1db8024812b15d401240938ae2009203ac4d5012d00261798dac80030004004401785a6005a034c12b00d100e637186df0bf200e2020c07f00f60062017c04107b20092000c001005d00e634a803880df2c5c15b82af1319012e1eb80ab0049) (q (ReplayFast.packedGroup 5 0x79c15d819e8003013400180050002005c00d898d008a008c00f40018022000c00d8005131a34dc0998017091e047c0378053059201b402289a7125a26a400783610eca31a464a8c7b1cc625f43148599057609d40004005823e0044001802f091e011400280610026014c164800f0039007e1978d451a6e059409a80b100e100761b1801c800b001400f801b026d001601a8049023e018c002401f8022006c473806f00260044036805711d200440298e4105920cbc0b18133002e0114247800f003b016c6fd401b809a006c00180470026193408f80058022014c0018047002600bc2478045059200146fd84e50f7232bc236842f0251006e008827700a601bc0018013008a00bc3268023091e047c164800500ce13943dc8caf08da10bc3434011808a01b400d80230022010421a812c8023006c0288023002e00dc00880d707c2020420b401b8022042c032810d0046000c019807501590046008801b00f2017200dc01b0029004600d801500da15ec008801d003e042c0108002803f0144308801b03ee040c20480028037009c00140158036000c00a802b0035005668080431b49003e0018005801e00141bc85d300b2188c01d801e801f0de400780250005003e1bc804b003610f4007805f0259003e1bc804b003610f400a83790096006c21e80dd14ae003c3438712801f012c00d844d009e001c0f4800f03c50056574812c801f19ac00a8b51052600f422a400584ce005c0038073087a0014008857b1afa00743434005802e01cc06f8005001e01ac084400f802e001c03d86150ac201da002c01700e6113c226800700fe0de42e9841508161c4c00283e103c200e40848085001e0b02039c3790056000a037c03d00a101b6003801680d7002c65d404f8256013c06e80bf1699013e5a280971889009602780251a25017e02f80c9012e2b8202fca5b017e2952016c06b005a12ea00fc02b003d010e02c85d2805b017c016801f9b4a3402000c1e507d20002007c32f00e6058a003c0830016021c047800f0036002c1738006801f001c00580430092162a003c11f000e047c043819b0112007c041800b011e123c007806d05460d64037823f065e058c1b680830016021c047811f0036049403e400f8ad602544a18169001e3214491406d80261394342879918ce37e4774806c8113007c043811f0016123c47780070026237c47482b71bf6025479c404d8086013200fc087023e007c0984083800610f400581288033020c00c40878006021c2e980030016008c010c0210111021e00580df0216042402f8d26810b321458e80ce8107020c04d81171645020e59080c917bd) (ReplayFast.packedGroup 2 0x1802f07b600cc000868f000a30a463b400580020cdc34783db0066001c00284f68003002c008800100460154343811f000e11a40148d01014603ac1ad8da5007e00640048068800b0004198800b001a0f6c018868f088211a421f87151d7a005463e802d03c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22165 : (runProg 6 (evenMask 217) (s22165,get4 s22165 0) p22165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h64 h76 h79 h80 h88 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4077 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,Z5378,Z1102,Z1102⟩,⟨(R Z1971 u104 104),(R (R Z7669 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2852⟩,⟨⟨Z180,Z4419,Z180,Z180⟩,⟨Z1375,(R (R Z6248 u24 24) u88 88),Z1375,Z1375⟩,Z2230,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z376 u24 24),Z4788,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u29 Z1509 29),(R Z6672 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2508 113),Z3357⟩,⟨⟨Z894,(R (R Z4982 u12 12) u76 76),Z894,Z894⟩,⟨(R u103 Z1796 103),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2667,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4107 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,Z5598,Z1160,Z1160⟩,⟨Z2045,Z7692,Z2045,Z2045⟩,(R u113 Z2933 113)⟩,⟨⟨Z261,Z4494,Z261,Z261⟩,⟨Z1412,(R Z6448 u64 64),Z1412,Z1412⟩,(R (R Z2293 u76 76) u124 124),Z3198⟩,⟨⟨Z476,Z4899,Z476,Z476⟩,⟨(R u29 Z1564 29),(R (R Z6819 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2525 49),Z3536⟩,⟨⟨Z941,(R (R Z5006 u12 12) u76 76),Z941,Z941⟩,⟨Z1826,(R (R Z7506 u24 24) u88 88),Z1826,Z1826⟩,Z2749,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),Z5807,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2166 106),(R Z7769 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z2994 u124 124)⟩,⟨⟨Z291,Z4556,Z291,Z291⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6504 u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u45 Z2331 45),(R Z3260 u111 111)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4940 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1645,Z6849,Z1645,Z1645⟩,Z2575,Z3620⟩,⟨⟨Z998,(R (R Z5043 u12 12) u76 76),Z998,Z998⟩,⟨Z1848,Z7585,Z1848,Z1848⟩,Z2776,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z6024,Z1347,Z1347⟩,(R u106 Z2187 106),(R Z3047 u124 124)⟩,⟨⟨(R u103 Z336 103),(R (R Z4736 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1489 93),Z6580,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2383 45),Z3314⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z4962 u12 12) u76 76),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1734 u42 42),(R (R (R Z6974 u24 24) u88 88) u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2614 113),Z3691⟩,⟨⟨(R Z1037 u88 88),Z5139,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2815,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4083 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),Z5389,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1976 u104 104),(R (R Z7675 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z189 u76 76),Z4434,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1383,(R (R Z6356 u24 24) u88 88),Z1383,Z1383⟩,(R Z2237 u111 111),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4800,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1529 93),Z6696,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2512 113),Z3456⟩,⟨⟨Z908,(R (R Z4989 u12 12) u76 76),Z908,Z908⟩,⟨Z1800,Z7152,Z1800,Z1800⟩,(R Z2678 u124 124),Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4116 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),Z5671,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2049,(R Z7709 u104 104),Z2049,Z2049⟩,Z2946⟩,⟨⟨Z275,Z4519,Z275,Z275⟩,⟨(R u60 Z1417 60),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2303 45),Z3208⟩,⟨⟨Z502,(R (R Z4908 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1581 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2530 49),Z3572⟩,⟨⟨Z960,(R (R Z5011 u12 12) u76 76),Z960,Z960⟩,⟨Z1830,Z7546,Z1830,Z1830⟩,Z2755,Z3875⟩⟩,⟨⟨⟨Z87,Z4184,Z87,Z87⟩,⟨Z1309,Z5964,Z1309,Z1309⟩,⟨(R u106 Z2174 106),(R (R Z7775 u64 64) u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3004 60)⟩,⟨⟨Z295,Z4586,Z295,Z295⟩,⟨(R u29 Z1468 29),Z6528,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2338 45),Z3293⟩,⟨⟨(R u16 Z682 16),(R (R Z4947 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6856 u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2579 49),Z3639⟩,⟨⟨Z1005,(R (R Z5049 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1858,Z7616,Z1858,Z1858⟩,Z2781,Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4350,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,(R (R Z6056 u24 24) u88 88),Z1353,Z1353⟩,Z2198,Z3051⟩,⟨⟨(R u79 Z343 79),(R (R Z4740 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1495 93),(R Z6608 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u16 Z2453 16),Z3318⟩,⟨⟨(R u16 Z791 16),(R (R Z4967 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u106 Z1749 106),(R (R Z6978 u24 24) u88 88),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2626,Z3722⟩,⟨⟨(R Z1041 u88 88),Z5147,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,(R (R Z7653 u24 24) u88 88),Z1940,Z1940⟩,(R u103 Z2821 103),(R (R Z4051 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4088 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z5499,Z1139,Z1139⟩,⟨(R u103 Z2022 103),(R (R Z7680 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2877⟩,⟨⟨(R Z193 u76 76),Z4454,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1394,Z6408,Z1394,Z1394⟩,Z2247,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z434 65),Z4817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),Z6766,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2516 113),Z3495⟩,⟨⟨Z924,(R (R Z4993 u12 12) u76 76),Z924,Z924⟩,⟨Z1818,(R Z7286 u64 64),Z1818,Z1818⟩,(R u113 Z2708 113),Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z5701,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7733 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z2959 60)⟩,⟨⟨Z282,Z4536,Z282,Z282⟩,⟨Z1424,(R (R Z6476 u24 24) u88 88),Z1424,Z1424⟩,(R u109 Z2314 109),(R Z3233 u64 64)⟩,⟨⟨(R Z506 u76 76),(R (R Z4912 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1592 93),(R Z6831 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2551 113),Z3589⟩,⟨⟨Z985,(R (R Z5019 u12 12) u76 76),Z985,Z985⟩,⟨Z1834,(R (R Z7572 u24 24) u88 88),Z1834,Z1834⟩,Z2764,Z3879⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4276,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z5988,Z1327,Z1327⟩,⟨(R u106 Z2178 106),(R Z7800 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3012⟩,⟨⟨Z299,Z4691,Z299,Z299⟩,⟨(R u29 Z1474 29),Z6541,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2358 109),Z3300⟩,⟨⟨Z717,(R (R Z4952 u12 12) u76 76),Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6862 u64 64) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2590 49),Z3649⟩,⟨⟨Z1019,(R (R Z5056 u12 12) u76 76),Z1019,Z1019⟩,⟨(R Z1865 u104 104),(R (R Z7636 u24 24) u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2785,Z4010⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4368,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1357,Z6096,Z1357,Z1357⟩,Z2212,(R u60 Z3060 60)⟩,⟨⟨(R u16 Z355 16),(R (R Z4746 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1501 29),(R (R Z6628 u64 64) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2484 u80 80) u111 111),Z3328⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),(R (R Z4973 u12 12) u76 76),(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨Z1754,Z6987,Z1754,Z1754⟩,(R u60 Z2645 60),Z3737⟩,⟨⟨(R u29 Z1057 29),Z5342,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1949,(R (R (R Z7661 u24 24) u88 88) u104 104),Z1949,Z1949⟩,(R u103 Z2830 103),(R (R Z4063 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4102 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),Z5527,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z6432,Z1406,Z1406⟩,(R u106 Z2269 106),(R Z3180 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4870,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R (R Z6806 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2521 113),Z3505⟩,⟨⟨Z931,(R (R Z5000 u12 12) u76 76),Z931,Z931⟩,⟨Z1822,Z7490,Z1822,Z1822⟩,Z2734,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z5742,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R Z7742 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u106 Z2989 106)⟩,⟨⟨Z287,Z4548,Z287,Z287⟩,⟨Z1440,(R (R Z6488 u24 24) u88 88),Z1440,Z1440⟩,(R u109 Z2323 109),Z3242⟩,⟨⟨(R u79 Z555 79),(R (R Z4919 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z6841,Z1606,Z1606⟩,(R u113 Z2555 113),Z3615⟩,⟨⟨Z991,(R (R Z5025 u12 12) u76 76),Z991,Z991⟩,⟨Z1838,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1838,Z1838⟩,Z2772,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4294,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,Z6004,Z1336,Z1336⟩,⟨(R u106 Z2183 106),(R (R Z7817 u64 64) u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3042⟩,⟨⟨(R u79 Z331 79),Z4706,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1484 93),Z6564,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 (R u106 Z2362 106) 109),Z3310⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4956 u12 12) u76 76),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6916 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨Z1030,Z5104,Z1030,Z1030⟩,⟨(R Z1870 u104 104),(R (R Z7640 u24 24) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2794,Z4016⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4379,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1362,Z6192,Z1362,Z1362⟩,Z2219,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z364 16),Z4752,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1505 29),Z6656,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2495 49),Z3337⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4978 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R (R Z7111 u24 24) u88 88),Z1765,Z1765⟩,Z2660,Z3760⟩,⟨⟨(R u93 Z1082 93),Z5362,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R (R (R Z7665 u24 24) u88 88) u104 104),Z1967,Z1967⟩,Z2840,(R (R Z4070 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4078 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z5384,Z1114,Z1114⟩,⟨(R Z1972 u104 104),(R (R Z7670 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z183,Z4420,Z183,Z183⟩,⟨Z1380,Z6252,Z1380,Z1380⟩,Z2231,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z380,Z4789,Z380,Z380⟩,⟨(R u29 Z1510 29),Z6676,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2509 113),Z3359⟩,⟨⟨Z905,(R (R Z4985 u12 12) u76 76),Z905,Z905⟩,⟨(R u103 Z1797 103),Z7121,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2673,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4113 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,Z5608,Z1161,Z1161⟩,⟨Z2046,(R Z7705 u104 104),Z2046,Z2046⟩,(R u113 Z2934 113)⟩,⟨⟨Z262,Z4511,Z262,Z262⟩,⟨Z1413,(R (R Z6452 u24 24) u88 88),Z1413,Z1413⟩,(R u45 Z2297 45),Z3199⟩,⟨⟨Z491,(R (R Z4905 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1566 29),(R (R Z6820 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2526 49),Z3540⟩,⟨⟨Z953,(R (R Z5007 u12 12) u76 76),Z953,Z953⟩,⟨Z1827,(R (R Z7509 u24 24) u88 88),Z1827,Z1827⟩,Z2750,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),Z5809,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2170 106),(R Z7770 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2999⟩,⟨⟨Z292,Z4567,Z292,Z292⟩,⟨(R (R Z1463 u76 76) u124 124),Z6508,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u45 Z2332 45),(R Z3261 u111 111)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4941 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6850,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2576 49),Z3632⟩,⟨⟨Z999,(R (R Z5045 u12 12) u76 76),Z999,Z999⟩,⟨Z1852,Z7586,Z1852,Z1852⟩,Z2777,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,(R Z6028 u64 64),Z1348,Z1348⟩,(R u106 Z2188 106),(R Z3048 u124 124)⟩,⟨⟨(R u79 Z340 79),(R (R Z4737 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1490 93),Z6592,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2385 45),(R Z3315 u124 124)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R Z4964 u12 12) u76 76),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1735,(R (R Z6975 u24 24) u88 88),Z1735,Z1735⟩,(R u113 Z2615 113),Z3716⟩,⟨⟨(R Z1038 u88 88),Z5142,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,(R (R Z7645 u24 24) u88 88),Z1924,Z1924⟩,(R u103 Z2816 103),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4084 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),Z5407,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z7676 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2867⟩,⟨⟨Z190,Z4436,Z190,Z190⟩,⟨Z1384,Z6360,Z1384,Z1384⟩,(R Z2238 u111 111),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4804,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1530 93),Z6704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2513 113),Z3470⟩,⟨⟨Z920,(R (R Z4990 u12 12) u76 76),Z920,Z920⟩,⟨(R u103 Z1808 103),Z7155,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2679 u124 124),Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4118 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),Z5693,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2050,(R Z7710 u104 104),Z2050,Z2050⟩,(R u60 Z2947 60)⟩,⟨⟨Z276,Z4520,Z276,Z276⟩,⟨Z1418,(R (R Z6468 u24 24) u88 88),Z1418,Z1418⟩,(R u45 Z2305 45),Z3209⟩,⟨⟨(R u106 Z503 106),(R (R Z4909 u12 12) u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z6826 u24 24) u88 88),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u49 Z2532 49),Z3575⟩,⟨⟨Z967,(R (R Z5015 u12 12) u76 76),Z967,Z967⟩,⟨Z1831,(R (R Z7567 u24 24) u88 88),Z1831,Z1831⟩,Z2757,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4187,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1321,Z5976,Z1321,Z1321⟩,⟨(R u106 Z2175 106),Z7776,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3005 60)⟩,⟨⟨Z296,Z4588,Z296,Z296⟩,⟨(R u29 Z1469 29),Z6533,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2339 45),Z3294⟩,⟨⟨Z696,(R (R Z4948 u12 12) u76 76),Z696,Z696⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6857 u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2587 49),Z3641⟩,⟨⟨Z1009,(R (R Z5050 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1859,(R (R Z7633 u24 24) u88 88),Z1859,Z1859⟩,Z2782,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4354,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,Z6060,Z1354,Z1354⟩,Z2209,(R u60 Z3054 60)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4741 u12 12) u76 76),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1497 93),(R Z6612 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2456 u64 64),Z3319⟩,⟨⟨(R u16 Z792 16),(R (R Z4968 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1751,(R (R Z6979 u24 24) u88 88),Z1751,Z1751⟩,Z2628,Z3724⟩,⟨⟨Z1042,Z5163,Z1042,Z1042⟩,⟨Z1943,(R (R Z7657 u24 24) u88 88),Z1943,Z1943⟩,Z2822,(R (R Z4052 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4098 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5501,Z1140,Z1140⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R Z2887 u104 104)⟩,⟨⟨(R u65 Z221 65),Z4462,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z6412,Z1395,Z1395⟩,(R u60 Z2248 60),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z440 65),Z4840,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1534 93),Z6770,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2517 113),Z3496⟩,⟨⟨Z926,(R (R Z4996 u12 12) u76 76),Z926,Z926⟩,⟨Z1819,Z7323,Z1819,Z1819⟩,(R u113 Z2714 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),Z5712,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7735,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2978 106)⟩,⟨⟨Z284,Z4538,Z284,Z284⟩,⟨(R u60 Z1426 60),(R (R Z6480 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2315 109),(R Z3234 u64 64)⟩,⟨⟨Z512,(R (R Z4915 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6833,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2552 113),Z3596⟩,⟨⟨Z986,(R (R Z5020 u12 12) u76 76),Z986,Z986⟩,⟨Z1835,(R (R Z7573 u24 24) u88 88),Z1835,Z1835⟩,Z2768,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4277,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1329,Z5992,Z1329,Z1329⟩,⟨(R u106 Z2179 106),(R Z7805 u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3018⟩,⟨⟨Z300,Z4696,Z300,Z300⟩,⟨(R u29 Z1475 29),Z6544,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2359 109),Z3304⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4953 u12 12) u76 76),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2591 49),Z3651⟩,⟨⟨Z1023,Z5077,Z1023,Z1023⟩,⟨(R Z1866 u104 104),(R (R Z7637 u24 24) u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2786,Z4011⟩⟩,⟨⟨⟨Z164,Z4370,Z164,Z164⟩,⟨Z1358,(R (R Z6124 u24 24) u88 88),Z1358,Z1358⟩,Z2214,(R u60 Z3061 60)⟩,⟨⟨Z357,(R (R Z4747 u12 12) u76 76),Z357,Z357⟩,⟨(R u29 Z1502 29),Z6636,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3331⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4974 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1755 106),(R Z7030 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u60 Z2646 60),Z3756⟩,⟨⟨(R u93 Z1070 93),Z5346,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R (R (R Z7662 u24 24) u88 88) u104 104),Z1956,Z1956⟩,(R u103 Z2832 103),(R (R Z4064 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4103 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),Z5531,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2041,Z2041⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z244 u77 77),Z4475,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1407,Z6436,Z1407,Z1407⟩,(R u106 Z2270 106),(R Z3181 u64 64)⟩,⟨⟨(R Z455 u77 77),Z4872,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1554 29),Z6809,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2522,Z3506⟩,⟨⟨Z932,(R (R Z5001 u12 12) u76 76),Z932,Z932⟩,⟨Z1823,Z7494,Z1823,Z1823⟩,Z2736,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4143,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1266 29),Z5746,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2128 109),(R Z7746 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2990⟩,⟨⟨Z288,Z4550,Z288,Z288⟩,⟨Z1441,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1441,Z1441⟩,(R u109 Z2325 109),Z3246⟩,⟨⟨(R u79 Z556 79),(R (R Z4920 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u16 Z1618 16),Z6842,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u113 Z2556 113),Z3616⟩,⟨⟨Z992,(R (R Z5027 u12 12) u76 76),Z992,Z992⟩,⟨Z1839,Z7578,Z1839,Z1839⟩,Z2773,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4312,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,Z6008,Z1337,Z1337⟩,⟨(R u106 Z2184 106),(R Z7832 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3043⟩,⟨⟨(R u103 Z333 103),Z4714,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1485 93),(R Z6572 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2363 109),(R Z3311 u124 124)⟩,⟨⟨(R Z722 u77 77),(R (R Z4957 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6947 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2605 113),Z3677⟩,⟨⟨Z1031,Z5109,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7641 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2796,Z4027⟩⟩,⟨⟨⟨Z173,Z4380,Z173,Z173⟩,⟨Z1368,Z6216,Z1368,Z1368⟩,Z2223,(R u60 Z3068 60)⟩,⟨⟨Z366,Z4756,Z366,Z366⟩,⟨(R u29 Z1506 29),Z6660,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2505 49),Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4979 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z7112 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2661,Z3762⟩,⟨⟨Z1091,Z5368,Z1091,Z1091⟩,⟨Z1968,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z1968,Z1968⟩,Z2841,(R (R Z4071 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4079 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),Z5386,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1974 u104 104),(R (R Z7671 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z186,Z4426,Z186,Z186⟩,⟨Z1381,(R Z6264 u104 104),Z1381,Z1381⟩,Z2235,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4790,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1527 93),Z6680,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2510 113),Z3395⟩,⟨⟨Z906,(R (R Z4986 u12 12) u76 76),Z906,Z906⟩,⟨(R u103 Z1798 103),Z7122,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2675 u124 124),Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4114 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z5624,Z1167,Z1167⟩,⟨Z2047,(R Z7706 u104 104),Z2047,Z2047⟩,(R u113 Z2939 113)⟩,⟨⟨Z263,Z4512,Z263,Z263⟩,⟨Z1414,(R (R Z6456 u24 24) u88 88),Z1414,Z1414⟩,(R u45 Z2298 45),Z3205⟩,⟨⟨(R u106 Z492 106),(R (R Z4906 u12 12) u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1568 29),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2528 49),Z3564⟩,⟨⟨Z954,(R (R Z5008 u12 12) u76 76),Z954,Z954⟩,⟨Z1828,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1828,Z1828⟩,Z2751,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,Z5856,Z1304,Z1304⟩,⟨(R u106 Z2171 106),(R Z7773 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3000 60)⟩,⟨⟨Z293,Z4568,Z293,Z293⟩,⟨(R (R Z1464 u76 76) u124 124),Z6516,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u45 Z2333 45),(R Z3263 u111 111)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4942 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1654 u88 88),Z6853,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2577 49),Z3633⟩,⟨⟨Z1003,(R (R Z5046 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1853,(R (R Z7611 u64 64) u104 104),Z1853,Z1853⟩,Z2779,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,Z6036,Z1349,Z1349⟩,Z2189,(R Z3049 u124 124)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4738 u12 12) u76 76),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u93 Z1492 93),Z6596,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2394 45),(R Z3316 u124 124)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R Z4965 u12 12) u76 76),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1736 u42 42),(R (R Z6976 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2616 113),Z3718⟩,⟨⟨Z1039,Z5144,Z1039,Z1039⟩,⟨Z1936,(R (R (R Z7651 u24 24) u64 64) u88 88),Z1936,Z1936⟩,Z2818,(R (R Z4049 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4086 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z5464,Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2868⟩,⟨⟨(R Z191 u76 76),Z4446,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1385,Z6392,Z1385,Z1385⟩,(R Z2241 u111 111),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4809,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1531 93),(R Z6712 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2514 113),Z3488⟩,⟨⟨Z921,(R (R Z4991 u12 12) u76 76),Z921,Z921⟩,⟨(R u103 Z1809 103),Z7160,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2680 u124 124),Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4119 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z5694,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2053 u39 39),Z7724,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2953⟩,⟨⟨Z277,Z4531,Z277,Z277⟩,⟨(R u60 Z1420 60),(R (R Z6472 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2306 45),Z3211⟩,⟨⟨(R u106 Z504 106),(R (R Z4910 u12 12) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1583 93),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2549 113),Z3577⟩,⟨⟨Z983,(R (R Z5016 u12 12) u76 76),Z983,Z983⟩,⟨Z1832,(R (R (R Z7570 u24 24) u88 88) u104 104),Z1832,Z1832⟩,Z2762,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4188,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R u106 Z2176 106),Z7784,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3006 60)⟩,⟨⟨Z297,Z4604,Z297,Z297⟩,⟨(R u29 Z1470 29),Z6536,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 (R u106 Z2356 106) 109),Z3298⟩,⟨⟨Z714,(R (R Z4950 u12 12) u76 76),Z714,Z714⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6860 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2588 49),Z3642⟩,⟨⟨Z1017,(R (R Z5052 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1860,(R (R Z7634 u24 24) u88 88),Z1860,Z1860⟩,Z2783,Z3998⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨Z1355,Z6080,Z1355,Z1355⟩,Z2210,(R u60 Z3055 60)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4742 u12 12) u76 76),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6620 u104 104),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2473,Z3320⟩,⟨⟨(R u16 Z793 16),(R (R Z4969 u12 12) u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u106 Z1752 106),(R (R Z6980 u24 24) u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u60 Z2633 60),Z3733⟩,⟨⟨(R u29 Z1044 29),Z5185,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,(R (R (R Z7659 u24 24) u64 64) u88 88),Z1945,Z1945⟩,(R u103 Z2823 103),(R (R Z4058 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4099 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,Z5523,Z1141,Z1141⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7683 u24 24) u88 88),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u65 Z227 65),Z4466,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1396,Z6416,Z1396,Z1396⟩,(R u60 Z2250 60),Z3158⟩,⟨⟨(R u65 Z441 65),Z4849,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1535 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2518 113),Z3498⟩,⟨⟨Z927,(R (R Z4997 u12 12) u76 76),Z927,Z927⟩,⟨Z1820,(R (R (R Z7342 u24 24) u64 64) u88 88),Z1820,Z1820⟩,(R u113 Z2720 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4132,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),Z5721,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7739,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2979⟩,⟨⟨Z285,Z4539,Z285,Z285⟩,⟨(R u60 Z1428 60),(R (R Z6484 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2316 109),(R Z3235 u64 64)⟩,⟨⟨(R u79 Z550 79),(R (R Z4916 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1594 93),Z6839,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2553 113),Z3613⟩,⟨⟨Z988,(R (R Z5023 u12 12) u76 76),Z988,Z988⟩,⟨Z1836,(R (R Z7575 u24 24) u88 88),Z1836,Z1836⟩,Z2770,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4280,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨(R u106 Z2180 106),(R Z7806 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3037⟩,⟨⟨(R u79 Z328 79),Z4702,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u29 Z1477 29),Z6548,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 (R u106 Z2360 106) 109),Z3305⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4954 u12 12) u76 76),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6871,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2602 113),Z3652⟩,⟨⟨Z1024,Z5078,Z1024,Z1024⟩,⟨(R Z1867 u104 104),(R (R Z7638 u24 24) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2787,Z4012⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4376,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1359,Z6180,Z1359,Z1359⟩,Z2215,(R u60 Z3062 60)⟩,⟨⟨Z360,(R (R Z4749 u12 12) u76 76),Z360,Z360⟩,⟨(R u29 Z1503 29),Z6644,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4975 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1756 106),(R (R Z7107 u24 24) u88 88),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u60 Z2648 60),Z3758⟩,⟨⟨(R u93 Z1076 93),Z5351,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R (R (R Z7663 u24 24) u88 88) u104 104),Z1957,Z1957⟩,(R u103 Z2833 103),(R (R Z4066 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4104 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),Z5580,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2042,(R Z7689 u104 104),Z2042,Z2042⟩,(R u113 Z2927 113)⟩,⟨⟨Z247,Z4476,Z247,Z247⟩,⟨Z1408,Z6440,Z1408,Z1408⟩,Z2273,(R Z3182 u64 64)⟩,⟨⟨Z459,Z4874,Z459,Z459⟩,⟨(R u29 Z1555 29),Z6811,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2523 49),Z3527⟩,⟨⟨Z933,(R (R Z5002 u12 12) u76 76),Z933,Z933⟩,⟨Z1824,(R (R Z7501 u24 24) u88 88),Z1824,Z1824⟩,Z2742,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1267 29),Z5757,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2164 106),Z7748,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u106 Z2991 106)⟩,⟨⟨Z289,Z4551,Z289,Z289⟩,⟨Z1444,Z6496,Z1444,Z1444⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3255⟩,⟨⟨(R u79 Z557 79),(R (R Z4938 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6846,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2557 113),Z3617⟩,⟨⟨Z993,(R (R Z5028 u12 12) u76 76),Z993,Z993⟩,⟨Z1846,Z7582,Z1846,Z1846⟩,Z2774,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,Z6016,Z1343,Z1343⟩,(R u106 Z2185 106),Z3044⟩,⟨⟨(R u79 Z334 79),(R (R Z4733 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u93 Z1486 93),Z6573,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2364 109),(R Z3312 u124 124)⟩,⟨⟨(R u79 Z767 79),(R (R Z4960 u12 12) u76 76),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6959 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2612 113),Z3689⟩,⟨⟨Z1035,Z5116,Z1035,Z1035⟩,⟨(R u109 Z1906 109),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2802,Z4042⟩⟩,⟨⟨⟨Z177,Z4388,Z177,Z177⟩,⟨Z1369,Z6224,Z1369,Z1369⟩,Z2224,(R u60 Z3072 60)⟩,⟨⟨(R u16 Z368 16),Z4767,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1507 29),Z6664,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2506 113),Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4980 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z7115 u24 24) u88 88),Z1789,Z1789⟩,Z2664,Z3763⟩,⟨⟨Z1095,Z5373,Z1095,Z1095⟩,⟨Z1969,(R (R Z7667 u24 24) u88 88),Z1969,Z1969⟩,Z2843,(R (R Z4074 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4080 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),Z5388,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1975,(R (R (R Z7672 u24 24) u64 64) u88 88),Z1975,Z1975⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z188 u76 76),Z4431,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1382,Z6288,Z1382,Z1382⟩,(R Z2236 u111 111),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4798,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1528 93),(R Z6688 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z3452⟩,⟨⟨Z907,(R (R Z4987 u12 12) u76 76),Z907,Z907⟩,⟨Z1799,Z7125,Z1799,Z1799⟩,(R Z2676 u124 124),Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4115 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),Z5653,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,(R Z7708 u104 104),Z2048,Z2048⟩,Z2942⟩,⟨⟨Z267,Z4515,Z267,Z267⟩,⟨Z1415,(R (R Z6460 u24 24) u88 88),Z1415,Z1415⟩,(R u45 Z2301 45),Z3207⟩,⟨⟨(R u106 Z495 106),(R (R Z4907 u12 12) u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1580 93),(R (R Z6822 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2529 49),Z3566⟩,⟨⟨Z959,(R (R Z5010 u12 12) u76 76),Z959,Z959⟩,⟨Z1829,Z7519,Z1829,Z1829⟩,Z2754,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4182,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,Z5864,Z1307,Z1307⟩,⟨(R u106 Z2173 106),(R Z7774 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u60 Z3003 60)⟩,⟨⟨Z294,Z4575,Z294,Z294⟩,⟨(R (R Z1465 u76 76) u124 124),Z6524,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u45 Z2337 45),Z3292⟩,⟨⟨Z671,(R (R Z4943 u12 12) u76 76),Z671,Z671⟩,⟨(R Z1655 u80 80),Z6854,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2578 49),Z3635⟩,⟨⟨Z1004,(R (R Z5047 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1854,Z7612,Z1854,Z1854⟩,Z2780,Z3979⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1352,Z6052,Z1352,Z1352⟩,Z2197,(R Z3050 u124 124)⟩,⟨⟨(R u103 Z342 103),(R (R Z4739 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1493 93),(R Z6604 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2435,Z3317⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4966 u12 12) u76 76),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R Z1737 u42 42),(R (R Z6977 u24 24) u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2617 113),Z3719⟩,⟨⟨(R Z1040 u88 88),Z5146,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,(R (R (R Z7652 u24 24) u88 88) u104 104),Z1937,Z1937⟩,(R u103 Z2819 103),(R (R Z4050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4087 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z5476,Z1131,Z1131⟩,⟨(R u103 Z2019 103),(R (R Z7679 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2871⟩,⟨⟨(R Z192 u76 76),Z4450,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1389,(R (R Z6404 u24 24) u88 88),Z1389,Z1389⟩,Z2242,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨(R u93 Z1532 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2515 113),Z3489⟩,⟨⟨Z923,(R (R Z4992 u12 12) u76 76),Z923,Z923⟩,⟨Z1815,(R (R Z7227 u24 24) u88 88),Z1815,Z1815⟩,(R u49 Z2682 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4120 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),Z5697,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2083,(R Z7732 u64 64),Z2083,Z2083⟩,(R u60 Z2957 60)⟩,⟨⟨Z281,Z4534,Z281,Z281⟩,⟨(R u60 Z1422 60),(R (R Z6473 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2312 45),(R Z3232 u64 64)⟩,⟨⟨(R u106 Z505 106),(R (R Z4911 u12 12) u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6829,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2550 113),Z3579⟩,⟨⟨Z984,(R (R Z5017 u12 12) u76 76),Z984,Z984⟩,⟨Z1833,(R (R Z7571 u24 24) u88 88),Z1833,Z1833⟩,Z2763,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4254,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,(R (R Z5984 u24 24) u88 88),Z1323,Z1323⟩,⟨(R u106 Z2177 106),(R Z7797 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3009 60)⟩,⟨⟨Z298,Z4616,Z298,Z298⟩,⟨(R u29 Z1473 29),(R Z6540 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2357 109),Z3299⟩,⟨⟨Z716,(R (R Z4951 u12 12) u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6861 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2589 49),Z3644⟩,⟨⟨Z1018,(R (R Z5053 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1864,(R (R (R Z7635 u24 24) u88 88) u104 104),Z1864,Z1864⟩,Z2784,Z4006⟩⟩,⟨⟨⟨Z160,Z4366,Z160,Z160⟩,⟨Z1356,Z6092,Z1356,Z1356⟩,Z2211,(R u60 Z3056 60)⟩,⟨⟨Z353,(R (R Z4745 u12 12) u76 76),Z353,Z353⟩,⟨Z1500,(R Z6624 u104 104),Z1500,Z1500⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3325⟩,⟨⟨(R u16 Z797 16),(R (R Z4970 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u106 Z1753 106),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u60 Z2639 60),Z3735⟩,⟨⟨(R u29 Z1056 29),Z5340,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,(R (R (R Z7660 u24 24) u88 88) u104 104),Z1948,Z1948⟩,(R u103 Z2827 103),(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4101 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),Z5526,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u65 Z232 65),Z4467,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,Z6428,Z1402,Z1402⟩,(R u60 Z2259 60),(R Z3179 u64 64)⟩,⟨⟨(R u65 Z446 65),Z4857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1536 93),Z6799,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2519 113),Z3500⟩,⟨⟨Z930,(R (R Z4998 u12 12) u76 76),Z930,Z930⟩,⟨Z1821,(R (R Z7489 u24 24) u88 88),Z1821,Z1821⟩,Z2731,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),Z5723,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z7741 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u106 Z2982 106)⟩,⟨⟨Z286,Z4547,Z286,Z286⟩,⟨(R u60 Z1431 60),(R (R Z6485 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2322 109),Z3237⟩,⟨⟨(R u79 Z551 79),(R (R Z4917 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6840 u104 104),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2554 113),Z3614⟩,⟨⟨Z989,(R (R Z5024 u12 12) u76 76),Z989,Z989⟩,⟨Z1837,(R (R Z7576 u24 24) u88 88),Z1837,Z1837⟩,Z2771,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4292,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R Z6000 u104 104),Z1335,Z1335⟩,⟨(R u106 Z2182 106),(R Z7813 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3038⟩,⟨⟨(R u103 Z330 103),Z4704,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1483 29),Z6560,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 (R u106 Z2361 106) 109),Z3306⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4955 u12 12) u76 76),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6889 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2603 113),Z3672⟩,⟨⟨Z1029,Z5097,Z1029,Z1029⟩,⟨(R Z1869 u104 104),(R (R Z7639 u24 24) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2791,Z4015⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4378,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1360,(R (R Z6188 u24 24) u88 88),Z1360,Z1360⟩,Z2217,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z362 16),(R (R Z4750 u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1504 29),Z6648,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2490 49),Z3335⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4977 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R (R (R Z7110 u24 24) u88 88) u104 104),Z1761,Z1761⟩,Z2651,Z3759⟩,⟨⟨(R u93 Z1077 93),Z5357,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R (R Z7664 u24 24) u88 88) u104 104),Z1960,Z1960⟩,Z2835,(R (R Z4067 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4106 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z5588,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,Z7691,Z2044,Z2044⟩,(R u113 Z2928 113)⟩,⟨⟨Z255,Z4492,Z255,Z255⟩,⟨Z1409,Z6444,Z1409,Z1409⟩,(R u106 Z2279 106),Z3195⟩,⟨⟨Z465,Z4875,Z465,Z465⟩,⟨(R u29 Z1557 29),(R (R Z6818 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2524 49),Z3531⟩,⟨⟨Z934,(R (R Z5003 u12 12) u76 76),Z934,Z934⟩,⟨Z1825,(R (R (R Z7504 u24 24) u88 88) u104 104),Z1825,Z1825⟩,Z2748,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),Z5784,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2165 106),(R Z7768 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u106 Z2992 106)⟩,⟨⟨Z290,Z4552,Z290,Z290⟩,⟨Z1450,Z6500,Z1450,Z1450⟩,Z2329,Z3259⟩,⟨⟨(R Z562 u76 76),(R (R Z4939 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1639,(R Z6848 u104 104),Z1639,Z1639⟩,(R u113 Z2558 113),Z3619⟩,⟨⟨Z997,(R (R Z5042 u12 12) u76 76),Z997,Z997⟩,⟨Z1847,Z7583,Z1847,Z1847⟩,Z2775,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z6020,Z1344,Z1344⟩,(R u106 Z2186 106),(R Z3046 u124 124)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R (R Z4735 u12 12) u76 76),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u93 Z1488 93),Z6576,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2365 109),(R Z3313 u124 124)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4961 u12 12) u76 76),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1733 u42 42),(R (R Z6971 u24 24) u88 88),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 Z2613 113),Z3690⟩,⟨⟨(R Z1036 u88 88),Z5127,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7643 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2805,Z4043⟩⟩,⟨⟨⟨Z179,Z4402,Z179,Z179⟩,⟨Z1370,Z6244,Z1370,Z1370⟩,Z2225,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u16 Z371 16),Z4787,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1508 29),Z6668,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113),Z3352⟩,⟨⟨Z883,(R (R Z4981 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1791 u39 39),(R (R Z7116 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2666,Z3765⟩,⟨⟨Z1101,Z5377,Z1101,Z1101⟩,⟨Z1970,(R (R Z7668 u24 24) u88 88),Z1970,Z1970⟩,Z2846,(R (R Z4075 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22165 ok22165)
