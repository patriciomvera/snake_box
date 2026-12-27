import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s39299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 974965) (lf 1130522264866586662) (lf 57349)) (node (lf 1269899) (lf 86865915215902) (lf 8781532974780047196196) (lf 1269899)) (node (lf 1548467) (lf 711654510547943452) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 109962840309806) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9740205143286557491204) (lf 3326221) (lf 1098997066737025112) (lf 9740205143286557491204)) (node (lf 88858040197222780681601030) (lf 954862082686738484) (lf 1153030369411907652) (lf 88858040197222780681601030)) (node (lf 614467) (lf 10469900316) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 7527172407557188288576) (lf 6241755165) (lf 6241755165))) (node (node (lf 1712269) (lf 3293509) (lf 7674737322161552801800) (lf 1712269)) (node (lf 11745419407) (lf 16913031292) (lf 11745419407) (lf 11745419407)) (node (lf 972891882211819716) (lf 7822320294045380313118) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693637) (lf 1130485978969063432) (lf 7315693637) (lf 7315693637))) (node (node (lf 87421443301523) (lf 3375481) (lf 7231862348601457147924) (lf 87421443301523)) (node (lf 34638307581975) (lf 9297933715856727310360) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 14227767336) (lf 14295916691) (lf 14295916691)) (node (lf 1067481769849749676) (lf 1130533258372415502) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 7158066364012550996100) (lf 1711436585126035516) (lf 1062950677531951160) (lf 7158066364012550996100)) (node (lf 4228112399) (lf 954870333990141982) (lf 8781623046772594769956) (lf 4228112399)) (node (lf 4362575925) (lf 94568469331996) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 7527091336166825705524) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11476770955) (lf 3490077) (lf 1130538762373087342) (lf 11476770955)) (node (lf 31338833158153) (lf 918839882200670272) (lf 1153035867104346182) (lf 31338833158153)) (node (lf 117111747289221) (lf 10603528222) (lf 117111747289221) (lf 117111747289221)) (node (lf 778327) (lf 954868681635692608) (lf 778327) (lf 778327))) (node (node (lf 46731190509587) (lf 3260753) (lf 6051198665889813790732) (lf 46731190509587)) (node (lf 3691421747) (lf 702645107438092312) (lf 3691421747) (lf 3691421747)) (node (lf 51132727140421) (lf 1008893185466564638) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986864231) (lf 972862740790706184) (lf 7986864231) (lf 7986864231))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 9076861015148939018260) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7084369463003828371480) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 98967589650476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 1130522263658627092) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 10000375941) (lf 210014103650366) (lf 1062957274601717828) (lf 10000375941)) (node (lf 6509797401) (lf 112163272884264) (lf 8781587019075087368230) (lf 6509797401)) (node (lf 12684992669) (lf 7527082315773431414812) (lf 12684992669) (lf 12684992669)) (node (lf 761939) (lf 7896125296833490157620) (lf 761939) (lf 761939))) (node (node (lf 10537246853) (lf 3309863) (lf 6789077433839769534472) (lf 10537246853)) (node (lf 59926403915789) (lf 13422362691) (lf 1153051261475323992) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 6715398556030482104350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 116561923440716) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117110136283283) (lf 3473755) (lf 8781478918390379118604) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 6420178589958019465240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510062301381) (lf 819754091852234792) (lf 121510062301381) (lf 121510062301381)) (node (lf 925769) (lf 738675560435449868) (lf 925769) (lf 925769))) (node (node (lf 3825410069) (lf 10201096216) (lf 8781478923887937257494) (lf 3825410069)) (node (lf 3825655849) (lf 7896107267041817853976) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 7527172396562072010796) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 1071941933532561430) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 1130533262130511942) (lf 4764917767)) (node (lf 29140078370853) (lf 963864884028997667) (lf 9002947957855609290808) (lf 29140078370853)) (node (lf 12953575583) (lf 7822284264148849655836) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 864791191529979958) (lf 1826971) (lf 1826971))) (node (node (lf 1215997190170861574) (lf 3506487) (lf 9002758780282980319240) (lf 1215997190170861574)) (node (lf 15906218125) (lf 954875284275494988) (lf 15906218125) (lf 15906218125)) (node (lf 5973286981) (lf 7527091324072197799966) (lf 5973286981) (lf 5973286981)) (node (lf 1876163) (lf 15033303136) (lf 1876163) (lf 1876163))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 7674584203072756809742) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 918817891967893528) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 954868679756480552) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930667) (lf 1130538755796418572) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 101715094446217) (lf 900805692213452828) (lf 7969741127546529169444) (lf 101715094446217)) (node (lf 864792845495992472) (lf 8265105198911463276568) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441649815) (lf 7527082325669036064814) (lf 119311441649815) (lf 119311441649815)) (node (lf 974963) (lf 1062939682415673380) (lf 974963) (lf 974963))))) (node (node (node (node (lf 155659) (lf 958553) (lf 1098969578946330662) (lf 155659)) (node (lf 4093878285) (lf 810734798842003486) (lf 7969885242734605287460) (lf 4093878285)) (node (lf 1564851) (lf 810733698323644444) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 116559910174766) (lf 5973401673) (lf 5973401673))) (node (node (lf 9740205152083657170948) (lf 3260687) (lf 140754334449752) (lf 9740205152083657170948)) (node (lf 100617059360903) (lf 98966986162228) (lf 9002947964452679057476) (lf 100617059360903)) (node (lf 1663171) (lf 9298113862040845713436) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 900825486107148352) (lf 16980386013) (lf 16980386013))) (node (node (lf 1543675923) (lf 3227975) (lf 7969930263337716285448) (lf 1543675923)) (node (lf 96218744414351) (lf 1008922871206674499) (lf 96218744414351) (lf 96218744414351)) (node (lf 972891882211819656) (lf 7896125284738862252062) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 6778560549) (lf 1130494775062216712) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985504407) (lf 3187075) (lf 8781388850795878055956) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 95667712540696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 16912449576) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 738675560972320788) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483101701) (lf 141304224719037) (lf 1130537659237564472) (lf 2483101701)) (node (lf 855771350710796430) (lf 1008893184392585246) (lf 9003074047650059616292) (lf 855771350710796430)) (node (lf 4094074925) (lf 774704905331245084) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 9297978767246163886132) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7453250302387237781643) (lf 3211553) (lf 140754334679156) (lf 7453250302387237781643)) (node (lf 1400875) (lf 954870336271843392) (lf 1153051260267364422) (lf 1400875)) (node (lf 8412634141899923931268) (lf 86868935114782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321375) (lf 9298122889031309770816) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801155093) (lf 3424597) (lf 6125057699778824273932) (lf 46732801155093)) (node (lf 16308936883) (lf 6715317487938654404632) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162573) (lf 900814488306286632) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 1071941932593037320) (lf 7986798631) (lf 7986798631))) (node (node (lf 7896026205551422750854) (lf 878287699444989976) (lf 6789140491931134230550) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7896026202248525037592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 9297969755648862617644) (lf 134704738771141) (lf 134704738771141)) (node (lf 13651122103080490516530) (lf 1107970730417373204) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 13221666949) (lf 17249042624) (lf 1130537660042870852) (lf 13221666949)) (node (lf 1297089471254331416) (lf 117653516083240) (lf 9076870032243798425638) (lf 1297089471254331416)) (node (lf 4362592311) (lf 810733702350274588) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 117659824472116) (lf 778315) (lf 778315))) (node (node (lf 13758603405) (lf 3457325) (lf 6789140484234552836104) (lf 13758603405)) (node (lf 11068532865973856059404) (lf 963880277192015939) (lf 1153055659521900632) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 95668115193886) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942040) (lf 7896161338824648720460) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 99516071190661) (lf 3375457) (lf 1153035863212032012) (lf 99516071190661)) (node (lf 101716973740197) (lf 7526983234382605828120) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629957) (lf 12080021544) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160192310947151912) (lf 882790748511567884) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 48932092846101) (lf 963853888912908312) (lf 8781587010278994346006) (lf 48932092846101)) (node (lf 31339638497305) (lf 7822338305145354944536) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215151174) (lf 7822338316140471222316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 747687708499165220) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 140750777180230) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 1135001672419401772) (lf 9076770962947600744504) (lf 88255274378863047984037892)) (node (lf 864796144030826654) (lf 9298023790048298139676) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056395) (lf 112162400469046) (lf 2056395) (lf 2056395))) (node (node (lf 11745222791) (lf 3391803) (lf 7674674271766769500168) (lf 11745222791)) (node (lf 1433647) (lf 112163273179212) (lf 1433647) (lf 1433647)) (node (lf 5436416009) (lf 819742001116659742) (lf 5436416009) (lf 5436416009)) (node (lf 1892547) (lf 1008922872280514644) (lf 1892547) (lf 1892547))) (node (node (lf 47830836387863) (lf 3342697) (lf 9076536752677232869390) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 83570400231448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513271053890756680) (lf 918844280247222312) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 68727060930605) (lf 738675560569667598) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828746454143238280) (lf 10469531676) (lf 1153012775078117412) (lf 828746454143238280)) (node (lf 105565532897432) (lf 1134990677303492632) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804653068487) (lf 7084369475098456277038) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 1107975676205760539) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 1693418338862694456) (lf 140754334040102) (lf 1204357)) (node (lf 121506572181645) (lf 864777994370547742) (lf 9076689887159191650340) (lf 121506572181645)) (node (lf 1466539) (lf 918820090991149084) (lf 1466539) (lf 1466539)) (node (lf 53332287332377) (lf 7896161322331974303790) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 10268778629) (lf 3277077) (lf 1099008061853302892) (lf 10268778629)) (node (lf 1035927981061849222) (lf 918834384642531382) (lf 9003074065242245660740) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 1134992876326748188) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 918839884616663104) (lf 14832803997) (lf 14832803997))) (node (node (lf 10134659219) (lf 3375437) (lf 1153040260990173192) (lf 10134659219)) (node (lf 131403384938639) (lf 1135023667417153620) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 117658348077086) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 882790748243132424) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782161559) (lf 3416479) (lf 7969822183543728963604) (lf 118209782161559)) (node (lf 135802102669491) (lf 9297942723055982067736) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 117655261069352) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407344877742) (lf 828747553519894548) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630618117) (lf 9445872513900345131228) (lf 891820488761327684) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 86868935335966) (lf 1153052357497307172) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7379481341585722294300) (lf 8389107757) (lf 8389107757)) (node (lf 123709622395033) (lf 7896071253637961613364) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 42334217805837) (lf 3195173) (lf 6051171642093026263048) (lf 42334217805837)) (node (lf 11611234443) (lf 105560633008192) (lf 9003074071839315427408) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 7084324430306089467934) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6510338129) (lf 918844282663174216) (lf 6510338129) (lf 6510338129))) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 7674584201973245181964) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 85772107743256) (lf 1482805) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 963864884028997672) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 1130537656016338952) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301653) (lf 774702703288090648) (lf 7969732112650693017622) (lf 31337759301653)) (node (lf 35737953558581) (lf 105563317338136) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 7896026213243641315372) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 747682760361295894) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 141304157438144) (lf 140750642249755) (lf 1006706695)) (node (lf 319523) (lf 819749694678155308) (lf 8781532985775163473976) (lf 319523)) (node (lf 4228309039) (lf 7527091322972686172188) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 954862084565925940) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835717) (lf 3457327) (lf 8781388844198808289288) (lf 112711552835717)) (node (lf 11611234445) (lf 109964249923656) (lf 9076897092324469669996) (lf 11611234445)) (node (lf 5436416071) (lf 9297942726354516951070) (lf 5436416071) (lf 5436416071)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877))) (node (node (lf 117108525670533) (lf 3490145) (lf 1153055654421626892) (lf 117108525670533)) (node (lf 134702322573477) (lf 8264852997332330070040) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 900819985864507432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 1130517865075179532) (lf 16040960235) (lf 16040960235))) (node (node (lf 48932092846089) (lf 1134990677303123992) (lf 1153051257046138902) (lf 48932092846089)) (node (lf 4362543145) (lf 116558433779736) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038389123694614) (lf 117659287601196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 882795697320525860) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355835527) (lf 3227913) (lf 1130533262801600592) (lf 13355835527)) (node (lf 125906229436549) (lf 954858784151855150) (lf 1153052358839484472) (lf 125906229436549)) (node (lf 141300197744825) (lf 900805694897848348) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321749) (lf 9298077847537477845046) (lf 6510321749) (lf 6510321749))) (node (node (lf 783713206178758790) (lf 3375425) (lf 9002839845076273135624) (lf 783713206178758790)) (node (lf 61026049777679) (lf 14362001475) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 105563719991326) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1135030259722092640) (lf 1925283) (lf 1925283))) (node (node (lf 47832446984211) (lf 3309933) (lf 9076861011850404134926) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 6715389545532692463640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 1008916274136809512) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639725) (lf 828747553117241358) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972878684850651272) (lf 963856087936163868) (lf 7969822192339821985828) (lf 972878684850651272)) (node (lf 499739) (lf 6641539521041959993372) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 819750797209681966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 1130504672680280102) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1130512370469748792) (lf 1597575)) (node (lf 990895282651873420) (lf 10940039198) (lf 8781587017975575740452) (lf 990895282651873420)) (node (lf 2056363) (lf 1008892084880736284) (lf 2056363) (lf 2056363)) (node (lf 53332287234073) (lf 9298122879135705120814) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 900803497552822404) (lf 3424537) (lf 1130538762238869612) (lf 900803497552822404)) (node (lf 2751782949) (lf 1008906378532118582) (lf 1153055658179723332) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 819741997224230942) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826911) (lf 12885819456) (lf 1826911) (lf 1826911))) (node (node (lf 14161207443) (lf 3490125) (lf 1153051256106614792) (lf 14161207443)) (node (lf 1581231) (lf 1135030259721961539) (lf 1581231) (lf 1581231)) (node (lf 44535388921925) (lf 954849989938020382) (lf 44535388921925) (lf 44535388921925)) (node (lf 909415) (lf 1130512367248523272) (lf 909415) (lf 909415))) (node (node (lf 118208171532423) (lf 3539325) (lf 8781532965983954173972) (lf 118208171532423)) (node (lf 101717107859607) (lf 98966247473176) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 7895990184446622285868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 1130512368053829652) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 9463472261) (lf 7449862207) (lf 1130517868833275972) (lf 9463472261)) (node (lf 4362330137) (lf 107214061027368) (lf 8781478932684030279718) (lf 4362330137)) (node (lf 16980123837) (lf 783712104586002460) (lf 16980123837) (lf 16980123837)) (node (lf 977398781112287384) (lf 109963242962996) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 10537246859) (lf 3326245) (lf 6789068426640514777096) (lf 10537246859)) (node (lf 8633859947400709554314) (lf 918844280247222339) (lf 1153055658985029712) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 7895981169550786134046) (lf 118210990497927) (lf 118210990497927)) (node (lf 12986944728738600517712) (lf 123158724870216) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 99516071190675) (lf 3277145) (lf 9002749775282748817420) (lf 99516071190675)) (node (lf 31339638464533) (lf 702645112269930520) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939109294114897932) (lf 864786790262095912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1108016365720617126) (lf 140747891343368) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5972893719) (lf 878307490654584856) (lf 8781397859094644441110) (lf 5972893719)) (node (lf 35737953558569) (lf 864774698855563288) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 7822284272944942678060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566579) (lf 891797948437413910) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 972886377069330459) (lf 1543626759)) (node (lf 1368227) (lf 11544059948) (lf 9076689898154307928120) (lf 1368227)) (node (lf 516143) (lf 819740901605031964) (lf 516143) (lf 516143)) (node (lf 1810587) (lf 7527136373262611120182) (lf 1810587) (lf 1810587))) (node (node (lf 25840603750411) (lf 3522869) (lf 7674593206973476683784) (lf 25840603750411)) (node (lf 11611185293) (lf 13690830915) (lf 1153056760912593012) (lf 11611185293)) (node (lf 4899528713) (lf 7896017198347805163550) (lf 4899528713) (lf 4899528713)) (node (lf 106994141370981130044981282) (lf 138552693194836) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 6125057700878335901710) (lf 7822122132367603810436)) (node (lf 134702859493557) (lf 810731499300388888) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 1135007169977434152) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 1130533258238197772) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280507029) (lf 107212853018652) (lf 6789149506826970382372) (lf 119307280507029)) (node (lf 106115288719541) (lf 138548666662936) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 954857686519414828) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 936838892849070116) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 140754334384208) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 900827139937992756) (lf 7674737355146901635140) (lf 1026919682161262724)) (node (lf 17248559289) (lf 918820093407363100) (lf 17248559289) (lf 17248559289)) (node (lf 6241820749) (lf 138550679928886) (lf 6241820749) (lf 6241820749))) (node (node (lf 14026924169) (lf 3178821) (lf 7674728314962298044424) (lf 14026924169)) (node (lf 11745452199) (lf 1335408) (lf 11745452199) (lf 11745452199)) (node (lf 119311039013061) (lf 864777997390446622) (lf 119311039013061) (lf 119311039013061)) (node (lf 893029) (lf 1130481580922486792) (lf 893029) (lf 893029))) (node (node (lf 84022336846697872777953286) (lf 3457393) (lf 7674521155976508391444) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 7822194189957278826520) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 954875276826345512) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 936833944174329870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 221203) (lf 85769423708188) (lf 1153022670682914852) (lf 221203)) (node (lf 417835) (lf 86871887822876) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 105564793733166) (lf 1777753) (lf 1777753)) (node (lf 135805928128694) (lf 1130512369261789222) (lf 135805928128694) (lf 135805928128694)))))) (node (node (node (node (node (lf 90117) (lf 7986913369) (lf 1062940781927301158) (lf 90117)) (node (lf 1286173) (lf 107212987236382) (lf 9002893903664964468772) (lf 1286173)) (node (lf 1548459) (lf 9297870667660967264284) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 112161863598126) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9740205152082650513412) (lf 3162383) (lf 1130537661385048152) (lf 9740205152082650513412)) (node (lf 88859811084653856798556166) (lf 954870335466537012) (lf 7969930296323065118788) (lf 88859811084653856798556166)) (node (lf 680003) (lf 138548935098396) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 109964048269376) (lf 8389369885) (lf 8389369885))) (node (node (lf 1712265) (lf 3342661) (lf 7969885227341442498568) (lf 1712265)) (node (lf 16040452263) (lf 963886874261880867) (lf 16040452263) (lf 16040452263)) (node (lf 7969930299079227113608) (lf 900806794409476126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 738675560167014408) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615582834835) (lf 3408249) (lf 7305649324896429572116) (lf 100615582834835)) (node (lf 65424633159703) (lf 6715398552731947221016) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 14362001448) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930401964) (lf 1098963530759962638) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1089541) (lf 14020088509751603462204) (lf 1130533261190987832) (lf 1089541)) (node (lf 34636696838159) (lf 963857187447529502) (lf 9002983975657512042532) (lf 34636696838159)) (node (lf 4362575917) (lf 7822194192156302082076) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764505) (lf 100067638165556) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13624254603) (lf 3522845) (lf 140754334629998) (lf 13624254603)) (node (lf 3825541157) (lf 12885450816) (lf 1153040265150922822) (lf 3825541157)) (node (lf 125908377182341) (lf 954849988058611742) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 9298113881832055013440) (lf 6376054815) (lf 6376054815))) (node (node (lf 46732801122323) (lf 3342673) (lf 8781316788803793485836) (lf 46732801122323)) (node (lf 3557187603) (lf 6346382606463792283672) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162629) (lf 1134993975838375966) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 1130522262853320712) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026205551489900690) (lf 3473791) (lf 1153051256911921172) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7527091320773662916632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 7822230229749414133804) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171728) (lf 1062934734143586324) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 11074117765) (lf 1720439936224313406) (lf 1130533261996294212) (lf 11074117765)) (node (lf 6510092317) (lf 1335336) (lf 1153040263003439142) (lf 6510092317)) (node (lf 16980091053) (lf 98966515908636) (lf 16980091053) (lf 16980091053)) (node (lf 761931) (lf 918833287546896436) (lf 761931) (lf 761931))) (node (node (lf 11610988677) (lf 3326247) (lf 7674521149379438624776) (lf 11610988677)) (node (lf 11068316684945203691532) (lf 13423370312) (lf 9076870059731589120088) (lf 11068316684945203691532)) (node (lf 1035945575395639430) (lf 7084333437505344225310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345474265) (lf 117661435084876) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321931657349) (lf 3490139) (lf 9076689873965052117004) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 6641539518842936737816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 864790088797028392) (lf 130306155323589) (lf 130306155323589)) (node (lf 925737) (lf 747682759690207244) (lf 925737) (lf 925737))) (node (node (lf 5972893717) (lf 13087473688) (lf 9002839852772854530070) (lf 5972893717)) (node (lf 3825655833) (lf 8265042148516679974936) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 7822320301741961707564) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1130534358420930582) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 1130534361642156102) (lf 4765048839)) (node (lf 29140078338053) (lf 1008900880973979692) (lf 9076734934150581715000) (lf 29140078338053)) (node (lf 12819292335) (lf 7896071240443822080028) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 9298023804341949300790) (lf 1728715) (lf 1728715))) (node (node (lf 10671480971) (lf 3522871) (lf 1153012773199069192) (lf 10671480971)) (node (lf 103915460010125) (lf 963882476215304259) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 100066161770526) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 16912449648) (lf 1876131) (lf 1876131))) (node (node (lf 1237015) (lf 3211625) (lf 7969732108252646506510) (lf 1237015)) (node (lf 134702859460773) (lf 10200875032) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396716473473078755400) (lf 963875879145439272) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722712141) (lf 140754333827084) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 119307280490633) (lf 900827138327379996) (lf 8707610890496253411364) (lf 119307280490633)) (node (lf 105565532897460) (lf 963853890657894424) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415255) (lf 98967723868206) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896951) (lf 1071946881670430756) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 77978150488493595035746308) (lf 958521) (lf 1130537658029604902) (lf 77978150488493595035746308)) (node (lf 6241361933) (lf 878300893987373086) (lf 8707755005684329529380) (lf 6241361933)) (node (lf 1564843) (lf 819740897712603164) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 117659421818926) (lf 5973401625) (lf 5973401625))) (node (node (lf 10268778631) (lf 3391763) (lf 1071986461069115419) (lf 10268778631)) (node (lf 819750800901554310) (lf 98963563241524) (lf 1153035866970128452) (lf 819750800901554310)) (node (lf 1728707) (lf 963856089681149980) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 112163071557696) (lf 15101304989) (lf 15101304989))) (node (node (lf 5570207763) (lf 3260743) (lf 8781587002582412951560) (lf 5570207763)) (node (lf 131403384971431) (lf 1008922877850550356) (lf 131403384971431) (lf 131403384971431)) (node (lf 972891882211803272) (lf 918821192918990878) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16443613413) (lf 828747552714588168) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171548823) (lf 3219847) (lf 6789149498030877360148) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 7822203197156533583896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 963886874261880872) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 1130493676355878932) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 4630585349) (lf 141304224653533) (lf 1130538758749208632) (lf 4630585349)) (node (lf 999886538786652302) (lf 1008913529518686238) (lf 9076861023945032040484) (lf 999886538786652302)) (node (lf 4094074909) (lf 9297933718055750565916) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 7527136372163099492404) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1155085) (lf 3244321) (lf 140754334695542) (lf 1155085)) (node (lf 3154485291) (lf 963875879145463872) (lf 8707836094666878156880) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 1134993975837786142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 1008911877164236864) (lf 14967038111) (lf 14967038111))) (node (node (lf 46732801187861) (lf 3473749) (lf 6789140486433576091660) (lf 46732801187861)) (node (lf 12282388627) (lf 7084252369413516525592) (lf 12282388627) (lf 12282388627)) (node (lf 51132458639373) (lf 918828887084204072) (lf 51132458639373) (lf 51132458639373)) (node (lf 6912794663) (lf 1130534357481406472) (lf 6912794663) (lf 6912794663))) (node (node (lf 1253401) (lf 734173610880778264) (lf 7231862349700968775702) (lf 1253401)) (node (lf 9076653869361651826838) (lf 819738702581776408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 7084369473998944649260) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 140747891441684) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 141304157438144) (lf 1107993268392067099) (lf 13221798021)) (node (lf 1297089473536049176) (lf 13087146024) (lf 1153052357631524902) (lf 1297089473536049176)) (node (lf 4362592303) (lf 9297969746852769595420) (lf 4362592303) (lf 4362592303)) (node (lf 778267) (lf 12080513076) (lf 778267) (lf 778267))) (node (node (lf 13758734477) (lf 3506477) (lf 7674584199774221926408) (lf 13758734477)) (node (lf 90673421238057828838834188) (lf 963880284506996808) (lf 1153056759033544792) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 7822203200455068467230) (lf 4899528773) (lf 4899528773)) (node (lf 1153045214564942032) (lf 954875278705459276) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108257235077) (lf 3408225) (lf 1153040261258608652) (lf 117108257235077)) (node (lf 101716973740181) (lf 86871619387416) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 954862082686615592) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1130511268005314572) (lf 1925227) (lf 1925227))) (node (node (lf 3825410057) (lf 1008895936929988632) (lf 8781623039076013375510) (lf 3825410057)) (node (lf 3825639465) (lf 7896125281440327368728) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 7896125292435443646508) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1130494776941264932) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 140754334302278) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 864786790463569966) (lf 9003074058645175894072) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 109961632350236) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 7822338321638029361206) (lf 1663131) (lf 1663131))) (node (node (lf 11745353871) (lf 3506491) (lf 7969822176946659196936) (lf 11745353871)) (node (lf 25841409253391) (lf 1135019264605519939) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973286921) (lf 9297978755151535980574) (lf 5973286921) (lf 5973286921)) (node (lf 1892515) (lf 1135023662652325972) (lf 1892515) (lf 1892515))) (node (node (lf 47832447000599) (lf 3359083) (lf 1153011674090078222) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 1134990677302902808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 13422362664) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722466349) (lf 1130493675953225742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972861642219094152) (lf 13087506460) (lf 7231952429390097743908) (lf 972861642219094152)) (node (lf 105565532881048) (lf 711654505716105244) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804116066455) (lf 7527091332868290822190) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 1107975678689460260) (lf 7986896983) (lf 7986896983))))) (node (node (node (node (lf 1597573) (lf 2072827) (lf 882806692436803640) (lf 1597573)) (node (lf 846763051944411276) (lf 878307491057238046) (lf 1153030367264423972) (lf 846763051944411276)) (node (lf 1466523) (lf 10469310492) (lf 1466523) (lf 1466523)) (node (lf 5973385289) (lf 954858786031042606) (lf 5973385289) (lf 5973385289))) (node (node (lf 13490004101) (lf 3162391) (lf 1130537662727225452) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 12214362166) (lf 9076861041537218084932) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 774706000279437342) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353229) (lf 9298077853035035983936) (lf 16980353229) (lf 16980353229))) (node (node (lf 12013707411) (lf 3391821) (lf 8781713103371979554824) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 117655261069379) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 10604118046) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 1130511267736879112) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985488019) (lf 3441021) (lf 8781478922788425629716) (lf 100615985488019)) (node (lf 105015777091751) (lf 6715425574329711493144) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 123152819290152) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 1130504671472320532) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483200005) (lf 9445872513900345000124) (lf 1130512371275055172) (lf 2483200005)) (node (lf 2080612377) (lf 107212987826206) (lf 7674674288259443916838) (lf 2080612377)) (node (lf 8389107741) (lf 7527055294175667142684) (lf 8389107741) (lf 8389107741)) (node (lf 1008925627905638600) (lf 864790092018352180) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 9887652997285959254020) (lf 3227941) (lf 6789041405042750504968) (lf 9887652997285959254020)) (node (lf 15772000427) (lf 1135012667535679552) (lf 9076861048134287851600) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 7527046288075924013086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510321753) (lf 9298077857433082495048) (lf 6510321753) (lf 6510321753))) (node (node (lf 83418980840614172431630340) (lf 3424599) (lf 7969732107153134878732) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 7822122132363240767512) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827885064449117683724) (lf 94565516541992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 1107960283042897928) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346069) (lf 819738699561877528) (lf 8707601875600417259542) (lf 48929945346069)) (node (lf 31339772813353) (lf 7822284261949826400280) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 9297978762848117375020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 1130494776001740822) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 140750642962500) (lf 1543577607)) (node (lf 352291) (lf 864785690951942188) (lf 7674737348549831868472) (lf 352291)) (node (lf 4228309023) (lf 100066027552796) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 963869283820683316) (lf 1810643) (lf 1810643))) (node (node (lf 112711552966797) (lf 3375413) (lf 9002749773083725561864) (lf 112711552966797)) (node (lf 15906218155) (lf 1135017065582231619) (lf 1153055660864077932) (lf 15906218155)) (node (lf 44535120453641) (lf 7084360459103108497438) (lf 44535120453641) (lf 44535120453641)) (node (lf 827427) (lf 1135019264605814860) (lf 827427) (lf 827427))) (node (node (lf 117110136348821) (lf 3514795) (lf 6051198666989325418510) (lf 117110136348821)) (node (lf 134702322573461) (lf 711652311524687896) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 954863182198259752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 972862741059141644) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252196339615170568) (lf 1135014318682636312) (lf 9076870023447705403414) (lf 84628054252196339615170568)) (node (lf 4362543129) (lf 117657945423896) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 11543642156) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 891802896575283236) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208417415) (lf 3260681) (lf 1130534362313244752) (lf 11208417415)) (node (lf 810742502000967812) (lf 1008901980485607470) (lf 9076897063737167347768) (lf 810742502000967812)) (node (lf 17248559295) (lf 112160655638556) (lf 17248559295) (lf 17248559295)) (node (lf 6510321741) (lf 116560447045686) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171597) (lf 3408193) (lf 9076626821371245559816) (lf 1171597)) (node (lf 11142112669538808283150) (lf 14362894422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013063) (lf 7822284265248361283614) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990851) (lf 698134917183275016) (lf 1990851) (lf 1990851))) (node (node (lf 47830836371463) (lf 3285391) (lf 1153056754067488782) (lf 47830836371463)) (node (lf 1499191) (lf 7084324427007554584600) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 109958679560232) (lf 15101206729) (lf 15101206729)) (node (lf 130307900154029) (lf 882790748645785614) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269787) (lf 963877533110681628) (lf 8707691955289546227748) (lf 1269787)) (node (lf 516147) (lf 6715326497336932417564) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 9297978763947629002798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 882796796832153638) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204363) (lf 1711436585663037532) (lf 1130517868027969592) (lf 1204363)) (node (lf 8117414155484147122316) (lf 10603749406) (lf 9002947946860493013028) (lf 8117414155484147122316)) (node (lf 2056347) (lf 85769423487004) (lf 2056347) (lf 2056347)) (node (lf 6510288921) (lf 1008901981559586862) (lf 6510288921) (lf 6510288921))) (node (node (lf 1006739467) (lf 3375389) (lf 140754334613612) (lf 1006739467)) (node (lf 31338833174537) (lf 100063074869302) (lf 7969930297422576746566) (lf 31338833174537)) (node (lf 117111747322053) (lf 864777994169024542) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338135) (lf 138551351017536) (lf 6510338135) (lf 6510338135))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 1153052355618258952) (lf 7748434236364146507923)) (node (lf 1581229) (lf 1135030264486920288) (lf 1581229) (lf 1581229)) (node (lf 44535388921869) (lf 9298113863140357341214) (lf 44535388921869) (lf 44535388921869)) (node (lf 974951) (lf 936833943771676680) (lf 974951) (lf 974951))) (node (node (lf 118209782210711) (lf 3359103) (lf 9076680871163843870740) (lf 118209782210711)) (node (lf 135802102669479) (lf 7896017195049270280216) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 7084360466799689891884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 936833944576983060) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 10000343173) (lf 210014640652382) (lf 972885277557686299) (lf 10000343173)) (node (lf 6509813785) (lf 109962102112296) (lf 1153022670817132582) (lf 6509813785)) (node (lf 12685058221) (lf 9297942725255005323292) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905540248) (lf 900818889037381684) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 11610988683) (lf 3162407) (lf 7674512142180183867400) (lf 11610988683)) (node (lf 1417261) (lf 918844288233209928) (lf 8781713147352444665944) (lf 1417261)) (node (lf 1035945575462789314) (lf 8264916051025648255006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 13422690376) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117108257235091) (lf 3359067) (lf 9076536751577721241612) (lf 117108257235091)) (node (lf 64325255864357) (lf 9297861658262689251352) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724082885) (lf 918829986595848232) (lf 114912724082885) (lf 114912724082885)) (node (lf 925799) (lf 140754333794312) (lf 925799) (lf 925799))) (node (node (lf 31337759301641) (lf 900803493190197272) (lf 7231952421693516349462) (lf 31337759301641)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 7896071249239915102252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679253) (lf 972862741730230294) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2617368583) (lf 3260675) (lf 972886381565771846) (lf 2617368583)) (node (lf 1400995) (lf 11543273516) (lf 7969930289725995352120) (lf 1400995)) (node (lf 516127) (lf 9297978754052024352796) (lf 516127) (lf 516127)) (node (lf 1827027) (lf 105565330604086) (lf 1827027) (lf 1827027))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 7969741112153366380552) (lf 9961448981879698046982)) (node (lf 15906218149) (lf 13691805772) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852101) (lf 810734801861902366) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 123159664394326) (lf 1892581) (lf 1892581))) (node (node (lf 7822230220957885309074) (lf 3228003) (lf 6789140487533087719438) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 819738698689347608) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 900825483422728232) (lf 53331750395977) (lf 53331750395977)) (node (lf 15772246187) (lf 1130534357749841932) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462601) (lf 783712101566103580) (lf 7231871364596804927524) (lf 101715094462601)) (node (lf 101717107974297) (lf 7896161310237346398232) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653084887) (lf 963864885774172204) (lf 135804653084887) (lf 135804653084887)) (node (lf 1103514964915290292) (lf 1130517866685792292) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122313) (lf 3195149) (lf 1062968269717995608) (lf 1122313)) (node (lf 8412526040113556504708) (lf 918833285130903604) (lf 7969885260326791331908) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 9298077833243826683932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389369941) (lf 954863184077553718) (lf 8389369941) (lf 8389369941))) (node (node (lf 1712271) (lf 3195205) (lf 7969876220142187741192) (lf 1712271)) (node (lf 11745452175) (lf 917571) (lf 11745452175) (lf 11745452175)) (node (lf 114912455598217) (lf 9298023791147809767454) (lf 114912455598217) (lf 114912455598217)) (node (lf 958565) (lf 698139315229851656) (lf 958565) (lf 958565))) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 8781325800401094754324) (lf 84023517438318590189256710)) (node (lf 65424767508503) (lf 7895981166252251250712) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151123) (lf 1008918473160097832) (lf 5839151123) (lf 5839151123)) (node (lf 139104127393965) (lf 1130517865209397262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 107212853608476) (lf 7305793448880598712356) (lf 1286299)) (node (lf 352283) (lf 7822131141761518780444) (lf 352283) (lf 352283)) (node (lf 53332287348821) (lf 7822284274044454305838) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 936839992360697894) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 155653) (lf 974937) (lf 1130533259983028262) (lf 155653)) (node (lf 1946329101) (lf 774706001822973982) (lf 9076680879959936892964) (lf 1946329101)) (node (lf 1548443) (lf 774704900767809564) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 7822338317239982850094) (lf 6510288983) (lf 6510288983))) (node (node (lf 79791760605869319544422404) (lf 3211535) (lf 1130538760896692312) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 963877534721294388) (lf 8707800059272789360708) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7896161312436369653788) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 7822320312737077985344) (lf 15101305045) (lf 15101305045))) (node (node (lf 114358739894408) (lf 3162439) (lf 8781541966586139164680) (lf 114358739894408)) (node (lf 12819226767) (lf 963886874261880899) (lf 12819226767) (lf 12819226767)) (node (lf 936859236700815496) (lf 112160789856286) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7852564549) (lf 1130493675550572552) (lf 7852564549) (lf 7852564549))) (node (node (lf 118207768879251) (lf 3424633) (lf 7674584206371291693076) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 7084333434206809341976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 15033172008) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 1130537656418992142) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 872488965) (lf 141304224719085) (lf 1071957876786708536) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 963857187447791646) (lf 9076770951952484466724) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 7895981168451274506268) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 7896026217641687826484) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476787339) (lf 3490079) (lf 1130538762775740532) (lf 11476787339)) (node (lf 2751766537) (lf 13087801408) (lf 8781713137456840015942) (lf 2751766537)) (node (lf 8412670172896167502018) (lf 963857187447570462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778271) (lf 8265105220901695832128) (lf 778271) (lf 778271))) (node (node (lf 29139004497941) (lf 3375445) (lf 9076464693983683182604) (lf 29139004497941)) (node (lf 12282405043) (lf 6420169582758764707864) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 810742494416699432) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1062934733338279944) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 1153052356423565332) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 100065759117336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 7896017206044386557996) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1130533258775068692) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 141304224555201) (lf 1130534361507938372) (lf 13221601413)) (node (lf 6510092313) (lf 1597480) (lf 8781713119864653971494) (lf 6510092313)) (node (lf 16980091037) (lf 7822230220953321111580) (lf 16980091037) (lf 16980091037)) (node (lf 761883) (lf 9298077846437966217268) (lf 761883) (lf 761883))) (node (node (lf 13758472325) (lf 3375405) (lf 8781325793804024987656) (lf 13758472325)) (node (lf 11068532865973856059428) (lf 954873077803057219) (lf 1153052360986968152) (lf 11068532865973856059428)) (node (lf 1646665) (lf 7379481342685233922078) (lf 1646665) (lf 1646665)) (node (lf 141302345441489) (lf 13691125836) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 99516339658901) (lf 3539291) (lf 7969930265536739541004) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 6715326495137909162008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 900818886352863272) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583899689) (lf 1130494775330652172) (lf 7583899689) (lf 7583899689))) (node (node (lf 31337759285257) (lf 954846689523949592) (lf 9076626829067826954262) (lf 31337759285257)) (node (lf 35737953542185) (lf 900803495874592792) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 900814490990870572) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 1107970730551590934) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1130537660177088582) (lf 9597689991)) (node (lf 55528894341157) (lf 94565516730412) (lf 8781623057767711047736) (lf 55528894341157)) (node (lf 12819292319) (lf 8265006121918684200988) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 109963377180726) (lf 2056403) (lf 2056403))) (node (node (lf 11745222795) (lf 3277113) (lf 7231952413996934955016) (lf 11745222795)) (node (lf 130303739076749) (lf 1008918473160097859) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 7822239229252087496734) (lf 4899512329) (lf 4899512329)) (node (lf 1925351) (lf 963886876006727764) (lf 1925351) (lf 1925351))) (node (node (lf 47830433718291) (lf 3228009) (lf 8781388847497343172622) (lf 47830433718291)) (node (lf 134702322458773) (lf 963853888912687128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791060552) (lf 105560632983592) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68726792478765) (lf 698139315632504846) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 119309428007061) (lf 918820090991370268) (lf 9002758795676143108132) (lf 119309428007061)) (node (lf 864792845495992472) (lf 9298122867041077215256) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164807) (lf 7896017207143898185774) (lf 135804116164807) (lf 135804116164807)) (node (lf 974935) (lf 1098968479434702884) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1106053) (lf 7852466233) (lf 1107976778201088038) (lf 1106053)) (node (lf 33537050976269) (lf 819741998096760862) (lf 8781541981979301953572) (lf 33537050976269)) (node (lf 1564827) (lf 864776894657396764) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 11677859886) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 13490004103) (lf 3178773) (lf 1071986464089030764) (lf 13490004103)) (node (lf 1035927981531652258) (lf 1135014320561684532) (lf 8781623064364780814404) (lf 1035927981531652258)) (node (lf 1613893) (lf 9298122869240100470812) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 7822338327135587500096) (lf 14832804045) (lf 14832804045))) (node (node (lf 3422740499) (lf 3293511) (lf 1153035862943596552) (lf 3422740499)) (node (lf 105015105872015) (lf 116555749425219) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 9298077834343338311710) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1130504670667014152) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834823) (lf 3375485) (lf 7305739396888977145876) (lf 100615582834823)) (node (lf 101717107957927) (lf 7895990173451506008088) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 116555749425192) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449960495) (lf 747682760227078164) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1409392645) (lf 141304224653501) (lf 140754334187576) (lf 1409392645)) (node (lf 999903581552459926) (lf 86868935073822) (lf 1153051257985663012) (lf 999903581552459926)) (node (lf 8389107765) (lf 6715398554930970476572) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493337) (lf 105565196386356) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 42333143932939) (lf 3277089) (lf 6789032397843495747592) (lf 42333143932939)) (node (lf 3020251147) (lf 1008911876090257472) (lf 8781623070961850581072) (lf 3020251147)) (node (lf 8412670172895966150788) (lf 6641602572536254922782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 1135012667536048192) (lf 1843297) (lf 1843297))) (node (node (lf 46732801122309) (lf 3539285) (lf 7231862344203410636812) (lf 46732801122309)) (node (lf 16308953267) (lf 7379400274593406222360) (lf 16308953267) (lf 16308953267)) (node (lf 59928551661581) (lf 11543085096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 1098953083653939208) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677910037) (lf 711652308504789016) (lf 7305649325995941199894) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 9297978751853001097240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 7527091331768779194412) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 140754333892628) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7231862348606289805445) (lf 141304157438144) (lf 1107993270875504708) (lf 7231862348606289805445)) (node (lf 1297089473536032792) (lf 138551552344104) (lf 1153056755678101542) (lf 1297089473536032792)) (node (lf 4362592287) (lf 7084369465202851627036) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 138550545711156) (lf 680011) (lf 680011))) (node (node (lf 95118293049477) (lf 3359023) (lf 7969732104954111623176) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 1008916280780783688) (lf 9076870070726705397868) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 7895990176750040891422) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564909264) (lf 9298113888429124780108) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 117110136316053) (lf 3440993) (lf 9076861010750892507148) (lf 117110136316053)) (node (lf 134702591025331) (lf 7822131139562495524888) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132676) (lf 963869282075574312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 1130512367516958732) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972893705) (lf 1008913529116033048) (lf 9076770944255903072278) (lf 5972893705)) (node (lf 3825639449) (lf 918817894384107544) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 918828889500385324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 828752501791981604) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 1130522267685158992) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 11677491246) (lf 9076861034940148318264) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 7822320292945868685340) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 7896125297933001785398) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 96217938911371) (lf 3522875) (lf 8707691939896383438856) (lf 96217938911371)) (node (lf 61026049810471) (lf 14227767363) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 7379562407478526738462) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891))) (node (node (lf 30238650327059) (lf 3178861) (lf 8781478919489890746382) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 6420241640352802766872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 954873077803057192) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 747682759824424974) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667668) (lf 954870333855924252) (lf 7305739405685070168100) (lf 972878684850667668)) (node (lf 499763) (lf 6346391615862070296604) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 100067235512366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 140754334023716) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1138823) (lf 2056435) (lf 1130511270958104632) (lf 1138823)) (node (lf 990878240020267148) (lf 900806791725080606) (lf 7969930278730879074340) (lf 990878240020267148)) (node (lf 2056371) (lf 954848888546983964) (lf 2056371) (lf 2056371)) (node (lf 5973385241) (lf 9298113871936450363438) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370117) (lf 3211543) (lf 1108015258624950299) (lf 110511187370117)) (node (lf 31338833174565) (lf 954863182198366262) (lf 1153051260133146692) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 783713199668396062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 116561118134336) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161191059) (lf 3440973) (lf 9003074032256896827400) (lf 14161191059)) (node (lf 12953444525) (lf 1135024762163740739) (lf 12953444525) (lf 12953444525)) (node (lf 1053954476615417994) (lf 138549069316126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 891787497707888648) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171532435) (lf 3473789) (lf 9076626827968315326484) (lf 118208171532435)) (node (lf 105015777091735) (lf 7084360455804573614104) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 138546787516456) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040935598) (lf 882790749048438804) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 4630683653) (lf 9445872513899808129212) (lf 936856480001851419) (lf 4630683653)) (node (lf 4362330141) (lf 1134993975838007326) (lf 7969822193439333613606) (lf 4362330141)) (node (lf 12953559221) (lf 95667980976156) (lf 12953559221) (lf 12953559221)) (node (lf 8265118743802991411352) (lf 9298023803242437673012) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9887797112474035109892) (lf 3260709) (lf 8781289765007005958152) (lf 9887797112474035109892)) (node (lf 11745452171) (lf 1135014321366990912) (lf 1153051260938453072) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 94568603549726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510321745) (lf 116561655005256) (lf 6510321745) (lf 6510321745))) (node (node (lf 83418980840616371656237060) (lf 3490135) (lf 8707601870102859120652) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 7895909108658213191704) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114947084) (lf 1135001672419213352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1107970729612066824) (lf 16577781927) (lf 16577781927))) (node (node (lf 1677910025) (lf 864780748853870616) (lf 8781388851895389683734) (lf 1677910025)) (node (lf 31339772813337) (lf 7896071238244798824472) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 7527136367765052981292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1130504671606538262) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 140754334285892) (lf 2617319431)) (node (lf 417827) (lf 900827139401121836) (lf 8781541992974418231352) (lf 417827)) (node (lf 516151) (lf 7822239228152575868956) (lf 516151) (lf 516151)) (node (lf 1810635) (lf 1135006070466281524) (lf 1810635) (lf 1810635))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 1153011673687425032) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 1135017070347386952) (lf 1153056760375722092) (lf 130303739125901)) (node (lf 5973286983) (lf 7527082316872943042590) (lf 5973286983) (lf 5973286983)) (node (lf 843843) (lf 117661971955796) (lf 843843) (lf 843843))) (node (node (lf 117110136283269) (lf 3539297) (lf 8781316789903305113614) (lf 117110136283269)) (node (lf 103916265447589) (lf 9297870665461944008728) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 963870381587218472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1130522263121756172) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 711654507528044572) (lf 1153052356557783062) (lf 84122774184073)) (node (lf 3825541145) (lf 123155503644696) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 138550008840236) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980628) (lf 1130512369127571492) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 1130537660848177232) (lf 13355901063)) (node (lf 1026919682631049378) (lf 1135002771931029550) (lf 1153055657374416952) (lf 1026919682631049378)) (node (lf 12953559225) (lf 7822338307344378200092) (lf 12953559225) (lf 12953559225)) (node (lf 8389402717) (lf 117659958689846) (lf 8389402717) (lf 8389402717))) (node (node (lf 14026924173) (lf 3522881) (lf 1153022668803866632) (lf 14026924173)) (node (lf 11142328850567594852390) (lf 15033172035) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614601) (lf 7896071241543333707806) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47832447049751) (lf 3375473) (lf 6051207677487115059220) (lf 47832447049751)) (node (lf 31339772796967) (lf 7527046284777389129752) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 1135017065582231592) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 1130511268139532302) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 237595) (lf 1008913529384468508) (lf 8781478931584518651940) (lf 237595)) (node (lf 516139) (lf 7084261378811794538524) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 7379562416274619760686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 1130511269750145062) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1597579) (lf 1711436585663037500) (lf 972878684984377400) (lf 1597579)) (node (lf 1302559) (lf 13087522846) (lf 9076734923155465437220) (lf 1302559)) (node (lf 9224227824150015983770) (lf 6715389547731715719196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 103971162662587912732344344) (lf 1135002771931398190) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 2885804043) (lf 3391773) (lf 1130537662861443182) (lf 2885804043)) (node (lf 3825541159) (lf 1135007169977540662) (lf 8707800060372300988486) (lf 3825541159)) (node (lf 112713432342661) (lf 900806791724859422) (lf 112713432342661) (lf 112713432342661)) (node (lf 794719) (lf 7896161332227578953792) (lf 794719) (lf 794719))) (node (node (lf 1220629) (lf 3211601) (lf 1153055654153191432) (lf 1220629)) (node (lf 12886327468) (lf 138546787516483) (lf 12886327468) (lf 12886327468)) (node (lf 59928551710789) (lf 963857189192777758) (lf 59928551710789) (lf 59928551710789)) (node (lf 843847) (lf 1130517864806744072) (lf 843847) (lf 843847))) (node (node (lf 118209782145159) (lf 3383707) (lf 8781587009179482718228) (lf 118209782145159)) (node (lf 135802102669463) (lf 810731503327019032) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974708232082422267924) (lf 7379508371979579588652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946257) (lf 1130517865612050452) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11074084997) (lf 210014640652350) (lf 972885282054144068) (lf 11074084997)) (node (lf 6510092319) (lf 109964249595944) (lf 8781532975879558823974) (lf 6510092319)) (node (lf 12685058205) (lf 7084360458003596869660) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627771322520) (lf 112162266251316) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 13758472331) (lf 3211559) (lf 7969660047360073564168) (lf 13758472331)) (node (lf 24741897609229) (lf 13422362659) (lf 9003074076237361938520) (lf 24741897609229)) (node (lf 963880284776317062) (lf 774706004842872862) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345490649) (lf 954873079682203720) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 99516339626131) (lf 3391835) (lf 1153011673955860492) (lf 99516339626131)) (node (lf 64325255864341) (lf 711652306692849688) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871749) (lf 11677319208) (lf 130305886871749) (lf 130305886871749)) (node (lf 925797) (lf 1130484879725854732) (lf 925797) (lf 925797))) (node (node (lf 48929945346057) (lf 900827138058944536) (lf 7674674279463350894614) (lf 48929945346057)) (node (lf 4362543159) (lf 7527172385566955733016) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 864785693971841068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679221) (lf 1130522263792844822) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 1130522267014070342) (lf 4764852231)) (node (lf 1466531) (lf 13087637548) (lf 8707800052675719594040) (lf 1466531)) (node (lf 12953575607) (lf 7527136358968959959068) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 7822284278442500816950) (lf 1827019) (lf 1827019))) (node (node (lf 1215988393071165446) (lf 3408183) (lf 8707610875103090622472) (lf 1215988393071165446)) (node (lf 12684992653) (lf 954875276826345507) (lf 12684992653) (lf 12684992653)) (node (lf 5436416069) (lf 9297969747952281223198) (lf 5436416069) (lf 5436416069)) (node (lf 1925349) (lf 14362214486) (lf 1925349) (lf 1925349))) (node (node (lf 7822230218758660702340) (lf 3309923) (lf 7231862345302922264590) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 864774695634141208) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 918839882200645672) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023324234301610) (lf 1130537656284774412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119307280507017) (lf 864776894858919964) (lf 7305658340891777351716) (lf 119307280507017)) (node (lf 106115288719513) (lf 954846691403137048) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610110881943) (lf 9298122878036193493036) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041811574325428) (lf 972867689868099620) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 1130533263338471512) (lf 40134926082057)) (node (lf 1368103) (lf 12080144436) (lf 8781541999571487998020) (lf 1368103)) (node (lf 565315) (lf 116558702215196) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 963870383332311094) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155209) (lf 3227973) (lf 8781532959386884407304) (lf 1155209)) (node (lf 16040452267) (lf 1597552) (lf 16040452267) (lf 16040452267)) (node (lf 119310502109321) (lf 7527172388865490616350) (lf 119310502109321) (lf 119310502109321)) (node (lf 827461) (lf 1130484879457419272) (lf 827461) (lf 827461))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 1153003977911222292) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 8264916047727113371672) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 112157702848552) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598604) (lf 972862741193359374) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1302683) (lf 1134992876326379548) (lf 7674728330355460833316) (lf 1302683)) (node (lf 11584834534455200006170) (lf 7895918118056491204636) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 48934106603593) (lf 7896071250339426730030) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805122822326) (lf 1130517866820010022) (lf 135805122822326) (lf 135805122822326)))))) (node (node (node (node (node (lf 548871) (lf 974905) (lf 1130534359494672422) (lf 548871)) (node (lf 6241361941) (lf 783713201077731358) (lf 7674737337554715590692) (lf 6241361941)) (node (lf 2056381) (lf 783712100156768284) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 9298077843139431333934) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9740205152083657170950) (lf 3244303) (lf 140751985139800) (lf 9740205152083657170950)) (node (lf 88859811120685952352403462) (lf 1008905279020490804) (lf 8781587035567761784900) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 954848890426392604) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 7896107289032050409536) (lf 15101305037) (lf 15101305037))) (node (node (lf 1204243) (lf 3211591) (lf 1153030365385375752) (lf 1204243)) (node (lf 16040583343) (lf 963886881576763476) (lf 16040583343) (lf 16040583343)) (node (lf 972888033719779464) (lf 7822338308443889827870) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852564517) (lf 747682759421771784) (lf 7852564517) (lf 7852564517))) (node (node (lf 87421443301511) (lf 3449251) (lf 7969732111551181389844) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 7527055291976643887128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 917544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135037413527748780) (lf 140754333843470) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1409359877) (lf 141304224719069) (lf 1130534360702631992) (lf 1409359877)) (node (lf 105014031999119) (lf 963877533244899358) (lf 1153040262869221412) (lf 105014031999119)) (node (lf 8389140541) (lf 8264916049926136627228) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 819754095744565300) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624270987) (lf 3178785) (lf 140753864188020) (lf 13624270987)) (node (lf 3825541129) (lf 954868679756505152) (lf 9076861042636729712710) (lf 3825541129)) (node (lf 7822338331541218279556) (lf 1008893184392364062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 963875880890449984) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190542357) (lf 3391829) (lf 6051207673089068548108) (lf 46731190542357)) (node (lf 12148170899) (lf 6641530511643681980440) (lf 12148170899) (lf 12148170899)) (node (lf 51132727140365) (lf 864785690750451752) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798663) (lf 1130533257969762312) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551489900678) (lf 3539327) (lf 6125057705276382412822) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7822239225953552613400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237829) (lf 810742498443296812) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986913395) (lf 1130537656821645332) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 17249042656) (lf 1098986071620747332) (lf 11074183301)) (node (lf 1297071879068287000) (lf 116553870016547) (lf 9076861025044543668262) (lf 1297071879068287000)) (node (lf 1564735) (lf 7896017197248293535772) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 116560312827956) (lf 778323) (lf 778323))) (node (node (lf 11611119757) (lf 3391789) (lf 6125057697579801018376) (lf 11611119757)) (node (lf 11068532857727317475340) (lf 954873085252239432) (lf 9076897081329353392216) (lf 11068532857727317475340)) (node (lf 44535120453701) (lf 7527055295275178770462) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 138552156323916) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108525703317) (lf 3318163) (lf 8781587004781436207116) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 7084261376612771282968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306155323533) (lf 918833285130780712) (lf 130306155323533) (lf 130306155323533)) (node (lf 598057) (lf 1130504670935449612) (lf 598057) (lf 598057))) (node (node (lf 48929945329673) (lf 954870333587488792) (lf 8781532967083465801750) (lf 48929945329673)) (node (lf 4362543157) (lf 112160387203096) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 112161729380396) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 140754333909014) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1130538759688732742) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 107213927350316) (lf 9002983986652628320312) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 864776897878818844) (lf 12819226783) (lf 12819226783)) (node (lf 1728667) (lf 9298059833138968330294) (lf 1728667) (lf 1728667))) (node (node (lf 10671480967) (lf 3359035) (lf 7305739390291907379208) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 112157702848579) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973352521) (lf 7896026205547059920926) (lf 5973352521) (lf 5973352521)) (node (lf 1990887) (lf 9298122900026426048596) (lf 1990887) (lf 1990887))) (node (node (lf 30238650343447) (lf 3309929) (lf 9002749776382260445198) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 1008889885857480728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513271052884082760) (lf 1135012667535654952) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 68727060930637) (lf 698140415144149006) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119309428007049) (lf 10940022812) (lf 9076545771971115532324) (lf 119309428007049)) (node (lf 101717040857240) (lf 1008889886931681304) (lf 101717040857240) (lf 101717040857240)) (node (lf 118211661586583) (lf 810743597954924590) (lf 118211661586583) (lf 118211661586583)) (node (lf 974903) (lf 1130537657895387172) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1138821) (lf 729145) (lf 1130538757541249062) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 864780749256523806) (lf 9002902910864219226148) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 900805692213231644) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 138550143057966) (lf 6510288981) (lf 6510288981))) (node (node (lf 110511187370119) (lf 3195157) (lf 1130534364192292972) (lf 110511187370119)) (node (lf 1035923583015338118) (lf 864791188510081078) (lf 1153040265016705092) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 1008892085954936860) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 7896125303430559924288) (lf 16980353237) (lf 16980353237))) (node (node (lf 82814444134824463330082835) (lf 3342663) (lf 8781623031379431981064) (lf 82814444134824463330082835)) (node (lf 131404458746023) (lf 1135023662652096579) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 116558836432926) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 882780298318929928) (lf 15906676901) (lf 15906676901))) (node (node (lf 118207768879239) (lf 3391869) (lf 7674674278363839266836) (lf 118207768879239)) (node (lf 101717107957911) (lf 783709905562746904) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 1135023662652096552) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040935654) (lf 1130494775867523092) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 2483134469) (lf 139104664527037) (lf 891820483057057819) (lf 2483134469)) (node (lf 999903581552459918) (lf 89620801781790) (lf 9076870031144286797860) (lf 999903581552459918)) (node (lf 4094009373) (lf 7084333436405832597532) (lf 4094009373) (lf 4094009373)) (node (lf 119311307448473) (lf 7822284277342989189172) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 42334217674763) (lf 3178789) (lf 8781280757807751200776) (lf 42334217674763)) (node (lf 7181017131) (lf 1008913531800387648) (lf 9076770976141740277840) (lf 7181017131)) (node (lf 1630279) (lf 6715389548831227346974) (lf 1630279) (lf 1630279)) (node (lf 6510338137) (lf 112163608428616) (lf 6510338137) (lf 6510338137))) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 7305649320498383061004) (lf 83417800140907063963435012)) (node (lf 8929043885775664726162) (lf 7526974227183351070744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947140) (lf 954857684640038952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 1098963530357309448) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745439023113) (lf 878288798956634136) (lf 7674584207470803320854) (lf 13745439023113)) (node (lf 1515577) (lf 7527136356769936703512) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 100067101294636) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 738675561106538518) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 17248813248) (lf 1130538759554515012) (lf 1105927)) (node (lf 303139) (lf 810742495423397932) (lf 7305793459875714990136) (lf 303139)) (node (lf 532543) (lf 7379517370382741323804) (lf 532543) (lf 532543)) (node (lf 12765570287955020955674) (lf 7896161325630509187124) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112710479093893) (lf 3408175) (lf 8707601867903835865096) (lf 112710479093893)) (node (lf 11611234469) (lf 109958679560259) (lf 1153052362329145452) (lf 11611234469)) (node (lf 48933703852103) (lf 783713204097630238) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214430691536) (lf 963882477960216652) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 99516339626117) (lf 3473761) (lf 1153051256375050252) (lf 99516339626117)) (node (lf 99517816152213) (lf 7895918115857467949080) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 1135006070465789992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164705535279146) (lf 936833944040112140) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5973155865) (lf 83570400452632) (lf 9076861016248450646038) (lf 5973155865)) (node (lf 35737953443865) (lf 9298077831044803428376) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215052822) (lf 116559775957036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 1130504672546062372) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 1062963871671484496) (lf 11208351879)) (node (lf 99517413499013) (lf 13087653934) (lf 9076870042139403075640) (lf 99517413499013)) (node (lf 12953575609) (lf 8265042150715703230492) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 918834387058524214) (lf 1810525) (lf 1810525))) (node (node (lf 96217938911367) (lf 3350935) (lf 8781478916191355863048) (lf 96217938911367)) (node (lf 34637770711055) (lf 14228676692) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502125765) (lf 7527136360068471586846) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 1135024762163953750) (lf 1925315) (lf 1925315))) (node (node (lf 47830836371475) (lf 3244397) (lf 9076626824669780443150) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 6641602569237720039448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 963880277192015912) (lf 14027432137) (lf 14027432137)) (node (lf 110016382146554406048989228) (lf 1130494775464869902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850667656) (lf 963856087935901724) (lf 7674674287159932289060) (lf 972878684850667656)) (node (lf 499755) (lf 6420178592157042720796) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 7896026214343152943150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 828753601303609382) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204359) (lf 2056427) (lf 891813891691561016) (lf 1204359)) (node (lf 990895282651873428) (lf 918821190502998046) (lf 8707800041680603316260) (lf 990895282651873428)) (node (lf 1400987) (lf 963856087935942684) (lf 1400987) (lf 1400987)) (node (lf 6510288969) (lf 963865985285799982) (lf 6510288969) (lf 6510288969))) (node (node (lf 13490135177) (lf 3277079) (lf 1108015261108060268) (lf 13490135177)) (node (lf 22542605918217) (lf 963877534855512118) (lf 9076870048736472842308) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 810734797835272222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353181) (lf 117660629778496) (lf 16980353181) (lf 16980353181))) (node (node (lf 12013723795) (lf 3457357) (lf 9076861008551869251592) (lf 12013723795)) (node (lf 1433773) (lf 1135024766928781398) (lf 1433773) (lf 1433773)) (node (lf 1679437) (lf 7896161313535881281566) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 891797947497889800) (lf 1892455) (lf 1892455))) (node (node (lf 100615985488007) (lf 3506557) (lf 1153022669609173012) (lf 100615985488007)) (node (lf 135802505339063) (lf 7527082313574408159256) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 7527055302971760164908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040902830) (lf 1130511268542185492) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 4630814725) (lf 9335178535360133824700) (lf 936856485035114564) (lf 4630814725)) (node (lf 6509813789) (lf 107213926793256) (lf 8707691956389057855526) (lf 6509813789)) (node (lf 12953559197) (lf 7895990175650529263644) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627905638552) (lf 7527172400960118521908) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9887797121270128132100) (lf 3309861) (lf 1152999579059339272) (lf 9887797121270128132100)) (node (lf 15772016811) (lf 918844280247222307) (lf 1153052360450097232) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 7822194193255813709854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288977) (lf 117661166649416) (lf 6510288977) (lf 6510288977))) (node (node (lf 86321931657363) (lf 3539287) (lf 8781388846397831544844) (lf 86321931657363)) (node (lf 64324987412517) (lf 8264843990133075312664) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939107644646129676) (lf 819750793317302312) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 1130538755527983112) (lf 15503777959) (lf 15503777959))) (node (node (lf 3825410071) (lf 864774695835664408) (lf 9002749780780306956310) (lf 3825410071)) (node (lf 3825655861) (lf 8265006119719660945432) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 105564659515436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 882790749182656534) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 1130517868967493702) (lf 4764803079)) (node (lf 1351843) (lf 918841537910636588) (lf 9002902921859335503928) (lf 1351843)) (node (lf 4228243487) (lf 7896026204447548293148) (lf 4228243487) (lf 4228243487)) (node (lf 2056413) (lf 7379562420672666271798) (lf 2056413) (lf 2056413))) (node (node (lf 1171471) (lf 3424565) (lf 6789149491433807593480) (lf 1171471)) (node (lf 12684992677) (lf 13691543628) (lf 1153056760509939822) (lf 12684992677)) (node (lf 48933166964745) (lf 98966650126366) (lf 48933166964745) (lf 48933166964745)) (node (lf 843811) (lf 14227996756) (lf 843811) (lf 843811))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 6051207674188580175886) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 774702701744554008) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 100063074762792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 1062934733606715404) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462613) (lf 878288799225069596) (lf 1153056754604359702) (lf 101715094462613)) (node (lf 94298575369917379513745432) (lf 10201464856) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441748119) (lf 7896161321232462676012) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 936838887815544859) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 1130538760359821392) (lf 13356032135)) (node (lf 1026915284114751620) (lf 864790088998453300) (lf 1153056756886061112) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 7896125283639350624284) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510321693) (lf 12214730806) (lf 6510321693) (lf 6510321693))) (node (node (lf 1171593) (lf 3547567) (lf 7305793433487435923464) (lf 1171593)) (node (lf 11142328850567594852366) (lf 15033983072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125705) (lf 8265006123018195828766) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 698136016694919176) (lf 1876069) (lf 1876069))) (node (node (lf 47832446984199) (lf 3408241) (lf 6789077440436839301140) (lf 47832446984199)) (node (lf 31339772698647) (lf 94568200896536) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 13690830888) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 1130512367651176462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 253979) (lf 89620667564060) (lf 9076626836764408348708) (lf 253979)) (node (lf 516123) (lf 7526983236581629083676) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 7527136368864564609070) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 891803996086911014) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1597587) (lf 1711436585662906428) (lf 1130522266074546232) (lf 1597587)) (node (lf 2080563215) (lf 954849988058832926) (lf 1153035864822644772) (lf 2080563215)) (node (lf 1548349) (lf 7527046286976412385308) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 7084369478396991160372) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9597722763) (lf 3440925) (lf 1108016358136594459) (lf 9597722763)) (node (lf 2751782921) (lf 900825483422752832) (lf 8781587036667273412678) (lf 2751782921)) (node (lf 117111478853765) (lf 918821190502776862) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 8265096213702441074752) (lf 6510338079) (lf 6510338079))) (node (node (lf 29138736029715) (lf 3244369) (lf 6051171644292049518604) (lf 29138736029715)) (node (lf 1466419) (lf 5829873772398985314328) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 9298122870339612098590) (lf 42336231399437) (lf 42336231399437)) (node (lf 843815) (lf 972852292208517128) (lf 843815) (lf 843815))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 1153040261795479572) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 9297969744653746339864) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 7527082324569524437036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 972862741596012564) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 13221568645) (lf 210014640521278) (lf 1130522266879852612) (lf 13221568645)) (node (lf 4362313753) (lf 112155286634531) (lf 8707800042780114944038) (lf 4362313753)) (node (lf 16980091061) (lf 7379508363183486566428) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 7822338320538517733428) (lf 778333) (lf 778333))) (node (node (lf 95118293049483) (lf 3260711) (lf 8781316786604770230280) (lf 95118293049483)) (node (lf 33538124849165) (lf 13423108168) (lf 9076861052532334362712) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 9297933719155262193694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490641) (lf 963880278936961096) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 117108525670547) (lf 3440987) (lf 7674674273965792755724) (lf 117108525670547)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886871693) (lf 1135002771930857512) (lf 130305886871693) (lf 130305886871693)) (node (lf 827465) (lf 698140415009931276) (lf 827465) (lf 827465))) (node (node (lf 1677893641) (lf 918817891968114712) (lf 8707691947592964833302) (lf 1677893641)) (node (lf 31339772715033) (lf 109961363914776) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 9298023798844391161900) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1062934734277804054) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2617434119) (lf 3326211) (lf 1062958374113345606) (lf 2617434119)) (node (lf 1351717) (lf 954857684640227372) (lf 8781587028970692018232) (lf 1351717)) (node (lf 12953575599) (lf 105563585773596) (lf 12953575599) (lf 12953575599)) (node (lf 2056415) (lf 7896071254737473241142) (lf 2056415) (lf 2056415))) (node (node (lf 1215997189164187654) (lf 3424567) (lf 8781397851398063046664) (lf 1215997189164187654)) (node (lf 15906349229) (lf 954875276826345539) (lf 15906349229) (lf 15906349229)) (node (lf 44535120437257) (lf 7084369466302363254814) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 138552827412566) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957683957892) (lf 3342691) (lf 7305649321597894688782) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 900803493189976088) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 12885426216) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 1107970729880502284) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007063) (lf 878307490923020316) (lf 7674593222366639472676) (lf 119309428007063)) (node (lf 106115288703129) (lf 9298113859841822457880) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415303) (lf 1135001672419770412) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1130522264732368932) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9740061028098481635332) (lf 3260685) (lf 1130534362850115672) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 13087703092) (lf 9076689904751377694788) (lf 30239724216359)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 9298122883533751631926) (lf 8389369933) (lf 8389369933))) (node (node (lf 14026907785) (lf 3260741) (lf 1153029265873731592) (lf 14026907785)) (node (lf 12819226791) (lf 16912449603) (lf 12819226791) (lf 12819226791)) (node (lf 119311039013001) (lf 109961766567966) (lf 119311039013001) (lf 119311039013001)) (node (lf 827429) (lf 698140414741495816) (lf 827429) (lf 827429))) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 6789140490831622602772) (lf 84023517546408279781031942)) (node (lf 65424633258023) (lf 774702706307989528) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309199059) (lf 1135019264605519912) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413930598572) (lf 1062934733740933134) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269907) (lf 1135014318951071772) (lf 7969876235535350530084) (lf 1269907)) (node (lf 1564861) (lf 8264852999531353325596) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 9298023799943902789678) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 972868789379727398) (lf 1112522164304265398) (lf 1112522164304265398)))))))
set_option maxRecDepth 524288 in
private def p39299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25fc44354658bc21302a31c011001a067aa30c00d0341517e128829b05064ff4042545d8e3e017c142545b890e12eaa2cc251021206c41bb828502fa22fca2bc973112d0dc603884be86db0dc4200836ca8ab1a14a29c6a70d8d4d2e03b934aa8a3062c35585f0a89f051c34885b6a89b177c25d41a7884e10842118da88347069c00b81a2a897095c0218272a8930f241d983c51741511e1ea83d117291f7608881568fb31a1431586c68f0f1f7436f87d88f071e1c36e8782a88b2654464c97b1191510e3e087c31d45510642486cca87f0aac17b543d8e2a09eaa1dc7510f2150e63d587d6a86f1eaca1ac7110fad08be20283ff0d5208baa19c689109125de3b48976a863118c1d1542f82220682a16c70d0a961e1aa15d25f0f364972a14c9611312241425a542591de25a2463d425118d09a6127802f058209a2a13c11102b91ff6409884a8ff31fe437387fca84b26444cf531783fa4c5c336541d827e5072149c73505254ed63c593b48d9f1214342868709591b3636786510d99508e4d388ed87fa23dc4765421870e268446fc98711bd507e2428711095a1a442d892daa83b1a4496d541b8fee1fd41d085eea8330e742f7541783f608623dac6a90d8d15fe2bf87b4a82b096c1588020a7df4fbc04353f180ae4fc2a09c379050950461748792a81f1caca05540d86061cc43c9540b88fe12d2963c4850952003c28a5273a4e6202c4049268a4e749cc40792c6a81311e442754078e5e1e3aa02c47f00c612daa01c325083950060248158a7ff0a149fec79710d94fee3988069051d4fe604188b191624fde4c5886ea7eb1e5c4b053f3a7a2246a9f8c47f096a020c9f7c905131221b24cdc99b133a24929f6c4e909a23c629f5d02906723e9a9f4c7bf1f4d4f9e2cb93e5932624a64c38928a7c7121427e93e1807e12aa3d8c6f5102a1ec433653df88fe094445d8905050a1fa425b53dd8c5621429edc44b08d94f663a38d64930b264c408886390c626129ebc67510354f5623e8494896311fc25853d3915e4f464c48904a79f1964335854e90c3218448153cd849e09a28bbc1bf036a072c8bb53c3902a4f0a9e2c70b104a4f143bf53cb869a10729e4c47d0dfa137424a53c785a610729e2c849062a1e529e1c7ad0cd94f0619c86ff006609aa9dfc7d110654ef60888158a5f7119497d53bb8d1a126c2a753b98f9a1f1c37a453988621db4410422d83fa08b2299c5330c8614e29dbc6710c1a1ae29dac67f0ece25da41ac693106905864098833106a1eac38586f482b7056c0088160a7670024002852501694ec612b803d0e260d7413c53af8092129a9d6c00b10b3216442b47578eae1452261c07509854eae97189489133261c44c44c3890e17ac39984c2a7531bfc13453a784b24e9a9c1c48727054e9e1cc8290a74b16b431b53a38b4a16bc33653a187424e1a9cfc7330f560e743fd539d865a10729cdc32507494abe024815ca4b74abc92d880524c54abe4078807255d4e6600d81a0a72f04440d248e592e623929c2c48727094e562428257009600829c9c57d0cd94e46386854909594e3e4c5888ea71b1c5402584a8a717251c4805389931622c29c3c7ab0ff54e162f084f309794e0e2f084f309814e06089841ca6ff177c3fd48b990c222e29bec02101530804054537b85fe0be420e493992e624e29bcc48709794dde24384bea6e3121c9b85375803606a29b9c7510f1d4dc639b84bea6df1cd4148536d84b20a4a9b5c117033d4da6088819ea6cf15b436352dd8d164b729b2c441042d4d8e0a8813f00414d8609d814b00414d7e37687d6842f1a4410b535d8e664d6e24384c2a6b3121c39b84c2a68307ec9a0535784b21cdc149487d92fe21f29aac89102654cfe0fd933ea6a723fc9a8c973112125be4bf896e91b31a1c2a7486990d223629a7c81310694d364c588faa6971cdc148534992de25fc47e492f933a24ba9a3c991118d4d16497899d131924d64a98934a687218c49948e1926a254c470533983f64ce29a0c695267f10dc10c533d9202251c45b533b8d26155296fc69525bd4ce634b9332a66f23ec4c58962a66b11e49325333888a08626fac44f08b237d2998c7c1085a207a4bac9750f454cbe4cd899d11a54cb636d87f6a6571b9c376878ea6531b6c36e878e92f31cb43fb4975933626744ba486590ca25e2985c42f26154c9e971898ca63b10ac98e5325875a4c8e2088312a643096c12e841ca63f204c221877b106d21ae43588db070d4c7634187c1103d4c6e2249300913b264444e5319a60e11b298bc11904594c5647988d593222352989c489091619b2988c5ff0af2166a987c5790b990346068826f05cd4c363b482c8a6171a0c3b48820a6130f1c3e0846d103a4c1e4c788f2a60b10f40a292daa607086410a843d02b94c061908386a5ff1a0c40f52fd829a07c297dc1fd031208b297cc71109554bde4578797931222ea3cac7950dca1e5a97ac9a708da23d643488f492af1e2c3f3883c90ab21544ab86d8a5e7210417b92f1934623464bd88d0a5df1e2c976c6a510814bae22f8848919b267446652e982220082973c1fd045d4b962be85b692ef1e8c4108977131f26444c748a592a62292971c99d13354b864cd899d11e14b7e0fd80d325bb110410c486790ce228210bc1fb028e085a96dc1fb042d) (ReplayFast.packedGroup 6 0x21dc43a871b131623bc4a391df12b223ec4b488c104a21c7c1428373272e06948c28011004e53ac90e84870fc6200490f921b0ec647f427794a88ec711f437e84950db21d2428b874b0ec6485c3859518a9d701d49cb91850e66548c9c384ef243647f4a6cc6fb298b1654a5cc47d092d522e865948b036a556aa45c875128e230438d91df28ee54dca2e471b90ee23bc4b4886f131623ec9ef890d090e432c7ed8fd904b201dc39b84c126960a3c277839b071a0c0c9bd91fd243a486423e86fd0056125c38d87490b121e6c4009217243e486c38582df29154f7e9ef91eea923094414253dfa7be24329f7c2510e3e53aa9efc807243a1ccca5c490da196481c02b94910e3a11fc9ef85bf096e24144c4886d29b224344a388c127de178caad921d1002486c90f84792aba477c128828506e653141f253efa35e432c90393df0b7e06d49f740a58eaa02929f7c71d08fe432c02b93eea9b306ac0f294d8a7bf481ca489533235e077ca88921d2196015c38e8801243e486c23c955d23be4f7c4c4886d2ab606fc8c2835f022216b431c92af0a0955761cc83e8aa67544490e92072922432c02b847f28e2171c482898910da06d40428b65004e07948c25511a40e5244a88839d0ff1530e9cb94c2a95f0944a6982f1295d544690394912a22477c8d790cb036a46bcaad8875128e2304a99945ca923432c02b949123de432c0e5955b810e432aa48c71d292112d643b88ef121e12d2aacc3a12ab10a4e039825907420a4aa6ac30329a9556640587fb0f56486aa5cc80b2971555e38594beaaab014caa795150365550612c9540aaa709649a5839b2aa3201490e554f804e071c042554d8b8612daaa5c80f23dd552603a84bcaa8f16ac0f28638aa8b202c90d554380aa550c12c91de9267193c4998987127d550e02a805323be46bcaa0c399269554fe051866caa7b01c49ad553b90024872a9cc39d296154dea99921caa6b1eaca63c711298d54ce1b987f8a9831cd4a60552f8e3a11fc25b85bf2a5d54c6403921caa5f202c403921b243a54b63d5952b8e6a1fd2a94c7530cd9549e8c28027037e0212a8cc8250ef9509643b94250e9106ce08481b302f917a60f095188bcb17a42f25525898a4ddaa91c48700ea17ac260545980be5162a90c68d0b6d12fe243806b097d547e10e81a091072624441551d803603c2a8dc1e32a3300ec04c5517933a239c1fe5515912e25cc43954ff837253faa89c1090366164401a8132a9a353449f191fc8f270bf43ac8792a9eb53d4a69550f804e543c040551187361fe2368c6d12815543e43b88ef121e12ce23f84b2a8ff171c1bd947eaa1b1eac3fb550b84b24d2a2dec1d5013116e62dc86530b79542610f9160aa0f0e743f2921caa0b06b48c25503806204242c88205026154063fc921ca9ff017423f85c3043e12dc0bd8909001225fc44380daa9fb46148988fd9040a2cb410a86910d1618f2a7dc4850955526e10f949aa9f3018c07e80f72262458404d82f129ef502ca7ac0df29e7519c48454f18d220852a77c21f193953b64c488928da71b4c36894eb86ee0a12a6dc485008a536aa68c5ab0b5a53448fe54e986ae0faaa73c35f0b5a1f6aa72c35706961072a09d4130109538e3a6876ea9c34d4c24b54df86620d5c1ac91852436165408481328dd71ba43758020a9bb11fc1c19471296a5276a4e890ca9b7152c25445e58bca19b2a6cc085004e4612a6bc72b08fe0dcc1ce94b5235e230c2e188ef121e12daa6ad21929a71c8ca0553dda7ba487a052c2fb05a6029415c53dd88f24f72a68c7052435533e23583d6a99b073404353c79316256436c482f8efa1e0441793c6a7bb20949ee87d4a997096414854c9a7ee0202a63c5b106be1f6aa4fd49f07d153161af94c3837e4612a09c87711de243ca07472984a20154394941281131d443c04087810e000404454c187360a429cbc1d7272d52ce3d594b2a91352243be54bf8f5620943ea54bd856e10729fbd3f711f552ee01593e0a973486ca5bc7ab0fe952ce3ed85890b5252caa5ac2510e560a12a59c49723f952c62f187f8a7ff09440dd837727fe021a9f7d3ef096d52be486949d050552b62df87f8a957003400c94a98e2216a42555495853e1c7c0de808510ee21d4477894712d223043a4879b292a4862a53c2dd05a21072a52d34d120d17762ee88c2a947003400b94a18b5a0d7c0ae549f88f2487aa4ec9471181526e0d581e703c248548c285c3021205eaa4cc8f913122414a05549784a2132c23e87490f364864a4a88bd1186262c477895911f6243c24a84b728e21d8c2df921d0db21cb43d287f4a92b0944142947705060dcc90e82e90e5a25e4a49c6ed0f21524643b85dd91de243ca0545d78bba175c336548fa7a22582a46c2510e3e1b62a45c8250efe522637687d4a7c311f4382858f092d17d624384f127c117ce2f9865b0be9521e03b9370a90b188c2be85f0a907164424b548188fa018426585c728ff51c4a39817ca8fb1c442d493e2a5f3121497c547b80a605f40028084a8f306d4042547787065172a3ac80f101247bc1af921a82f711fc25b817b28e7515c48554718e4e171c25b546f928e21d2a36c1dd00ce02621d5c73300d613021d4c3a908120eaaa35c059043e05eaa34c0590136002a9e0c24f27815176128945ca8cf)) (q (ReplayFast.packedGroup 6 0x1a425a921d289a05f42558069240e079c0bd84c50996026401f91fc82f705f425581e700d212d490e8259230a481c38e8fdb1fb2200490d947d23fa50a48d781090b8e05eca40837305160f9c1f48435069a117c20e83092a1150a60be8069096a48740f383990fce2e929b7c2e903460874075916129a62424a3380e0895712aca5450cb901e4852255d1ef240e05f425584cb23fa51f4aa244aba3de481c38e84ab235e432c8ef8251053a201c90e85dd050a0dcca58534b88fe50a2865c17d095646bc03391ef2a62243612c83a126dd12ae8f79185240e05f4084890d243a12ac8ef8069112d12ae14e84aa912f481c39a8896921b11fca3f489784b20a441478373060253548b0890b043e25cc44b817890eb523c3a444ab8e3a11fc0be94dd27de202c90e88bd1186486c4c588ef28fa23ec4b491fd0dfa00d4a4b8497242e1624aab921e86af4eb4483417da19612ac15391ef02fa015caa1920682fb12ac86582a723de0a7c8ef817d00ee12d490e944d219612ac15391ef053e477c0be9541235e06d486584ab053e477c0be80770e6e0a9c8f78fd91fb625e423a887506ae07941f54875a19612ac14f91df02fa01dc39b91852a4a432c25582a723de0a7c8ef817d2a8246bc12c80770e6e0a3c180916126960dcc0848027043e05e4a8a808082fb432c0be9215039a05f4a4a9185240e1c7423f90cb09b221d42df84b7121225fc4438905131221b4255829f23be0a9c8f7890d00e601bc2f991610102519400182e901bd243628490cb240e1364255829f23be0a9c8f784b50be6075c5df417da92a4614903871d08fe432c26c88750b7e12dc484897f110e12ac14f91df04b20a9c8f781e502fa46bc1cc807326d20a2c10e82e9060203848b0417da19606d4903871d08fe432c26c88750b7e12dc4858973112e24144c4886d09560a7c8ef817d00de4584040800528d505f6903871d08fe432c26c88750b7e12dc4858973112e24244bf888709560a7c8ef8259121a000c002817d06e60a2c174830101be4582a4ad0cb004e06fc486d2070e3a11fc86584d910ea16fc25d84b690eb432c90384d909560a7c8ef8259054e47bc43a839900e64e5c145918529aa009c4828909131225fc4368887121a06ac040490da19612ac14f91df00e6096415391ef07320a2c1809161117f0ba40d1821d01c121d6865920709b21c7423f84ab053e477c8d7890d00de458443a9215037a170c25b89051312087c436817b000a020243ad0cb235e06d48d788bf230a432c25582a723de24340f294a32436005c14f91df1fb63f6443a85ab255e0d2c1ab937b2a76519612c839b0e6a0a3243ad0cb09560a9c8f791af117e46140f2920709b247f4282802b178221d42e3921c921b46bc86584ab053e477c15391ef096a4874486944d900a4852486d0cb036a24324bcc25905220a3c1c6937a921b432c25582a723de22fc8c281e5240e0a7c8ef84b5243a171c5e948bfa196481c01381af117e21d490e48bfa19606bc26c85c72a1d21d686584d909560a7c8ef8259054e47bc1cd8735051a535425dc905131221b404044b584b25302255d0cb096a131427284d909d647f49039215090a12ac027805500a6477c8d7873728c912ae86584b509ca47f424284eb242a136490384c510ea16ac02484ab0db61c4490d84bb0bbe54ea43ad0cb096a13948fe84eb242a136490384c510ea1784242954890eb432c8c28027096a13ac90a84d9240e13148d78109035e21d42df85df243a24340be889712e622fca2e948723bd21d686584b509d6485426c920709ca47f42628979243a513403b91df10ea51daa26d0cb096a136490384c509ca47f424284bc92f31214493c733289921d645d898910da01fa38dc991124d12d686594bf23be0154a5f91df10ea530c25a871b242a432c2df88051012487490d921f0bd61eac8d78979230a51d4a9a91fd0dfa00aca4a92170e1620943eb54bf90ea530c38d9553242925e60de87ab004e553caaa810910de21dc1b9898b11de25e447d888f12d2486438c948323fa52fc90b86f92a331e6c3a454bf8e2252fc4128589286e0cc4099548388fa1bf4a414875a98612d42df871b242a432c903847f0e3a015c25b8907120a262c4c488fb10da202490d954f230a201490e953523fa1bf401580850c2a125a25ad4c30e36485486588051012487490d87ab29d6477c38f805510ea46bc1ce938712f21ccc90c9207295e11fc8b0806d272e461425a954e90eb201490e8809243653ac8ef8055037a21d4aa78085230a00aca9a91fc90eb53ac8ef871f10ee21d44778947121e2304a2e8373270e1ccc903951188fe5532a75c73507364e1aa61c71b2953552c90a548b80ea4d62a3dd3c30cda04642c3542d85c250b29efc01b02bd4cce03b9358921b0dcc1c1950b23bd1c6e865871b0b7e24342ef921d0bc246bc40391ef1fb63f64400921f24364ccc8ef9477070622ec45f898912e621b444b81b528f54cce23c825900ee1cdc9a5828f071a4dec1ac882907d6188c3c3471b921a432c9ef95430e351d8e12882f105051c6e38d948b235e4f7c8658fd90ec64874400921f2436549c0ef81110b5a0d7c31b815d02b61e1c361804126651d8e38d890d291646bc03a93df21960e74a61955a8e372434a4591af00ea4f7c0ef90cb10de) (q (ReplayFast.packedGroup 6 0x481a255c17d070248540988069000a125e39b849589ee4dda1c0c17d02624fbcaa84131a35e477c24a8497242a06e48d791df092a04c48c2863d092e1e4c90a413180be00140be84ab09e247f423e84c5092e48541d7871f04a23f5c084859108e200d448088f911fe251c4c489731182214c44988910016544c098874b22c202741c0828701b205e21c0c42b06fa0e041fe88e7133a234c40483428e9703dc0be463d82fa025c25545dd89c2520a255c05f000a125c90a817d00d64ddc3999550892f05f402f800500d613dc24b817d0bd2541224bc17d10ae05f402f8005025e48741c1825102fa079c00284f700d617a404c80fd230a008c01f9131021247f410f847d02f251a442c8894892b47bc86591af23be47bc02f800502fa04bca984219843252a2238c035290508668d7817d000a01ac27b821903ce546c07e9185035a53f217ec72f26ed08660be8005025e487440391ee825f13dc24385df075500160be92070432001426a84cb242a47f4a3e921b10162004a4791ee800b086400281ab0bba47bc0979215100a487490f8291873a1d2a097c5dd23de086400281ab240e1c7423f817d1fb63f6409784ab230a51348fe80352a7248744008291243e486c8ef847907d20fac1ca838f06b2107407e80f729f244c48b09219040a026c17e8759063a4f1415d921701664d54440886109290a4610c85dd23de12ac8c2817d1002486ca3e91fd006a487c0978067000a06ac903847f1fb63f6412c934b0732241c1f483e705160a444c5847108ee0d3437386e90db61b9439888fb083a486424b8495056a4dbc2c485170faa145441385d68bbb086400292070e3a0f541e1828523be1774a5a4285901e241490a4219800a46bca8280050356481c0be8fd900761e4c90a8285098a132c8fe848528fa16ac90d84a70c7a202c34391ef243e17a49ee80fd002e08640ac4793901e51d48f78897243d0a160be80050356481c38e8fdb1fb2221c8ef828523de25a490e921f08f24f741f483eb064a0e5c20e94f924321cb43c9488782fa46bc475890912fe03f407b888722624584187c09b061d23ae903952f269647ba450c70d29b51e9645083fd12a623aa187c21f01b90c2e034825927f61cc4185830f0f494f7623b94e8a72f0cc40ae534b82fa4fbc90e806904b200140d592070e3a11fc25b94710b7e46bc1cc829105161cc49b79218825f05f437d86fd243651f48fe4005a40e05f40978005242a1354407880523de487490f81e127de477c3a594d7073a0e5c9ee4005825e481c0be81e3000a1314265874723fa1214a3e85ab27c64ebc90d86e30e1a4d2c405880123de487490f847907d20e5c9cb53ef80d212d2002c12f02fa078c903800523be0a148f784ab12d2487490f847907d20e5c9cb93dd8e8646bc0be8fd901ee4584114821f16a54e5e8d7817d1fb203dc8b08229043e2cf2461c8ef118525a6400921f24360d7c44bc47907d512ae0be81e30076019c08894a12436200490e839d0bc64e5a142c4ab0e3a11fc4058807053a486c90e921f0b5a1eacaab9217050a46bc9f788c311de243c4b484b70e9216fc3cd895924310a16255817d03c61c7403381110bc60a144ac898924322584a8c400582fa04bc0f1803b240e01a49ee91af000a47bc25a951b243a13f440091fd243616b41af83e702ba0dcc0839480800b4f748d7817d00d204bc255920708fe202c403921b243a487ca3e85ad23fa54bc483898b11f6555c90b8897000a4d5424a53dda85247bc482c807243a1cd42f1955891770a749f7428584a211fc45d8905050a12dc1b985bf03494d2e01d806702224ef401080c90d2a223e28885528f4b0a441c6c38d083912ae0be86f70dfa5342097d2070e3a05f48c284ab025e1354402921d243e1e943a581db235e526c42bc0f722c11e9626a871d08fe0dcc1ce91af0b8606cca3984b68e9711e41f4417b840a02d2097c4ab240e05f47ec921503ce04bc26591fd28fa486c3a38801243a487c07b8479289a45841f491af043e0e5c1148b3c825f12ac90a817b23be4614903847f0e9646bc097921b1002487490f921b02fa079c8c2847907d20fac1c8836f0f4a47f427e80fd29f91e9637d80350b2a5384a6f412f82fa079c38e8fdb1fb21e943a1812f06e609fc1f383e906b20d34237841d10ae53e490c485785fa2e3a097c25102fa51f48fe81092902487401a86fd0e3a11fc097940b120e262c47d849529664d543859216825f042401a86fd0e3a11fc0be83312816241c4c588fb10ae223c24a800b025e02b49a5535582fa14b49a5c0fd2261256639687f48f4b05f4a3e91fd006a537490e87ab02fa079c5af947d23fa1bf438e934b292e485c38593dc8e9705f490a81e7230a11fc033944d23fa1bf401a874b243620042ca921d092e0e742f188ff07ce06944b98331020e4d523a5d18502fa4854a2691fd006a1c7423f8959096e241c4c5817d289a47f437e847f11f6125c2c4849528fe0e541c780fd2262487c296874b0f4a485aa3fc17d03ce527a4acc5bf28fe05f490a81e72a0e52523a5c6fd02fa3f6c7ec895911f6523424a874b0a2e03f4898852d242e20be385882ea92b2d6c3a18baaa91f54e490e53f5a7ea1d223d2c70b104a1e943ea547f86e61fa4a80534b8e3a4d2aa26c03f09fa51b20bdc4ab02fa) (ReplayFast.packedGroup 6 0x197436353dd8062482c38e9498a77f01a44ce4953a24e46b48d5871d00ba00c4a4c920a897b4e0c002880d187e06ac75c93dd00b2254c01d93ff277e12f29ffc05923f644bc9c892070062482c04d821f11f223f4441887d1156036c05b824b27f70ba415d8abd88d60c724a9c0051d72203461f938327ba01644a9920923fe44cc8c3847f0062482c04d8109157a4d524a9d3bf23f644bc8c1803124164d4c4a953dda24e46c48d593c58d6e4f06292803124161594907c91f11f93f661bb829d1aa112f68ff9133061e00c425e920a987f139c26e91fe901b00fc907880d223e3f640f181e728fa454c8ad916706da081419e8c3f121a085434a84a69fb33ae4406920f000a3f648b153bf8b863ada7ecd157007e06ac8ba915f00c2170c38e84b7121624e435b861d101216247ec5175875620148b4480da41e00fc2428eb9101a078c0f3947d06da2afc71c808b22ea4df68db821f19fd46de115865b26f945d68ba91a9067a46da9d3d3a7224d477e89385c3226520369078eb9101a07848ef86cd1fae4ebc6358cff08f208d474153af8d5208aa9d4d12f040a460a8efc005241e477a9d3c20522e90c3e899830f23612036907803f1d7207b49c293a700d24dbc67f931f043e46dc40691b0a74f3ae49c1920f274e3adc6b5938d0b8646a414e91a6a74f482440791eca7231adc904538da3e20a748f053858b624be29c1c06b26f147de407880523ed4df6114822b0812102c32e811b26f9483e002938300d6483a9c1c00526f2483a9b7c22905fe1194145536b8a2202a27eacfd31faa19b29abc4d12359483e59b81e709a2483a992c4632649483e59b921f28fa202c9075337843e469a98fc21f235146be29293d48da31b449ea4eb9a66e019c8d78011034a06842328005007e00e498f803b1d722efa9aac85311f13ae697386510d52085475c824118d54d2e25e80dca66f02448d7531f80ce4c7a995d33725b94c7e9bc931b89a213748fd530da5ba1bf401a8963269a52e2981d21911254bfe38e940aa5bb1bf43a4521f89a247b290ec4d122bd486e26e915ca4334fcc2b4521791264856a4e8894a41714949e452078a2e149429491fb241647f638684a8a35f019c9bc946d235e47ba8efceb90d6e461c899820518d60854109865123bd47be6b587431d75477e1ff843725ce3ae4741823d19fd35c66b88fd7181d46be59b8004a30b02e40105161a6562562898c111285e069423290cb8d524b9a7edc68b087a505a7ecd4fb0e22459a7ebc68b04292cde27384d12411267618189918e620a3a4c5c6ad0c752626268918280174d440054987976e2d4411a8b3692ff2ce41218bb892fb1cdc260497b81b24eb24b9d31328f525ae39a941a92d30154a2f495f85364ffa4aec1fb2605256e39194ae92a7070ca8147518ea24f124a8c431261904c624281308da7017c369494788fe51c24a2c24f2751250e40993be84db093c1364267849e099a135c24f04d5083e0fa820e892711f4249449988fa126247bc3b1263508960fb8224850f0944143428184a20a0225bc47f096d0a0e128828288e3138423848e391ee238a451c8f71145222e4a9888a9233254c4a848ef92a6246242fc8ef10bd2206477888090ef23bc43b485d928e217248bc97b122d235e4c388d690b7264442d43fd93220ff2087c991021d244e4c889128f5326743d4474f933a1d3a474c99d11d1236e4ce88da915b25cc456491f92fe247a455c97f115521ee4c5887a90a7262442947a992fa1ea23a7c96b0e9d1b664af86d89283257436c493f92b61b62327c9450c9d24f649f864e9277250432748e99276193a445c9430c9d216e49e864e87fb23a41fe410f9116043a005c85b0015214e429800a90bb2174005485f90be002a486c1fb29e12416397945a92030174a6948fb83ca528a475c68b0f69239e30f9454912b018ca5a43ab890e0eaa1b8c48706e11c0e12b943c8aff20542bf42698e0609a2449c063281d1d5e2448756906b204c41a489185464f02443c485275d218603a938490b312149c8485780e64e9a41bc07527050ae60fd92dc823707fc08d425b84b60ae2147c259051d0a3612c828c8a2b122428a421383f6084a10ac1fb0429086e0fd821a84f7095c13d427984ae09e213ac25704e909de12b82768517096414544a7890a129a256c48509591d7640b875c9067204c4194831902620c2260c48709810cbe12e832e8b0f122c2c3427384ae09ca115c1fd045508c60fe8230845307f41144793902620da3acc43325fd12a624284a8894b1214252463d80e62432186c7332a45029612d80a4861301dc9ab4285890a4e3210cc693263d05f602e806322b104c62a284a8800b18f410c9207000a018c8ef825900ba45840be813100ce3f647ed828523de0e6414580eb061a0c249b5841d07ce10d41f4428582620864903800500c60a148ef474b80421ba4147463d8432481c002806323be04c40be81db050a47ba1c0c181004108660be813100ce121c10c921509ee0e0225ec88311f10e062f084bc843304c44078805101247bc90e921b0bd64e7a098c17d026201a48d7821900c2481c39b9377070247bc0be91af0432018490384f7219512ae034825906020a3a10cc38102fa04c4034800504321cdca924381895605f41c09215026201a48d78061092e)))) (q (q (ReplayFast.packedGroup 6 0x2d3c5da83eb046a2cd407e8fda8523203c8ad880522d20a448b541b38e5613140d5809503b607848ab91530b8612dc484890b123e515c49c81b30c3a0dcc1c185890b22164c8b4915d22ce1c449c384ad0e5a145c8b2879f0ac50eae035880526ba45a2187c909123e241c9a684930ac616243568636820f002400283ab020e217c02e8097061e478499b84fd23b6461c07e9128861f017400484c511262424a33830f001213f426280051126242448f9467120e4d3402e84af12461bf44c580fd224e087c06e80032972162431b86ad275e15a43a19217194a05ac90f4c3f8a464f22491d1ab01fa4e9a187c0fd061d217e08383ab0012001464e91dd00b6217c27b91ad043e00148c380fd225d217e8d8821f01fa461c89944bda41e159a083c3ab001213140028c3f01fa469c02e84bd020e4f748944107801212bc246850100ba001423f806701fa1314128872b1126241c484890f269a519c46181070dfa248c06e80e100060bc49e494b9226e148c2c491350c6e44c48908595227a1d4489c44bd897a478427e91da897b0174257847f00ce03f426282510e56224c4838909121e519c46184bd09fa44b408391e6897b12f442f938ca34f469c8eed1dd09ee47828d3cc9d187e019c128805b234e13dc491912ea34f016c1288923226532768d384f71939469e90484f123fd30fe26281dd03b647849c691f110161c7c02d8807244648944ac922112b60bc43cf9209050613c43cb8c3f23fd0eae1d58bc5978a001400485f9091a140403580fd098a20149e2935d22750eae1d5918123be469c8f5c5c303722f4a8efc009000a13144498909123e477c30d860b0ad21d0c6c151df800a224c484891f23bd479e04d80dca3bf1adc2b48eb78e862d8a1d5d1810756203c40291d923ce0a448f443ab800a019c07e8009098a224c484891f0d6e15a43a18eb707562d8c0e19120a303025c0044bc58bf200245e291810a0201ac402935d240946062fc8009000a13c48d6821f012e4e425e2c163230213c4407880510122f148f55181901e20148f692112426076c148456591264fcc2b2417b806a026c292817a820f4d3402d8251043a06840d1942f020e0dcc14380d9275a46048968035224146064c5802d230105fe23e805b04a205fa8c3c09b2696262a42fc06703b603f4899809b01ba08740d0942f020e461c016885ea367100ca0b5183871e069275cc05f1175248e23e809b131600c475c88f89103159405a8881124544ae397935a9d73220c42980dd020e547a75bd1311b0a2d8c3038d82993b13f48fd4c3f92c24b725e2d1ab240a4e7c901416f82de4eb243ad40b0f3e21d25e0c95922cd2226343854c897b48248f091330757016c04d8893242e24241b994670346087406e417f813600c49aa4009801212f44448eb9075500260048069111212f475c8099007e00e401d897d000a05fc61f4bbfa7e6159a5ded12b27ba47aa0a0c1410235262e018920a92b31eac4ac43aba2ae05fe5df8eb702d605a473293a919fd002600491591d72455c44484bd000a0eac8af80fd02fe447c14e915b1126242448f8bbd035a06e48a9916313161594292954722b92ef65e085c322c6262c3a18568966f16aca7d43ab80d60eac8b4880722b603f42f48099223e454c01f915d035a08142928b2d26fa2ef20bfcb3727523272004c4bd01fa4e0c4448eb9000a2f1402c918300124cdc894871d013645d2004c0051d7212f44449383178a35ac07e9183177e016444989071212242c9a6946728ae46cc90380dd01c2000c004809b04fe05fc8ef81ad224217a447d86392a8e44e42c493a70df652e2903c88902d23ada8d9c0592436037404d81b72255460e02c912f043e026c5df80dd035a06e444191832412246c01d9207131615925e2c4bd01fa4e0c4448eb9000a46b48d38953224e0174449803f01362424a33891f01ba35ac5e2823b0ad215943d0851723fa46ca5e2c743178948762b387490a2e515264ecb5f1ade05a464e521ba63e0a7499b4b3796be35bc0b58d509113222459b8005243a486c1d5947d22d220048b34889911201a44be84bd000a4c6c01f8098a6af0ffc1d6521f967a4ebc5b34889a706001475c84bd166e51d490f888926ad262632e86ca9113222407e94729113087c02c931b0136037444488ad0c76551c3568989035a08141245475a8ea0a749ab837726ae06dc10f8b5b27522cf2a3ac4d123b951ce268912ea8e301a404c4b37800a4e0c59b5391a4124e440dc8bd5275e2d2a25ec0fd097951a621b92daa8bf118411454558dee12a29d4c46504512afe193811a910b382c0ba8dec901b0cac08d44bd83563ae4002880d097a078c4428abf223e45748a98525040a31ac757937d8d2a085255fc0051d72203425e81e3035622149c18c3f157e2b0c048808b26f94d569aa920aa74f016489691fb01361c7410f9175a81653cc06e4c3fa24e46b48d593a7013600c4292805d016a21e443e93d111fa1b42442d21b270630fc02c9175098e44b48c0809b005a081410f80dd110a222443d88ad016a156c124517580b247ec89793a90062149404d821f016a21e444180dc987f46b426391aa897b203475c8005187e12f488f915d22ae458c8ba915f00c2170ca1ec0310e3a482ca14d4a5096d506e2da86630a9d503e343854f27ff) (q (ReplayFast.packedGroup 6 0x303e36d93769787032c23b4b2d829a4b9251dc1850235217e42f92be91ff4e244b187489173196c3634881920622e4135487f8b2252e2171c2e304e512562a292b282ff1c249e6933d2971037e38a827880b7040c9598d7b00b6491c9df92cd00d203dc8b8817f254e0174480890712124d34a33891f01fa453404d81032566037c174828f0db61e7c4c585672526145c01f84a909fa125495f45e98e2a09da24ac6b70ad105fe89781032566016c923873700d205fc35b8495257d05fe0bf91a1040a03dc8b892b300b6491c016809b015601a444085170a4a4a4c01f84f1094e25f448688e718dd016e0bf91a101ee45c42f48a3b257e040c07e92b3229a070c10286b7005a016c9538b2d11fe473c607821f10fe22b41244b2d81ee45c42f48103256603f48a68a3b257e05fc8d081c3040a1adc016805b254e23fc607887f115a09346b88b2d03b60f449364b2d965a3f5c5e14c0f82fe468407e914d005a03dc8b8809b040a040c95985e902f602d49498517007e0a14253922b121a0a64607405b8136016c4498907121221eca3388ab0166037c9fd824ca2670b6413b43578212026c016847f06ae041a898c47925a928ee2f48a3b09fa13dc27f9293254e4acc4498907269a262c897c0fd22994486135922a9fb30aec16c922b0532251251dc5e902fe468408180fd2566453451d926d03ce3f640d691cf28da513401e929308ee48ac29282991ad13f668d0914d040a2d7c5968299042648ac220843d1ed700f41394a3b82fe46840e080fd0bd203dc8b8829d147a2d7c51d808b012207748db94ef239d17a66bd85e8801700d423e81090016544a6bdcd7b09ce4afa6bdc4c509a21374953929300d600fca3e809925a2079c405926c82ff00ec0bf92bf03c635ec953806b09ee02626bdc17f257e03dc8b8805d020603f4959914d09a23dac92393bf1af624049664f6b82fe4afc08192b309a203dc8b880fd229a01744498d7b8136241c484934d28ce037410f91cf289a262c949417f81ee45c401d817f239e07546bd92a7020603f4959914d0d6e133c7b59247277e44849664f6b8136133c02e811103aa019c39588932606242448794671186037410e819f06e61d0ca484d7b80ce040c07e92b3229a1adc04c88ffa566131427893c1252505fe0bf85e982064aca0bfc0f722e2087c02c85f909ce03f48a6809b02fe4a9c38e917482ff15640b180f700d605fc92393bf26de4b343cf8d1282ff01ac2f484f102fd17a613e81630bd235ec9364135826a23fa45ad351116904d69a88205026935ee1d48fd89323202c9684923828a10f434a92da91bb203c95f417fa57e23740bf880f24d9247601b94b904d616249cb417fa2e2025c94992bf256603f48a684770d6e05fc292898b16c235ec47e86cd10fa11e49d9823f1ab9237614c829d245649b49d8885f90124b422e0c4c509de13cc94992b30f3e4b722abc71f053e0a0a2a8c86f10da4e243cb826b279a0a0ca488429066a0aac22883fd11ba0e1a258c055053e553a23bc5510caa155a188c71d09a2502c48493d1123e258490e430b862226420d9d32b131505e608481b102f105f62c4833102b5041e030951081c31cd49d0400981c2248c8af91810b82455c00491eb22c500260028009020e0384491915f230217048ab8f6b1ed201a4262871d02fa456c9f791690b8e4dbc400916722d611dc18584b117a608ec688417d81c2002427e915d000a248c8af85c122ae018426281b322ca1e7c48d817c8b83038408380690c7a45a42e0873129960e64403915a8b8303840048005020e248c8af91810b82458c27e863d22d201a48b2879f100e456c1cc828b0346119c97386510cba457400280fd10be153c76245c1898a18f48b485c10d6e1c9c9df84b1a2ca1e7c90c84b085ab0b543aa8be0923700c429286d18ace247448d934d27a21b42894c111255d449e1928366978b1cd4147432d865a15fa4a9c8fd13150ade15b86f4917f046c010430f8fca2f4a070c0e1224e079c00484fd020e4fbc0028bc500d213144ce80fd117e4814917913b0dfa1e7c4808525061d22fe02e84af0e4e502c4849467117e4dbc8968952917f0e6445f828aa24f041c07093ef178a01a48939225244e11e489491b126de44b610f85c71a2144a60ed955ca24f041c03480e1133a00149f78bc50012131435b8805245e44863cf9128977b2efca0540e18012041c0348bc5224213f400284c500ba12bc034871d28162424a338bbd0e6a18f414782e901c203f44a94bbd80ba03f438e940b120e4d345de8807240a262c89d5121898a44b48f89127100e240491289090e6a18f4a339120a25b47dc39a863d051e0ba438e880f29fe46a2894d2191201449e4ce9220a2430a3c8d882e901c1447e2d884ac993b1b943be447786b211dc1f54be18142096a070c05901c12f160048bc5193a041c03484c5000a447c4ce80fd241a2f84897511f80d2131427b899d01fa48848998be18f3e262c29284bc978314644744923820e01a49ac490b8c3618145f140e1843e038242fc52502fb03f488f4107820e456400484c5000a05f48b184f709fa457c8ae80fd223e262c1d5c8f905234f4444941b3900e202c5e0916882fb041c8ac8009000a17e435b83ab22be05f4407915b03660a448ab85c303722f8436693af08f2) (ReplayFast.packedGroup 6 0x14ee96685c10f3e4acc45a92bf25aa1b1405791cf2132425c38a804b09f20a14a7d85410a7616a42eb92d1101618ec0ef926c8b8322d495f85d328de259c2d382e3229a4b3438c835500b6445c96e874925261bdc37d804b25a246a42d492a70b8253ea45ac8b50ba545d648092a68ba702bc8e785a705c64534966871906aa016c88b85d3009e45a602a8057248e021c953916925661e7c0d9929322ea1784277897ca2d31cdc02d9117106e45d22e9c5a700b6445c171914d004a0d5404140af8b4e016c88b82e3229a00941aa805328f202bc915805b222e014c2d382e3229a4b3438c835510de51bc9a689670ba64acc8d4852b13164a9c37b86fb25264b44025916924da203c95f85c10b5253ea8b4c0af245621bc9a682e3229a174c959898b2526012c02d9117259a0d542d380530a561bec96886f71071174e057922b0ba622d495f5167809620e245ad167116a4a4a8b3c86f269a169c02d911705c6453401286fd10fe4f848d092d122cb011c1b28d7a916b1c54025880f101249b4968883986ba09e22ecc04b29f5174e43693d10f2e016c88b80530b4e0b8c8a68355259a03ec8b889010e4a4a9c92385d309e64dc2057c05b222e014c2d382e3229a4b341aa86ff0a564acc05792a70bb221b49e8890122a517661aa85a700b6445c171914d00a60094a3c458b804a459c4b3452b804a1c643cf851fa84a020a057c6ff049e016c88b80530b4e0b8c8a68025259a0d5484a88b5257e06f4042886f10da4d349c4894504d60af415f880f101202bc94984ed0bb102be23e887f27aa52e428f852b015e162c429810d068a234c47488392a2d176602d91170b4e0b8c8a6802506aa176404248b589e6016c88b80530b4e0b8c8a6802506aa020c2ecc86d0f2e174c2d382e3229a0d54966805b222e4ddc39b80fb248e1c948b845a78bb2473c45a922b0dfe169a45ac05b222e17648e7805305c6453426284e92566136495384eb257e1394949802506aa426484b8715050a012c29d854129f60c442d591a1035e01fc9bc886d0f2e174a2ecc05b222e13a495984d9254e13ac43092be8b4f0b8c8a6805b222e00941aa80530b4e06d403f45a780b6445c272929309d64afc26c92a709d24acc26282e3229a00941aa9099212e21bc43693890f2e09ac2e985d90b4e0c4429d93770db61b9496345a78a82169c25288870e22468419f92d08ba74b3402d911700ee01c42e945d980b6445c26c92a7098a4de22e9d24723f645c2188c5d90ba619b2171c35500b6445c17184c509d2136427584e525664a9c95f9293008a15148f58285094e1bdc36d8711245616242d5883725a200a48d091cf067e06bc08488b504d50b8e02d911705c601448b242e386220b8c91586ff22d24b3438c835500b6445c042946f12ce1d243cf810125650c46171922b0dfe45a41aa81ab062247fc437938904d60cc41e692d5112e49b2188c311254e016c88b805300aa473c92381cd257e1784a4551ffa2d20d5402d8083222d0b8e8b4835500b6445c079917100a2020c079917100b6445c0288043259a21b43cb82e3248e47ee1788556a2d3016c88b8029005648ac949871505b245a28f5c4ed23bd0c46966871906aa016c88b84af00ae502c9f88909004600a40158027123e48ac94991a123d61c54959879f10ea159c18886fb0a2e142496885ad09590b8e84c909705b209dc1718713132249b28fbc809257d47b62d58886a3d7016c88b80290056009c915929323421c542a291df095a13e42d8885e90eb1c6443a51e780924e128efc045026124ee48b893aa3bb0d6c13c51db8676476a8aec70927a91c96392802522b9476e383826aa363073404251af8e1246ba8d6c723235146ae07d92b2a35300949f851a78a1e1d728c3c325074d46064818877010522d645a8132a2eb073495f516980b6445c011802904ee48aa8b3d46f010545960799170a2c71c9402a915d85e2020c9fe8282a2730cc41f14355a59a0d5489c497989c64afa1aac023001a016c88b829f054e0a94923926d2456012c0238043252646848a684e506aa4a9c02b8979239e0e6414582e9060245c404d94f492f3016c88b81af22750d5637e805b222e1394152922b054e49b414f92472132425c8ae95410e6e45c48e7897900a206bc16b8355010209d44378713269a455ea6292d0a2734b3402d91172132425c89c914d22ae4594915829f054e1364923926d22c64a9a8b2c05b054a445a8afc05b222e06ec0d7926d06b646828abc05b222e455c0d580252132425c14f82a7054a491c936922b22be005c03b807300de4a9c8e79171035e026c48091a1120e0d6c43d827302ae0aec10180b2a2bf457c4bc86db04f209dc1a482cf26f610741c9828aa2af016c88b9099212e455c953829f054e0a94923926d2456458e03b873712f2457e16b835504e54576038805b222e0a7c923830122b31cdc147515780b644ec88b515381f645c289ec2cf083944ee3918057004a12eca05513780a244da89cc05b222e44e4152922aa273016c88b913b24da44e414f9246a277016c1539116a273426484b82e385c60b6413b944b0db61b741a4897926f60054146825b0726107289bc4bb12010b8e1aa82e2a26b00d419c826a80bf017c1bb9490a25f24a449e4d7b8e2609e26b8c32508c60e9a637c6510be1))) (q (ReplayFast.packedGroup 6 0x20c4379389269a017c08881d9257e4f84968817d22ca4f54392922b279a09ac198815f008245340588c12849b016c88b926d039611ac085917100a2000c949802b010621c4455886f269a017c1018247049a087c8e78b63028e05140ec92bf27c21adc96892b302024ce43c3417d80064a4c02f870922ca48aa099c10b00b6445c8b8805100064a4c015808310de4e249a6805f0266011c9158709297205f413541338216016c88b917100a2000c949802b010621cc472886f27124d3402f8355248e04cc19883d7239e04449de88b50b1248aca5c83650e0a4b421ebc1bb06ee0f5a099c10b00b6445c8b8805100064a4c015808310da1e5c437934d00be0d54923815b0fba16248e786d32971042e02d911700061394949400380be0d54923805b222e45c4028909502664534106810b257e16ac001922b005214ec04184c509d21254443453b8dfe00a438f805110de21b49c48797128a09ac2ab9491064210a417582ef06fb545c46282c880070d54923805f0092083408592bf0e3e16ac099914d00b6445c8b880510e2a162c2d394fb0a2e151495384c52566224c484890f27e21594a3388770006037411d8086841b0d54923805b053e445a085c05b222e13ac085805b299a445a085c86d0f2e017c1aa924700b6445c8b88051015e155c174810a8267017c0248133270a4b448fb805f009204cc9c292d10df60d54923871f00b6445c14f91710136014405785ab29f6129c36d86dd0e2a145c915820d117a5044141420d80b6445c012887b271202d48ed826b040649b40bcc33103ca056a099c355248e016c88b829f22e2131429d886d27a204cc95f84ef123904ce1aa924700b6445c38f9171053e131429d886d0f2e014414182e900be02bc085c80f24da202496894c70dce524a02fc355248e1c7c02f40b3804e138c43f405f86aa491c099926d00b6445c8b880512342009c14d81c500fe21b49e8886f27122244915805f2526012c38a80b3256613a4449861d254d02ce02d9117004e01440e2807f10de21ec080914d040a026c05982bb0a4d017e1aa924700b6445c099926d05364684013917100a2071403f805f239e139408592b306fa4fc4953410b826649b402d91172342009c1aa9247053645c402881c500fe21bc9a6886d0f2e52449c48891245611f41ba828305de0bac4c5810b041a453202fc86d29da1e5c437825100be0ddc08486d5050225ec0bc461d9016203c96892bf0b5213bca7d45278e2a012c13b420d90de4e249a6805b222e009c09086f709ca18ea090c04304ed042e02d91172342009c1aa9247026649b414d917100a2071403f8873127221b444193d110de21ec128909505760b648a6809b016e02cc9d685170a4a146c293820d0216048494988ed050a193c262889301ba4a9c351869f09de187495f437d815e1cbc41b88dc82674b5423c837d06aa491c02d911722e201448d08133257e13ac258886d0f2e155c174886f2712009c0828fd906390df602d91172342009c1aa924702664afc27584b110de45c4028886d0f2e155c174887b226204048a6809b040a02cc15d831c826717e41aa92470e3e016c88b829f075e009c128917100a202bc3c48979010621bc436934d271e4e243cb94ed0aae52441758373226a4a9c59b92b322a604240d7837d0e9e4a4c27781330dee1bfc37d922b22ce4b42099d2d508f244e402d9117004e09ac099922b0b12176638a85d88e9f11f437e94b927aa16542c68519102226043a787a910a9454e8b8805b222e0d54923829f12f21c7c89a92a7015e1cbc8e780750bc24d6a89ac02727e12cde057805b222e1cbc279883728b6473c2df8109035e51aa4bcc05b222e009c02880af098a13a426c92b3254e1cbc41b945b239e16fc08481af00fe21b4a76946a923b224c95348b58e1224723d7c6ab25cd1c9602d9117005616242d6897929711b5e3d7832e8c7718ec89a922a8c771bdc38a871322ae4a4a2e9c9310b91170602284a68b4f13bc59b458b8e2a012c256451f81461d5a259c71d09b200a437f851e82df502c25980dd0dae05ba1cfc02b01090d5605783030f2a02ba171c6ed0dba1f6a057c05b222e4b341aa82e3229a169c05791cf0ba6491c1cf91710a761704436926d27a255048ba439fa59a0d542d3839f24561bfc38c858b0e921e7c8d5458b815e473c2d382e3229a4b3438c835500b6445c4b3946f0a7645c4036916900b6445c1aa82e3229a169c2c545d380b6445c966835500aa169c171914d0e4a45c41cf922b0dfe14ac8d545c1873e48ac37f80af239e169c171914d259a0d5402d911700a214ec295886d25664f4448092a7101e1cdc41b92be8a7700940288082873f02bc8e785a700b6445c171914d004a0d5484c90970ba621bc439934d11ca14ec94986fd297216242e0924700e60e7c02391a10b2a4b44389863b04ea1f6c16b86e70f5e4dec147463b808e468402d91172132425c198826f06ba0d8c1a8926d26f60714145831d06e6533a1cfc63b25a21c4c31d92d10b82491c05791cf00e6426484b827906c60d449bd828b04ee0e7c89e45c1a59a17043cf92b30b4e0b8c8a6835500b6445c02a872522a518ee29d92930dfa169c02d911705c6453401285d310de4d34a5c8589116a4afc05791cf0b2a202c8d0926d03ca1506088835b02b9) (q (ReplayFast.packedGroup 6 0x1a1448754558a6a192435c542584c20b14a09c3f90685504608e8212a7fb10dc23d53fb855626344ca88cd11920bd414c82c4a7ef19c430786b8a7e709d49eec7130e1e1e4a9a0c0c926814f16307859aa7830aac16453b38eda19fc41153a9888a4d3a9d3c67f0a714e862228216a73f11b49cbc3f306894e4608e8598a71f15e42ff85cca71b1a9c36553878e1602229c2c5ad0c714df6494859aa6f70a24a18536f889e484e3509212a6bb1f949aac44f107d4d4646e85cca6974b8c99bc69d12f14cae3f38810a63f11040638213026e050c3ee865501160084a0a931b81ee02a298cc5790bfe1f942cd899b107d4c0e35192e325d3116c90952e58ae21a1c36352cd81864b3296ac3c508d94b463c58840a59b02ec01052c78ae2032c3bd91eaa57f19742a952b38a32165a957c54f254f1c34a7d52939116265a936c8691259491e2139319103d48ae3e2920c91cb19ec40888e5103d489623693071041488645a852ea41b10b4906521f8e2212a2908c441242148762c0811aa43724b443483469147228c4965217a63245d2909c7e5107d484634587dca41b0d1446b8993103d482e2be85eea413031c99c52078f862042902c27f0709480e0638212a3ff0c843f3827f070a237c4d08978a3ef187436651eba7fe154a8e7c14d06d546ae3c58974a353265c8d0c9190d7145d633d933092eb25d442051718d524bea8b4d44505893f663f783211fb12476233891ca2cf1ccca2d515f933e263c99851578156083a8a9c67b0f7e207a8a6c7bf0eb144e60a992daa26b1db46485131a64e207a890c811222f218c4d050999116269284ac9290b2d3f66a118842966f09846c349918d1651a24bdc7ef107d25e622a87e7107d257e32d85b2921f1a9c487493b927614ba49cc4290cf202c449ac12b041d247607590ca921f187c36448e590c6264a46ec935134922ee39984be916b23bc4cb48738e2609d242fc5150cd91f7606394168f5316dc2d9874f809247f2392c5ad0f0d1b4e02382728c9f32f40588c008c77340c3a38ca88c3b15cc1eb45dd8d164cfa2b2cdd31d8a02c46404557990208cc5eb451f84ea09cc36d800d051d0f5e6c387471d750d563459416861701d49bc42bf88ba0f7423d42118082057c0fd82110cd9083603692e882fb23a4492859e8267044c197410b8af2165a057c06d2a3a06a202dc6ff005221bc43693890f2e2514135855708520aac02d405f8d5608b202dc71f00aa155c0be94908007083400180d7015e1e2402d9117212a017c9238055021648ac0148133010621bc43693890f2e03cc8a6871f0dfe25142ab949104d60afc15e817d864211441fe88cf05ed04ce00180af00b6445c262817d00e20bf2085c0af00b6445c0858133098a0bf40bec4d9254d04ce085805b222e02bc001805f248e01541068133254e1cbc17e935b02fa46848b292d10df60c2c27784f30bc218a431092932566473c015835511f2240c3cb887728ba22ec042837324da457c1f3435580b6445c01585e1239e1c7c05780552132425c4c593d5229a145c28f895f062249b4108835b02b50c2e0be91a122ca217a0bec10b02664a9c057872f26b60bf40be929300b6445c057800300be491c02a820d05224afc2f08629239e06bc5b14291804e553c9fb85dc82fb042c09992a7015e0bf4025871509de09e495f880925a20d7430e926c8267016c88b80af0006017c9238055041a05f414881332342011c8b2835b25a209e437d8715252600ac042886f10124d3495f94b903ca1f0c5ac413382fa02bc001805f248e016c88b8055041a04ca148c0af0006017c923872b24da016c88b817d05224684013896905d21e52148d165132105f602d911702fa072c936417d80b6445c0be835b037e46820bec1ab22620faa085c05b222e000c03691cf036a042a099c0272825042e02d9117000601c495384d9015e017c923820d010e0a44436405f80de0c2a001c20d00b6445c00192930056017c1aa924722e2014484a810b010621bc9a6938902660f5c0d581e503ae4afc8e793e1043e4b440be94b927aa459491593cd10e222ac29d860f016209221ebc1330216016c88b917100a2000c949802b010621b43cb8355248e0f5ca4883730dfa159489883e48acb04cc085805b222e45c40288003252600ac041886f2712017c198835b22410f5e1aa871f248d04ce085805b222e45c40288003252600ac041886d0f2e0d549238133049b0dcc38f9490826704cc1eb8565049a4b9c126805f0222042c02d911722e2014400192930056020c43693d106aa491c35581a500ea24721ebd26d0216016c88b917100a2000c949802b010621b43cb83550c76491a099d26d00b6445c1aa92470aca072c3278133239e0ddc5ad41338aca016c88b926d0396193c1268b5b043a04cc085917100a2000c949802b010621c445583d7077a092a327c0af08c61e522b2d26d0216016c88b917100a2000c949802b010621b43cb8355248e159431dc8bb239d1596936805f03b2237224ac6ed0fb50f5e356884f25a904ce057813308be1e52126c05f0222042c02d911722e2014400192930056020c43693d106aa491c0cf81a300ea16fc953872b096d04ce936846b049a04cc1aa924722e20f5c8e783a904520ddc10f8c9887af042c02d911722e2014400192930056) (ReplayFast.packedGroup 6 0x21ec9c480b504d6145c19f909102df1c44aab40d980b6040483740ada5ee4f3204ec4cd2815016e02d8f5701fa3c94274809d090a016c7ab804501b2048c8018f250a5605c47bf8051015a3f8401481f30a76020a06ccf25015a3f84014905f09a60364810816f04430a949f8416f8e461cac393908d2006425c181946481b33c9482f84d302e23dfc0568fe1005207f415093f10e461cac84690030606328469e80d902dd048e0ff820104b201dc010409d815a3f848208709006e11f42ac86590cd615340b88f7f049e016c7ab81f303f6080407e8f2509be01442958083050221bc43882bb269a4e2445580d522ba52e413580410a4214642148fa30b1a0cd4094812b02464eb404e837d0592088446282490d6223a2295c0ad054a3f82140c709006e4fe49e6417180b603cc7ab40ad80b63d5c2ac82d9008619ac0fd8659040203542f4854c80b70a047bf959300b655ec801405b95ae3c9413e958500b6095c56b8f2505023dfc2ac866b0cb202ac2a981ff03f608040569395208214945208c110042011c44140ad804a0154041886d27a21e5c43782510cd61964055855303f607f4038806d20be3efc23f872b112a12dc0ba8171193e2fac05693ac80b72b5c7928025050207cc7f084e9054a1bfcacb900300aa14ac02d8082ab2f0a04acacf7f2af70c04abd559395ae13a47924f49852e020a56bc28101ee3dfa4f3c1ff04023d22140c2811e4a279c035905f011a296626891ee93cf0a0479285590cd61964055855303fe07ec10089e72082149456b959293cf02ac20b81ff080a07ec1009563272a279c56b82e701622962ac9cadb18e6008401d8883840a3e8a0b7c30300a22674ab9807320be3efc23f81bb010221bc43693d1110605baac8c07307320a2aac7c83904f20d6c2db46d5840a304a140c07b01ae05b605585590209036e12888830f2e0a0c14080db0daa05b4429558d8c62189ca2d558b8dd64ddaac4c1fb03fa561c62f8bf904722cc2ac3d58719e208cc5d85587847e08d45a55585853e400aac1c00d01e1560681b91eea41f483c9ea557f846e33baabec6f9053e1d22abdc20103fa55e603780f0aaef0a6400255658d0610cc4104a0f89ca13ac81e49b589ba3dca4d5c1ff040247bc0498097004207ec0fe89e7135626d41198a0e935708fc4d549cb83fa5594552823f139555d6ab691eeaae701dc8ac55718cc2199c03b87372a824d6c9bb84ef096a17c27f1c2a51fc555be1d683e8a35b134c8d655439e2e134426a95591e36550c7904d3786ee34daab6d56d0996138482d556da062135481e46e38dc21b8c010553b8e1a00fc27d953aaad71bbc370856f0f0155a637f88feaacf134426e9030aacb07ec4f5556383fe0804242803f004127364e689f5046628aa7a4c257007a0082458c1ff0402556c9ca8f4884cf22c4133556183fe07ec023835b03ca055aaabc4f92aad3d26012802b1e914d7e9af877eaabf5364a5d8f9eaab700a40128f40a9db011ca7655599e2e132c7885037aab213942749036aab33c6c26e8f10aaaf16a425244b380ae12caa7bc05d29ed520e32c86671e163cbc79c8f350e16555c3d58825290616d2aaac057096d554e1b2815eaaa312142438506aa9b1c34a9d554b8be24d6aaa4c39b0fed551e10f8b1eaa8b07fc0fe85e10341550e38684f92a77150c254553780ae0a84a9b5539853654de0e880848dd707fc10086eaaa6b0bc470144958a2e1624198849486f30de46a0553383fe103420981fd034206a40ef83a4aa631f9ca485181a3024f52a97d52f009600fc781552f9e2200f47e854638732518aa93c5df074d250e347843f128554961ae8274aa471c3438585b2814f1a44053809f0cda101ca0b551fa6720104a634199832a0664010551d8d3a07d433b885aa9db0d94a765519890a12242a655158f921f3c37a551188ca1aac0cd822caa1f1b9c36d87daaa1311940c48228aa0f1aac0c5822aaa0b1aac0c5822caa0711940cb8228859b1c448f394fb019e086a163c2cd07de0b1aa6dc62329b5272e4e6823d135d26ae4d5823d1395540694584e921fd53f621e80ab06a953e63e092d2a9e7111441954f18af218042cd53a98d2e4ea2a63c697298d478e21193c0a19f433c14f91e2a9df213496954ed8e2609eaa67c697299d53a632685190b3153860a3890ca92f10f4a4b45398ce646a429c54df843e1732974c6a325d153769498820a9b7051c2da5207831e07ba88bc83f222e0f1c90354d78fca4e3aa6ac931131e4532a69c68b260953464d0883ea99f0514a6354cd81924ce2a63c44525b5531622293390a8e20d2a61c7c108621da440e8993132a235c4649424a98315c4a2054bf81920852a5ac6a70c4e1b1aa59c8db11a55236344948ca9631cd414654af8cea4cc2a54c439108a0afaa52c43507be11eaa51c06f0515528605882c8a93f0aac13f82f4a93b1f04408549b861a25f41d2537da6fa264a976c45b25d9526642392d2a5df115c9774347885209841e58346a92f051410949758abe25d2a4ac70f04ed4fee341876927f62082a49c84510664d3ca47c70b092b12543c0548d908a4d3aa45c67f1041520e1af87d6a8ff1f9c1909423107d51ee3f285cca8f326143ac54759022445c41f547381565042a35d517118a0b12a2ec0730515515e3878274921f))))) (q (q (q (ReplayFast.packedGroup 6 0x36401c4211a02e132c809419f8e1e0b9413b410d943a08d44f5409d813a08d411e89f4813b277c11b8aae80ff284c4eb8243145500e601c82a3053a3f2201ccfcd05323fba004c6610cce00e40f381db033e002412c84b52ac617c404b897d2ae900260cf8009090e279c01c81e7013a043403f809702e313848f7410d89e2036e3a391ee813b04347ee407f80fe3fca004c0f70072025c01c81db0cc2199c0f385ef033e07fc100817123de55b4a9d93950012027408684cf01b5067e045803882e33fdc7ff84d523dd04c61788885199100e601c81ff03fa03640988faf00ce06840cf839d073203f47f58fc91e82040c00281712a8a20147ee41718b7e19ac33086590cce3f542f684d100c65134a1e8fd0826304c401c806900ce0a647d84131807219ac33086590cce03f40b8821105de0e741cc83570bda513409884ff0c4a153c262809304420bac3c0831b139626aa098d1ef020604c406d4357807205c410882ef07320e74aa2810d0532201480642ef8cc2199c14c8fb1096a17dc24b85f0842307fc330866703fa067c14c8fb1096a542c2fb417181fa07fc0fe81a11e7e0a647d893bf096a3f047e2872126b20964ab18fb71f72132c8f7817109560a3c7b382e9013653da0b8c0930dd5036601e805a807300e418d9588807305c401c803b007a00fc06c81030cd6101433086590826153c36584790f060fac412836e81b300e401d803f0126040c07b866b0cb2153c8f78211035a0bbc0d681fb03fa3d3c06c8f7885df07f44da821f16a2156c5a442119f2a13747cd41718206016c07b8171013203f4375822104225622175c1ff04021b8a108c1630cc2199c0fe8319063611e41478291279e13f4ab184f10bde0024108821f14310a4620286590f061e043858832844307fc10086ef0de20082108c2991ed905c6035806900b6040c33586610cb2199c0468171000a29647ea417181b647bc098c29909a23fda086c2991ffd036e14c8ffa81b30814aa3409d85323f4a03fc2991fa1016e16d9494804b01fc02d906f01b23c9427a905f0e3a13fc83d84c503fe07f401288f927a2041c4028fbf212e203c0339021073a076c0cf402580fe016c83780d91e4a13fc83d8025208202747f08709006e13140ff81fb297221fc2c48fa3007605640f080da81b30094820809d1fc200dc03f84c501b2417c38e822081b30094820809d1fc200dc03f84c500b641bc279907b054a04348d880d91f4602747f0805b20de01fc15284f320f600948208709006e131420d866b03fe1984333886f269a4e24a5c93d504d6251440285890662425c1088f57016203ec7bf807f00b641bc279907b03f607f42b984c31f7e087c3078bfe821b016c83780510219036604e8fe100b641bc03f82a509e641ec01290410e1200dc26281c710fe240c43b8086813b0094820807f098a016c83780d9001a008c01e80471e4a3e8c04e905f09e641ec0e38471120621dc2588081200601448ac83011efd027606c803d1e4a009482080570e3a04c443693d1013904c603f80d9007a3c9402b80471f46008c26281fd01060204ac282a7035606bc81094631f7d036602d906f00fe036479284ff20f604c403f805b20de036479284ff20f64ec406d40d9804a410437e825700fe131402d906f03fe07ec100802b01b2417c24384f30246008483d9585009e01d41488fbf1f4606f4042886f269a52e4a5d85892aa6424206cc025208200ac03d807f098a12bc28380d92b0a0a9c81095611f4605c484682092122536447c93d112025652104c713107105c60129041133a1cc41818073051a51947df8373000604240d7948081b31c7406c410d81f63dfa06cc025208201fc262802b27e1009602d906f004a04047ab402580b641bc03f84ed20be13ec79280570e3a13e483d84c503fe198432c8667040203647f0939500961c540868fa3004a5614153806f00e640847bf8fbf0bde20e42e18357212216dc2c98b02804b016c837807f09f63c9427c907b021a3e8c0e380d91fc21c54025820103fe4e5401284ed20be015c38e84c503fa0214436879727a2555408388090b7e3efc8488073200622541b9883903e2068a086c0d91fc2012c02d906f00fe13e483d81ff03f6202484885b12aa5036602d906f00fe13ec792802501b23e8c024805b20de01fc27d8f25004a13e483d810d02632024848410d81b23e8c02d906f00fe13e483d81ff03f616c40af835f01b7203c81040d980b641bc03f84fb1e4a0a9437f84ed20be015c38e84f920f613140f9954f10da2024407880527a2424481090972aaa041c2df855129d6400a03fc0d923de01fc7bf807100ca0df203fd1ef01b201fc7df806700ea0df203fc17120820364006805b20de01fc06d8f25005200947f08f570e2a04c206dc05b020641ba03fc05b20de01fc0818f2480ff1484ac28521200609440b8904101b2013c02d906f03e610140fd865903fa04047ab81b5043e026c03f8a0117d621bc4368209040a082c9d680db1f46043417782eb23ce545c3c9898d104232aa290d1ef01b201dc034837da0be13647924171a3de05c42728f2482e3036403584cb20bd036606c8f5700b641bc0ff8201020603ec7928f7f116247bc04d805109b21394275905f208241ec9ca8fe10dfe0a94ac580491f4606fc102807f10de) (ReplayFast.packedGroup 6 0x15462a1855086fb0df4371cf21101e009479c8f21101220147979483104a150c3c1437d920e0df2358c009004a1bdc386870f0e163c447818f2f02f2241c2f4c8091e420df68f784f301f63c5c4808ef682f300dc1be8efb03f64d349c493e12972476c1358f210b1205e478545c58012009438588250efe1df415d82db0a2e150c78182551e21170e2f095328b63536477d459390021d44797458da7ea0a0a2a8cf110a2e151c0f980311de514ee004802505760b8416d8ef31e0600bc4a2452b80da03c2290cd5f09eb304c11a8ca0899f087c66044bb8a4a35da12ac70904a912ae2ef8f3484ab00dc12a449780c6256a1bed4d9067e22021abc00b0efd0c0e01b870922ba52e428b858929110bbe01b870927990a469b9802484ab4f5499e93cc84a7090c11e8b1e844708dc59541f38dfa4f520e4c4ed2a99071e276819f8a860a1209ac043033d037641280b388f22122044c04700b500e6025805a8017209479c4009804a0224004803901ba1c3c02d82db008e010ca928023009609d4198800b01663c844048f2e816702cc14f8a0f1e863e348048ff32976071c09a40b3853e3ffa005c02501ba1c3c16d8275066200e4a92808900b6012c02385b900460034021825f0012198433381c92af612d42f882910166002c7be8f651f063dcc50781f3297502ce7dd88051f89002e028800b207a3e7c8408a0f035e5324aaf400b801617148268fa90dfa02cc0f9d3532a25002e0f981fb03fa002c129825514c227bc511842f044651aa005c8051f523d7c028809b0016202482342918cc2199c2f880232a5e3c8477d8ef31dfe3bdc79a847d2a261644084809b00b217144468b0310a5037601c80890012084406e82ef05223c82177c0390012084406e957b1dee022479081c91dfe003403b8f172a861c74a7f82e909550a4625a88051e6903760448039001208440e480dd09e907260ff86610cce07f4039863d073255042f681a881bb02241528fdd0012084401c80dd03923e240e384eb05220034022899d1e823f8c89d95711fa50a460298089054a3f740048211007203740e48f89038e009c24284eb0cd6198432c866702463f5438e84bb020d072638684851fba012409181c9254e12b42a18508839316c44048fe481bb0a947ee84eb0422198433380dd00ee1cdcaa084b52a95037628391ee8073002406e829100710376004808904be1c3c02d82db008e010c011804b04ea0cc406e80fb05de54bc7858efb1de63c840e48471026b164409a42ef86ae014450782a71f22404c80e81c7299211c206ec2ef2af60412044c00901ba0bbcabd808885df0bbc783829d1e150226044830300b6010c004810486af0a9c7b8430381ba0024181803980723c2a181c0dd05230a9c1be40dd86060b8406e800d00b60224004829086070374006805b011200241ab8517042201dc03783030a563f8c29084cf092e0a94002449789a6125a295cf1b1dee3ca478b9543092f24043cf8bbe86af0374006805b011200240fd820101aa0a46108806f02090376044800903fe101420686590826080406e829100b60b6c02193952a4a125c3c087830dca20cc23c81052af60d5c9bb935b0c5217842ef956e86af1414ac042eb81e20412148c08900120844148828f2ae61bac00482112af6041417580450a090a460448009042255ec06e831705221b943758781018a0412175c00911425602148c00904220224abd825903fe0804148848500420114082429180120c6404495810a0a4d6c314958881bb022400486db0dba1c3438782eb092e084414780dd062e0a42108c3570421125e3358659018a153a06ec3192b021414427862526b5022606e852b01b615bc2b9808906ae125c36d86dd051e0c6418b884f0521125e29580db01ba02241ab8009054e0df42b9856f09f204042028659092e0c5c18d828f0dce1b94375877d009a539c4278832892f14ac06d80dd01120d5c00482a706fa09642b9856f09f204040ff84050cb20804ab587810f06008437686e5009a539c14788330632213a044c0db0ae615bc27984c50a56037407d8101080a196438782db01121e043c186e5092e5494a048832892f22c4177828f06320a9c80b9025092e3dc2295c0dd001a016c295835700ee47bc26c84ce8a570374080800d00b6556c07d84c509e60d5c03984cf09ea06d41818fe3226e14861528f6886071cc4181943a89eb0a947d744cf854a3f4a24bd1370356562206ec0fb020200247798ef70136036c26284f30ade3c5c02e84971e0600e414c8f0b1e0e037403984ab05d20c0ca7a8f288957002477f8f170cc2199c0fe94651e6a17dc89640dd80ba2674794890129ea24241749467051603741cc821f1dfd125e02e80090e1e016c16d800d01121e0479486e529ea0ba4178828f1e0d0bbe15382ee86fb0a947e64357853e0a947e442ef853e3fba108cf0705323c0a01cc2a3054e3c0a004c0d9042200e48f782ef04b201a4ab180090e6e125a004c0d900120bbc034803923de0d5c12c95630422532c1be849782060a8cab3800486fb01a4206841306fa4d621abc25900d2558c9b8956c8073036400483570071084600482ef042247bc1abc357012e5622108c06904b2558c809840d08260844270950b26b240741bec5e12a4d0d5e034831901261bac14742ef8012)) (q (ReplayFast.packedGroup 6 0x201c402926686a710dc10b428386a60a0a110c71104411bc621c948c8dd71a5ca7946e380ee25f236bc04b0e051ac623095048cb31aa431686c88bd34b6ca0b809f26c5171622d883e8b8710fc0a687d106d516c6350897a859b129434a82cc8b27031ca4b4565819253822a8cf551ea619b22a3d2e3108220f4325837f2a2d14ee21e8216899f17ec98744ab889e46aa24cc6410c7e113c3f29351107d12560c4846507450e2e213915287131a54a0b437d8ef620d21abc7fd20f10c0e01586fd0e3a0c0c042886f10da4d349e894b90bfe5552181c71d00561bf430a860b285252e2148c38b07e60e22141c1130dad0886024911e839300dc38494b8833f019c08881d5034905e6385948882472094084c6c5108d041e26c84e52061022619f826a805b018c43a400b805a0094044800d2a86002c37286db0e2e041c37d873d1e5e15941ab4107805a0094044800d2a863c5c00586e90012041c0848f1b0b623ca43968f350b263ce2083c04f0e2e048a044c02d1e2e002c36d802503fe101420982010dd60224083955909aa132c9ca80450092150c790952f1de63becaab81791e5d041e0058089005a3c5c08387170212048e483940a8213002c37286db004a4d349c485510a761e02044cf1b005a3c5c268810700160224375410780c60174783957b1ded0226011802d1e2e002c37286db0e2e002401281fb2816241c9a693890a761e0428b81f31e2254bc024849d09421bfc1358efb18d604ac75a402d801600b43978f29081a1ccc79a87371e0e105c209807100ea3bdc1898eff075a016617883831bd900b600587331e6a1cdc01685c3100a3c82016c00b0dd6008c3978f29081a1ccc79a87371e0e1b9436d8009004a07ec2098eff075a0e0ca3b88bd269a4e2429d87810a2e00b477b80fb1e361e7c9e48c591e2254bc02484a10dfe09ac77d812b1cf500b678383831e52105c20681fd01ae0bc418984ce80170a44794800b098a00b478890372ab211f427083711e423bdc41b8eff01123c0c1278037020e048c02c84c10bbe072479a405980b21c64004802503f60804006807711f63c1c77d82f102120a0c45e9389275a14ec04d8ef30a8e0352091c00b005a556481b8f1109c23c8441b8eff098a0dc477b82911e52002420b840d08263c2c09180771e0e0c4c1d182f11a6d048e785802d1e22002caac84e11e42131426085df100e3cd2083cf2f020e202c78541079e5e00b478880891e0600dc00584c5206e55641b88ef709c23c8441b8eff00b21bf41488f290e3200240ff81fb033e07941108123020e055a091c487066205541358123115e3c1c3cb8762844307fc0fd8159020f0034083419f9e5e3c0c78884050cb2104c3338efb0b760dbc2ca833f1a95022600584c5005a40dcaac83711dee3c442708f21106e3bfc02c86fd08fa002401281fb0cb2199c16d819f1e5e0224ab0805b026a3bec2dd80231de61654084809b1a5e30545238853016223e424c4089833e009416d870f080a104c044836b04e9067e01282db0e1e002c0169559206e3c442708f21106e3bfc26282911e521c64004840d082653b477d819f098216fc2ef95251e160e9ca2c950b1e0d07261108024833f002c0169559206e3c442708f21106e3bfc26283711dee0a447948417081a104c006807704123c1c1898f0b07460bc41bb87411be100b600584c5004a07fc100802d0dfe1bec7818f2f272a067ca558f1b09ce3c82016c00b098a00b479781c91e3613442738f171e4252ac9bb4221900e3ce406e8f0a8393002c2628025005a3cbc38685432aae12a4790800d09aa4ddc78b402d8016131401288a11de6123420284130f6e00b4a97804900963bec0bcc36f067e1d040fd82051891041e2608801095500b600584c5004a2284779848505223ca438c80092a864a9c0e48f1b09ce1e7c79085ab1df600b401c8efb02463c1c3db81ff080a104c1008f0306de0cfc544826b004222bc02780710f2e1252005c2911e521c64004802503fe07ec10081fd00163c6c3cf8565020e3cbc37d874912c625949c4891f02f23c44242870d06fa3c0c2d886f10042088451789f70f0208dc18145b18f3e1c643a489610f2e003402788751e2e048c0388f07092b1d8c77b437d807200920bcc0090f3e1c6437d874912ca247c4b1934d0aca07ec100817903663c0c77985b101aa145c2b341079e521c6478d879f0aca00240838f1103664b747798963269a4e2424a837d1e0512560fd820129da010c77d80d5006a145c9e4437d8dfa00943858009006e4f24a5c849504d5041e08380250e163ca438c8f1b0f3e159400485a906fa35ca2b2c009004a0b6c29d95691e050df62428f1b03fe08042778f1715f20df428b849d0042013c5de437d83f612b42b2837c820f041c79c437d808a3bca181c5170ad5041e7948f1b0f3e1c6401288251e421edc004880f100a3c2c79a9483286e50b4198835d1de63c0c01786ff11fe09aa005c2911e521c6401286b100160b6c29d8f03115e22dc9e8938b1e7217a479785c5104a1bb418187d51e2216a47908107093e47ba005c2911e521ac4004802506fa4d342a887830dc6002c79786fb23de13e478881791e0616c413b400b801600922d8c023008e16c2378c023009209ac19f8efa820f08840e48f17020e240477f806d1ded) (q (ReplayFast.packedGroup 6 0x10ec022804913ed4c56208840306dd4c3e302860f1d394c26193813902354c1e2ad8538a5ef0a141ae85b8a5eb19d43398e9294334c8450c841ca5a31b9c36d87d4a58f186c3078b4ca57f183c68d438981920e22411c7bf0eda208a8ffc61b23fd337e64d83c119bd49ce30b860f1d0948162289204a47f19d433986711d9948ae3028cf4a3ff183c5d947ab86d61eac581cfb1160547ee33a8427071620845bc876d179146c634d85c8a35f1a4439e51ab802e00340af4fff889e4bd490948c78de61b843ed43fda782231c383433388961a9421082ab0e0e267c4d3934707fa23d47ff833308d90d16a5983449fcb3f9499851a78dd64e1c9d451838f16527a8aec2ab05e9456e3c5842f27f532ee2939457289611da5beccbb04662df28acc707264e256a89ed327104144ee19083fca273512c3698212a26f1c4c3eb48838d22220a899c691282d44b6066814304253d3e1538f4ea23f456c1528f4e85874d1c1614935885624d2076d4c7026e03b4a8449358cfa24d24e5c27f0782272c90240cf8d2a050c06750e3a5ea16c286bc427076245d4863d30727b53f661558fd894c30ecc22c91fe91db1aac530484388aa210a15ec429057a0cec19988eca16702ac99c50b188420d124bcc7690e05033e067821481db547c076464b884e2082176d2e305da192c4bc47b18e661ec284bc7e525950ff6155842907f94246a63951f02b90cde9a383fd066e0b121bec44306f94236221841ca1031c3c3be507b89420132837c3210685417ea8287f8a09b1f1433d812924190d06997834090871a8442142ed86420bb2812c42d12b50fe61fc831f2049411e0b59020a0830cac1d342ed8fce0bb281ec12b0f860d1281bc5790b3140c697187069f3711947cd4fd988a21e2c3508fd8a04b0e9413e82f4a04311543f794210b6123b6476899910393e36385935e892b54240c48f8d0929407698e9017a64e484a809c683025648aa806c6db0fad037e02580dea0134c541a15003808635ea7ffc42305893fee21182c89fef00340ac4a0f887e283c3c94ff3887e1f443478792824310f40904fef9fba00f41b34121828a0484a4b48b58a6622d49d34a018dd21cb450080209fd70a748714fe58c8217323fdc6ed0dca1fea7f1c70b0efd09c6138836c9fc3511440e4fdd86ce3ec413b4fd58e1e1dfa421c7ef10853f4e40b94bc9fa315f4310868d093616ca0cbc197032600827e6c68d27253dfe7bf86ea9f931ee442a4fc58f564cb43ea4fc191ba17227dfc5830cd93eee9e187d49f731a843f785b10c0215e40b5935082433ec409083669f6f26348a94fb186ce1c4c1b54faf887a053c1b6804304253ea603a81a4904710c41649445104525ee192897a941f0da43878a2a91b7283c20e454788b223342a342ed88a24b8c46d82ed2a2d3e8e15582c29f3f19342e642f788b21e2c17b4f9b8d56066c1184f958e661fda7c8c7e90af217fc0ba85cc90cf219c4d24f8d9e820e9a7c4d0d70546431a7afcf5f178a0e9a7c1c6650cae16d27bfc35f298d3df6427934e9ef31a5ca63835f0f253dce0c6937a92af11444ab4f71824e53c27b6c6e90dde1e3a7b4c46108f53d9e00a828a9ecb132c8804f5f864a0e8a7abc22d00da4b9a7aac43b029e03341094f53863e0ff277fceff21c5034e34880d29e9f42c415190b29e8740b41518fec9e831cd4037828e9e7f267c2d84f3588b2484a797c34f08393c9691d90e3054247a21dfc27f077e435a790c06703493c6e03494ca9e2f1a843834f118ebe154a785c601261d3c1e33f852910413c0e006828a8be752c4184828b00e617ca77fc29921a90bb6176883c9df705341b649478876251c1b34ef78ebe0b220b0d31302c1097e3af8825058a097c1b449ab8fa226aa779c40b05cd3ad602285b49cf7077c116425d84ba286269bc651257d316640b82b30839151e2a382f48703061c1c04bbf8ed20aac1624bbd830248721c2c6230afa513a176c3f905da0e12077c62903dd03b607780ec91cb1efc30a88e485e70fe41794b5180e60a3a581c7d506d52b5e9a4876e955f04f40a78020936b1a344da4a898b2a4c32530c1990459291e05591e2856f10442018417056d03b60768020945f04e40104a2b86d20dac511c04704ed2866193802084ab0a5412a4a0f8a1e144412d4a01856a0c4a15bd321056e10724fbc94706dd27d6abb923e869310ec1a4913c93df011425649e780d20a2a4e5c3f905e926d624d854c9357126c31785b88bd31a442f4497d8566469a4bdc4650839259602191328e6310f439840d38876054c069821a92b71d9ca45494788220b9a4a2c8ef1195249e21e92da923711648d548ff898e246a181c4cb060500b6268802c91f71c7cabe40a783f6029a321c64329d122de02a95389163135ca9b488d8ce24f12442c689258d06ce26e81b2859b1c44166470788b24b42267c69b099d02263838088910715f4a6d48818796530a083c1072ab112c627584b090ff134c89d44b3854a12ca43dc05523f521d601791ae82ff00dc0bf41f9822e460a087c1f9021d171635285c48b6311542d8485380ea551241cc7132a491f7627194ba8ec700d4a6c475188624eca39ec4410fb91cc6348913881c3178c07045a78092169a393c487124d1c8e03089468e4311848654703884e4c2237bd2731002) (ReplayFast.packedGroup 6 0x106433488150836197c2078657082a095c27286d928d61ec437a872f118601d4038806b1e020eb41898ef91e123cdc02c8f2a9187139412b86d928d6131427084dd11863c2440a8817090e1bd43978f2b0cbe195c334841b0f623cdc78e8f23081e10544308f01075a0e0caa787471aad230e12b8487083219a420a8665007a09dc98d810320d91b6627084e5098a0a1a178c80b20350a1e389870f0db61bf423e8371181e013c03a807700d63c047848f231e4e3cc477c871f2aa63cac3a682f1050e562479b428784a21e9c1c186d911860a1a98dd46d2a36046c01092cd26354dfe40a873326fd549ea8595270dc55586ab0958ba052202480f4a89a02a40a47c987a1151156160158c3ea8d7205c40a848728d554ae40a952a8a83011c2a0500fab0a4004ab6900b2b1220048075589902a3f52ac2c487102e19a420d865f0cae095c402900f0f621c4c404900a9f2b20547ca558189961d8aabfcf1d09ce3c8a7eac7330bbe1fd2172c8171026000c7b082e51fa955f68248809207d55ee832957790124172abac801000555c64009066aadb2054409956ca95b21b49e894ad0e5555be40a881320ce2004832956d86ba44da90ac8150fea1fdc2df8373242955ae3f290aaaad31f9490ad2150e55559e0e2839eaac7205c334841b0cbe195c8279033090e1ec2ab0c80f1016420aaafc1d1038a3e82aadc8070005545640988012a2a40a42d492d0aab3204c0849514a7ab14b49ea55578b521f52aa6c81710265532aa9c817280d553e40b88130f363c9caa6c2db1fa90e7e272839eaa87121c40b881504ae1bd438995430ffe177c40a865f0cca1fdc2f8554b89b213948195547a0aa133479d4a978fca2a5aa9cd539207e137483655458b5a1f52a79d4f32056550e40590a4a9e7201ca79553989c2139c81c4cf7a0ee3196403901a97ff201c80a49878446261c5ff8239046631925ffccf7047e2ffaa9bd02d100e42aaa99c5e10615536ea7a94daaa5f54bc26884dd206554be82b84cb2071536ea6d901eaa53203c82e55258e261f52a91d01900c63fc2a8ac807100a407aa89c817102a095c24287150de9428640390a0a9ff202c84954f78e3a1c7c7fc54f5901e201481554f3900240a2a6dc80721091bee37e86fb2091483e2ec856d0b1515ae2918701241e15aaa05c43929b51d5e3ab866ca5470564a52815ea50310dc1094001898e148c380940b00024f52883c35b2895163638f858ca1ff1aa4230822ca00700ac38094b88b7b0d7480144d780ce00ec2de44c98992135c8834f259e4a0a6c14a90d489af4a0427192a28993132488884cd251d132626484d721fd53ae0648476a80b0dcc3cb88949e9300a47a452ab85b2149a395c72b2809451608180fd000a4aac134914484db00dc13650d9852a4362899c437226553a66ec876d1d95539e353920aa9bb2f345bf80b116713fde00b8ff6a8c710d4a31847a9a6b1dac69a48ed88c223b2a6dc84510655366345821aa993548c3be88172a51411e1909046a39f0c941ed91ce87e3183c3df867f0af21a6c9fb894912961c6c4c78597103e206c1f8851d11d1530e21083c71ffd1f363ba87cd0f25508e356884f06f94df615594230e0d447e8ba87c526f9089622d82248b9f1f942e74f4f9e9e447aa5ec27304ea003436d94ca9f231a8c7c849ab829a26aa181c057060522c601488b0a97710dc7b44bbd82762ef232cc6850cb102260198088a9271a24a4954b3884e537298cc6a1263151fe22a947ea84b10a4a1246d1898e1b42a4dc0752935445e22791169bd311546f454b1a962275c12089aea96308dc11d89a8a907520c59e824117d534e622784591a7152ae26e90faa91b2d141208bf2a917186c59f5483846e08ec5904ac7a9062b2c2fd8ac6a913005400680d4a907180c3068b068e9709643a54a3b827228ea4ffc9ed0f7e27faa40c711095950be039942ea8ef11a420e4e878bf63a1aa35c7370de927be2a589ee8c7b18f42f654678ce619c46bc50e7a1ca132c87349f793ee129a260c6db0981519621f8792a8c710241ff83688b0305140f8457f8d2e1e4a0a0c58102810ca6194857ea8b31394941497b83fa25eaa27c48b0de61ba43fb85eca87b2abc96d543b89161bcc37487f70bed50b6a0490fb0996440aa04c4d909ca49ea581c6730ce23a3251dc583147516162c28b02a7f70a1425288870e220db29fcca2b0dce1f529cad395094d3de621f8f78a7eb01241b653f1a7e22ecc3038e9ca7e318442fd8bb497bf4fc45ef86071dcd4fc630885fb17c94f863f491cca79f19dc339867118e927de02589f6a78b1f9c62b53c38c0a183c68b53b38ce619c457053ad887e54543c95395887a053c0228212a7271a4c2a6538782b23f729bdc2930bd94dc630b8e86864f03140104141864e050251dc327147548ae9158237047a1814631522ba456090c3028bfca5ef0d6c97b47cb8cea19dc3398c7a8aff1f2c2bf535f8e36165a517c041145d4d6694d84d92211094e129957f18b9094e11e824317ed088e129822304a62d1c1208bf484a7091412942238476088a9a9c70d094927be38689ee99bf337c1e883bd19314d260a4804ca193186c302860f17b53e268ec90c905320a947c451d9854e0a747c450c9a1920a7c8ec532fa65e0a6415290daa65f433414f91e093ef)))) (q (q (ReplayFast.packedGroup 6 0x25941728f510f3614b448190731afe290451f88f90ec21bd442a872d0fc241da172c7010e3a1d244b1934d187e240c7a8427980c2034c40b881304f24204838427980c2034c13c835700020b942928d790b2a553484942e58002018413c8357023a12bc0038407102610547da87630b2a200447c8d6d1b1e4f4428287c11a960b94449836b1f6603f47a24357902a204ca9242798002047403080d3000e195c33285bb0e2655b42c4881710261c74986879f0efa426c811908f108e201c47389590005000603080d306ae12ec1ab82790002162400386fd10ee148c2498fd5a69a258c38e87a125b921de43b91dd06b61c3c36982d91eb121de8b28fb51faa04d443b4fd59016408a7dad093026a3d727d8c62b108e41e21abc27922ca018483a86650cae00042d980d3000e0c0c83883571ea23d1e07e8fb086af14b46b4862b06ae41e440584792035000613c916500c212bc0038813000241d47a385051ada1efc6ba4fb180c2034c257800710260b642828d751ad21db46944f47800201847a380fd1ea13d1e000806101a609e4181907122ca41d4409852d1afe1efc6bc4d47880e195c1ad81e102b603f4a0b490380624f52181c81710264202000c279000214942919165060621dc8b2813529fe408a43bcf4710163d72181d16500c212bc003881323ba0d6c38786d321263d64ab8850103ca031c0ad400180c2034c6bc806101a6204c6bf87bf04f201840698813000e459440b80012102424a000c6fd0e3a1e843a4896312c24d349e8800084f301840698f9d10ee0c0c13c8d79102635fcab693e8860701847ce80d30cae19942dd8713060521de29185251f4a04d479e4303902e204c38e89651e7a06cc3d0877d1f4909e603080d31f3a0c0c40a88130faa01842578007080e204c20a8fa706d655c413c803d0a090c0e203865710261054332870f0e263ec47d28fa70b76148c6bc8d7f0f8a351a030c0610bf2303c03085f92afa01842fc86650cae16cc43b84af000e0c0c481858f2851018e4048062920735b4081850690ef040c03085f9095e205432f8665101220146078f31214a0a7c4b5900a8df703fca0b4063901e40a2030c06300c21bec405901e8df7018403184ff8ede202c81644b7800e47ba091c00709fd018603086fd0df21bec81f904302464152070c6690cbe195c332954d1fa90186aa58063000e205440995390e264594030876f0faa162482a902d1f5a00d4a5c890310ee038427f8f3a81c3015cab34061a2ca1c4c38e806327da001c40a8813075640ac80a8f93006a1f542c494b911f24f44a9180e12a563ed42df8061096d548e38e84af000e103c20a95231fe212dc14f85bf1e1a1fe4aa783a28757001c153829d075613fc78443aba2ca1c4c0038817102a204c12b81031e6e3bf407087350faa54ac78086f50c42188c0d889bc80c70eacab680632a731dbc854542982063cc2031c3ab27da018ca0cc76f21553ece40a87352a91018e1d58007102a1dbca0c871d2a721fd43fb85bf0bc60e6c0318ff51f1e3ecc3b18061285154e61d5876f0e6a40441d5876f2832018e1d5956d0ede018c00392ff120e4d34a9c5419800e47741ad81e50db60f9c1cd81031e76404414f921487574fb42578007102a197c332903f210a55b484183ab1f42477436d87f528321fda1d5c4af102a199432f896b20020eac3b155719aea35b43e28d449fab41f44b28fd4aa97420c607c713181d13fe27f91eea7db552c9f6953190021dbca985559902e5032aa7c03d09fe51b2aa5c7df263655b4a9b5539a1524154ac08faca3bb011c8ee5531aada420aa8ac801181e420aa71d023054e3c9a9f6c7df2ab254da98dc80121511ca614d8728981f20544099165181d3f5629685509f071e2c75d4c0f9f061f523b7c6c50bb3204c42340d38cd2195c2a781350a99001e3b78007098a101c49f80df0bb2034c60784d909d641742d4862320ca473c3fc9570981f24fc2038f1909aa3c8c2d486231e62473c3fc896d90023cda49fd54b1e32132c78948c3a7da3c7426c905681a7001c3b793ed098a197c20788c309b2132c78980d31e39230e003876f27da131432f840f1e32415c272903301a7149c06f82850bb215c406980fb06364b9c4c347a782120a123b7c103000e1dbc38a952e8edf001c06c8103007a1314334865704ee0b642a982852a5d0166081952e800f131420c86690cae10543328257090e0164003803d00d6036408180fd01ee154c0548285004254e4a36951b02350426334865700724aac2a9405980b213a427588130e7e544c3b7880710025454ab6907521060424854476f8cbe121c12b8657102e19a420d87150f62204c8429077021242aa39fc815207e1b647ea904e8db3201c40090152ada41220e3c74d0f361dba003c73f00b23c4c32f848704ae195c40b866908361c543d88f37098a176400388c31e39001e0e380591e26544c32f848704ae195c40b866908361c543d88f3728d63c2426287170db225b43cb8747000e54c20e3c25700b23c4c38a946b1e120944a89872f1e56197c2438657102e19a420d87b11e6e1c5c262804b181e3c740e386d91e4e25bc3a6893f0f4e3cc410488071e19303e26285d91187139c79185a910023cc236cd5130e5e3cac14285170a4e0aec0e38f272a9e538a02cc487102e) (q (ReplayFast.packedGroup 6 0x3860e8880901c1074680f8d471f41048e01a8487102e205412b8f2b0e5e1bd43898f311002202479b95891e4500d60308007006a3c4c0918ef5131623f448f879d06ad048e0308f130a461e242ac80d30832103c4b280f30db61c4c77c8f3110123c8c091935b00ee3c2418995348247177c4b64035806a1b6c38984bf09ee55f401a87130cca195c27b85b300c2148c2ac80d30f3a204c7698ecb02461efc841412380c2156406986650cae13dc2d98ecb0b1e1644070cfa71a8e018a01ac03d04ee0b64000825704f200f413b82bb0cbe121c12b8657102e19a420d87b10df201ac0308523038e25c49c5898b187e3d8401a88052a2a3cf427b951a8167204c05940618002038403090332aa64112030c0e100c2074400081f305ca3c6480c81232a510b9640b82e483e7205c0f982e58206501c79541f3aada000478c9065024655da0e8c0e100c200040f9906300560004003881720d655647fc94f705ca406440390670e5a1e44174896903a21dbc82e42e5800255b43b7957a83e7038403081f32ada554c84e90a30ede0a1e404907e84a30a7c02a858c83e7038403082512aa613cc003840f082a409c15381f3106e549c1d18fc31aa20decaa1425181c2554c83f880f204d07ce39990a081c3018412884bb02061c64172879b050e0e6c9a683ab01c213cc25b40e185ca1be4000800704ae13fc153874912c2259c3cb946f01c24124389946b2ac61ca47fa40e18df2001c015890303e60bc4841871301c10bc6003802b054e074423888b7073e01441788f5d01e63e12178c2570e26459417844ffa02a407c814847122ca3e4a1d5c06105ca12ec128879b0e32040c143839b269a0eac40590150fba407a1d5c06104a213fa1cdc7190f361be4003825712c61d2447d82a71fe251ac38990291012521c279901e850f0b9437c80071e1a0a1c4b187491016201c4078f3107563c8a143cf1305ca1be4003934d12063bd44b2880f050d094625d810305ca1e6c37c80070ace258c4b0934d0f2e55b41cd82511e263cc448187631dea15a477e4251aada4d3417286f9000e094443d8ff52016240c3b18f451f1e15a616c910684a30b949a687190e9a1be400385bd04a20a7c02a949106e615a22decff51ede240c0798f448ad34d3417286f9000e15a4ab68f95209e429423e90030f764f1a2b3d56d090e0b9400388170cd2106c32f865704ae15a42de88090ace1ec4ac48fb3200223ec143873e8b7b3cc485288fb1f66402a2b4d56d26362014a984567a832421225dc10305ca1e6c37c8001000e40cc78c84bb0ace4d344b188fb1ff23eccab74567800e240c7a682d90b7a512c832835b0ec63e6225dc7190f361be40039019054e4b744b18967269a51bc4818f4d01e63ddc02881cb073d0e6e32f86650e6e542c03b954107364ddc9ad84f30be10a1e79184f3050d0bc6a358f8e85cb553417882e48927424c400958900050bc6aa6876f21350b9683e8809181e424a13cc6d92ac50186000905700c2000482b8487102e19a420d865f0cae095c38987b12ada33da030d0751002202483b958920d9000603080d3000209e417284bb20ea0c0c24982f11ea2010ca2582770ace0d6c7ce958111f24f4400380f31ef6240499490728acf406c15380fd1e390bc603080d3000209e417284bb20ea0c0c24990710e3a11fc00385670da60d6c17845678dfa240c9c5852d20ea195c40986651f3a16ec2ca8dc915ba3b343b287b91281124e15d827900c20b9437e800720e2124c839874d0f360b647a8852d15ae240a249c2e500c2124c16c8f5089270b940309071057609e437e8001000e205c018852d120623f4a06887d1ffa0a7c78e80f709263dea25dc6fd000e205c389830312ca41c47a8852d120623f44b785670576071c839940d1ffa0a7c14e84ba8acf1c4c13b8839007a406c1538f1c89773c749d8901a85cb0b9413c84bb0a46149403080d306063d649948964897701840698ec505ca556403080d30606000440987a1200a426c14e80b3204512d606983028927026c05b42e584f20b9403080d30606423c29187a11d890b9603080d30f3e3b1403080d304f212bc00382e506061e7c75d85050a4a03f47ac42e58a461e74762427980c240e400080d3000e09e47ba805b1212247c18190430f421b6482783571e9625943899049101640541728fb31e260a7c7fa43578a52159a172c00701b2410c3d0905508f21ff4356856884f3000413c9015054e03dc7894279800203dc789829f1fea01bc25a82e480bb1e64822405b80ba4bfa000c00100b63d2c09a8f472085016e00082791f2e011c030903901a6016c82185291aed09e600084070cae047413c9043026a3d2c10d86d484f30184000903901a6001c40982791aea35a43b685291a520b647a5427980021c740038061207212bc28282790db61c4c1ab904f092648547fa4493a09204749f7880b15110d5e00086d884f3000413c82e58db2413a13cc0010df2018481c8817102a095c13c86f50e6a1cb47fa802d208909e603080012072034c520852912ca3d2a000c279000200d408e806101a6001c32b88130cca0b9438985bb0e3a0d5c83a85951b1e35e43b3930c86af3f5461f42e584f2018406982e50a461e846be42e58e3a09e43808001006a0184069847f000e205c40a881304ae) (ReplayFast.packedGroup 6 0x16cc844858f16160a1c844856b1616121c24586d905e11be6244848b214e42a433646d98bde0644a2746d5907e1afe9d586b88bb3176404b85db8bb626e411989de8bb708e411a89a88bb3284c4eb823f012e26ba2dec3d11ffd16be55d8ad10dde1b84244848b15aa1df43b38025213619b227fc6891026122424584fe8b4b2a9411f89c289ff07f427f456b890e12142b585730a0116463c58a6e8b1b2c042c68ae90eda299a2c6c7670ed2295a2b5c4b51585159e23087ae89db204c42444b5896a15ac2b384ec8ad7138427645698d521a2c3644567890e121426a84e724f113fe354866c89f7119ca8244f98ca24b6a25ac103096913cea5889cc89db12d4243848509da49ec08184dd253513b608184d109964a0a25ac485090e12d425ec4eb281112ee58887c3151912d62428487096a50b225bc595067e2a0a25ac4e1090a43ec24384b189aa43da249c819108d11c623392e687571a1ca8c438d8bb60e321cfc4e51ec90e6e34192212ac90e3637486f30fe90dee94486c525310d5e36186bd26250c0e3df8ae085e3181458342e595b6157c57e42878c36271a13cc23b046e2ce212bc3930719094636d86e50f0108260948125182907ce6a58c09024e2d620e8c053005206ec150808482471f448e7410988621da433a882081c310dc2f440d3a2e2417a05ac235047e2cf204ec7470e8232a2041c5b5243e16da03fc55f1d5d01de2ad85611d89017634286c6807b027403f40358a861c2c25285af0b4a2094a6486bf0ae9009e01b94b8800f1a24a05400180ba00d4003906d0002037c407901b06ba202483a40078002037c03b835d004e001c2ec8056800f001c00080df00ee45941ae80270ae20a1427684fb2a26203c7c98f0d203253d439a8ff109620a7c01e4057901e40b2013c0830ae201dc8b2805d1f42000406f835d203e544c38b8007050a13ec2768f2320ba0c0caaf8027054e015c83e80850df251bc4b394db0e921cb43cd907e810701742ec908880ef017400087150cae204c332807723ba16dc9078083108e4222041c00100ba01dc38a91dd0cae19942db920f1026202442390a880ef0174ac5805d00c7202c031908280bb017400084f9096d0176000803510261e9c0848fb10b1500d6000855900ee00d427e87a6806b000402e80350072018683e880f2045017602e807700021c5432b86652762018202ec55900ba000203bc001010600d403b803920c101de05a855900021e9c08484ef00ee162a05ac083006a000438a8485102e19a420d865f0cae095c01c906120461ec4aad4083806a0004a8992ab00723c9c7ac8083016a423ca7191ac816b408c396955a810700d400080392a26012c10490930106423c39695748107000401c80350e2a47747d292ab1eb206fc43f407b8d5a211a01ec86d280a52b201ac7a1006a00042ac81092556197c32b86c7007901de00087150096195c332958e80c347742db405d8212162a01ac001006a156495581090b1618ac3d0803d9026211c7b185291d8900d62ac87a70003001c0308559006a01ec000803d00ba521c28585f90e7e1e8429184bd2b09017601e803500c2001c40b87a10df201dc7fa829f11f609444b082e90f2e020c2948f4b12ca03cc36d8f7510f60172041c001006a01ec030855901a6001c6b4850b0bf21cfa03bc061007a1e840008035000e56149a6896311f601dc153900f1fe101de01e80610f42148c2ac80d31af900f60008487006a01840038817102a095c01e80e1208600ac2928f59008602d4847872f0dea1c4c8498077200a0a7c02a82d904e6020c437934d0ec6202c7d2835b204501de0708001016a423c03b899c816b03840008257016a4014a3587132126202483e80770e6e4d6c2ef9574816b0384030803d208614947ac80350056001c14f916301e63e0201ec0610ab2034c01e8303208500f601a802b00f601842ac803d0a164f2447c879701c202d400080350246401438f805529220dcc3f3937f0005048e000825728d61c4c24940b5800200d4030855901a60a9c18190232ada124a01ec001006a01842ac80d3000e35a4181829f290e4012000c0610ab2034c000803d0606418201ec00120661bf40308559006a01ec282847d01a6001c40b88130a4656147598ab71ad223e4153829f20323fe4ab6940d20ca418c3a687191f9100d6030855901a60004003803520663c6407090610f4203f47a6898b11fa21f47a680310a4615ac07b8f7723de026c04b80b504822f3201ac0610ab2034c01a803d06063c9a070c0610ab212d201ec03d00c215640698c0f01c22024181909281c3121c40b86690836197c32b825720fa420c38788010f62421201ec00703a100d601a8123000e00f482281d104ae205440b84870e5e1bd4389957c807b01ac01e840f082a095c070950b28d61c4c0f9899d050e42720f9c06b09ee04bc04c946d03ce0e9a070c0610a461e8401e855901a6001c070900703e641fc07e8f5b00621adc2b541f380d613dc6b48099053a079c81340e180c2148c3d084870ab2034c0038817102a095c39786f50e2603840e8900b0cae19942d990010b1e3b2a070c0610ab2034c070829d1af9038612b8815102e121c39786f50e26001c07081d189ee47ba070c0610ab2034c32b86650b6603840e890830b2a3b2a0e8c5911d95))) (q (ReplayFast.packedGroup 6 0x121c01284130a02055c20292b1104e4c4c23c925d100e0e34001441385ca041c4238412880b202c23c925c8697004c242801d27524ad406a840506964522209c6ef0dc21e0443b43038ed6246a172c10705ca2bda0abc10715ee0c0c32b88130dde1b843bf951902ad0c0e18184b523de040caa843ab908e0afa181c3030ab217e4409810715ee2c0452e869d0cea1ae44a5898f02122bf2181c8130dde1b8432b848509120c0c3bf854c86970b0452b4303820e2bdc0abc6ef10261b843c286570f72163483841079eda1bbc370856b020e211436186bd0d8a0c6c3bf83ab0b1a0094989908f15fa0c642c841078636041c34486850dc21bcc3ea856b0d161a1c3778013090a00743c280d50b1a21ec8a7929525a614941818b00826311bc23a83190f61041e1a586a7020e20e400f815709fe00640d486e90de61fd418c8130820f15ac0838157000e10e400c80132952117423d83d9118e18ac8f780991011103626884e921ed0d2e365810782ae204c2b586bb262615cc8f78103090e121408341a18dc21bcc3ea86e90fea27cc4ff87e525b1055e2b581570d76009c37086f30faa18ac20684870032004c24285710b5e026449f81072625055e206815706961bbc370801f0032004c00e86cb0d4e1aa40d087ff0efa0c6c06a858d229e468c8e8820508251ffe37786e1091212141d5854f01961dfa206c56b0dd21b8437986270c5a18c43fa87d5004e1aec41b91ee82af0d2c2b586ef0dd21b8400f80130de60c6c3bf81570c4e18b43fa92a3081a103c22e931310721aec00183ab0b19055e37786e106361dfc1a587ff0ad61ba400f80130de605640ab861f0fea09dca3183d91072000c2c6857107551ffe2b586e10de655121a5c43725b617740fd86ef0dc20074908934106321e0412d86f102021b2c32f86a70ffe117420e93fd0696291457e8b0114fe220452e47ff8dc24d0490886ef0f021bc42c686e90de61ffc41c800285030a5c140413180321ba49b6801d01e23db496b91d722e604c49264809890a202245bd327274d21fe33d85790252447a37cc7e50d42445a013c0270df120de24288370fc2079c25d470195b6156c561448b890a122c0a3870088e303ac2384801a27a4bb2397c489090a1cba25dc4bb1002202c93b44bba4ea201c96c44b7896e12ea3eec6ef0dc21f743c0487b8dde1b843bf86870d8221de2c692b490af28dc52085391499215637585ad298d176e4ec8237140500f62ed803d13ad20e63f38a96906f121c242928b09964a82404c79d0fc31374a8047dd8d261dfa397c6950e5d1eee213895a8f73122424285590a9a0b923d8c6ef003a107418d825a8f5f28cc11b89fa8e53032499c87288f3b12143ce84cb0f4f136487c479d890e12141cf92788f33245c4a747918d3e28723c4c3d908f51cae1a984370d2e533c463872b0f251d8e37086f30fae1cc43ea47618fce000a3a6c4870d56062ca88943a8e930fcc2c7473f8cfa1cde3e193108e5f03242a7472b8dde1b849a092090f011ca637786e10912121434a80c90aaa1cf43bf47239ea6267a147c6e90dc200640098319051e0c6c13b8f888e2f118407b82288e1f11143eb4705888a086a380c6910b751bee34a94be8db3256c3b38995122e14ca310d0e709b213949274595886a0f7ca52840906363f722c7c42d242d14b604b81f089e7204c0fd8697262512de3df8620880b4a2c296914886d70c941ec845d074500f62ed8a13047e26ba013c02726260dac01e8404882726a44f9816913ad10162429053090e41a40fd81fd09e6101431584cb23dd1016242905303f607f400f801302b23eac2ca8a2113da08cc4e3436b890a414c0fd81fd091615ac2d990870b1e28844f68237161500f624280272626414c2439069080a07ec20681fd096e0dac0f181e51e7211ec266803d0c6247ba1b5c48520a610140fd841303fa122c1b58fab0b760f7c2ca89ed155208d451044b7804e4c4c2028833090a414c24584b71f5616ec2ca8b110c431f0454144b7890a414c243906903f6007c00981e302be3ce43178287899a47ba013c415080e000414380270c421b640008fed090a41542458fad0b7612da36cc0011fda121c835848503c60794aa3902d067647bc314870e8c430dbc0f28368804f204c37486f3004e18843fa90ab0f7e1f9458b4621804e0a1c3108625080e000420a8589003e004c24290550b2a3eb40ae836910261ba437987bf1636274c38b87f707b2091455a46218b12007c009848520aa16547d6815910261bec3df8ad4804f0a1c24290550e0a00042038415003e004c31086d915060dbc1b481590e021bec2df848520aa00047f6848720d61ba4245802711f24f4439590111f66215c2fb47018dd21bcc58387f52ad5188624286e90de6122c2dd870102a61c4c31087f50e2f4c6c85547138dd21bcc38b87130c3e1fd4ab58aca8e2f121c83584850032004c04c95468e2726f44f1824115991c0600f801302ae1c0438786210df629e2387c6e90de61fd4ab58a848e0300047f6848520aa1c14243906b0dd2007c00c86f3067640b438084c50c42009c3fa88f921564f443918fc7034a0e6444990108e03204c37d87c115a91bee243906b090a415420384c72a8e1bec83c46d980023fb400f801306620cfc0ae8fac850f121482a848b0ad6) (q (ReplayFast.packedGroup 6 0x1a46b78099099600fc82a4053806641ac0008fed054a3cec0818a5920f100ce0008fed00660a640974033849a06f48448053215647bc019907909d23ceca3e931a806706f4844824d00023fb437f80851f5a00cc459896f00a642acaa990a302de15140448f6282df05bc98d408980023fb437f85170a86426c16081c6810b00047f686ff049a06f484485a70b561c34443909b0a2e02147b182c104d222cc4b781c72aa6428a042c24d037a42242d588870b4e1b6c8f7854520f213a4042403380023fb40198815102609ac0448331286a42a2126d1ef20aa139426e8f3b03a3040c83c41bd80a606ce40290aa80a71ccc0298085897e3cea029c30d1f8e015cac4908900023fb401482a500a606f4275808510da1e5c7d98f95049a4042097d4872021015e097902d000220542038813082a015c4059537211242a43fb8fc50db61692097c5af025e41ac37180572a6e177c844412f895e16bc81680011fda04bc79d82a10052205432f840f082a199426c86ff07423f1c1d381d110de4e244b581b304d50e862d783a12a6d16be1b9902d00023fb40978f3b054200a4207841520220e941d1830d20d6225445e88c1271251bc458908903661bfc13545a5a87216b41b341b380023fb4409833106760ce485487251f5904be081902d000216bc7a19537002641e440b8815025e404412c80fd277e1cd437a8f630b4a428c38687190f3e06cc82a412f825e203c844412f80023fb437f812f20d600b485185d98e5a48522d7d07909a2139c8359089025e54da2d2d09b20f200047f684190cd2101c32b85531ec60b9c29482c11b81045608a931707fe4b6a2c8c57d0c3e16ca2c6c261058d0c9e00980bd064d15ae00980c1230915368bb90b9035a4302104c20916ba0f1c5ac4209879a0f4c6a141f3841207ca280cb3d16ba08d45904485a7e2121227fc01128c101de03b807f1d6112de28b855b00fe3aea243c1f1071e07aa242ce9f1d4a18045db447788ee2fb41208b3e88ef08dc11d8b2285e30f6c6b8410d88424b52009c0130dd21bcc08681fb08ee0bc42b586270d16534c46387f5090a45c435484ff10724c4c25b90a4890b043423b8aef05e2004c2b5862715e61214352854d05e215ac2fc810d0026534c3f2911714fd1216178856b0bf2043400994d30c4e11dc2a68a21144e1be4505434b8fca445a178caf705e2153411e8a1c85e3004c3a68af305e21a749ae854c85e3004c3a6869d021a11dc39493b3090e12144d289190696025c17886b90ab214121a5c0130e9a1a7408684770e524ecc1a58ac70d7104362808af70ad6004c3138af30a022bdc4f5854d089e15ac009862d2426267c4c7810d15de13fc8a68b008a03153412189ea89e74e44a6344b581d65422245c929122911de39880130dc21bcc10b870f09150d5e3df867b26310d2e2ac872f0e0106862b0803d8d7e1c1a013c6ab08e1004e2808af70ad606840098027102613fc01e81fb09e60d5c35d84b4804f0684370850115ee11dc2b586f3069618e43ea86a7004d11de0098848804f009c345858c8697140457b81a10026212423b86a9069511de2b584770d0a009c98987630e25163600985a513d512d62b580130d1213fc365803d0d4e531c9c286ea834316342b9856b0c4a12d42c881a1069516462b580130d7a212400984ff09e6176225ac4b50b1b140457b454d80262a92280c0131386091455244b58ae6121c24285048913195c32f86ca88ef004c0fe81fb00790d2e0098aa5138608e450e41a1802618ac35484ff0d961a2c2d281a080270c6c00942e59cf63da20abc6050d71007622e801c82630f649cd41078d3a1c1a00fc6bf266d004e00989eb0262041c57b8241138500761ec918680270b94009801982024ce2009c10715ee11dc0fd813105ca15640ab86ef0dc2007c00c8013003a4d0407d8103063204041a5827704b61d2c940955102ba17e431b85670f22215c7c4846f29c911de172869102024cfa239c2a51dfd07e60fc841c88270a9c15190d4880b4eac9fb42f18c1e0bc21c6c42f065f11649be428f8ed2246a098c2e50ab2041c57b8489090a040c18c8101026211e4197828f149628dc51c869d12361d7c3b5933b14810cbe09884790032007c009801d06321d2c17281030dc209dc2ac810715ee3e241c641318032007c009801d06321d2c17281030dc209dc2ac8157020e2bdc0988a4b146e28e41c6869d123610e43af876b106a2902098c01f0de63e2410883dd07be0cbc098438d949628dc5268a390ed21a7448d434b820e15d2172c2e506961014243848501fa14121a5cac3071a0d2c3ce438d85ca4d0425a801328da0e32202c489090a153c3ee8476871b041c57b89eb046e1c5c50e434b820e2bdc2b08afc85cb041c57b82e50e021bbc370878106960b94243929d090a4a1426586e1003e0064009801d06321d2c13b89f514790d2e172875f0b1a0e3400986e104ee00141a58473020e2bdc00c8013096a1e7404c946d01ee1cac11485db0e8a1eba1c6ca5515761dac56842e58dc2004c172838d04ee00121c6c6ef0dc21e04172841306960e3424384850a0a1bbc370878105ca3db42808479080a50ac1518a37058203f48a34501871a1e6c202c38d14ce0b0424284870a0a0b9423c80fd227e0a8c525438d890a1bbc370878105ca) (ReplayFast.packedGroup 6 0x10661d791d8856f106415b479f876e1e7a3d7c81321191e962b8862d28811e7e19090208f3b15cc31887b480571c24015479b877a3ffa3cbc3b1064242c23c8c58710bd1e169a588f08efb15748f7476f82061b323b2c5710e011d8e354822c8e9f10947ff474d909219623a5c6250d991cbe02e868512bd1cb6190904c8e57058c2e54729931e52ba392c69d10811c1634b87048e3b1e9449c47198ae61f6238bc717038607340e790b88e2f1c5c87581c121791c5e0e581bf23210fd64ca8999119223d47fd83f508d91c4e97093da8e1f098491647018d0e47aa37cc56d0d9907160fd8813088a4c820ddc7d1165906c65eb855f178d06be0d790c3237a07148bc41af835e42ec0dd918e835f06c40d790e883f311843548f5721fe1c840fe881308721bc4422847b014a07e237ac175076e1fa422993008bb3005400685d88de719ec42d46ef8a6219342cc46e98d521052370c46701d608a2332c613091e19e42d045f78cf2123c29b45e987a6177e2118ffe8bb71f0c98c45d98d520cec073822a8b8f4acc47445a5886e1a2c1aa85a525b516be9738f570671169e3e1859a8b4b43fc0098720815b15cc366409580520a5c02a80ad2921023e04a808f004100ae01584df00aa4602009c09f0082004a2a8d2e70a8b0ffca0b44bf8d121aa422292db06aa547c865822d013e004a24bc07126f1106e2bc869b0b95105634385710d950e960c1818d064d083602289ef095a1c443c940a38ea6028c28a401380260832070c01301c10e8600988ec8707004ca1e438180264eb212ec01304b90de60098a1886ef004c517433f80262aba0cbc013032d0cee009838081db004c07642b780260ada19cc0130bd106660098198861b004c9b0426b80264d8a134c01325990966009931e849b004c8db408580265052034c0132771016600986f48043004c010403589a2486402d40338066021401a805923de1dbc03441d18b560764894406980d254cc034840f082a0e8c9bf81d1025e093483b84dd209d093612684dd18c909360978bfe83a301a4207841507464dfca794069882a230ca97947d007e103ca3683a329e6205440988470fee1fe436d88e727c501668f781d10066021401a948700b21dbc4614059881e10540348037289a01620e8c033006a521c12c84190cd2105433283010ede093403480fd2a3647bc05481d12a5d093646191ee83a3004ca26803f117d02ce2bc80638cf6447a030c03f094d00de5e283a7051500d601a8085006e205432f866512d6536a01bd487006b021401980010832106c203841506f200dc03080b303a20934031826b1e0a3c8c79884e11e261c448f3803523be0d9c77e8f271dea0b9c134426b80021064334841b080e197c32b84150cca13ac2728fdf210640fc38891e7006a477c1b38fa120fa0b9c2a8826986720b04692424da03e13ac78641d19e1213ac80040638002105420387b706d20de420780631e0a3c8c19d84d504d63c6418683a31e020ddc6a040638002105420387b706d20de427584d91fbe4174014833f23b609a4457830d0f2e3ae47de40618066204c4238085000200dc1bc8d7303a2204c6ba8817080e197c32b84150d8e15c46b4876700c21df43a7870b06d2018c12641d1810a00040e8837980020e0c1bc8fce87070004151829d1f950746203841506ce35141d081d085df22ec2f74037810a00042038657102610543328383006e135c1b382ef29b50e8640a8657102619943eb87870e2216d2177c787286e16d201bc3a106f2000440b8813074a407c8008fbd1d7222f49a6938911223e848f3903f006e0bbc15d8fe320fa30fc8a243a5882a000440a84071026203c1d28367286a000420a840706ce195c40986650b6a1e1a1d2d1e702e240521d0c0011f9e203c7ef4383810a55821bcc2a305323fc219fd01f0676420a134c415081e0e9480f900104d2421219ec33d067e367c3b38da6867f1db43b48e42867b39146d4876b1ca909ae79b80011e0a3c3420784151e120e94134c29506f1093633286570b66204c8149571203e40542718f0c83a300040e88fcf1fce0cf47c541d1a7d60cec19f8f92838f34342188cb2837b01547a441b388ee2df4613416f8b560dba097c81510261c44aab40b3aafe13a4275906c810b02cc01940579c161e2c76e40539f063802019c053211206cc02b80011fda00cc14c82a520224fbc79d403380ae3ecc808803320d6021485180532112135424b8f8700023fb437f802d01f641e2042c03320d6014c84488150cbe1994042901112d6014c0d99088810b06cc0008fed053213542ec4053806641ac0978f3b00a613440e84053825e3cec02b80851f664044029803320d6485439690a3092e03dc7c3412f806641ac044c4d923dd0216029803320d6197c33290ab010a3cec26c80891f8e17dc2e38d6e811300cc83580851e76136485580530112404409783732ad104be019906b09b200047f680290e3a1bfc09795690fd205bcaaa93d3279905be15d931b09b200047f680290e3a1bfc23f824f10261fa43f19555120e4e249e3826b0eca0cc47c6909a825f204c3f38e66811300cc8358057073213643f38d50810b014c02b81e7010a00cc081944d2a5e35aa042d0ab006641ac32f840f082a19947e385f70b8e021480883ad07063552042c03320d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f60be859f13ea276435489f70bf227b42b98aff086627ba4fbc9f50b3e276457f817d13ea1aa42b987d9141527be3ec8a03040607d4241848111d227dc4c689ee941727fc5764a038d0619f458748eb92ce24c42e5417d8b3e05f44fa85a513b227f20bec17d0b3e11f424088eb13aa1a2c908933f268228140558a170cfe25ae9d3876d132a245c29b48eb93d6167e0be847d090628442b986a90fb22a9c2cf89dd0d1623ac90888170bf2294c4b58ab30cf610c43df93e722a525ae555868b123a29ac23e81c526721114a668465156208343f287f90f161e5494b459f8ae605f450886a90fb22a9c48e8a6b090612040fa867d0b3e2acc344881715622aac35090991e2d167e2b9817d14221aa43ec8aa70cfa11f42418a03136e18c404b87bf229a264c494859f023a165c0f585ff12d5280e2b9817d14221aa43ec8aa7024e19f423e84830c2a45349f28598940324c438d859893ff1a0c23e8483229a1efc9f349f582fa286a4f5c5a513d1277e354868b0d95276e497892493b3211421c868908c243fc354847b0d92077c31281f892fb11f42408aff15b22bec50d87670b4a0e6c4f4496b83162aaa0bec17d13ea2114551896b02fa08d44f494cd15b11746241847f0fca17424b5c97d015a25ac0be88450d1215cc40b86a503ee2bc455189c125d208d44cf89e912ce111410b867915d925ae0be884513b11cbe4db8aa727422772379c6a303ee120c24086010de61cba0bec17d13b61a2c4ef896b15e1277e2b9881693b708cc4f4496b88fe182c4b8896a93b308e455149c7933e484a4b5c1f709061204351860b10b61cbe498896a8adb1a2c363417d95fe27ac4e3897d03ee2764343856d13da205c34c89db13be080c4c8811d0e5e27ec4e9847d0906120433d87bf02f927ee4e485ff13891cbe96f89ed0cba15b4398849b136a3e3439749df83ee120c24089de93b725f44e38aff13d627642b6944093b31a944ed86510d4e2a8c0fb8483090227644efc9e90d0623a442d898d133e277c3ac49d9a67e264490880ab13f626fc57185ff13b127ee23e8483090219fc4748911131a14dc9d3876714c9276e2b986a512fa07dc24184810d8e1f64337868b11d2216c4fb898d133e27ec4f7843313f20c6438389da93df27bc4ad8b0c93f72ac44e189dc93ef2b7c4f2843313dd27ae4f589f592fa02b24f9c67f0ece52ca4f7c483090219ec4748fb693db1a1c9b349eb88d621224f1c09703d5277e40185c493b303240a38ade93af2c340a389f893a72bb40a389e8938f2bfc4ce89c6939719fc56c49c7938e15cc4e549cd8d0619fc4f249cb91ce2bc24e3c1f713722bb24e1c7672ac926f60fb8b0513731a944b649af88fa120c3df867b27ce0e2a4b8c97112c926a60fb86a3090611fc240896390b6258a4bec5f90c4a18c44be899d139125b633d896c933b1a8c241847f13171f944b885c8930b2a84a6689dc92fb189457885f90d4625ac4b8d34313424ba24b7c7bf0cf6165a4b6c47d090612043df893da12a24f24b5c48308fe05a42e549639262258a4b4c435280516762ce86410b41259e240848310b52596320863f12c71f942e44961877a0f0c1db8b9492bf1a243c949598ad646cc054494f826e15aa49fc6a9032e08b248fc42308d9242633a915f266d241e0c4950903d2038c073830c822b07ec08a866c920703f414dc2b501510a5614a90eb052e47c214ac29505364332480d1e1054248d247ec441282d23ee204932291f3032c69b48bba412533412893a8906b22ec41a40139176004a2ecc8bb0bb1023e45d808e874b22ec1d245af917616ba2d2c8bb0b4915ae45d856a864f22ec19340e1917603821d0c8bb07410e0e45d8382870322ec1c0437791760dda19fc8bb067d065e45d8196867722ec19d40ed917603b23fbc8bb0fed058645d8160867322ec19c419991760662186c8bb061909ae45d826a84d322ec134425991760962126c8bb049901a645d806880b322ec02c402191760082476c213042a0ffc463c6510459230e22c92f29183433c152829921b922fe21f87da917b10f41c448bb95f21d0c52148b585560bda3f0d5010fc2139488648b39e4a48ec8fc829721e922c691d829923f122be9219227052e444244acf7907d5224621893a70eda45a2239c4731dfe0a7c8f4487b8cea46a48ba487787162634971936e90df44c4974486d9326266446b88f5273d215e1e392469073149c41bc0470b7120d618693688c7b542c31e48278d261e4a40bc62528a513e627c822c901f20940bc48098dda1e02403c00d26f120163b688b48f9b19d43e08985266115fe222857e8a8b08ac11486510a89140626f8086834b004400681a4816b14043e68beb016a326a3e6c233047230322e7c6a10b9d12de22c915a883717ec20d41bb8c4606ea03bc4b700ed1cfe34e935c8e1304ac39f407f8ac201fa1cfc4dd073d12fe1da9046838b071425f413188ba04c22c8c6850b21048e21f81228a83075c2a0405b89a2016a29fc6930f9909b6384826c844b1a9411242b788160ada051c53f01451dce3b9897c866f10a419b42bd85820af20b0c81302c11ffe22889ca87f30fcc1fc47f78e6a28023f1c43929250cce0fb83328fbb10a47ec47d7a6a627da1c1c43d07051f562289182869300041a447b988622efa3d8c7312729) (ReplayFast.packedGroup 6 0x152c36586a90d321b342fc80d30b120ae40be89670c72174c42d81f512c5216e4d489d48ba725f4069847d090611fca348437023a0afc2cc8925125e0e6c2e481f70fde28322a5c0d305721a24345854b0ba327c44e68b148a97156436685f90d16282c4b1439b8906120435088e88417120c23f85d281a70ae40be80d315921d1c52440d38736216c2a580d3041605f44508ac50ba2287a450c17d06a61cc445091ef0c12120c23f87e51442172422d892f135a28244c083cd293922862ee817d08fa238c42286f110aa228494789338c1247ba471cad30ba228d242dc54b01a60ae40be89e113e227542e8c45b1441152e06989eb0737034c15c839b02fa120c23f8a9f154e2aac4ee86090d421f942e4892f1302152c508873114ee17442238455038a2a3c55991710f8226dc340c3cd102117461cd82b9155605f45108a9e8a970ae41cd8aab0d42120c23f817d153e18244c5420b85721a84352820793e2169451240d387362a8c0be896701a6152c10582068a971a840fa848309021a0c4b1885b0c12267c4e9420b81a6259c3f286a103ea05f4241847f108a26e410594a923de18242e4893711c61d045868a311536250c37a8a8a8417082c304860b1375082e23f89711435081e4b381f502fa11fc5698a350c1225c44b140d392ce1f94350868103ea0ae487f8163126617443419343134227cc06981f9123a3cd453a40d38d06118487f847d01a6082c103862d03b22c3c56f91252336152c37849f38d5227ca4fac5710f691a060fa868112ce26e64dc817d0906120435089631266216c3048163133e43fc4e9d2e9142926e615c839b02fa2a7c555860912c524ce24184810d4224cc2e84963890611fc24086a112c5259e57882b982fa11f423f89670c3e25f415c8a3d0a2e274c87f95110bc2178c18d89b9152a297c3f380b124fe17048a149b992ce0ae42fc89f51371274e15c89670c4e17e44e98a4113ea049c5134a418572259c313861f1481291618d8a5e93a70ae44b386270c3e274c520c9c50466287a4e9c2b9147a1a044b385f908fa120c2cc892513ea274c4ff8a34944f27fc4e849f5944e28f4353868913ea156436549d3857228f434081f50906274a51ec6a7147a105456c49d38902274a51ec9670c3e2bb4513c2b912ce25f442285f9137327fc57f42b993d225f415c89b90ab2259c30f85f90d4e1a2c2d293410d96285c56f884503ee1a944b68aea857326e42ac897d12ce187c2fc86a702fa27a434585dd28d2484436580ab023a211415c8ac50aba2c3215cc47d0906120433c8599125624a448b89930a6e289c3b382b8944f2c749d38a64937305f452089b91489122e298848b0b3126e64be817d0a2e10dc4b3861f144e16942fc847d14961b144229035147a2c3458e89b91461292e4be85dd0d161a9c08086ca948305f45258a4d14822ae2526d34112f9292e0be8a4593c21d044fc4a43a6822baa4fac67912fa259c2fc847d0906120437880070ebe1edc4fa496f88fa120c4b7493b88fa120c240867f127527ce51f8afe935f2b7c1a989be92cf1a9c0be89af12ce1a2c363897d147e47bc4f98a418e822b9a4f9c5dd015616942ac847d0906120457f867f0a62244451e89f3146128ce3a091ee92fb0e6c551496787362a8c4be817d0c3a47dc4738845161a2c744fc896713fd273630989fe92fb1a9c4d789cd0736282c55189af0d4e05f423e848309022b64560855d146614bc48888e90d4a25f451fc689108a1b22519c75f0ece1bc457f493b8ece24ea505c1f513d1273633786c90736273442289dd0d022a824e6c9cd13fa1a0457549af8d4e4b92475c48308fe23aa1cdca0b147e26bc344839b13d208fc4e08a33296926be5058a41135e2bfa520c46b1092282c51f890f15d928fe2278a2115e10e6e1cd8a3d8e82282a1cdca0b073626bc40c844f144211ac4248b0d121e2c4a1cdc39b299a2c721cdc39b15cd26be30989ae9473038c13586fa946f0c3401084a10b6928ce1cd857115b128bea2d93790db600342544a27910e1704a6c4a218c12276250ed3a714b50dc62f7873306e10e6e1cd8afa943311f4241917514271f149f34a0b82fa2b024b3c613159d174e4b385d294071f041e3867f248d27ce0fb89d38d4a23a24e3c4a526a61c44418477da25e16621cdc39b03ee1a944f98aff0efa1a0433c8239138e274ca63477d873607dc35289f315fe11f4241848111d224443be853101564ce44e3477d82fa1df24f9c483090227ca4fac52f0916165a1cdc39b13d227d499c80ab143607142338465242229b45498a5b05561e2c3b584232782151c46249f593ea2bfa15cc17d15a6157423e84810a5e14c43b580ab057229a24fac17d08fa12043b3867f084e256c4ca891713ea14ba1cdca1b047e1a040fa839b0d121aa44e092fb1526280c578950701f652d2501c4830902280a1cdc17d15820e6c57f4a038d4242642d849f58aba2b021cdc7670735271e11a89e8873711f4240855d073505f60be846b0ae627ec578857302fa11ac4e388490d9a17e44f749c78ae627d435487d902fa11ac4fd86890f3a271c4f749fb8c4a205c4fbd4330d99274e4e989c093df113c4ecc48308fe1f9490986a11f81271e30589fa8b3f216c4e3417d93ea1aa42cf85730fb227dc0be86a115da2bc430a86b11381)) (q (ReplayFast.packedGroup 6 0x81c08e8143026e106c51a8b19161e1ad42cc8a9d124a24bc3f791b08837081c09b8143023a11f424185cb0b322494497877d028a034c20d85fd150d106e0a281370286047423f841b02c6184c2a2c6810a89172e0698b0900d7287c35a8a950fde01aa103c0d3090611fc1038b09161e287c56f869b0efa084c476844102c6297c2e59345274d081e06988a116322b945148751018202e4463820715591d46069847d0906525c1098a8708821f14531859727ca1d42463c0d308fa120405580c10172031c19d8a630dc21db45398537128a478a450caff0d36120c23f877d292e084c22088a11262172c0b188ed0bfa2822450c47d09061c6c4c785970f8a29ec9d38a4e8efb02ac0638ad914b61cae23e848112d517d623e8481073728144b58a16840f0cec103420b80ca03b4105872b15fe0e6c397847d0906531c08e85990bea2492395c72b01da01941cd872f041606ac23e8481161e26bc99c94c7015617d448885310abe275a395c0ed00ca0e6c395872f8ce219cc56f472b80ca03b41cd820b035617d44928aff08fa120ca63811d0b3208f439745f58d4607dc241848111d10e6e10586a303ee034c23e848309022c645848ae5298e19e408e877c84171a8c0fb80d308fa120c240839b260a525c2c9866f015623a410588eb122226343ef816302ea1cac3cc823d14c617d4572479988fa120452985f515411cae00e8a91274e29421cdc8190d4607dc24184810ba648fc1cd88e9124a26344b786f383562a044d7842d0636256ca7488208ba7034c58485d3150d13c6a0b83ff0d0208a42a8818709e20cea340c0e70d011ad6a8483f70d03038c01046138906287c0318a08873707dc11e861281db01940768aff073619d442d46358bfa29f2309caa70ba629da1cdc0d31632034c4918a870bfa2c241a9839a8bfb19ec50c45d388fa120c240867b0f8a24f2076c06501da174a2cec47d09061204338877c81db0d4c34a9305298e04742ce885b13b22674338845508b203b22cec0d308fa11fc5848a870f8622844b289db0b39174e069839b00ca06ac4f7872f0ce22282076ca95143e03b4538406580ca27022e8c3f708ca1a4411492e7032619742b589590a950fde073950281c3039c19c406580ca27a2035c69b090611fc8d8820b26860fdca6840658ba20a44035806513de2a8a032c43702d2058c03292db0d22081c50f406582d2019450d406f80de1ae2032c16302d2174c9a0816b28be019407085fd15bd174e21b81510082287ca0b8461118d01be3cc853080cb058c00b807100de01942e9815d06d62a522e9c1b508fa11fc87b85ab22051746035829113d208ec23f84830d36172c9a1894d1262263c48982450ba617444c285fd8ce6216a2e8d34108fe120c34d85cb268626842fe8adf142e4ce4a6380b904d6039ca8185d08bfb4ce4055951f298e111434b847f09061a6c2e58931122616fc069847d090219cc29b875f0f26507c9d2903b11d5174e23e84810ba6287c51a8a110d2219d49a091af267e285c50280ab0beb1db429b45d38d36174c5538ab30e6219d48d78a770d72294c2168559274e2084550875f0712032426083ff1a6e4b9a2e9c69b0bea174c35c45f58ce619d452145d38d6a216a2e8c5b1152116be3f286808a9709ac48644f18cba2562260c0e714710e6e4f78aac859b10dc23085ae8573111434b820d0e0a012411084ad0e1a15fa035c06b0523034c57a406b8b1216fc069847d08fe0a44035903b205e18d427b82cd1e1d01ae14885890b7e034c23f82b90c6a416403582cd1e3d0ae6148847f05720b36338847d090611fc0da81bf1402106a15cc2b920b213f478a42b989de13c478f42918ce2258a035c06b098217d2103c461118e51a20bec27f0521034e0be91ef040e259c069867d03ea17f44b1420793d2293416689670d420ae4103897d01a605f42a585d107362ae44f285fd0d1616942e98a170de626fa1cdc2cd12ce1a844be80d302fa11f4241839b03ee184c4888915125e24a4395868b0b4a51a450a811d0bfa1662395c97d01a605f4241847f13c227542fe872b21fd184e103897d08fa120429785310ece184a1cdc2cd12ce1a84103897d08fa12041cd893b122214c4309c0ab0bba27e22e8c97d08fa120457589fd0bba16940558a350a6207dc1cd89108a97259c10380d302fa152c2fe91ee8a9725f400387b70de21d7c35080d308fa120c23f84810b2e2494495892f0736245c2e581f70a5e058c87f8a16859b034c33d86790572081c4be858902fa11f457f8ad913d210e400394c5059a4a2a15cc97d01a60ae40be88450a96184c2e88ac88c27152c4be884501a605f430989e113fa17f433d885a8c27034c33e88a08a9725f42d288e30a96034c2c482b902fa2b2451286131379238e069854b0cf622822a5c97d108a0ae40be88e31629081e4be80d3057205f4103867d0cf6152c42289fd162a1694471454b81a6081c33d8aff040e034c33e89e912fa001c3db8559040e19bc36685f901a619e415c847d08fe51a408e859d124a24bca66896515c5081e2a5897d108a034c2c482b902fa24dc5648b150c2627344de8206926f034c450c5ff10b7258c1fb89d88a97156415c817d0d9a17e42a58ac910b61b2c35489a91429216e0be86cd0bf2034c344868b15a627fc4f0454b8ab2) (q (ReplayFast.packedGroup 6 0x264c4ca89971252245c48c86b90c92191c29a94731119258e30d86be92a31f0c4a6d3370fce0edc8904405880a041a047c6290042023c90349458c8e018a396c10717ad0ed61da872c9013041c2af86be85071f9ca10933684cb0a0c099857f0dbe2022131d0c91db5033606680208083098c132804092831f0c094888c927b19dc3398c7692771ddc3b88058926f1f9c72f492b8fce39f2433c867107d24563f38d54803f1a7400f44f9830204dc27c47a38ed61e8a488c63113d923b6316805c8c8b112c32248eb888244b2471d44512a11cbe4848e7480831cbc02048c78fce36c2450cc57188e0ecc60b485d854e3faa42dcc3718ae09fc60b4857859e0b5c20e48158ece1da46e548038fce1e661e191c48efb20549ce475382360082020c04112811d4602093c68e5f010442e412781ae058c9d74125824a049c727472b8b82221c7eb46f3891a165a322c4491bdd18d61e687cc8bfb360c1308e488beb1f0442b4581864a1252298d4a3051601cca2f4507803a50bc0984483a18e256a04fc465127e027c86542e5a2a64c9c99b41f98d52118421c884503f20b9451f4481893a142a148c68d064e1284a0d404180820a4424184810a0e5474298899f08ca4cdc54945318a0e14c42c0950515e11606298829109061204020951d133e4cdc2838241136654444e4453180820a4433b860510b5141e0208291046e090c5088483090254744cf8319140e041c51842c385560984161899e881f02ac78843a181624f02069c753269d0106069804115e9004e23086ab0026159a1cdc441018e086a118c197045101963558199046101064f4840f15fe0e6c02085f90d2e019429883a10b024cfca34860f0c2e4d044a78ac50572022c25cc4b90a0d0e863078531074201922e9c56b26710e6e20780410bf2174c1cd861b13a20d4c5598385110615f4398943728a208f451a439ba7420e6a2e9c5d30c3618149d089c88ba7181458a40658c3601922e5c045283d16063078aa68a631814298440f8082103c2c0459d842e538420083ff018202e410345818c0a2bc2278c6fb01921a54067813709e114c63078b0489e7200c41f440f87361a7433a84830902103c10b838507fe107c3db9505103e263447481f71435103e020860f081d11fe0a28a3b292e15ac0c7808b03d5103e1cd869d0cea01042fc84830902185c56283a1154e1ac450f81f711d2263404b933115020f7c2c043a1847a184c50f439b8082186c4e0433f8d5615f434881fb04564b9c2a88199081e54fa037c0d700d70aac46140658c1e2712020c06513d20a440358af100de01020a8c4412405010602089c10df619d434e84830902054419f81f7047a23a44c6839b083e110421b882114a61db4550439b82a20cfc33a848109061a740fb88e9131a1bec1098217018e28744b68ade867f1bec33a833f042602ac06385f4867f1bec21e847f141217f450f415183165414a8388ed08120ffc32240418d3a0474020815100920e841cd85fd0b9607dc4e08145026e0cfc50443a18d2204fc0a384f282a304741d0839b0d22220c09f815109e726dc11e89ad08fb1aac340822b09e615421d0c81901a611f42e5884b20a10e6e55389c5047a050c09b8a1f067f1a04a834041823a19d434e848309024d0402081f711d2172c4c689af274e0e6c19f89c5028a1bca19fc883067d0e6e9a08221148a0e1419fd1af136101be578806f0476010633a847d09024d0402092810156031c060839a80834d0433a847d09020cfc0558041018e0e6e05c83a107350cfe99f8a1b0d22194423085671eae038c19f863515d901be11d8af100de17f41228a1114ee1aac21e80ed07122a842989417042619540a785d28a6319d405580c70e56294a037c06f048a2a9a037c23b15e209143988a1114ee54444848a8e80d70194578806b052227a42ce8aff0a6e01ba188c0a3062101be34e847d0906120499c80ab00de07dc11d9341137e19cc4748911139e157c298406fa67202ac34e847d09024d0450b86731462157c037459d80d60a445518245138101ae14889e900ca2bc4035872f028e047434e81f70b3a2bb2397d4c715fd01ae34e847d0c2628d4a6393a1299a047450f82b9142e167481d806b0ab618a48f7461383165414a83840907fe184c4768645a5b60304329811b0d01184e0a181370d01174e340854525ce066420580a88b97120c240867b225e11f4241867b0b3114de355856708c24ce4a638013802608b2279c0b9033111fe3488675235e085405585f48417431c9d340ed8b06065409e8abe80d719cc23e848100d642cc298406b88fa120c48a892909e501964f480ed00ca034c035835327424d9410b94e108020ffc06080b9040e082c4e58aeb0ce62c62105c0ab01a611f4241848104162c645728a2914c607dc351876d11d2244429b420b8156120c240869b041607dc23f823d11d224443cc447f847a2aca20dc183031a15aa105c77d1469081e5de8681067608a2035c06501da082c10394c72a3e04dc20d85cb00d6531c08e847d090611fc2cc8925125e46c450d94c7026e547c35a87ef1525172ea638137023a547c069847d090611fc5848a290b321ad44928a99125e1a843f785c88837034c3978b090cf22b92103c0d3040e19bc31f8645247e4c142e98b18840f034c23e848308fe) (ReplayFast.packedGroup 6 0x294618c8cc08c6b1f9431a4a438b62290a527d3371ce929061558a40949b12fc5f94a4b8b623cd46164a45aa3e2912524ce9b274e36da522d427298d290e79a8cc094830984162497188620b923d1c76b1d59028e3d186ab08e2028a3d1c7a312e22d2a3d1c23d12e21e8c5d849b99372424251eccbd0eda348a518c4632805281e2118cac92e3091411d87a319e1232e07280e90041219676c93a71b9d0f2610483c9288d1e8e18c80a28e0b10dc899941d0ad5186646a9347066e5092308c69d0a6f157c29c4309885e02c4166c76b0abe23bc46593c082ff1144a4f40a3814605fc1848b87048208ec6198cc70a6e03b435595111c0e37841668deb076a3812184c17f01460c242b380d70c322f3408389a311a222d430846198482028c184817f0c3214dc639461984820c24051951102fe1ab463980ed108e0f9ca5d4309861205fc5e3461186362dd2184c17f036708ec682417f82fe028c0d9830917121aac2af869d048230d416680ed0a6e383c70487051bc50c26184817f17110c260bf823b199106ce5c78241047630e466786ab0a6e544416680ed1c3a37c470983b51bcd05fe0bf83090abe041c3c589a310ca1e8c5bb8309036646bc339869d0abe041c4d2891912e21ae2184cbd702ff028c0d98a310ace035c34e84610d5608b40ca82cd2a223d5c29b867301da15ac3408795140e4a0499f803b008e01242af81070f16194c4d189a511a2246445a86b90bf2073430c8611061243f486f90d11ce609fc0bf48ef8ce6246447794549473531c409843703f611744b489d3212128c634e823b036619cc518855f020e1e2c4d189a510ca24643d186b9291646bc9634a318476344a0d9c0a3036628c4051856701ae2f5c08389a311a222d418d8b76836728c40d98a1f163d06ce11b86ad14622d4c3c5855f020e268c43287a3063606ca51acbd717b22cc421991589463090411d8a312a2219cc6408c530abe2772518c6731802157c083869d12c528a616580ab2501289e593823716852896306887a944308dc59d4a1f846e2cc241dc69d0d7e20ea50ec76b2269286e2af8c809433116489d4a0d9a464e9c65e47d39dc64e9c6e9475b941a1452138c7d302aa09c212dc75b04b5285e5bf93a717d128563b3876b170128463b3876b197d28363ad841c941703ec2b349cf9a16158467e49ad8092273a05fc085017d0a0e22a828280570a5c015436186c226b24b4c45d12d124fe232893e90ff180443f43f588460fd20f9c1ab03e5282606b88c2940b112c2268cc693ff112c2268cce814727fc05187fd848a08f45a540a393fe1ff40518243048a54445978ba301da2e5c4848bce81471ff44ff8243048a028c59747fd93fe2814121824517121ff45984a079cee3b8c72583b51dad28164ff8243048a028c5984a019d16156c74149ff93ca27fca888bb104823a6c72d8c5f121203b471649ff93ca2ec405189fd8482317a4fcce990abe3a2a4f9c7670c950ace15882b30a2927c673193a71b5520de142883693df19cc3388bc88e3b0aac38e47fd8ce61ff24f5cb251722270c5c744ab8ed612aa4f4c3bd266e4b8407a47fd8d562f643fe833f01ce038c19c854b07fe03040cc822c8ffb03b4a8887fd174a0ec45cc47fd84162e945cc8bd116ee1f141908441018e504490640f588464f6a053c6ab0afa0cfc05380e701ea152a051c6ad0ffa028a348c2450aa3090c598420b884e082a19fc6910d560cfc06085508e0b184443d411585163e22076c6ab01da045406080b90d02066411541158d5603b408a854503321a04382471d885e07d4190871c93cb2ec423ec23b19e1053e4468cf2822b10f40a7821281471aac40993a90d2e4ce4a8f80a3022a11f23fec6ab03f6212c3fe8697088a4ce4a63951f08fa04f4a0e81150b06278605182e293bb186c00f49858f163a62382d2e7081626142a8427ba53e132c943404384f6011c021870480cb528c03249db88ba1e22032cf9b1ece0192184c30926f51df622e877c90bf199c20e482b90561dc442f46df8dbe4cb2032cf9b1e0601924ecc7332a19275e15880a8939f47f48f387928ebb1a3c49d87930eba01a2480cb9d0476336a150c005054243a414b923285430a8486c4295939e0a5448048b191620a7415191e890bb217487a829f2475275636d8c9c93a707fc9c049d18cea19cc5e749cf852a436a05fc021017e02a24e6c4eb09c243e24e5c459198527263078ea083771a3c0dd40d1887603423ebc7330a11129625287110fad27163388c7c93831a4c1c041618c1e31f2069c0d302c126fe63e860d18d526f633a867718d126ee33b867118c117b62f885ed031e0bf21b8c18b0d560dc4a2849b983fe3efa4dbc03f009207aa4d9c04902bd0b8e171857e92c326dc4b089b2936f25841e983c7172526ce5d083cd1c3d26c6a218e350f7e38ba1c2c385110526be3298c6e870b487c1c246ff864a0eb2016c6ff0059166e3df859a935b000479747a7873e1e9c93c49a9889e11646f4499d81be35ec2d9498b8f163b124c2c6550151259615982e68b07006c2c1885e85e3064417840cd831e259205fc0bf019925f63078e9492e3186c3078bd092df102c7ab808492db19c43398d0692d70f0490244938d5a124a446c60f1119259e2ad93b692cb0614010488d8abe19cc3df876727ae)))) (q (q (ReplayFast.packedGroup 6 0x1e0c5bb891d07ea109c4ad899511921d9c48e868b0f2a2e24225820b0f16422c15e43f59712109c4ad899511921d9c1fa91e286672f5c48e8333175e2dd45c3842308960aac3c5838b1746151c47883bd123d0e2e48e8b872a2211945e590cb0d422822199cbb106661dac5bb433397b224745bb84231712112c3c5838b103650fc06b90cb08ca0fd4199481b8556233c9a382c907eb02c4598438b9712112c0e2933908ca02ac199c42317124f049a388f31036247a086c33317aa04345e68baf16ea2d243b48235089a0e2c59743b98f1620021c5c703172e10f43988355179202ac1c583f507a22d82086c333021a2dfc5a98bb9084e11349d38a71133104365d883330cfe27cc086899911ea2d2c11a844d1646247c174c3d1164104361998bd505d22d2c5bb867f13e6263497185c50fbe113c345899911ea247c1d78b89021a0e865d283b916c504361d08b99021a2d8a1d0c463027a0a249cd42e985d219fc1d08bb916fe2d4c53689ff0eda192e2fa864b173a265421e88c9148e0d521d0cbb11032285433f844b084e27cc4ca8999119223d49ed83a110322854345896b16950e861d0823516610e8659f83a1163d25ae0fb8b77057b4f043dc80ab057a505c21e8b9892c71efc988433397b22f54199896b171e2d4c536933916fe04045dc8423089e258c4d38a7191ea11b41e88b6892c72ee42278689242617145f187df0fce239c5d5846312c604f41928289033a0eb24b5cbd517622d2c5bb823516624ce4344810113ba108c7ff896b17a50cce5e38a7117d22eec5c08b55142a08d421186a506662cec1fe94fd173d29c65a58a7116ee1dac5eb4a7196ee2f5c977899f268e2ec4ac391e321662cc2537d2ef0e2710841e3871294db2ee411a8b3892d7205c51942f3878209fc0be896b043e0bca4b1d4c72a3e118c1f5896294d72e943f78bd294d32ca43f78b3494cf1f9459a413d887a249c09e856b282d167e2bc859e94cb0bb44784a638fca1a8479a88dd271d297e215947e94bb17fc81b4a5b864a0dba52cc57313f5294e2c582e6897b1ddc4af44b1a85a12f425849dd87a22d8a40dcba5077a2ec22c6c7670cfe2cfc5b686a525de45644cf842d131e2dbc40d87310f7e2de21fcc78b17110e0e5a58bd321fe066c0d9c9571749054e3b48109288a1632070c7df07f101fe13180a30d3a294c03f80e1048a09047478e5918ba181c25f87d3298e38ac2bc81531d190386131807f14a61a740518245048208ec7478e9118ba33bc30393392a3e1194904826b017227e46da8b03032e1ae411486e11292035c6fb88cd116901fe5298263014606cc52e8ec313ba118430384390d3a098c0518a5914b626849a1807f0c8219c4a3d816302d608a40708e6a80ff098c52d89a512324ce405c86970c0e1a7405186ad14be1cc41c186370572039ca2f806700ea1ae42ac850300fd297e73484bf1c7929760d98a5304c62774171c6972672482413583f7063202e451c82d517c20e0c17141b384c606ca474c45911d1294e34e826301460914120823b14a63a3c97a8cef18ba3a4c52e8e590b6212fc0b587ef134238ac9a187311e163a3252ec6071d221a741358e8d13f221fc35c8e2b129223f497181071bed296e2d88e6894b33b3c73785b1097e05ac3f789a11c864d0c3988f0b1d95294e1318ec714a6098c18d831914b2041c7014a59933e263c0848dc694a7098c76249dd848231ca474c319198d1f4e2d8816b0fa5227e4d093431e1518d630386348f13028c76145d1886a1e2219cc16b0fde3c2a135c3f70ba2038c19c854b04d61004060856b032e487244dc89b113e2774474488b81e64ce2094d2b3111504960928c4702523212528c29f2465293e2af8edc94930ad451848fd81d611c41fb86e10ca219740c989590705195e06384411eaa23f410983f70cae04f4042897a84c709141314941928236624fecef70afd2776494864292c7509c820815c92033cd464a47d38fde4d42131c9fd0ce6028c34e82630fa624042af8e970c0e1ae44a492e30b62396a480ce771d4e16c43f784bf02d6268471993430e623c2c75047d384c61a744fe8673014611f41fb89f91d323a5c30386b91292252c971898f020e37e437083170326174c52442638d3a27f433980a30476098c3e989010abe0c6c4b186070d7225244a592e3125e244c08385b11bda36bc23886e10ed619440b1933f015614d43f28f9e92c7028c4fe82631202157c34e867312c6293a480ce771dba16c43f784bf02d626849a184cf1dae1cc472547d38d3a19cc05187d30abe240430386b912924b8c08385b114a1240605186730fa6157c4ee47d39cee34742d887ef097e05ac4d0890126861cc42678d1884c708ec4fe869d0ce6028c18d8a5307ee0c6438287d30abe098c30386b912924b8c0838a578e8634f2131c0a313fa0c6c11d8a5306320fdc38282630fa525069d38e1884c7157c34e86730d5a098c35c894925c6041c70547d39dba38343038d871dae15e43f28f3507aa267c4d0871b131e218c4a087d31022392c34b87b707b20c945074a5386361a743398d130abe294c30386b912924b8c08383190e863252529c55f0d3a32e43b5891b063233324eec9dd19cd27f652989fd0c0e090434d86731902157c35c894925c6041c52ac3191869294e051824118fd) (q (ReplayFast.packedGroup 6 0x90c23586ad109e082c26183770a7a15263fc87950a9216063ca87f9278a015c96b45498fca4b5c3c58c808a7b11ac0fe8a350d5654145488091029210241ff840b0c4618a455e826f06de034406184a5269103461378091018a2a2c06893490ef2152429e8fba898711942c042e98fce1f9473a420b88d61ab4105884f12860ba4051807f2192130c90493cf0486299c59c8b2f0caf1e2c2af883a89871ab4105846b109e250c17480a30c6e432403f8243152e130c8d387f9258a4b2c3c587e512550ba610594cd0d21082e174820b048601fc051846b0d5a212c34e8bd9084e2a5432b87310ff2432431b8a6b25950ba610592df0486091459d8b39084e1a7438389a711ea0ba49ed420b953a01fc1054a9d917a1a42105c44b0146090c54e873101462a6c5ec820b133e263c8fd4a9d965e2cec591838b16692a6e34d8bd2953331fc2fd8c7c952f1a745978b231672157c2554a95967245645974a93949631fa1bbd305292e030405c8376952328d40a48a35031602440f54a8fa5c61cb2546c7b7116d2a2e349877b123d2a262118c20938b19dc4e24a87909e250a542c7ef0b6223742674a838b6230724f9d1a913e528a60c3945e866b10a408e833514512a063e088111302260c497898f1fc928de3468a3694ff10a4a0982a694fb0e94504832694f710dc89c4753812207843a9433fa8962382162c4c1067d0a9e7f082c4853f0a9c869829f23c929e6916847923e5132e88284cb21f929c64e68a7094ef10049ab4a73802200340d442a785320a94870429d94e60a7415390dc939b139c4e64a7580da4e642954a73a1da0a7c91b44d5a6b213548804a71a9564422536c00f001a0baa532c00f2b050236049808d0041279e08894009087528c4f3810486730ce446e884294a74d4c5294a5d856619b2523c20f023a28fe0f681e9012e18ca134c18d030609a23ffc9a311a2268446f87fe947301cc0f74a35aa0e28ec34043778676194c328822d04561024073868106ee046a50bc67d0d421bce2ff85792426167c4cf850d0e361bcc9c943398d420ce2179c9a311a2268446f845305e528567f781e884bf10fc12f417fa5e205fa505d48901aa0c3475a4a09865604ec90e49eb8852299407a496392c63b824eec7f30759270604b862f03e1266e0808502919b23345b3496b92d6072c0db90c492d743bc0da91c092c71d0c6c248cd994e08cc60c43fd84c246220b6c2ab1186035c48d816d07f921ae09587c324361c22118c465046120f630588b681c34b8c466951701c220f21f6c3ed10d5255e00b800d270d247e21f8f7c91c31b5ca2b8554919f025c2b781048b030f6c2c045cd8e1249b42e647758eea2702261c69704d60fdc09e84c28087111434b93dd008503be04b80ee86e30dc4a8344e391a6138a45bc7e522423cd2451c8d51145229e09c81e8914723cc07a4545a5f6542434c8a08817f031c3408545030e02fa449c1430429207620d81e8903702ec13480cd011607ba3dcc44f21c5192e42784c282fb1fa41e081751f2223840be45cd885640f22e5c93511461c222bbc5770bf217322cdc3c50b1d163608080048abb022c0104121864a0482271c12b09c504e609c81490041138e3e1879689931a5c98293a109874ea4a4786ea87eb1f04216886e87071a843f294d5271d0a4e38488a3127100be0178bd6851b1a2442286ca805f0a340178bd505262f1c48e84c30b4a08742df8bd907ea256c5c4898d25c60e0a149c293178d0cce08e915685272f54146802f06360c642ae8a150f060fe43ca8bd905260ccc2ee84c90b1a02ac07f85590ae61b14402911323de138c95d455d8d4e28fc28dc62514651326473868b0bba205c2e091ef0aba4a142478b4d17161a9448d44c38d4e1a244228a0b0d950a36017831b05190fd62198b3086672d2c1fc86a525da267c4c78a3513d50a4e50a83f9259d0a36017846b17aa0a3410e90ff123a07e41258783114e4f445e3879505262f8c5bf8be9171e11641c54293942a2f4c1fc87e500060a4c2619245254a1d04449428d805e2f545e3828d06662d2c5e9851b17b10cce18c86f1000e2114128870b0f021bb43fa879517ae0fe418792d6851b264408e828d07ea1cc45ec8333131a4b8c5a592e917a50fd65ec8bd307ea2d2a146c4370bba001c42288bb0b960a3442a86cd0ae603fc8f7945b09910a364c8800729da0c642ee86f105aa211445d87e314723dfc14680fd0a8f3e245b1451b88b64ba41c5899f16fe2c8c4c789c287eb19fc22d92e90716267c5bc871b12c50fbe22d838a874315e42cd438b916e484a1c3cf070a364a4a199c67f274e4cc45b742f787a211b215ec7e71751082e18793548367112c2fa402f805e2ec2093c3bd12ae269c47a89a311a2268446f87e727b60fbc1f682f7024e0e1a017cbd7005e2f54105891d057a2e249088b31084a06cc4d388f507424f6a15ed51117a64844598842513ba3ffa151c71b0e110926909899b14b904a60fb86a30bfe15e4094420ba4220436ac38b30805f2f540868333005e2ee448e8b8f179a206450b844b179a2dfc3b6867f132a23248f1864b29b900be5d88bd5021a2474199821d084e082c5ba8b870ed20aac3c5838b1746151c46288f1131a478c3dc80f52616207401782a30492476c9c488a884172f5408683331032) (ReplayFast.packedGroup 6 0x520c50783d51519238e11d807f04c609049a08c0117e6116490987e50f161ffca414263848a08ec356838d04c633ba29dc81307b20c940fd831b0d2e25a499c94c7141e2f8429d850690cf19d433b8b3a904710d44ed47d59a32042465b453b8dca52da202ca9d175d083e107823b046e2cd2107cb4f04822ff20bfc731268201fc5bd8be5175225c45ed4039807214ec0098d11047608dc5e9817f00f631fa0bfcd11047608dc5e994cf18fd00e629d8839002600e418d851701460f7c0a2820f046e320410787d50a2e028c1ef8145086a1ab4423840508f610240bf47d58636083c11b851701460f7c0a281bb080a3202179d3370fce0bca202c2370d3e157c3ea840518451f5622b8974841f0c6c107851701460f7c0a284350d5a211c23d840902fe1f5465e874319251f5633982ab0faa02c44338d2310463462433c0b10612238c95f47d598021d0c5f5420f8636145c05181bb0d3a083c65e8cb70abe1012107c517014606ec1ef8145155a116434e8673086a25d4058842f1a32183c5458ce903221f5400e811d0fbe219c1074a8b8a2e028c3399337003e267c2ad889d23de2a2c1074aad97da3004405c45912e900e629d88390072202c11b869f155a2b2463c92ef133e26944c7891915ae31ec084831b183d2b5e0dd8c750a7a4fda564c3df02892aee18d8c20955b248c11b8aa294cf09fc60248c78c2e370a0a2ca3b028a525c05c80c10ad6033404581e8901700e429d823701464d0411d8b30852b315460e8e770aee313a01cc53b1072004c56480391a0905fe311814d14cd023e65a8ce312e2343a01ec45902fe1c9201cc92307be10d43568039108e529415f84470d5a211c3ca8ac717f249c401e806b19d60f04655406b958e2b5c3ac403d901649c201cc31b158e1a7449181bb156e1a4c01c91ef1a261a745568617007900e61ef8a3b118e15bc3148097029207bc04781910be602f428888cf0aa6153c06b803900d62aec14a8c9295af4c9c3924ad581221572569c60f1a312b2629d801315912b467e891ee959f2d541208c0295932b24051934117f12b365a9824118012b2e5fc8ac984822d2a471c2ab11c60422563c78b1a252b160848caa9587098c5da4ac1846e08f462f4abf84862fe255ec6750cee300a55dc60f196d2ade33b867117f52ad604880209567157c6824a578cea19c468d43b98ed210c41dc453b80262acc122823d0486295c68e8b4f17fa14ec491843d299e345c684888d1a3d295e5598a57047a090c3568851156a2fe252bcab314ae090c11e8bf895671ab45598cf91d4e08ec11b8bb918ce533c4288ab495672acc67a823b046e2ed4631853b124610f4a678e9d1d1e22347544ab395662ada55cccf1046e317a55bccf1046e1ab44288c5f156b1ab421e87310712028c51d949708fe03042b58629094e022c8f787e18aea1f82559ccf1046e295c62f4ab180fe2ed2557c6770ce2321a556c56119fd295ea6788bd014520e61ba8de28aef1834554437586ea004c2bb8a5710712aae2ad801e955319d408485612351295e664823714ae30d2545c11d118d299e7f792fc94af206403d48c78c5214b241cc0131bf208f4664457786ea004c2bb883919a208dc61d807b828a4a04060807b0b29229e38d812890733324a67823718691f561928191142915de1ba80130aee08f411b8dff299e30ba2bbccc319a2090c2bb46bf8d5a2a2a2bbd4cf17dd15162af84c38d7e4ba21c6c8bd130d004e009837f94ae38321bacde314d62e2445e82411869082e373900c81a3369c72193a71ca9004e105831b01a2004c7258da10f16041c15589a30a8a234471187d51a91004e10580d106360dd49a08437002601fc5cb81b115362e741818b6e86eb2e641208c42827f09ac260813f04523c84082420b81a2082c71640d18416299c06888a702c61184261853106360f7c21a847b0d620ddc356869d08b2211c1ba87e5107e26849a184cf06fe39cc22c883f13462344553437f829a1f443478ff306da525401c88390aee16ea1bac7f908b21a743ca80571082268c468885b06fe49bc9248e7503ea0dd413f8d31071a36421bfc1f508b21a7442089a311a2231c495842f05560cbc17a837f1ce9229e1ef945f01c6039c07b88a6954f3b5c6c087d51b9d216e42d8c24946b18149b840d18d5a213c261879501a21fe450dc937130a4b5a068c4c306ee07f435686ab152228d4a828a1b0bf2052420483ff081626ec55389f9063a09bc068836e926f1f9449b4aa7803e396a552ca990d7124c69af89308dab1f9436a4a979292252c971898f0b6227c64f88e5894cf082c5338a9715473204550c74318252a7e629951118fd216e42d915c952f2a5c9a0807f11d52a5e54b8bb0953b2dcc22c897517712a5e03f88bd18bd2a561e1932a8027004c05148db8ff2425a34ac1071901004e34a94690026505a037c06f0acd19a633488da94cf0904475ceb717ad195ea888e968417082c6f1820b152a090c54b88eb1c7a299c3398c490cae311a54bc243152a082c54b46578c0a1f9432b4a9789e2310a54ac20b048a2e62533c44b017e36844ba8e4a91d7184c62140bf82a21cf447581370caa02fa4bac69d0f161dac4ba420b8416090c53383771869299e5338a6b80fe2e22533c8bd048630d250dc623152114f650d8c728417))) (q (ReplayFast.packedGroup 6 0x7f49878a35029a4bf42da85b7069a127c1ac841d056a081a249c94925c6124c12185c395063092249ca971b750ade198808f002612d423395050ff21b840c384710ca21a74075837702ee1ab415b87830926170c2e886f3048631ca2e1c6370486170c60f46378c6e36aa249c7830ff2124c3918243191a1f940018a1d18f51c8e31b8e628de7396431bc9f9003d17463b685370ec239da2e1c24304be30a2249cc2b048636fa15bc84f087e247c419825126e61f243e782b729960c4a090cd230b3e1dac08092b4811f124c0908731299e01ec68a807b011d167e691855f1a19124e03d817708ff2afc678445194e652249ba80d485ef33ec1218c0284fb108c17b41778662288c21a83df02ee09f42498f68878332641728ca284fb01ec1ef8331063200e40bb8819086a1ab413e8ca90b7e211c15f87e50ff233a41e0927684fb01ec0bb827d06620c6401c869b06ea0424818898c84fb0cc418c80390d360dd421a86ad197a206442382bf0e0e1e2c3f28caf0ffe324a124c43112ed05de1ef86ad02ee533c1248847297509260bb8923299e01ec1988cbf1a1a0c64090837519d6348c228897482ef0cc428e807b07be0cc418c803904920dd423f843502ee00f2124c5bf0bf2180c9e192fd012e47ba0bbc33106320dd4155803907be01ec0bb8249180234640fa842f08b23cd439185c2849305dc198831906ea01ec13e807b0492048c17ac74319450926198831906ea0aac124859484fb0c24556424986620c6401c869b06ea1164383878b0342268c8f788d113560bd4672827f194500f635688471a460afc3c58ceb007a32aa0bbc07b1a2605dc198831900721a6c1ba82ab08b21c1c3c589a113464d0c46894d705ea058c13e836a82ef0cc418c80390af2162434d85bf06ea0f7c03d86ad0b3e3004674842f0fca290c22c801f133e268444e9343271e46c40b18177147e291c08e88ff0491167e198831906ea01ec2cf8bf30f1600f45f5459f86620c641ba80390d360f7c21a807b03ea10bc18485950eea1f9422c878b03420cbc41d91ef063e156404b8a2b02da1edc3af86f28b2b33843c5803d193d11fe198847f0a3b0c64009447f80f632d222fcea70a6e3a3a1b6cbe90e862daa0bfc17d1835051655491ee80f705fc398807b117a0db411e823b028a2dcc5d78bbb1766028c2188ac30f7e21ba0a2c36d00f605fc09086ad10961cc445e823d0f06051449b87f908be000c7508db90ed23a8a0a2c14508fe18a40f391ef0f621f8222fc78308b61a7c49b87f9107e000c4cf898f13e2133c75488151d4d05fe560807b86da1474398823b043a0cc4356807b0446117c22d93410146432431b817f03461fe43f291cd02ea2eb45b8838b1745117e22f88470ba114761988a2306da0bce19886ad063200e42df837507be10d411b821d108e0afca5284090a3a0bcc0a6859514e62852179c23718aa0bcc60a451d8a3a115c2679017143d147660e84cf82ea2a121b6c36d047a08ec34f81f7099e22f4a6394cf0e624ce408e8baf01462ecc8ff80ab1586146622d859f25d209244d285190a3a23ba267cac106db0cc41b68a22871b2f8c3a18b6486db08741ef836d01b31f447f9812301b23bea1b6d4cf046e31f4198831906ea29242df83df299e0db421f869f15161dd479a89a113464d0c468838d29ae3e440b18e77064a0dac00e952d14550e361558457046e1a7c3c588c3043e0bd4267827d0fbe1fbc098838c951708dc302833106320dd422b85bf0d3e07dc3568a8b18f2167c974899f1342269438d93431232535c35c81630c86047451f4a8b85561a7c79a878b1342230c9a1821f29ad2926198831900710db6198836d14470c64111436d846e1a7c19886ad299e0f7c18c8375007230a479a85bf0c0a1f943c589a110764d0c2b0855f23de307c04b87751356308c9c78f9102c6087c60e8a3f003a0dac5118c051e823d3a06cc0d906d919a63358668947f0f7c51f4a1f98b6042473b4a0d941a342a090c3db0241231e30788c693e7183c6a949e98c1e328a209c9e9082643d24f4c413054a47e24edc3251ee6276c09c436d837605347f987d103d20db4539949493b7080452449038dc211c432e80eb0122240c19d46ff8c1e3a32288cb4d0bf62d3a144c46305121bfa05ec2b501ca144405e80a892e315bc9dd47758db61b743ba48e399522b1464948db8cee19cc59744b1a85a138425848a78b164fd23bfc03b277914ee3d3856117ad0fc62df87f90fca09c6356863721924b2a0aac6510cb6119c0fe815504e216ec026877f06a23f4a1c6d4d718a9098e15a936a844700e441c80130445097e2af89f28447098c1118a1f04bd088e2df873121921ab431b8263071a088c423882311b50e36131825f143e16fc39890c90d5a18dc12f845704c6088c9a092090a76068c3fc838d17462dc44ba8baa871b05d49f0425f84c62d2a111c6ad04460e34398825f13a2238c11e8baf17662eec97487bf07e2267c45389a484bf088ca63811d241216fc39890c90d5a0e3434d825f03ee115c11e8b03175e2ecc97482490b3e269428c91a084bf2d1c4b68b4d167e116490993190556108c4f4899f0f6e3ffc5a293470dd615fc1d7832504bd238e5a38b4d10ee2d52131c07f04c610d430386ad11c6117419283d908f6211c34993410636) (q (ReplayFast.packedGroup 6 0x37e2014c07b0c2613c406c8013089600a474a8e0901023b540278f35133e263c432404f9d9a35e43f28605009d0206230843709f2547c2e98681145100a603d80d90026184c2788039005202042498ec30f86374476f842905561db42fe82a6892701ec014808101b2004c2fd87c31e6a22dc4cf83cb131e45d46c4408181b2184c70580d9002617ec70787e51a7a013e1e587cc805319c4225807b01b2004c309869d09e2080c10e81ab0072531ca8f93390572010c09b80b9129e1ad4340833b009e022c3fc822928be111c9878df91cb636dc49b883f048e267c4d288ab143224644388f331fd2412c35c84df00520202225c07b01b2004c30984f10926382427d923f0896530c2fa8ee689271254225867100f6036400986130d3a13ec24985f51dbd13ee235807b09e2126601c86ad0c95125603d80d90026184c34e8e0b092717ec1a540f5855610841d888a301ea1e5c47987b7268e27f206cc4710dc203ac328865d030e06042b589591126008203dc07b01b2124c12184951d2a1ac47648dd70632384422c89751dc91256249824301b201ec7608e950c0a0c646e78e0906123b5a249c0d918f90a8e1d887b881b301ec9e780d90486124c34e82a3092a183c3588ec3149e1ae44a5889d1272374224ac6b100723922151c69d0a3a0c6415184950abe0a4c6e944958256380c22c85da854717ec15144938926126401c84950cae3a2c6db89a91cb61c746fc449989f63a5a24ac01309f638c2249c0391c5a04ac2bc85fb0d3607d42498e8b1b6e226c49c44938d72252c7458db7113a24e206cc07b279e036435883190a7a31fc34e85fb0d720fc64a48205a5c6023a06cc0d92a2231fc01c8c432986317a06cc0d90072310c6298c210f0a0812179ca4b134e23d461082058852317c61a8c5307624f6a06cc07b09f612d463f85fb0d3a4f3c29e86b912924b8c102407b938a01ec06c82f307e1119e0fa8e7f1bba0aac52f43f186c60fc434e84672a12035c76b87071346234445a8dce88cf1a7423343f186c60c6400986b108c20fc497d950907ba062432884930bf207bc24a809106561a02249c4590d3a124c2bc80571082267c4c791751dbd124e095806306ee11b63838ee287e31a740fa845907e217ec02b8841133e263c8ba8e7f143237721f8c69d03ea0fc476e812b0af2018c77143f18e0e267c4c791751dbe37543ee8e7885e71ac434e83630632004c356869305e60fc4233ced70e0e268c4688aa71ce50fc6307869d03ea11641f880571082267c22fcdd1143239d21f8c57906ee1c1c2d88e7686ef04ac4cf89a5113a1c6ca8e8919126a166428686b9015612342ac854e85471ae4151894a86c70c641bf40d980f6295418c86b101b20d8a1bac7c3076e22da1b1c695133e263c1b18c871846042464443638d2a268c468899f131e004c1b1950901ae45d461588b519210d8e549899f131e45d464140d98d620c6435680d905e71a4c18c86b108c24beca8483dd0312197407d80f701e612540f7854f065618cc24e86b481b303640098c5314c2304a059c5fb016505560aa8db6857b17ec43d407b80f60c720efc321076e17320aace5b1d2e286479f40d98d3631fa047c695186901ee01c84fb12061b8407584b5017a058c0c3818106760c9c06281050ab201ec121808f1c5e358474e8e5d06420ecc810408f8d3a023c4a486b9276e3a1a047d2e31cb616c474b407b8d3a00e45528c5f1292255497188f50b86108c227846d040a228201cc07b0cee19c43398039011e01fc59787311791023e198803904460c640478731007201ec33b867501b2219c1228c6881b3023c3568a86811f00e403d88bd0662088c33886771666091418c89ba807301ec33793050ce60cc401c93cf0f96023c00980d904a5023e33793050f964f3c0dd893d0d6619cc33b831918ba094c3708163093100e6198808f002601ec33793050ce219dc33a81550072077c06c82f3157903661ef80d883bf1ab40ef4039866200e4009837500f619bc98286b30ce219dc320863f156e308c1558f35155e1f944d0878b2686537c46141558d5a11ac11e8154811f01ec18c808f0cde4c1433886770cea1ab40aa823d1376077e54389bc82ab300c5438bfa811f02f418c866f260a1ab448184710dc2061c0c08327138a2a1c0aa407b811e0ddc03f807b03be2d4c3a18b3c83bf023c1bb8331044605dc0ef88fd04e301fc2a88bb083bf1ab40bb884f011e028c03f87f903be1cc41f882bd04e1077e3568177109e023c051836312861a44558860503bd0316062856f012604121bbc08f02ee22f4348835886c71fe4138893704860914534435998be0ade1208bb0840f3aa40848ea6840b16c462941df8d3a27e435c8493152e117c754408f811e0cc400986e10302061c238865101d6240c1bb84672a0a05dc35682b7017a0c9c19d8139119e0414427835902aa077c10382431531077e35686332296467c1028aa282ab061c09c833b03021974328865b146e12840ef85bb0aaa4d241b1815486b3213c21f8a87123e20cc319854303e20d749a442b78662023c00984710cbe194432d80eb0dc2240c1bb84672a0a07f40bb86ad056e17e410382431532053497e85b50b6e0d341ac841d056a0cec505849f0aea0412103c5f90662004c238865f0ca2196c48184672a0a) (ReplayFast.packedGroup 6 0xc9c01c86ad2742192a1dec03900520c9c1418121093e19cc24a91ef146a156c35c894925c60ef467d92e91d510ef624a8673146a156c35c894925c64e84a639339023a02ac24583bd25d23a7224fce2b1d263a3c9d094c716063a3408e87c30e6e24b443483471ab9125634d869f19e9042e6698cf50f8a17ec08544498eda1e8a1deccf3091633b21d9c42904c20eca090c23d0241085e01c8da3091636720f6c147110607b4486849f01720332090c3f7047a04820a2c3bd1c51048601c8029064e048424a84b90896085c0a243438f0653ba10bd3a71326235c3b6821703da0d0c65183c70f82098453f4343a74e264c46b83431941085e9d3899911ea06140c8818f19be0f8c2b594e10f0e085c6518ce5089209f210bd3a7132e24644ca89171326235c3b687bf068613c44f491ef0c52499a0a2c44b09720c9c090802909f607b468d8029007232ac0a2850c83db051c311857d042e24340f681eb080202e404587528a1b00e42c4860f0f861e1c3a391ef0c52025c0f586d3244513ee01484b908960c9c0908039030a06440c78ceb0ad6112419094e11a361f0c1e3842319560514804827c89f3284c9d344f18ab619cc24789670c9214ba25cc23d064e0a0c0908029092a4e8499c94c7096a02ac08e91ef0916343a25ad4c72672253c04593a1057218a425c448b8ce6156c247860d0942252c35c86490c8e122a250c9130e361bba24cc90919c10d0e3e2842304c20f143a48342892b08f414180291a09051666e82611955048611e832700521a7414186ad092a051c9d0890d109a1e0c0908499131a4b8c0a2873f1a39051625085f90c5e0512250c7692582040435b92b48933042450641218242343224ac23d00520a0c24c896d0942265c48c8494894325b421184931a2912661418499064d12566898d0f0d3a2acc35c85fb1a210ece1d9906e883f1f148ba93e50b410a0e18e841f064e1a741c484030df604dc06794cd0192159446588cf092a47bc2ac82830942289475087451ac1128675687451acd107e11e8029196a0c9c0148565299a08f452b8389083e1bec08e80390942124c6878cd70f8a0f1c43644a1847a345224ad36b0aba0412249c0390212207c3ea87c519b511b6088815e88cf060c504444b8052112a22fc6770ce62fda225c03919ad0fde0148cb4864f00a419343758072183c723432795720bce11e847e850700e47178e351c6615dc6cd427f84fe334c11b8c3c84ff08f41218bf084eb335c0d3c2371885062624f85b910e60132069c3210762408203bc603155100a6069802901b201dc0c4827504fe0a0c0d38656850739b46d88def08b225d473e427f896a0c6472f42758052167406c8189048631fa0c4c07701a600a434d827504fe19dc14182f32a120fdc0c481a701c628241868021012207ac2fc862f14021ae44a492e3242637d43a38d3885e739a43028ded1b5e0c2473b4283896a0c6472d427f84ea01dc06980290b3a09fc14181a718bd0a0e6168c1d18a211644ba8e7684ff12d418c8c4c84eb01dc12180290b3a0c9c25a8c52834f54241fb818907ba038c5048ab5120d01de069802901b2167401c80770d3a069c0fa824304ea004c52f8dd10556382a13ac6e102c6061c18c8e30834f115401c81a7184a31dc61b897519150366a8380e701c60c3406c41a7804e1b84623815582c6061a06cc18b0c46278c1ba407781a600a406c85b11342218c0d381f50cee09d4009832102aa11841db860520424cac00f81630f6e517c11680e701c6196c328830d0b6e18bc03b4155802616fc1b981551bf109d606c80390dc2058c18c879f1c59069e06c80290b3a00e40d380290b3a09d400983730b7e1fe43ca853104fe30d213ac01306e60bca0d3c6e102c60c6461e8187876e0c8414140d98052167401c85b11342237c13a82430fde1b840b188f71885034e014803901b2004c0c380d3034e1cbc0148039030e034c06c8013089602060408f34889724246f641878d1a4beca8483f7031219740718a7d14120cfc010830d012241ea069c0390052036400984f101a6383c0c381a70d3a119c64641a78d56062c311857d0bde51441ba89d91fa1061e01484f10072036400980d31c1e16fc3fc86ad034e1e541bf853104fe39e2069c0d3030d0c9ea61801284eb0a9c00940d3807200a406c801309e21ab43ca832704ea116406986b100ae1c944cf89a311a2216c0fa845e81a7213c069837e84eb0c9c01c802901b21e5400984f10d5a16fc3fc837f087214fc298827504fe112c33b8e770d361e2c3f2860503424b0c3178e64889739dc3f28c1d18161e2c130922e84ff1a6c2d8899f089607d450c827f14c234ca13fc5b1133e28643f7878b249209fc696444b8896298460d444b8fde1e2c84f92490fba299a1bfc7f9109e286a193c0390052036427886ad08d6213c19380d304861602069c8130d1a07f406943278d5a11ac42785bf048615220c3c039005203641bf40d38d5654140c586230afa17bca288fcd07fe1ccc06940d98d1a11c43708903017a036432e818703020cec0ec83270942238402641a78072069c34e846d134e23d49ed83b10486316a1bac57d06e10a9e21082a281b311c437080bd0cb6061c0c08a3681031ca44cf407b80f645d44c692e30b623cd46f5407b9c0e0dd4738404f88b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf740c8845d057e100418c83a3006e022c8d581e8821700e4014807b025604a413a81df046e1ab442380390f0e06840d3810b0c524b220efc319010d069e3e081a19912254462d415399ba336c3088cd4825704ac043807b0072054c9a094c72672047405584b50342069c0ef81ed1d7a1d1c6c641ed891647ba0efc6730d3e1dac2af87430d72252c489871b0a6a19342d38d80834f4d040d38d7d0e8e3ac20d3d3410e86519c0b99341063234ea0d0d3410d3e116c0d08e511c86122c71d41a1834225d40d341a1a68238fc71b86710342069e18c883882a704ac0a981a7046e01ec0438c870f86253473b83dd032203bc0e3cc1b0e8e31c20d3c07b0256054c11b81ed046e021c33881a707ba064418c80ef02e61d0461841a78f86253411b8c5282a704ac01c81a68257021c03d8029007204a49a094c72672335c08e80ab096a04ac0e3848b02a6340a0e3cd1902a71a740a9412b99fa1d1c64f41298052021c03d8129156e0f740c8831901de04ac31d81738d3a06848f7412b992a1d1c6624129807200a466b8d0f12a2338a068cd8d0f820984914407b838e1a7c068812b00f619cc043831903be04a429c817307ea3b920b9d3a7132a23244c6876d03ee10a40b985791c2e116c1559517066a107c29293c08253077c3568087025204ac0e384371dde3bac26783ab1ced077e3568087025204ac18c81c70d3e10dc03d86730ed6157c29b86b91296263c42382bf123638544a084cf1be5071e068812b025201ec0438029040619cc23581ab0d3a0c640b693a70a6e263468e8a2d1a32333c9718579048e116441f872509f222a43f587ed0f1a12443a8412d8a6e1d0c6a740d1807200a403d8129025a021c18c883908ae03444ba8e5081a31a7c0fb80390a2e0cf4339845712ea39540688e53086214e44ca8579070e23249e04173a74e26345e084f882db145c2cf8d2306063342096ccd90d36337429b8cda825301ec01480390256010ca6393390d3a0474055812902da05cc0968d91020209845278004825b531c08e8673025a3b5a0b9c6730ed6157c3a186b911de252c4d289130e3614d432692e90b4e362a0b6c1f70ce605b472985191ca105b63b5855f0e8623bc4d292e91a9904a699c80ab298e047434e86730252054c68e8d190f861cdc4968869068e32a20a9c6730ed6157c3a186b91296244c38d85350c9a169c651412b810e01ec01c812b046e071c0b9823702a6321c3e18319183605b461c41c7846e312462381538d3e19cc2a2412b80f600a401c8129025634743a18ca4825700a414180290256193c2e58c0082571a6c339855f0e861ae44a5889d12722faa094ccdb0e86325a070c4991a1901ee04380e1268204a401c86ad0f0604ac03d8e411d923b3c76888150f8a1e1ca4c407b810e4d0401c815300f63b2c76688811af101ee04386ad086e4d044238319057e01ea0a9c69f268248fc7218e451c7e0424554898d132638dc4978929012e0e847c8811d1c424a041ee881c825704a404380e126821e0c91f820308d600a40d5803919aa071c6858d071a1a34243e28579092602cc3b4869b13260474123887b12524a0445589cf0b2e02ac438809702a614043c391148253021c07094c7023a4d04014812902563b0c9a081df1d961d0c6bc41df8ce204b639b9303124904ae9a0896d1a0e34243e188e9263104a601c8087268238f2070c03901c200a413a8129046e31f463f8029010e038401c827502520c6409641298252346c68c8881194504a6094812b1a3e34744408ca482571f0c09580b30e1224b44348347195504a66008c0311022faa070c0e1046e038409480870632077c64381ed8e8630520efc12d02e7322c3a18c16825b116c3e186710d3e15e497487e52632267c4d089a3134a04b438d934310c6234448c859729ae172440893f7043e05cc36883cb116a301a070c129010e00a455b81ed03be0f7422e831901c20a0e17a8d1881c307d4214812b0f860a0c68e8ca5199a0d1c15584590f16038446942838f8604ac3848925125a4b8c43483471201077e0148d0f010e00a43e1869d03be253467341df83be15e4670869306ee0c6452141ed97fa2fec3e1831917d62fbc0b6c3cb116d04a6014803904e904863c5816c82171a7c0fb829508a6042c6438aa918d9042e190842922ea1f144c689932a2e235c15583b3180d03068d581ef022206a2043c1211b6e04841418327005200e4356838510320ef43b68087018207b43c389b1068503068f7810b018249ca085d3a7132a245c4cb89190eda13c42ad853911de1a7c05594e119e5021e1de838502420c9c0148039093e042c98780868217025c25c4087807200a41938121070a206433a83bd274e26344c98929092a127c29c8097098a2654464820303561e1c4d880871d2a4e9c4c98929132e04a474b4087892a1db4218867519a6091c67a8cf3021622ac2bc852510e2171c1fd8f2d05960984043449f892a47bc51a9306877b0a0c0908e8a870b04841de8e9a8183051c48680c107090ef624f83bd02420a0c19393a1298e4ce425a811d015647bc2458e94893f0ef40908283064e3a4c25a91ef0e8e35721dec49f077912e60a3890d0c5e27040f5841b07c5127e01c83270506048424f86ad09723aa43c1885108921814960862f0f0e26c496944b98506) (ReplayFast.packedGroup 6 0x111c4e59505011e11646fe408f8c0a1a6c2df867713f21ae44a492e3011d036600f86ad109e0df4085807b0486007c356884f06fa27e434e8795040619dc6fc89850e4a269448c93f70d7204a406c922b0cae0dfa094c07b04863a5206cc07b0406036423f410b80f6090c302869b0cee27e436a40ef867614aa063c1a10f2502fe3f28914811f37e479a8e96810f1efc332407b803e0c6c00f86ad0216021c90480c70b2611041099365023a023c716807b0d3e02fc7508ead1d2245d43e280b3132e3a9c48c89671d1218a4428878713924b2205fc69f003e4824063859326ca1cf43378441042638b408e80bf0abe3a6c8128997123225f435c40bf8d3e1ab47498e8d0f8a02cc1658e8f1d0218a442887870dfe4b2203dc10b00f6007c043920926ca11040478cfb19de053c67c408f810e007c0638441042604749b28593241201ec08586ad047a023c05f8d231a32342c3e28ad310a21e1c160812b0a4a454205fc01f2412164c18b93650882023c11e873d0cde02fc07781b31a2903be665888d19a102fe6868a050be9023e11e8cd6810f317c179807b80f6007c05f8c5e80f7007c05f8c81003e0c5c05f810b00f6023c04387ba811f007c05f831700ee04a4047407b803e0c5c05f810b0a7a01ec0ab83f101de036463f40ef803e02fc34e86730d7201dc1988a99137e54440c583e301dd055e339869d02ae007c05f831707e10b2e2b08a248217007c96f8c5f003e4b7c1798517003e4b7c08542c18cf6107a15fc5ff06950a561ed89da852309e4566425f8cfe097a141c42b10d509fe2e08a5284eb520c4664253878e27aa111c6a10fa504860068120842f19f47b842058d42535a0ffc00110ad06c60d8802e83db27bc01741e980fe236a0efc9d1005d069e198822280ff06ac03f41a1902620aa0b9c4430eb904b60ff858282430044148410b80f6007c03b8317085a19d43e0881f010f08144c6407b80f6090c745824302163a6a03dc01f00f6021c0908c5d18f20c5c61981070253007c18b871318650486641810ba846007a043c07704fd01ee00f833100ee094c35f8c69047a0bda03bc317002500a62af8152803f007c0148077046e32d203bc01f010e01ec1a98c2080d7061c60e401f810e007c03d823706a62a8a01ec69b00ed007e00f8029025a348c225808700f60d4c60081df199e11643e0806a803f077c00f812d089610a4043802900721ab434e8847007a11d409488e302da325201ecf6b0a3e048423a885c803f04b4225808700521ab418c869d108e0afc00f86b70342220401e8cd0803f00a4043807b06a61a7455e84290072007c0b980970c5e15bc0908cbb02150686655828f192904866558c950ed204820b9c69d23de05cc5548cd0825b112c043807b06a600a401c84390d1e077c0968c01199e07d434e82ab14be33a41ee93f3195209841e5863b012e18bc0f791f10322181468e412d83be01ec34780870872112c014803927e604b430b91ef02c21d0c64a880b193d04b61a98a330c5e058422f801f07ba04b45f58c950612327a096c261079647c200fc12d003e157c2ca8cc682c3025c317849b0ade142a096c743193101ee03d8dcf00f6374c0d08087268204b40d3843700f61ab430787c3129a211c15f8db3111a36b2096c1a70342021c9a081610ce201eca639339023a02ac0968dcd08b61f0c24593191b8a12d46ed412d810e01ec0d081e90bf204b446341e982c2116c0d08087267202aca63811d034e4d04338807b0f864c6418c81e9096a37420f4c67102e647bc2458d96834f06840439341086e058434f807b0072369c6cf855f111a4fdc6d48949298e4ce4971811d0156085c97484b51b49068603d8161034208dc03d87431809068611b8c2882db4c9c083416180f60fda0a9c69f0c0a130a095c94510f504a613083cb23f1042e130922682131b4c7b581f081a329cc0f4407b80f617e4043803902124d04095812d0f0e1e0c53d810b0c1e3bac72894e901a1042e0848039010e042c53d83af268201ec2fc812b025a1e0c3c3860f025211e40a98d8f0ed253e20a9c261110229e43b58ecc82531d0c6a5410b810e04249a0803900f617e4095812d0f061e1c04b81ef0216183c7758e5129d21f04302926b1dca0edc0c88e76821704a403d85f9010e04ac04b81ef02c6042421b8319007204b49a086ad108e1a7408582bf14f651740c388b313e504b69a084c908f2531c09b93390ad60ae404b81ef00ea266a095c07b0c2e47ba085c039067a38fc41c855f12350426084823702c201ea084c10b021201ec04380290252185c6808097085217e409580ef03d60ebc1ee811d19ca27a4190933704c20d02095c1630322061c67241298c1e01ea085c07b021608dc54c410b80f600a49e1410986ea01ea070c431274e454c71f407b825601ec043802900721ab40859341086e0c6491f8783108e0afc53d80e10d3e04a4096810904c2489c31480da821304244848d56825b10a43568847025a025c31492c10be6489c45782c11afe36541668d3e825b036c6bf8d59155635d2094c6ad108e1e0c01c833d258218a48f7812908622aa472882e51c4d04a672a812d1c890386356884702a6038409484290eda1c3c1e04109821214dc4c690311a7504a6686869d02d9042e095807b010e00e435688470216)) (q (ReplayFast.packedGroup 6 0x3ac43f84bf007a09ac4b881ec807b00e400f80531d4236e40ae803d018a3a12027c1b1032e06cc00f81a700a637e401487950d5a2064426838907fe1bec0648013085a19d422c89850e4a267c4c788210ebe029c2ac804f29d634dc0e8822c814f004c22c8029130a1c944cf898f22ea269448c87950d5a2064426869d25be19d495b86b902aa029c30381e8836711f40e44177803e27920aacdb91d420a3c6fd406b8b5e26044c192e311aa4e5c41f4053842a08a418c805302ee004c0d9806b1cee0554645406b80a605dc0d98795002601ac6168c3702ab055402f406b820e267c3c5831b00d6315c3fc93c5184a427c50c406b820e268c468856700be035c0b188b500d506ce0098043097e314a0bbc053003e069c0148291036608c4107817704762fcc11d861b129a1edc3e1874115a22fea118c01f034e06cc598823b1499014e118951118fe2a84029423182ee08ec5fc4229842a007c1ac42158362055c74d4213804e2e6a034c0690659081e40989b883db395c730803d1b5507a61038dba83bf2d2c0138bd2827f0b1409f41c98362065a0d9ca27048208ec5f841b1a68200a20cfc7e5278905b6a2586d30429017e230805e82a3533490484c8821705b45108ace81eb25fc120824518cd036603d8b3f04c22cf2038d379061601c411440d3970a2e5489d8b72817b060c40640b38ef62f0a029c04304823202021c01f0086004c5cc83170071010e06c804300521bec08e80b3003e014c5e8801f0b7e010c014934101b21bec08e80b30dc2058c06984710cba02f43568819109a4b7c064833104d6152c4b8810b033e01cc01e83e110ba2d7a029c0d9008600a437d811d01660e241ff92df268216fc00f815101ea15642b7822902c6034c0298b7904d6042a029c675007a014c12440d397ba09ac0694043803e15440cb81770632036400f804317110366014801f01b2530c0bb842b032e181400f8bd9087200a400f83191d6e2da41e58b8f1e6a22dc4cf87b7268e08644138b7f0ebe29020cbc01f176105de00f8b308257007c356898702562fc209fc38907fe1bec064813e82db08ec5674157a99a00a20a9c1a700f608dc593415180520e2420183ff0df6047406485bf003e036405980f526d608a4082819f0076065a07ac4c117a10366a668bd881472eec11e8b54811f2cfc11e8b728087116480e402981b2023c021869f003e028c03f80290f122f945f183190ece157c48d8b8c8053036400f807f03be023c0218319034e03d40a8802917390546021801f01b201fc0ef83f506d904ae0d3831502ed03d60ef8b9707ea2f3a06cc08f0632007c051807f071a007c0d3804300fe03649049339015603d45c38b9716c22dd479a8429058503d600f80430ce601fc0d8815281b308dc03f827903d200a4597408f808608f400f807f1761010e03f801f01ea11ac18d8319007201ec0478203048e22a49a680d916922d045a98b3f167a157c1558261008622445aa40d9803e01fc051831b007203640ef81b106322e240958bcd13162dd41248bce8257007c03f831b063206c4051803901b22e2454d812b02da097c21682a28257007c03f80a3063600e406c81b1153629ec18c858922661c14055810101e603f45c481b3000a517c24681c900ea14ea06cc1b108c210dc0fd83190636204c99c94c705c6222c080826528be10745228be105aa1fec2bf83e70b5a496a047c0f506320c6c00f807f0362028c0478b8701b22f2a047c01f00fe06c40f480a314d6023c06c880b16f503d607a8317007204ac00f80a300fe1ab40f684710dc2055c34c8a45173201fc0d880a302a201fc0d880a317a22f4c2fd823083db03d418b8039025601fc00f8b49168e2d4c59f8b3d168619cc3b58421089e157c1e28261244a2d54021d339008616320abc31704d61b841f081a50362058c1398b990216055ca24826123f2001408093391099055e5b28b5d054e2d6a0a8c2bd179503d600f807f00f604ac05182f303da03d45a4851116821a7416540f5803e028c03f815101ea055c5e58bc9179e1a6c2fd81b110f5055e00f81570842028c03f821304e21adc3578bdf05474ed41668be284e3007c12fc07f01462a6c0d8823185822f62109cb8b171a2e3c5c885fb0d36097a07ac01f02a2055c03f81ed01464ce4a63951f111602ac05c811d046203d454d81b117120a8c35c821304e22f8a151ca8f1291054600f80a300fe0544904811d05460b92179c12b235e0c72172cbb517ca2f6c227859b16c90b360518bdf085a01fc15e85fb17ba45645c542cb90122d4a15ec07f17920af45e742c190f614e45bc42a397b202cc5e8427189562dea07acb87175e2e8c07a8b748427028c03f86ad090a17ec21082a3174d034e5f18bb901a639da0d9c16d085a201436c8b7e82db2e041818be881b307a406c408f80fe06c4051890b011d055e03f84051709053e5da8243166904ae00f827082172dec5b980d316e10366302808f88b2028c03f8a9b0d722524971830f107d01ee0d380131685013e95b86b72589007e00f8317003e0c6c0274077930a37e2027c04f046e01ea027c04f003e01dc03d820308fd013e047844f009d023e04780d9021504a60b6931c82171a7403d8e9b263a26349718df9130a210206cc24300f5023e00f86ad109e0df403d824301b2) (q (ReplayFast.packedGroup 6 0x247470440ed923a03b47048207825a247413a412d8d521c62085c5730c7103b6083891d171203b4138891d04f103b608582232a221624083891d01da04b46f68e0f076a378a096c0ed0d161aa440994cd2122081c99c89e10259088e48e8e0a821709c443b82710446041c48e8b89123a08740858e0f299a09e611f8c34844709c40838517002618042bc891d04460a446f68465047e09e2148c91d1c1d0a3e34486390f6909e60e28c3484bf0f0c12f42738af2088a138c91d1bf1041e48e86a9020e244413a4107820e08740854107a2e224746f6891d04e209cc6fc81071c16189c3098a91186a378c1d88321202609e2083c91d04e209cc6fc9171020e267c4c787bb04f3383c344879d04eb1d047004273a1fe1ac40fc823102c6382c7078383186909c63a08271123a3802138c91d0d5215cc3ec8e0884cb1a843f2860b15010986350889f26a9097e3f384550f7e2a5447283ed1301092e0b48205a5d2237410242499e3628e4a654247852a449a122c6ed17c21df2121cc1f0ed231ea120ca1119661da4686423d947a342a11dcc29143a31e211bd10b036a4722118c5a501d508a61ae83ea842f076c3a942158b0a4c22109c81328ca3fcc4b9420f887e20cc3db820f04263a62017c679124a53c410b802e842717e40fc8213002652a43188ed71a263b1475d8edd1cee19e4247857912623e42109c1f90356344c76e87e502d208cc4118c811cee068c3fc8f7f0f31083e353861d0d9500be633811d024d004e009802e806b004c01a41ed80263bc20f4c0130495077e0098d2083a3004c75541c980262f9a0d9c0131b2506c60098562834f004c77041978026386a0c3c013191d05de0098ee882bb53840a384670c5a02e420d8ad503d5055e0a687d10b6d055631881ee82a7319c0a7c2391801051674d8239047e300a099c6250d4e27b2095c631288104a64978204824f1a2c493410b9c06247468241079e2e16c46f640f5aa420ccc38040e1846a344a06cc68713e9034e009896301b203848b8891d01ea0f1c3ca80d281eb191409540e181ea036600989630087530c021406f8ae618c44fb879c808703648b8804301c201bc344810a80df01bc42486e881c3010c06c80e10d0a1e7408340e1a2e2108c3cd8e2680df113c211806f202e038206cd4c3188608d466b40a789ba47ba021c0a7008604a4009844f298604cc7768ddd01b245c448e8e7f024e386206ccd1f14de0362099d4c3089e31fc34185f48253004c4b180a70086113c0998c47046a33648b8891d025104ce42481331c9a113c909899f131e21dc4e19565046a1d7c0a286e90cb238fa0a2ccd5195a15c447c84148267113c909899f131e312c213887712b631143d28c408087010c075c01312c5010e0538043109239546248e5310ee394432c81328087029c021844f1bbe376c80e8c2881b30c5c70c40439092010c76e83c7089e1f9435082bf01d618b4a20857323de1824a3a87c10e8e3652021d171062e19643fc80430f0e1f9435092d9057e1f0477540a7814e03640a24129825238920a2c01312c61a24085814519b208d462341458026258c344810b188610942de8235192d04ce11a8cda82171e74085412b9c4a394c094c1271bc9042e72581078e8238e206cc0d9298603d6688823518fd03ae68c8235190d010e2108e7d1916385c772804309c50366009831712c61e548b883c72986034e02b80d3089e39d40938e0a81a71fe449583e324dd029e0538da0818b126c4da88250b65029ea618dd081471dac677408f94e227342749458810302046c787c11a9502063df87c31a9d01fe3a093d880f718c437c406f828a3ffa031c4b11f12356a02fc321076e0d1437a4053884e1ee2027d4e90ed21d9c6e44043876e0bb201ec6a1057d00e63b487671b6900a62bc85ff00c5009e3c58ee2803f04cca3b40138026090c122801f1662009c014801f0026091411e88bd007201ec1098b428073009c00f8013048a08f40ef8029007a00e4013801f002609145c48bd3058a54445e890d7174900f600f87fd002500e60ab801f002609145ec40278052007c0098245047a11ac356804316a6261c45e815725be113c5a180a312f2023a009c013063200e2009c053007a007c0098241004e013c02f4027803e004c120820302a6009c5c2812901e9014e00f8013040608dc565403d803e004c120820302a6009c11b804301022d0201cc013003e0ada013c013003e09041018039007a009c0218319029d00f610186ad0632261a01cc013003e090401c803d00a6017e18d824100de017c5d5406f8482010c1fc806f00bf0904021820302a607d499b8187133e058c02f8b8d14322dea037c69d17062dc40378ba880a7010c027d51117a500f60098241003e00e402181a70052080c0fa86ad17762e14427814f08b21cb41be9511133e034c5d040398482080c0a9842b005208dc0fa86ad130e042c5a0829108721a4c22c869d020e267c9a3803908ee0aac1978a190e820c7ca4691ef08ba15bc334827501b20f2c30c840f1f4500e635682030636261a009c053003e00e401e83190cea2cc411d804f002604aa027c04f166218d44848a9e809f2cc411d8aca807b317c01cc1b1009e05dc0138e97032e01fc96f80391c5a014c0cb807f25be03240bb804f08e2197437d86e10222) (ReplayFast.packedGroup 6 0xc6c075812d0ae61c640f881eb11ce041433080ef015e0ac424383950f5e5102026c047062e003c00680c301d61a142b981208017011c18b831b01ba020c00680c301d607c40f5807f0016204c221879502d60134251806900b20a2c1f181bb0ff23fcc9bc83290e7224ea02cc39903220e749bc873900b101a6221877112c90166034805882d74bdc06f82cf07c616d41c7839510bd04863da82ea80ff15c4090400b808e07c406e808300164bdc0b5400b86360374041800d01d6011c0f881eb0e9a47bc061839b001629cc1ed80d300fd002e353857d03220f8c019843b02320b9c3af89d529924ddc00584eb09b2416a0b5c0df106e16d43d691368233105c52e40dd8d0a03aa041c0eb008e07c4041865b0b6e16d438884a90ae2032c38080dd0d99020e9728083008e23b408092e503d6198c333857d0616046421d816a8233011c0f5811911da040407d866313ae00840c681f106360f8a0b5c03303e24bdc0b582e7262a4e8c04e416ba3fa027625891ee808f03ac0238689029e040ca5a809704b202720a7c103040e1ed209fd2a7094e4be4413409d8636019e09891ef013a08d4033413180fe47ba023c0eb01ee03f4081809704b2024418d88490d9a189c0f381e303ba18b409384a7027a275c098843b008d04c63c38131025104f632a89888263034c4d84129a572029c94c41278d0e105469b865d255d042e32a93fe810f26bca5a40678e8200a2023c09101162b5412e821480870c6c01440378c3a03aa014cc670052322a017c23518410076075861d003a00bc11c8233006e208c73b81670086061c64586a711ce0a340334043805e3b743988233003a08e40178037104639dc0b380430d2e1a2c0f6804702ed010e9c680ea806f319c0e88ea70d164e3200ec02f047208cc762801d18ce07447538731087a1a2c09383551d4204f408e80ab0cf200dc30a8101102e3a242478043133e244c38d84a10cca190c3db85f70ebe257a021c6a508b620fc97687df0fce39dc0ce828900ed00de11c81d10466319c9088dbd0d163a6c22493a7132626544948917006e15642b98533091e3a2201bc1d1102e021c744401d88f208cc10e81ab005e03ac422801d1cee059c30e803711ce010c40186df1f8a3b141e191bd2386042c9088faf0f0612b48df85232375042e64387bf1921010e30e88e7108a0f0c0218067990e3244023c61504bd010e353868b0ada04f440b85e100ce47bc3d88620806f06ac49581a30ff21e6200ec43507b20c9418c831b003a322c0fd8731132217740218507048a1fd200ec31b0f0610d419283d90c3a1a9c4738043003a04c41b585e30f5615b49de8c1b0476011c01d88c0803b239c353831b063210d419283d908ba2d4401b801d002a255c0fd868b0ada205c2ea803312d2096c33640438db64fe2017c23904663b1401780eb00862114125810b0252116c1c58aba82531cc490883ef1bb1042e77587311921010e0b48c670e620814750402f82d208e41198ec5027e3b5c02180eb02163ab463386eb0f6e04a4017410b81d604fc76b8823063239dc8fb810b0d16083c771413f8e623202021c2391d3208cc41183191cee042c02181b302fa065a085c17f1871010e4c8811d08a60d5a01ac03d1a3900a601e80350086072408580130ae2533409f802916a5010e021803d190216746894043806a00f42df846b043a00a40d38689274218b40218123029a055c7f987d10cb616e4476805f25ca54ec8fe8a7303d5042e01a8b3880bf15cc3188180807b00f464084250b7a361a027d4cd109100f676b80eb040600d4029803d1c9500a67718c81034e1a8c226846b00a6392c1e3810b005205743168e77288205d43f4857312662a02014d21108d6109c72583c7005211342c7844d009e1c0a014ce4b0f8215c41c485650df6510420083ff0f0e04740f1863103ca0764014805f21e23af49308e7709a60e9c39392568217014c725846b002615c437d9441023a00a45ee85ab29d61d7c3814053a9a622f40094035806a014c11c81de80a700d40a7921107a608e42ef8cbc806b03ac029803508ca0714640403581d6014c1268e77190205ac1dd81ab2422182c01a8dd908461ee201ac7e9088a547c2df87f908d61cc4a0e83e50d0249a48e2916f10aa1b147d49263006a4962029c0eb123a09340298eeb1c3a32448d7826b0e62377c1188e7680a711ac42483d301d606ac08580531ced042e2df8c810ad2277c135810a849b18043f2826104e6058c73b84650ec603aa118c2531c95088e1e68264840f022c04881dd03c603f407b824c83f3132c26c84e524f906567f781f083031b34a1986c6820f541c1b8865301f61ed2046ca3303020c6c48e8795025a15cc39080e304e208c487f80ed0d62065440b86250e9602343438013020e18543c5910f03964cd20c0c31b025a43fc0b18271046203b40838a6303f102b62b9872101c643fc0c0833b15aa18c428580ad009211e429641f99dbe374463f84b71b05041e6c08dcf1db212dc63e40ed840e041c111801301da09d4118891d1c1230d40fc861504f1088e11180d90bf203b413a8231020e24745c48c3503f209e68a687bf1c16264ca888863152a37b213ac0ed052209c639086a901f60a320fcc0ed0462247461a822301da16fc0fc90ff02c624741c18e0e8447)))) (q (q (ReplayFast.packedGroup 6 0x25cc41786c308e6012c6b2807700b1012e11f8c12808f00b400086a900de48440058317063601fc02582dd01fa030c07980bb013e432c11580c728ba1024021819929020da40238f8900bd012e03f802d00021aa4037921100160c6c02580f70176031c03486c30d12037c0a6822d0086251c06c40df82f22164453804901b30f248cb81bf21e901a606386a903fa1b2c424881300d2145433680d905a61c349a9880f095a189445380110092161c1e487b30a9a089c3d740d98886204c35481fd029a257c11685d712e5031e35481fd0d0a16a42d186cb1092110c06340bb8d520602025c6a9020a012c115407f8d520c6c007801b0176038c03f8105009751340c040438b56279a016c3170f2a032c35480d902ee0414374800100de4844005831b02fe2124113844304321dec17385a90822279c025828f031654cc0cd806507d2010c10481f3231e46348c9918b005a45fa025d21100021aa4374817f0016036418d8849043216a44f380cb0ef6110c173841102ee0414071806f062e189424e893f10860fa4021816f00be011a000c6a903fa0c5c18d800105b20b6c16782d70e2a012c06f86cf02ea25ec3da86cb108605dc08280e301ce1a041bc82270f2a0504a7d858b09de1dcc42487f90e720e02037c00b0636004c06586870ae201bc00082db059e0b5c44787651786154c69b804b01be198c335813d023205dc08280e70d0209741bc822702360d940a941198016004c343857102d601bc16d8bc3009605d40658553027a0c6c08c822902a505d6473881729f5046618d83170016484400985710d0e032c03782db0aa604f45b18bc30eca143c33580df0bf2223c5e98795109208641c08ff30f6e51f41a88639020a07fc2779579088e1ce414e87df02ea061c0fa811907a2285c5d9418796560f440c341198f422944874406f8016004c2b881190d0e032c2a7813d016601ba08cc00b002615c406583170636046435480d902ee041407180e7032e127449f828b07d2151a0cbc00b002604645b1818b8ae2032c35480d902ee0414374817f044e002c18b831b109208642d48639033601940b7417f81960c6c11688490ef605320bbc0f7289a08aa0bac02916a608d45dc411980162d8c005801302ea04640b7c00b063605cc1f488b11f122124a3e8218823305d400580130ae21a1c0659211062e0c6c0bb92e5082a17e4424816f16c6110c10c888f029a0b9c3db85a928fa104408c8105083218942958bd3075a1f7c0c38b47170a115c0bf4187889e1d3c58f817f8d4651d20bbc00b002615c40658d3702df002c009877b05be05d40b5831b02e621245b188b108e60fac9f1947d064a05ba0bac00b002615c434380cb062e210c0ba86cd091204f420a85530cc20b4c16f825716c6104c01f84fd28e105d618b800b0026032c2b88687063605cc42482190ef651f44479579020905ce2b8831b110a51020b5c00b002615c434380cb06361de45e185530e2204f40a9c219109105361ff8ef2828b1b6c06f85ab0a9a2d447c480b48277036c05a41218f4e0e7c20641078d4a456201ac0b5002600d406640dd847e0372070c0e1046633d445b8cc281c3318c41e8c2e81bb1d0c01440cd8e86020c63340c182a6020e11f823319f1017e3fc83d307d24ef402181f3232a08fc0cf40478ff224dc4b090f3037e4652021c3e906cd00d600980b5028a08fc11c83cf084e2fdc5f784831801002e041805f0876010c07580cd006a15cc0058047062e1a2444280c1041a142a060c8850ae604142858a65095a520425e4083819a03ac01a85730d9a01be18d884880bf010c0759211006a033400580470636296402f83e3018207c202fc31b062e011c00580cd006a03ac908857300be5104221888500de07ac8d5850b041a01249ef812080df22142218573031a09a4090850b001e0ac42c584ad0eee0b9a02fc31b006a03ac328805e808703ac01a831b00dd00d618d8a3301ba002c0708317008e033451981a70276129408380350bb24de42588082806b010c0058a33020e08d401a4043820e28cc0d39211008504ee06c813a820f038451981a7242203340e38a91046a18ea070c31b019a28cc0d3921101a6041c0708c8082971c444af413b8ae2032c380940f020a299495341198886032c059810514ca04fa066c0eb0c6247bc3a080eb0c62002c18d80cd01bb4f6474440cd8c4e00f476e40858ae2032c374810514ca049a041c03d1d7d016696787a1256d007e96884ba8017002c31680ea80170c6c075800b110a5302005c00b028e053400f80590636034c3a18e9880ff1a049d74059801605340a3831b003e034c6af401f8016007c0eb814d01d61a1418b831b11ce243c353857d241617c42b9873307c600cc3f88391072e04643ca884902e619ac3d7401f801605340758685028e04ec0a58047062e0c6c0f7805901a6239c2be881b031603340c781910ae215cc158828b133a3e2403f8d6b044205342589377003e082a03fc7a905ce110c8f787411d8a392c6ca89ff1405016618d804c803f110c40986850276052c0a684c5135a12c41858075019a06442c8808504021f1c00f404d9d321d0c6af400b81ba002c0268047062e0c6c02c82dd01760b440f881eb067609a407587190cb6197c33085b708d210741a683e280b3002c0268047062e) (q (ReplayFast.packedGroup 6 0x37e27291ee81bb137c8f740d989d247ba053c1fb014d021e313808681a715c4a0740cd87b6091a01ac035141d032e23580d2818f1a3c0ab408d811a03aa020c24f008100ee3458fd700762572061c001063902ee9a788bf106102de02380f4816b1d6c33640b3848208f2053c43d06c2086a04cc1f10e2e004a016c6670cc617942f383ac802f00b488d40118022005c04c409f8036005c078408f811e142c8f7409ba3fa052c25440958a4e0212049c6a91cf61ed203ec07d23dd002e284800b23dd0216282812123dd01ae2bf87b700d5020e24791ee80ff1a843f2860b28e901ae1e6860b0fca1a8403540778d4e189c0c0401980322122037d379002a005c3c8406982d2059c6aa405d8cba1b2202dc91d01d501660b28323023e15ec087405582be07aa01fc03f1c95012e3df85ff28f1008e04582168017002c01184e909a2440a01fc7c10f863baa01ac68901d500c601880351a6a35fa01ac7690ece34aa018cec51a661db46ca402d837e06d48be402b854a45aa011c4e7001713542759358800303ac18d8317001648440378001004608fc03b4023800a32043c580ec80030004354806f2422002c18d8005ab0e2fe411c8c5e80030c5c3ca800100de4844005831b000a00ac9288023250e040c07d857321fa47bc04181cd251a21840fc402b838206dc0e59199238e012c87e4023800a0c5c3ca800100de484400582bb005643f40df81b5039a46648e3928d2b22044491e802d23de1c642a0815b02b248041988023052e099c0de402d898a134ca99927c8057156400283170f2a0004908800b063603dc01a91ef0056134493e402b898a139c9c1928d0bc208ac09d4005862e1e54037921100160014081802b00aa029c002806f00560c5c3ca800b0126484438c82bb01fa03dc081805500b200c49de803f0c4a08ac016405983860704932916d228213dc0bd925510f24f4402d4031a24645540188525013602dc43e895280ab497c0e081b7233a4724025c1110076135c38c81588057001408183170f2a0004037921100160c6c025805500b24ab401591ef270609ea02cc5f9038606e402e919d0efe472202ac1810c4a47bc1f495110e8e02d2025c0a7000a040c01ac31b030200ae04980f701fa040c908800b062e0c6c31283e9005604f4365841513ae1a2449f803480570c6c00583eb08760fa407b84ed005a4ebc0c9896f12f5001618b8795000201bc908800b06360aec0028559005613748f787190302189402583eb07d206fc0da83730a0a55cc02a86c3109213b4059805922f646e41ad86fd0e3e02548da4059864a10ec1ca8853083a0b4c159821280ab46948ea924b0a821bf438f80952461012e1f583e9064a012c1c9839508ca437c86280b5035a42fc1ad829921a1012e1988f2b1e520aec1a494a721a242bc025826c805701bc4b5802b098a136c26f84c7221e54cc882402b80de1564000921100160c5c8f78719005655cc282402b92d601540df81cb232648e4088815902b6030c137914123ea1494015405592d60aec86f90ef038242fc088815902b6030c13790af21a2149412a4005862e1e54000806f000a01a402c808512d5001618b806f00021e5403f82bb013e442c11b9241037e07348ce92ad000a13142669533253d001602a91ef0c5615041408004813f0c5c3ca800100de4844005831b01f615cc04191ef010b13840fc886109ca443a041c22b016a47bc03e90c5216a087c3a28083180101feab981f900fe564402c823680ff0164034d10b0396497a02cc57323dd012e99e8874807f00fc0e781b7239500fe93281b9238100b6037921100160c6c02c4001807e00b4000806f2422002c18b831b02e6012c3538059816a0374066404b8d8e1a2401a40478ca622e2021d2a70ec900b6037921100160c6c021802d0c5613f4023815b07d6012a023c02d09fa18ac01f80012422002c18b8059008e50047fb82210036032c1754047808e00b427e804300de0c6c2a683d500bf0f4c6af4059808e00b427e862b008600fc000806f2422002c18d80590a9a0f5405a40598876002c18b94011fee006c08980f106d20b640824047887600b427e862b007e0004908800b062e0c6c023940106be3fdc00d80f1020a032c170895f0069011e01683170002002c18d80470f6e0ebc31285f900de484405a80dd01c1011e016862b00160c6c1f48059087600fc02382db0b1634dc4af88490829016606580c305b25204023404b87921532021c03f000201bc908800b062e0c6ca26804300be012c361805911ce068c27f80690b520a14254804707d60f240a2405980b2032c0828a650a564a9c447405f80164844021944d007e000418b831b0c5618940d184ff00be01a60658a750209017e2c59481095a011c36d80b507d62d447c4404ba89a00fc000921100160c5c18d804b010a016625385c114d9012e021944d0d0a239c2d486cb0346016416d804a80b3012c16c8d370509012e02383eb082602d2023c43b14b500fe2b9802d80024844005831b0275000600581fd0d52000408080fb0ae215cc865822b045e0a14205814d08ca09fc8fe8685001e069430f857d121e0684a644001805a01fc0fe800b0636011c1f4846507d610ec1928c590a2a1aa4116955d000224fc024836f007e54440379211062e1e540c080c7025e) (ReplayFast.packedGroup 6 0x1e0c3c380310102021c0b8929080c703ac00385730a0600d615c9440805703ac0f78039013204440d4807300ea01b4539800108a204142b980631f120424a4a8365069e00d414e8027005602ca031c09900020194031810906ca1bda032c0650131018e01c800700c5017607580130072001c00086a70c4e030c02e810900d215cc081810101f607bc0c7818500ee003c15a80d30cc6144c31e80711f120c4c1ff83550a4101de0c2818f0c4e026441a8021110e01dc03d93772a1e1bda03dc6270132050c44381090dee543c1248f8900c713d403140778bd6027202ec0070026030c075862700a628ec02e80f701fa040c56a810b0535017651d8007018603ac31386a7007200040f78099031e052409c88cb056a01a42b981010536198c02e85130c7a01c418988fb25d600d41b28f890a4101c618385ed0fee1e3a034c00700ee03aa015c2350055019611086f680b707bc04c808f022226ca02bc0071d31012e0038848807b001c0614039800e016c061402b847630843b58242804f001c0008e9b007236f43b484491d89008e2128a88802f18bc0c44007802e001c000802b0062009c011808d06c603ac01e804b08620aac9e080ab0bba015c5f580b1193d015e21883b9020e1a0c608404b918a23249718995274e4bbc64f403d800234b2015c027004602341b180eb000215c49a080e7002e00ac6108c930d061e2c9778801133e08cc3af889d131e2d5c3ac914d0f6e34bc31680b68057005c013934101d6008c0468363146604cc609930b0d0626341dc92e31e2e3292013c007002e3622003c007002f1d0c0114007804603ac07f80eb0de2001c38583190f2a211421c86891026008c046836300020a349c686cd0cc2005c1288781296e1d5402587e3104600f423d80270812004c318802b2b1a271c50a81e30109012e07588450d9a008c3158a32802f03ac422813d0d9a1a249c683190f2a001c0118363009618ac2d485ad0c5a236407e808526f201d45b1878b002d012e075828d0cc221143668689271a0d8c18c87950de2001c21c8023011a03343fc802716c601ec519402b83ba54cc539813f0109009e0d581a30f16009c6878ca51f723262013c06905d2474a011c02b1dc6008c0758001108a09c401391f6805700ac0118ec506c60aac3b693a7132a232405880eb08620b2405585dd190100ae0008dd2804f009c316802710aa02e2013c68908d6083c3f140239b0e036c18c80231b0e035c07586870c3a009ca5a81ab0a2e0d8c235800100f618c404b88cf08f2042c0f783a502c200dca2e82a101c2248445681e901f239da011c0eb0c3a009c0008d870096008c06d8631012e042c01b8f4e80471a1c011847907be04f485b833f0055012e025802701d6187418c80f314ca015c23c91f700f618b4093405780960c6404f8a6501e603dc00080eb1b0e1a1c30e8027296a4d0402b806502c218c429689110e02057c32f8661014a25a2032ca650d0e125c042800b0a4e18b47c492a7111e55e202bc0af02aa036a025c0eb0d0e187401394b506320004354872121fe02b4230809301c64bec0a780ef00e2361c04a80f0804f012c5eb800106c6044c02b836301d61c8406b8d8721fe058c13893410d42230c0138c8107063b5c09680da80af0c641b180eb0e421ba46c3847901ee1184343861d1dba205ca88806500fa0efc73b404ba68203ac343861d00962f5c0878d1d1952205c06d404b97ae0d8c075934100ae0f5c18c879508f22114305810f18022b1c69181150fca4994025862b1a1d04565a983d51951044e1558dd280af4d0407586870c3a0d8c18c800123ee04f49c6803700ae02e631585570171043e1198c8080af043c4118dd31c96056c3ca81131b222f8c02b812507f9044e76b8e4b022a361c1e58112822b2cdc725411385063202087ce7701f22d4c68e8d19158e0ce207ccd871dba05f476b40f5a9120412066c0eb027a1c2c18c800110461f6c122877d11b202949f18104807b11bc9e540378a4e222409a88d8805f12bc0054009864a118c18c805b01d6000428b8009005e3a6c67c8813087e007400983db052a033450a8fef032a149c0c88631006e526c042402f8002016c18c8009005e00f46918235192100f622785170632016c000803d183600a4600827d11e24b8c2e287df05e203d201ec43f1026145c192805b047e08d4009812307b60a5401e8a1503223472017cdbd005e32f2004c319000203e474d8db7087e204c00440b1885e5282004c31901d6043c6af80b1085e1dac519857300b6002451882a9059223144fd92e31d2e4ba4678410f8632317a07cc0f9102610fc00080eb06322a8428b832500b608fc00983db052a28540ca81910c62019a07cc51701f2004c11f8c8281f30c6407580f901ff15cc51940f9825628ca07ac239002503c600680910229039e21984311841008e0f380eb004611e43b740878f061e1c01880812579008e04b808701ce008c0988235146600a2043c1e703b6025c07581030d4e011c177808681cf025c07380b880bb195402e40d391960a6a021c04301a503b62b886cd25ca196c34380d30eca20942db92a68173036c5198ca8804703ac0f0868b25b610047eb81e701fe02e4023802281cf03ac0ed81e703c21aa41168409275e024407c8681008e046a070c4c50361))) (q (ReplayFast.packedGroup 6 0x3400180390002003c1e994c3140e3ffa007c039000e33e401c80070e86326a006c039000e00346788039001a000465a85e90005003600182390e6222f400e87e5000605a435180070e864ba44d09343271e3582005c1ab0009000e007800b0072000400180230b7a13d2001c00d01d623ac00186870ae252d476e400f801a015a005c0eb001623ac31880070c5a000ca6688490ae2033c0648126801b03ac475800b0c6228ca005c0eb0016000c0038571299a5102005c00b0072001c086400b81d6000c006805301d615c43668047001e004c0058687296a00e4003804d046a00a43a184f4802703ac2b8810b0d0e03f404b80910a9e4a9c380400f800e031c424400b807203ac2b880011a1e042c34394b51942002c9998037265e17fc688400d81d6000c2b88007001a025c24080c3001e1bec06481371196233a007c0070186003407585712882004c04b80eb0ae2120497286610cbe1b344678701105a003a009c0eb0d0e15c4366800d008e042c0039441018a030c04b94b5090203cc00981ef03d60f8c8d5800b266644ac9ad87d72649004e1d283e308da07c2007c2fb060a232c20e89d3022e07aa006c0eb0ae21b34003800d01ee03f4048808b0186010c131830d01da2122006c0eb0d0e15c4a5a80070016521c185849703de030c00d83e2800700e4003800101d6004c0018079001e008400b8573020603ec061800d0049006e8b3890506164c9200acd650ed63572006c19103d600540068049013a521c9bb82fd0fe64c9200ac19103d61b4c231801b013a521c00a815f23560cac4ee9376802b0274a43819103de00cc3538685121e15f42c894850fe60e4442493771052005405a82110a41006e0c884630952221c36e890f29ce501ca4388490626100c04d4017804203ac000801701fa023c02280d50036007c0c888e700a9007e00b8021000203f4047804501aa0284005948901e600f4231912b26660c4a00bc0070186008401c8007002e041404b806900cd005e01080eb000e000406b80f701ca0c04074808f001600b41d78017003e07ac4db8887095a27ec037401f8002023c36b800b01d6008401c800702c60644065806d003e543c128932f11820a7c013805d0d121b1c34c802b044a22944d284f2802f03a407280f701d600044738467061a28bc00b88ca805b016c186809880570fcc22d8d0f19ea2fd42e68cd280430084075815d000e00ac2b98035011d00ae075868b03f6001c395808f013a040407d948706aa030c20083ff0806101c18982fd120a0054353802d0ead008607580f701fa040c048808b06aa00ac0858021080602a2007c079000603ac0098007000218c4313800f0206040436286c1018601c4039816d26720d547eb87830802079403b8063082600c2039c075002501c607586310c5a01ea007c0eb0026000c038800f00e901c6009800300e603ac316863100e2021403dc72b00e901c607580710d1618c431386e300f6079496d916714ed01ee07586310c4e1b8c8b383a880e303ac318862700e201ce07580fd03c63f5c0394079800603ac0098039000e014c03c809700f6189c033407b8116040c07e80f701d60004023810b00f62b5409c80bc80f70f6c19280a90536102c2018fef03aa3d7a03cc01300060f6c03c81ef25fa064403d807d2666002a03ec0eb0ae64fec185809c80f70f6c0f7818d013204e40a481830322001c061846311960ad49cd9161062501e600980eb00a601ca03bc4630dc6526ca184071800201c2007c1d908363f5a001c013001e000c03ac0eb00e7189c31880248007000c03980ea801f03ac001800f00e7014c00383e2801f003c03980eb0ae6001c4fd4073800e00e406d8520801f003c0124071a6f2125c07a400f8006004c00786db01d615cc04b800100da002a007c007007203ac2b98097001e142c25680eb008e001c1f180c72881003e007800d14e607ac09c83e280df1b6c036d35b2a7a03d2032c78700021e0c0038027136201b2031d11925520a1c94a405d9962028c67c402b826e3f5a001c01300ba000c04b80fd0056018c0f180eb1fae0092031c00702065104075402b81fa4ce404b8025800e00e4033401f981a358c6ae8d611a4e0a4c6a14003805603ac0098631007201743168063004a0214362806500de000ca658735003d000e000801300ba03ac01586310c5a009401c8063010a1b1403787830ff22174001406f8072001c038406581d618c401c862d00c6021436086c50202001c032806f00e30544033406f8ff200043c1806f0826000e01880bf000501be00380c305f20bfc01c8001297a029c033406581d618c401c862d00c6021407d8101000e01e40ec8fd700cd00960758013005618c4019862d00ba000437180650d761b14360937928b6003437386db0dca094413b80bb00de3e24018802480cb03ac009802b0c6201744038039002603ac02e802b0c6218b403180650dc603ac0009379092e516c00a81050db6035413b805311763e24105808102510196009805d005603ac31880330c5a000435e86c300c901b6948911501ba4ac2032d379092e516c00a81050dce1b9406a81fb00dd018e253888701a100ae00981ef00ba00e404c8111035201cc03a80630ff200aa031c0eb00260264000868b00a605b40a380630e56002c7c481012672) (q (ReplayFast.packedGroup 4 0x4c00180390182006c0fd8310804703ac00080210f061a249c64021802a007401080eb0d4e1a2c02586ca8043000c0d580071129007e07586250c3e1cac00ec013002f000c01c80070181005600980eb0c3e1894001801700c247b49a985c11d8a007487481af0112005200ec0d9215a14a48764017802603ac30f8625002e000c0d58039000e0044002401b81824ce43c14017800606ac01c80071d8a030400b8cf91d4200740418065148a43940da91ba802f00e400182391a2500562f092528027146c0754011800606ac07580fd002200ea007c00b000e3a5a006c003000e017a005c003000e00e400580030c16003c0b48013001a0f342148015002e4ce4a6380ab023a116c909806b133e26843af934711324d0c16381d30966173a00ac00d0006003c0098007002e533499c94c7015604741e6823902d207dc305845b0e86484c03f8015133e26844d287bd0e764d1c02c83371132229416382ad055e074c11280510081005e0068003001e08e40b4800704463a6a006c003001e08e400680071c59004e007800d0006001c00080130472366a009c00f0006001c00082391b7a000c00783cd047205a435180eb0c16001c00080131b7e4ce408080fd0fca116c2e2947513421f0c51993431b7218ac01785ce8027000c0b48222801f) (ReplayFast.packedGroup 3 0x50002002c001803904723442002c00f0003000c0d58039000e03ac000868b0009000607586a700021b1c2b98a33000600e400380c1000203ac35380070d1615b400c86c8800303ac0098001020200247ed80168013004c0018039000e03040758013000215c436281010206156430f86250e564ce43c3803f223a037c1bd400181d6007400080070d4e1a1c02786ca8003000c00083d50019000600980eb0c3e189400181ab000e000400a80211d8a1e0c40c80230036004444b83e90012030a00dc021003e021407580010f061a2431280070066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39299 : (runProg 6 (evenMask 217) (s39299,get4 s39299 0) p39299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h52 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s39299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 (R u52 Z3054 52) 60),Z6424,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4191 u84 84),Z7527,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5069 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,(R (R Z5543 u39 39) u103 103),Z2246,Z2246⟩⟩,⟨⟨(R Z163 u8 8),Z3380,Z6642,(R Z163 u8 8)⟩,⟨Z957,Z4443,(R Z7740 u64 64),Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z5708,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3639,Z6848,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1180 88),(R (R Z4644 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1865 u116 116),Z5270,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2528 49),Z5968,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z539,Z3858,Z7205,Z539⟩,⟨Z1377,Z4964,Z1377,Z1377⟩,⟨(R u109 Z2116 109),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2783 u120 120),Z6152,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3182 u61 61) u64 64),Z6514,(R u65 Z34 65)⟩,⟨(R u16 Z732 16),Z4228,Z7548,(R u16 Z732 16)⟩,⟨(R u29 Z1501 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,Z5589,Z2270,Z2270⟩⟩,⟨⟨(R u65 Z226 65),Z3456,Z6696,(R u65 Z226 65)⟩,⟨Z1003,Z4519,(R Z7775 u64 64),Z1003⟩,⟨Z1756,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1756,Z1756⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5734 u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z466,Z3692,Z6903,Z466⟩,⟨(R u29 Z1255 29),(R Z4905 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1935,(R Z5303 u120 120),Z1935,Z1935⟩,⟨(R u49 Z2586 49),Z6002,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z560,Z3883,Z7285,Z560⟩,⟨Z1406,Z4991,Z1406,Z1406⟩,⟨Z2162,(R (R Z5435 u39 39) u103 103),Z2162,Z2162⟩,⟨(R u52 Z2852 52),Z6208,(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6550,(R u65 Z66 65)⟩,⟨(R u16 Z790 16),(R Z4280 u84 84),Z7608,(R u16 Z790 16)⟩,⟨(R u93 Z1534 93),Z5118,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2298 45),Z5619,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3505,Z6768,(R u72 Z284 72)⟩,⟨Z1114,(R (R Z4559 u39 39) u103 103),(R Z7826 u64 64),Z1114⟩,⟨Z1815,Z5223,Z1815,Z1815⟩,⟨Z2472,(R (R Z5789 u39 39) u103 103),Z2472,Z2472⟩⟩,⟨⟨Z495,Z3738,Z6988,Z495⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨Z1961,(R Z5340 u84 84),Z1961,Z1961⟩,⟨(R u60 (R u52 Z2645 52) 60),Z6046,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4091 u39 39) u103 103),Z7349,(R u16 Z577 16)⟩,⟨(R u60 Z1422 60),Z5015,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,Z5464,Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z6278,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,Z6584,(R u1 Z103 1)⟩,⟨Z894,Z4345,Z7709,Z894⟩,⟨(R u93 Z1582 93),Z5141,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2321 109),(R Z5659 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3578,Z6815,(R (R Z325 u8 8) u39 39)⟩,⟨(R u88 Z1137 88),Z4596,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u52 Z1832 52),Z5249,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2509 113),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z511,Z3793,Z7087,Z511⟩,⟨Z1350,(R Z4943 u84 84),Z1350,Z1350⟩,⟨Z2047,(R Z5366 u84 84),Z2047,Z2047⟩,⟨Z2736,Z6096,Z2736,Z2736⟩⟩,⟨⟨Z605,Z4151,Z7494,Z605⟩,⟨(R Z1460 u84 84),Z5042,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2224,Z5512,Z2224,Z2224⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6382,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 (R u52 Z3066 52) 60),Z6438,(R u1 Z12 1)⟩,⟨(R u16 Z685 16),Z4203,Z7532,(R u16 Z685 16)⟩,⟨(R u93 Z1489 93),(R Z5075 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),(R (R Z5559 u39 39) u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R Z167 u8 8),Z3386,(R Z6652 u64 64),(R Z167 u8 8)⟩,⟨Z979,(R Z4454 u120 120),Z7745,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5176,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2358 109),(R Z5713 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3645,Z6856,(R u1 Z408 1)⟩,⟨Z1186,Z4655,Z1186,Z1186⟩,⟨(R Z1869 u116 116),Z5279,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u49 Z2532 49),Z5980,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z544,Z3866,Z7211,Z544⟩,⟨Z1384,(R (R Z4971 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2136,(R (R (R Z5395 u39 39) u84 84) u103 103),Z2136,Z2136⟩,⟨Z2787,Z6178,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3197,Z6524,(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4235,Z7558,(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5098 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,Z5596,Z2277,Z2277⟩⟩,⟨⟨Z244,Z3470,(R Z6708 u64 64),Z244⟩,⟨Z1042,Z4528,(R Z7790 u64 64),Z1042⟩,⟨Z1761,(R (R Z5204 u84 84) u120 120),Z1761,Z1761⟩,⟨(R u109 Z2412 109),Z5741,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z475,Z3710,Z6946,Z475⟩,⟨(R u93 Z1287 93),Z4909,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1940,(R Z5317 u84 84),Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z6014,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z564,Z4052,Z7309,Z564⟩,⟨Z1410,Z4996,Z1410,Z1410⟩,⟨Z2176,Z5441,Z2176,Z2176⟩,⟨(R Z2916 u61 61),Z6226,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3312 u120 120) u124 124) u127 127),Z6560,(R u65 Z70 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4291 u84 84),Z7628,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1554 29),(R Z5123 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u72 Z288 72),Z3531,Z6795,(R u72 Z288 72)⟩,⟨(R Z1119 u24 24),Z4567,(R Z7831 u64 64),(R Z1119 u24 24)⟩,⟨Z1820,(R (R Z5227 u39 39) u103 103),Z1820,Z1820⟩,⟨(R Z2484 u80 80),Z5796,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z499,Z3758,(R Z7015 u64 64),Z499⟩,⟨Z1335,Z4928,Z1335,Z1335⟩,⟨Z1967,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1967,Z1967⟩,⟨(R u52 Z2651 52),Z6062,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z581,Z4099,Z7373,Z581⟩,⟨Z1427,Z5022,Z1427,Z1427⟩,⟨Z2210,Z5474,Z2210,Z2210⟩,⟨Z2979,Z6350,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,(R Z6598 u64 64),(R u65 Z117 65)⟩,⟨Z906,Z4363,Z7716,Z906⟩,⟨(R Z1604 u127 127),Z5146,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2325 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3591,Z6831,(R u72 Z332 72)⟩,⟨Z1148,(R Z4608 u120 120),Z1148,Z1148⟩,⟨(R u52 Z1837 52),(R Z5254 u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2513 113),(R Z5843 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z519,Z3800,Z7093,Z519⟩,⟨Z1355,(R (R Z4948 u84 84) u120 120),Z1355,Z1355⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5373 u84 84),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2749,Z6114,Z2749,Z2749⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4159 u39 39) u103 103),(R Z7500 u64 64),(R Z612 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5052 u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2232,Z5521,Z2232,Z2232⟩,⟨(R u60 Z3009 60),Z6393,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 Z3075 60) u64 64),(R Z6448 u64 64),(R u65 Z21 65)⟩,⟨Z715,Z4211,Z7537,Z715⟩,⟨(R u93 Z1493 93),(R Z5079 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2255,Z5566,Z2255,Z2255⟩⟩,⟨⟨(R u72 Z178 72),Z3417,Z6678,(R u72 Z178 72)⟩,⟨(R Z986 u84 84),Z4479,Z7760,(R Z986 u84 84)⟩,⟨Z1729,(R Z5188 u120 120),Z1729,Z1729⟩,⟨(R u109 Z2362 109),(R Z5721 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3671,(R Z6868 u64 64),(R u65 Z434 65)⟩,⟨Z1193,Z4668,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R (R Z5286 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),Z5990,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z548,Z3875,Z7241,Z548⟩,⟨Z1390,Z4977,Z1390,Z1390⟩,⟨Z2151,(R (R Z5404 u84 84) u120 120),Z2151,Z2151⟩,⟨(R (R Z2835 u120 120) u127 127),Z6190,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3205,Z6534,(R u1 Z42 1)⟩,⟨Z776,(R Z4239 u120 120),(R Z7563 u64 64),Z776⟩,⟨(R u29 Z1509 29),Z5105,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2286,Z5602,Z2286,Z2286⟩⟩,⟨⟨Z267,Z3489,Z6734,Z267⟩,⟨(R u93 Z1076 93),(R Z4539 u120 120),Z7809,(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z5211,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u16 Z2444 16),(R Z5757 u120 120),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z481,Z3718,Z6951,Z481⟩,⟨Z1307,(R (R Z4913 u39 39) u103 103),Z1307,Z1307⟩,⟨Z1946,(R Z5321 u84 84),Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z6020,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z568,Z4063,Z7313,Z568⟩,⟨Z1414,(R (R Z5004 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2182,Z5448,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6242,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3316 u120 120) u124 124),(R Z6565 u64 64),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4323,Z7693,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5129,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2313 109),(R Z5634 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z292,Z3540,Z6802,Z292⟩,⟨(R u88 Z1124 88),(R Z4576 u120 120),Z7846,(R u88 Z1124 88)⟩,⟨(R u52 Z1824 52),Z5233,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u49 Z2490 49),Z5805,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z503,Z3762,(R Z7035 u64 64),Z503⟩,⟨Z1342,Z4932,Z1342,Z1342⟩,⟨Z1973,(R Z5353 u84 84),Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6072,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z585,Z4115,(R Z7391 u64 64),Z585⟩,⟨(R u60 Z1431 60),(R (R Z5029 u39 39) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2215,(R (R Z5482 u39 39) u103 103),Z2215,Z2215⟩,⟨Z2991,Z6362,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3353,Z6612,(R u65 Z127 65)⟩,⟨Z929,Z4395,(R Z7729 u64 64),Z929⟩,⟨Z1639,(R Z5153 u120 120),Z1639,Z1639⟩,⟨(R u45 Z2330 45),Z5678,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3614,Z6836,(R Z352 u103 103)⟩,⟨Z1167,(R (R Z4627 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1848,(R (R Z5260 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2517 113),(R Z5864 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z528,Z3816,Z7165,Z528⟩,⟨Z1359,Z4954,Z1359,Z1359⟩,⟨(R u72 Z2071 72),(R Z5377 u84 84),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2769,Z6126,Z2769,Z2769⟩⟩,⟨⟨(R Z617 u80 80),Z4167,Z7515,(R Z617 u80 80)⟩,⟨(R u29 Z1471 29),Z5060,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,(R Z5528 u120 120),Z2238,Z2238⟩,⟨Z3041,Z6408,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,Z6500,(R u65 Z27 65)⟩,⟨(R Z721 u80 80),(R (R Z4222 u39 39) u103 103),Z7542,(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5083 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2260,Z5575,Z2260,Z2260⟩⟩,⟨⟨(R Z191 u84 84),Z3434,Z6684,(R Z191 u84 84)⟩,⟨(R u52 Z993 52),Z4495,(R Z7767 u64 64),(R u52 Z993 52)⟩,⟨Z1737,(R Z5196 u84 84),Z1737,Z1737⟩,⟨Z2382,(R (R (R Z5728 u39 39) u103 103) u120 120),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z447 65),Z3677,(R Z6877 u64 64),(R u65 Z447 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4703,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1925,(R Z5294 u120 120),Z1925,Z1925⟩,⟨(R u52 (R u49 Z2576 49) 52),Z5996,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨Z556,Z3879,Z7253,Z556⟩,⟨Z1394,(R (R Z4983 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2158,Z5425,Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),Z6200,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3231 63),Z6540,(R u65 Z62 65)⟩,⟨(R u16 Z783 16),(R Z4260 u84 84),Z7584,(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),(R Z5111 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2292 u124 124),(R (R Z5609 u39 39) u103 103),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u72 Z275 72),Z3496,Z6753,(R u72 Z275 72)⟩,⟨Z1091,Z4555,(R Z7816 u64 64),Z1091⟩,⟨Z1800,Z5216,Z1800,Z1800⟩,⟨(R Z2456 u64 64),(R (R Z5763 u39 39) u103 103),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z488,Z3729,Z6956,Z488⟩,⟨Z1321,(R Z4917 u120 120),Z1321,Z1321⟩,⟨Z1950,(R Z5329 u84 84),Z1950,Z1950⟩,⟨(R Z2626 u116 116),(R Z6026 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u16 Z572 16),Z4080,Z7328,(R u16 Z572 16)⟩,⟨Z1418,(R Z5008 u120 120),Z1418,Z1418⟩,⟨Z2186,Z5457,Z2186,Z2186⟩,⟨(R u60 Z2947 60),Z6258,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,Z6573,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4338 u39 39) u103 103),Z7703,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5134 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2317 109),Z5654,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z314,Z3570,Z6810,Z314⟩,⟨(R u88 Z1133 88),(R (R Z4591 u39 39) u103 103),(R Z7852 u64 64),(R u88 Z1133 88)⟩,⟨(R u52 Z1828 52),Z5241,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2505 49),(R (R Z5821 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z507,Z3767,Z7082,Z507⟩,⟨Z1346,(R Z4939 u84 84),Z1346,Z1346⟩,⟨Z2030,(R Z5361 u84 84),Z2030,Z2030⟩,⟨(R u113 Z2720 113),Z6084,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z595,(R Z4128 u84 84),Z7490,Z595⟩,⟨Z1440,(R (R Z5034 u39 39) u103 103),Z1440,Z1440⟩,⟨Z2220,(R Z5490 u120 120),Z2220,Z2220⟩,⟨(R Z2995 u124 124),Z6370,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3372,(R Z6628 u64 64),Z139⟩,⟨(R Z933 u84 84),Z4432,Z7733,(R Z933 u84 84)⟩,⟨(R u88 Z1650 88),(R Z5161 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2334 45),(R (R Z5685 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z386 72),Z3632,Z6840,(R u72 Z386 72)⟩,⟨(R u88 Z1175 88),(R (R (R Z4634 u39 39) u103 103) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1855,(R Z5264 u120 120),Z1855,Z1855⟩,⟨(R u52 (R u49 Z2523 49) 52),Z5960,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨Z533,Z3829,Z7180,Z533⟩,⟨Z1369,Z4959,Z1369,Z1369⟩,⟨(R u45 Z2084 45),(R Z5383 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z6138,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4175 u120 120),(R Z7521 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,(R (R Z5534 u39 39) u103 103),Z2242,Z2242⟩,⟨(R (R Z3048 u124 124) u127 127),Z6416,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3055 60),Z6430,(R u1 Z4 1)⟩,⟨Z671,(R Z4192 u84 84),Z7528,Z671⟩,⟨(R u93 Z1486 93),Z5071,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,(R (R Z5551 u39 39) u103 103),Z2247,Z2247⟩⟩,⟨⟨(R Z164 u8 8),Z3382,Z6644,(R Z164 u8 8)⟩,⟨Z959,Z4444,Z7741,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5170 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2339 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3641,Z6849,(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 Z1181 88),Z4649,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1866,(R Z5273 u120 120),Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z5974,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z541,Z3859,Z7206,Z541⟩,⟨Z1380,Z4967,Z1380,Z1380⟩,⟨(R u109 Z2122 109),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2784 u120 120),Z6158,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z3183 u61 61),Z6516,Z35⟩,⟨Z741,Z4229,Z7549,Z741⟩,⟨(R u29 Z1502 29),Z5095,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2272,(R (R Z5590 u39 39) u103 103),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z227 65),Z3458,(R Z6700 u64 64),(R u65 Z227 65)⟩,⟨(R u52 Z1004 52),(R (R Z4523 u39 39) u103 103),(R Z7781 u64 64),(R u52 Z1004 52)⟩,⟨Z1758,(R Z5201 u84 84),Z1758,Z1758⟩,⟨(R u45 Z2395 45),Z5736,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z469,Z3696,Z6913,Z469⟩,⟨(R u29 Z1260 29),Z4906,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1936,(R Z5308 u120 120),Z1936,Z1936⟩,⟨(R u49 Z2587 49),Z6004,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z561,Z3884,(R Z7286 u64 64),Z561⟩,⟨Z1407,Z4993,Z1407,Z1407⟩,⟨Z2164,Z5436,Z2164,Z2164⟩,⟨(R (R Z2864 u24 24) u64 64),Z6214,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 (R Z3237 u61 61) 63),Z6552,(R u65 Z67 65)⟩,⟨(R u16 Z793 16),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7617 u64 64),(R u16 Z793 16)⟩,⟨(R u93 Z1535 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2299 45),(R Z5621 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3506,Z6771,(R u72 Z285 72)⟩,⟨(R Z1116 u24 24),(R (R Z4560 u39 39) u103 103),Z7828,(R Z1116 u24 24)⟩,⟨(R Z1817 u103 103),Z5224,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2473,(R (R Z5790 u39 39) u103 103),Z2473,Z2473⟩⟩,⟨⟨Z496,Z3739,Z7007,Z496⟩,⟨Z1329,Z4924,Z1329,Z1329⟩,⟨Z1962,(R Z5341 u84 84),Z1962,Z1962⟩,⟨(R u60 (R u52 Z2646 52) 60),Z6050,(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4092 u39 39) u103 103),Z7350,(R u16 Z578 16)⟩,⟨(R u60 Z1423 60),Z5016,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,Z5466,Z2198,Z2198⟩,⟨(R u60 Z2962 60),Z6280,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3333,Z6588,(R u1 Z104 1)⟩,⟨Z900,Z4351,Z7710,Z900⟩,⟨(R u93 Z1590 93),Z5142,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),Z5661,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3579,(R Z6817 u64 64),(R u72 Z328 72)⟩,⟨Z1138,Z4599,Z1138,Z1138⟩,⟨Z1833,(R (R Z5250 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z512,Z3794,Z7088,Z512⟩,⟨Z1351,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1351,Z1351⟩,⟨(R Z2051 u39 39),(R Z5367 u84 84),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2737,(R Z6100 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z606,Z4152,Z7496,Z606⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5043 u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2225,(R (R Z5513 u39 39) u103 103),Z2225,Z2225⟩,⟨(R u60 Z3003 60),Z6386,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 (R u52 Z3067 52) 60),Z6440,(R u1 Z18 1)⟩,⟨(R u16 Z686 16),Z4204,Z7534,(R u16 Z686 16)⟩,⟨(R u93 Z1490 93),(R Z5076 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),(R (R Z5560 u39 39) u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u72 Z172 72),Z3403,Z6673,(R u72 Z172 72)⟩,⟨(R Z983 u84 84),(R Z4455 u120 120),(R Z7747 u64 64),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5179 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z415 1),Z3647,Z6859,(R u1 Z415 1)⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨(R Z1870 u116 116),(R Z5281 u120 120),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2553 113),Z5986,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z545,Z3868,Z7216,Z545⟩,⟨Z1385,Z4972,Z1385,Z1385⟩,⟨Z2138,(R Z5397 u84 84),Z2138,Z2138⟩,⟨(R u63 Z2796 63),Z6180,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3198,Z6528,(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4236,Z7559,(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5100,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,Z5599,Z2279,Z2279⟩⟩,⟨⟨Z247,Z3471,(R Z6712 u64 64),Z247⟩,⟨(R u29 Z1044 29),Z4531,Z7798,(R u29 Z1044 29)⟩,⟨Z1762,(R Z5206 u84 84),Z1762,Z1762⟩,⟨(R u109 Z2421 109),(R Z5743 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z478,Z3712,Z6948,Z478⟩,⟨(R u93 Z1292 93),Z4910,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1942,(R Z5318 u84 84),Z1942,Z1942⟩,⟨(R u49 Z2591 49),Z6016,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z565,Z4054,Z7310,Z565⟩,⟨Z1411,(R Z4998 u120 120),Z1411,Z1411⟩,⟨Z2177,Z5443,Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z6230 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3313 u124 124) u127 127),Z6561,(R u65 Z71 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4300 u84 84) u120 120),(R Z7629 u64 64),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1555 29),Z5125,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u72 Z289 72),Z3533,Z6798,(R u72 Z289 72)⟩,⟨Z1120,Z4568,(R Z7832 u64 64),Z1120⟩,⟨(R u52 Z1821 52),Z5228,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2485 u80 80),(R Z5798 u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z500,Z3759,(R Z7021 u64 64),Z500⟩,⟨Z1336,(R (R Z4929 u39 39) u103 103),Z1336,Z1336⟩,⟨Z1969,(R Z5345 u84 84),Z1969,Z1969⟩,⟨Z2681,Z6064,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z582 16),Z4102,Z7379,(R u16 Z582 16)⟩,⟨(R u60 Z1428 60),Z5023,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2211,Z5475,Z2211,Z2211⟩,⟨Z2982,Z6352,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3341,(R Z6600 u64 64),(R u65 Z118 65)⟩,⟨Z907,Z4379,Z7724,Z907⟩,⟨Z1606,(R (R Z5149 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2326 109),Z5673,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3595,Z6832,(R u72 Z334 72)⟩,⟨Z1160,Z4615,Z1160,Z1160⟩,⟨(R u52 Z1838 52),Z5256,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2514 113),(R Z5848 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z522,Z3801,(R Z7094 u64 64),Z522⟩,⟨Z1356,(R Z4950 u84 84),Z1356,Z1356⟩,⟨(R Z2056 u8 8),(R (R (R Z5374 u39 39) u84 84) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2750,Z6116,Z2750,Z2750⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4160 u39 39) u103 103),Z7512,(R Z613 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5057 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2235,Z5523,Z2235,Z2235⟩,⟨(R u63 Z3011 63),Z6394,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3141 93) 109),Z6494,(R u65 Z23 65)⟩,⟨(R Z718 u80 80),Z4212,(R Z7538 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2256 60),(R Z5568 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u72 Z180 72),Z3422,Z6680,(R u72 Z180 72)⟩,⟨Z988,(R (R Z4483 u39 39) u103 103),Z7761,Z988⟩,⟨Z1733,(R Z5193 u84 84),Z1733,Z1733⟩,⟨(R u109 Z2363 109),Z5723,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3672,Z6874,(R u65 Z440 65)⟩,⟨Z1200,(R Z4679 u120 120),Z1200,Z1200⟩,⟨(R u109 Z1917 109),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),Z5992,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z550,Z3876,Z7244,Z550⟩,⟨Z1391,Z4979,Z1391,Z1391⟩,⟨Z2152,(R (R Z5408 u84 84) u120 120),Z2152,Z2152⟩,⟨(R (R Z2836 u103 103) u120 120),Z6192,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3207,Z6536,(R u1 Z43 1)⟩,⟨(R u16 Z778 16),(R Z4240 u120 120),Z7580,(R u16 Z778 16)⟩,⟨(R u29 Z1510 29),Z5106,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2289 u124 124),(R Z5604 u120 120),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z268 u8 8),Z3491,Z6737,(R Z268 u8 8)⟩,⟨(R u93 Z1077 93),Z4547,Z7810,(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5213,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u16 Z2448 16),Z5759,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z483,Z3719,Z6952,Z483⟩,⟨Z1309,Z4914,Z1309,Z1309⟩,⟨Z1947,(R (R Z5323 u84 84) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2615 113),Z6021,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z569,Z4075,Z7315,Z569⟩,⟨Z1415,Z5005,Z1415,Z1415⟩,⟨Z2183,Z5452,Z2183,Z2183⟩,⟨(R u113 Z2939 113),Z6244,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R Z6566 u64 64),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4327,Z7697,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5130 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2314 109),(R Z5639 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z293,Z3563,Z6803,Z293⟩,⟨(R u88 Z1125 88),Z4583,(R Z7847 u64 64),(R u88 Z1125 88)⟩,⟨Z1825,Z5236,Z1825,Z1825⟩,⟨(R u49 Z2494 49),(R Z5812 u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z504,Z3763,Z7039,Z504⟩,⟨Z1343,(R Z4933 u120 120),Z1343,Z1343⟩,⟨Z1974,(R Z5356 u84 84),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6074,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z589,Z4116,Z7393,Z589⟩,⟨(R u60 Z1432 60),(R (R Z5030 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2217,(R (R (R Z5484 u39 39) u103 103) u120 120),Z2217,Z2217⟩,⟨Z2992,Z6366,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3355,Z6616,(R u65 Z128 65)⟩,⟨(R Z930 u84 84),Z4403,Z7730,(R Z930 u84 84)⟩,⟨(R u88 Z1641 88),(R (R Z5157 u39 39) u103 103),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2331 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3615,Z6837,(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1169 u24 24),(R (R Z4628 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1849,Z5261,Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z5954,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z530,Z3823,(R Z7172 u64 64),Z530⟩,⟨Z1360,Z4955,Z1360,Z1360⟩,⟨(R u72 Z2074 72),(R (R Z5378 u84 84) u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2770,Z6130,Z2770,Z2770⟩⟩,⟨⟨Z618,Z4168,Z7517,Z618⟩,⟨(R u29 Z1473 29),Z5061,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z5530,Z2239,Z2239⟩,⟨Z3045,Z6410,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3179 u61 61) u64 64),Z6504,(R u65 Z28 65)⟩,⟨Z722,(R (R Z4223 u39 39) u103 103),Z7543,Z722⟩,⟨(R u93 Z1498 93),(R (R Z5084 u84 84) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2261 60),(R Z5577 u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3451,(R Z6688 u64 64),(R u1 Z195 1)⟩,⟨Z997,(R Z4499 u120 120),Z7769,Z997⟩,⟨Z1749,(R Z5197 u84 84),Z1749,Z1749⟩,⟨(R u45 Z2383 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z455,Z3689,(R Z6880 u64 64),Z455⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4704,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1928,Z5296,Z1928,Z1928⟩,⟨(R u52 (R u49 Z2577 49) 52),Z5998,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩⟩,⟨⟨Z557,Z3880,Z7255,Z557⟩,⟨Z1395,Z4985,Z1395,Z1395⟩,⟨Z2159,Z5432,Z2159,Z2159⟩,⟨(R u52 Z2841 52),Z6202,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6541,(R u65 Z63 65)⟩,⟨(R u16 Z784 16),(R Z4274 u84 84),(R Z7587 u64 64),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),Z5113,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2293 u124 124),(R Z5613 u120 120),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u72 Z276 72),Z3498,Z6756,(R u72 Z276 72)⟩,⟨Z1095,Z4556,Z7823,Z1095⟩,⟨(R Z1812 u103 103),Z5217,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2466,(R (R (R Z5764 u39 39) u103 103) u120 120),Z2466,Z2466⟩⟩,⟨⟨Z489,Z3733,Z6957,Z489⟩,⟨Z1322,Z4919,Z1322,Z1322⟩,⟨Z1951,(R Z5331 u84 84),Z1951,Z1951⟩,⟨(R u60 (R u52 Z2633 52) 60),(R Z6028 u64 64),(R u60 (R u52 Z2633 52) 60),(R u60 (R u52 Z2633 52) 60)⟩⟩,⟨⟨Z573,Z4083,Z7343,Z573⟩,⟨Z1419,Z5010,Z1419,Z1419⟩,⟨Z2187,Z5458,Z2187,Z2187⟩,⟨(R u60 Z2949 60),Z6266,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3323,Z6574,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4339 u39 39) u103 103),Z7705,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5136,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2318 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,Z6811,(R Z321 u8 8)⟩,⟨(R u88 Z1134 88),(R (R Z4592 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1829,(R Z5243 u120 120),Z1829,Z1829⟩,⟨(R u113 Z2506 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z508,Z3769,Z7084,Z508⟩,⟨Z1347,(R Z4940 u84 84),Z1347,Z1347⟩,⟨Z2041,(R Z5363 u84 84),Z2041,Z2041⟩,⟨(R u113 Z2726 113),Z6088,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z599,Z4135,Z7491,Z599⟩,⟨Z1442,Z5036,Z1442,Z1442⟩,⟨Z2221,(R Z5495 u120 120),Z2221,Z2221⟩,⟨(R Z2996 u124 124),Z6372,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3373,Z6634,Z141⟩,⟨Z934,Z4435,Z7734,Z934⟩,⟨(R Z1655 u80 80),Z5163,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2335 45),(R Z5689 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3633,Z6841,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1177 88),(R (R (R Z4635 u39 39) u103 103) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1857,Z5266,Z1857,Z1857⟩,⟨(R u52 (R u49 Z2524 49) 52),Z5962,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩⟩,⟨⟨Z534,Z3830,Z7184,Z534⟩,⟨Z1370,Z4960,Z1370,Z1370⟩,⟨(R u45 Z2096 45),(R Z5385 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2780,Z6140,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4176 u120 120),Z7522,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1480 29),Z5066,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2243,Z5535,Z2243,Z2243⟩,⟨(R Z3049 u124 124),Z6418,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 (R u52 Z3060 52) 60),Z6432,(R u1 Z5 1)⟩,⟨(R u16 Z682 16),Z4195,Z7529,(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),(R Z5073 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),Z5552,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z165,Z3384,Z6648,Z165⟩,⟨Z960,Z4448,Z7743,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5172,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2356 109),Z5710,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3642,Z6852,(R (R u72 Z401 72) u80 80)⟩,⟨(R u88 Z1182 88),Z4651,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1867 u116 116),(R (R Z5277 u39 39) u103 103),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2530 49),Z5976,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z542,Z3860,Z7207,Z542⟩,⟨Z1382,Z4968,Z1382,Z1382⟩,⟨(R u109 Z2128 109),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,Z6160,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3195,Z6518,(R u1 Z36 1)⟩,⟨Z750,Z4231,Z7550,Z750⟩,⟨(R u29 Z1503 29),Z5096,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2273,Z5592,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z6704,(R u65 Z232 65)⟩,⟨(R u52 Z1005 52),(R (R Z4524 u39 39) u103 103),Z7787,(R u52 Z1005 52)⟩,⟨Z1759,(R Z5202 u84 84),Z1759,Z1759⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5738,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z471,Z3707,Z6915,Z471⟩,⟨(R u93 Z1281 93),Z4907,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,(R Z5314 u84 84),Z1937,Z1937⟩,⟨(R u49 Z2588 49),Z6010,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z562,Z3885,(R Z7289 u64 64),Z562⟩,⟨Z1408,(R (R Z4994 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2170,Z5437,Z2170,Z2170⟩,⟨Z2893,Z6216,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3306,Z6556,(R u65 Z68 65)⟩,⟨(R u16 Z796 16),(R (R (R Z4284 u39 39) u84 84) u103 103),Z7623,(R u16 Z796 16)⟩,⟨(R u93 Z1536 93),Z5120,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2301 45),Z5623,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3527,Z6775,(R u72 Z286 72)⟩,⟨(R Z1117 u24 24),Z4563,(R Z7829 u64 64),(R Z1117 u24 24)⟩,⟨Z1818,Z5225,Z1818,Z1818⟩,⟨Z2478,(R (R (R Z5792 u39 39) u103 103) u120 120),Z2478,Z2478⟩⟩,⟨⟨Z497,Z3741,Z7009,Z497⟩,⟨Z1330,Z4925,Z1330,Z1330⟩,⟨Z1963,(R Z5342 u84 84),Z1963,Z1963⟩,⟨(R u52 Z2647 52),Z6052,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z579,Z4095,Z7351,Z579⟩,⟨Z1424,(R Z5017 u120 120),Z1424,Z1424⟩,⟨Z2199,(R Z5469 u120 120),Z2199,Z2199⟩,⟨Z2965,Z6286,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3335,Z6592,(R u65 Z115 65)⟩,⟨Z901,(R Z4355 u120 120),Z7714,Z901⟩,⟨(R u93 Z1591 93),Z5143,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2323 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3585,Z6829,(R u72 Z329 72)⟩,⟨Z1140,Z4603,Z1140,Z1140⟩,⟨(R u52 Z1834 52),Z5251,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2511 113),(R Z5839 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z516,Z3795,Z7091,Z516⟩,⟨Z1353,(R Z4946 u84 84),Z1353,Z1353⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5369 u84 84) u120 120),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2743,Z6102,Z2743,Z2743⟩⟩,⟨⟨Z607,Z4155,Z7498,Z607⟩,⟨(R Z1462 u124 124),Z5045,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2229,Z5515,Z2229,Z2229⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6390,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3068 60),Z6442,(R u65 Z19 65)⟩,⟨Z688,Z4207,Z7535,Z688⟩,⟨(R u93 Z1491 93),(R Z5077 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,(R (R (R Z5562 u39 39) u103 103) u120 120),Z2253,Z2253⟩⟩,⟨⟨(R u72 Z174 72),Z3412,Z6674,(R u72 Z174 72)⟩,⟨(R Z984 u84 84),Z4464,Z7750,(R Z984 u84 84)⟩,⟨Z1712,Z5181,Z1712,Z1712⟩,⟨(R u109 Z2360 109),Z5718,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3649,(R Z6862 u64 64),(R u1 Z420 1)⟩,⟨Z1191,(R Z4659 u120 120),Z1191,Z1191⟩,⟨Z1871,Z5283,Z1871,Z1871⟩,⟨(R u113 Z2554 113),Z5988,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z546,Z3873,Z7239,Z546⟩,⟨Z1388,Z4973,Z1388,Z1388⟩,⟨Z2145,(R (R Z5399 u84 84) u120 120),Z2145,Z2145⟩,⟨(R u63 Z2802 63),Z6182,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3199,(R Z6532 u64 64),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),(R Z4237 u120 120),(R Z7560 u64 64),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),Z5103,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2281,(R (R Z5600 u39 39) u103 103),Z2281,Z2281⟩⟩,⟨⟨Z256,Z3472,Z6720,Z256⟩,⟨(R u29 Z1050 29),Z4535,Z7799,(R u29 Z1050 29)⟩,⟨Z1763,Z5209,Z1763,Z1763⟩,⟨Z2435,(R Z5748 u120 120),Z2435,Z2435⟩⟩,⟨⟨Z479,Z3715,Z6949,Z479⟩,⟨(R u93 Z1293 93),Z4911,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1943,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6017,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4055,Z7311,(R u16 Z566 16)⟩,⟨Z1412,Z5000,Z1412,Z1412⟩,⟨Z2178,Z5445,Z2178,Z2178⟩,⟨(R u113 Z2927 113),(R Z6232 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3314 u120 120) u127 127),Z6562,Z87⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4308 u84 84),(R Z7632 u64 64),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1556 29),Z5127,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z290,Z3536,Z6799,Z290⟩,⟨(R Z1121 u24 24),Z4572,Z7844,(R Z1121 u24 24)⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨(R Z2486 u80 80),Z5800,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z501,Z3760,Z7029,Z501⟩,⟨Z1337,Z4930,Z1337,Z1337⟩,⟨Z1971,(R Z5346 u84 84),Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z6068,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z583 16),Z4104,Z7381,(R u16 Z583 16)⟩,⟨(R u60 Z1429 60),(R Z5025 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2212,(R Z5477 u120 120),Z2212,Z2212⟩,⟨Z2989,Z6358,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z6604,(R u65 Z125 65)⟩,⟨Z908,(R (R Z4391 u39 39) u103 103),Z7725,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),Z5150,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2328 109),Z5674,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z340,Z3596,Z6834,Z340⟩,⟨Z1161,(R (R Z4623 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1845,Z5258,Z1845,Z1845⟩,⟨(R u113 Z2515 113),Z5855,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z524,Z3810,Z7124,Z524⟩,⟨Z1357,Z4952,Z1357,Z1357⟩,⟨Z2067,(R Z5375 u84 84),Z2067,Z2067⟩,⟨Z2754,Z6118,Z2754,Z2754⟩⟩,⟨⟨(R Z614 u80 80),Z4164,Z7513,(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),Z5058,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,(R (R Z5524 u39 39) u103 103),Z2236,Z2236⟩,⟨(R u63 Z3016 63),(R Z6400 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3150 93) 109),Z6496,(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4215,Z7539,(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5081 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2258 60),Z5570,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z182,Z3424,Z6681,Z182⟩,⟨Z991,Z4487,(R Z7762 u64 64),Z991⟩,⟨Z1735,(R Z5194 u84 84),Z1735,Z1735⟩,⟨(R u109 Z2364 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3674,Z6875,(R u65 Z441 65)⟩,⟨(R u88 Z1229 88),Z4687,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1920 u103 103),(R (R Z5290 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),Z5993,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z551,Z3877,Z7246,Z551⟩,⟨Z1392,Z4980,Z1392,Z1392⟩,⟨Z2156,(R (R Z5413 u84 84) u120 120),Z2156,Z2156⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6194,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3208,Z6537,(R u1 Z44 1)⟩,⟨(R u16 Z780 16),Z4247,Z7581,(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2290,Z5606,Z2290,Z2290⟩⟩,⟨⟨(R Z269 u8 8),Z3493,Z6744,(R Z269 u8 8)⟩,⟨(R u93 Z1082 93),Z4548,(R Z7811 u64 64),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),(R (R Z5214 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u16 Z2450 16),(R (R Z5761 u39 39) u103 103),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z485,Z3722,Z6954,Z485⟩,⟨Z1315,Z4915,Z1315,Z1315⟩,⟨Z1948,(R Z5325 u84 84),Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6022,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4078,Z7316,(R u16 Z570 16)⟩,⟨Z1416,Z5006,Z1416,Z1416⟩,⟨Z2184,Z5455,Z2184,Z2184⟩,⟨Z2942,Z6252,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,(R Z6568 u64 64),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4332,Z7701,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5131,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2315 109),(R Z5648 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z298,Z3564,(R Z6805 u64 64),Z298⟩,⟨Z1131,Z4584,(R Z7848 u64 64),Z1131⟩,⟨(R u52 Z1826 52),Z5238,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u49 Z2497 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z505,Z3764,Z7049,Z505⟩,⟨Z1344,Z4935,Z1344,Z1344⟩,⟨Z1975,(R Z5357 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6076,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,Z4123,(R Z7394 u64 64),Z593⟩,⟨(R u60 Z1433 60),(R (R Z5031 u39 39) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2218,(R (R Z5486 u39 39) u103 103),Z2218,Z2218⟩,⟨(R Z2993 u124 124),Z6368,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,Z6620,(R u65 Z129 65)⟩,⟨(R Z931 u84 84),Z4415,(R Z7731 u64 64),(R Z931 u84 84)⟩,⟨(R u88 Z1643 88),Z5158,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2332 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u72 Z383 72),Z3619,(R Z6838 u64 64),(R u72 Z383 72)⟩,⟨(R Z1170 u24 24),(R (R Z4631 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1851,Z5262,Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z531,Z3826,Z7174,Z531⟩,⟨Z1362,Z4957,Z1362,Z1362⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5380 u84 84),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2777,Z6132,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4172,Z7518,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z5062,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,Z5532,Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),Z6412,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3180 u61 61) u64 64),Z6506,(R u65 Z30 65)⟩,⟨Z724,(R (R Z4224 u39 39) u103 103),Z7544,Z724⟩,⟨(R u93 Z1499 93),Z5090,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2264,(R Z5582 u120 120),Z2264,Z2264⟩⟩,⟨⟨(R u1 Z206 1),Z3452,Z6692,(R u1 Z206 1)⟩,⟨(R u52 Z998 52),Z4507,Z7771,(R u52 Z998 52)⟩,⟨Z1751,(R Z5198 u84 84),Z1751,Z1751⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5732,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z459,Z3690,(R Z6882 u64 64),Z459⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z4715 u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1930,(R Z5299 u120 120),Z1930,Z1930⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6000,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z558,Z3881,Z7268,Z558⟩,⟨Z1396,(R Z4987 u120 120),Z1396,Z1396⟩,⟨Z2160,Z5433,Z2160,Z2160⟩,⟨Z2843,Z6204,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6542,(R u65 Z64 65)⟩,⟨(R u16 Z787 16),(R Z4276 u84 84),Z7593,(R u16 Z787 16)⟩,⟨(R u93 Z1532 93),Z5116,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2294 u124 124),(R (R Z5617 u39 39) u103 103),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u72 Z277 72),Z3500,Z6757,(R u72 Z277 72)⟩,⟨Z1101,(R (R Z4557 u39 39) u103 103),Z7824,Z1101⟩,⟨(R Z1813 u103 103),(R Z5218 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2467,(R Z5770 u120 120),Z2467,Z2467⟩⟩,⟨⟨Z491,Z3735,(R Z6958 u64 64),Z491⟩,⟨Z1323,(R Z4921 u84 84),Z1323,Z1323⟩,⟨Z1956,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1956,Z1956⟩,⟨(R u60 (R u52 Z2639 52) 60),Z6036,(R u60 (R u52 Z2639 52) 60),(R u60 (R u52 Z2639 52) 60)⟩⟩,⟨⟨Z574,Z4084,Z7345,Z574⟩,⟨(R u60 Z1420 60),Z5012,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2188,(R Z5460 u120 120),Z2188,Z2188⟩,⟨(R u60 Z2950 60),Z6268,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,Z6576,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4340 u39 39) u103 103),Z7707,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5139,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2319 109),Z5656,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3574,Z6813,(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1135 88),Z4593,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u52 Z1830 52),Z5245,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2507 113),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z509,Z3773,Z7085,Z509⟩,⟨Z1348,(R Z4941 u84 84),Z1348,Z1348⟩,⟨Z2042,(R Z5364 u84 84),Z2042,Z2042⟩,⟨Z2731,Z6092,Z2731,Z2731⟩⟩,⟨⟨Z600,Z4147,Z7492,Z600⟩,⟨Z1445,(R Z5038 u120 120),Z1445,Z1445⟩,⟨Z2222,Z5497,Z2222,Z2222⟩,⟨(R Z2998 u124 124),Z6374,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3375,Z6636,Z161⟩,⟨Z936,(R (R Z4439 u39 39) u103 103),Z7737,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5165 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2336 45),(R Z5694 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3635,Z6844,(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 Z1178 88),(R (R (R Z4636 u39 39) u103 103) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1859,Z5268,Z1859,Z1859⟩,⟨(R u52 (R u49 Z2525 49) 52),Z5964,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨Z536,Z3833,(R Z7187 u64 64),Z536⟩,⟨Z1374,Z4961,Z1374,Z1374⟩,⟨(R u109 Z2110 109),(R (R Z5386 u84 84) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2781 u120 120),Z6142,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4183,Z7523,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5067,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2244,Z5536,Z2244,Z2244⟩,⟨(R (R Z3050 u124 124) u127 127),Z6420,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u60 (R u52 Z3061 52) 60),Z6436,(R u1 Z11 1)⟩,⟨(R u16 Z684 16),Z4199,Z7531,(R u16 Z684 16)⟩,⟨(R u93 Z1488 93),(R Z5074 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,Z5557,Z2249,Z2249⟩⟩,⟨⟨(R Z166 u8 8),Z3385,(R Z6650 u64 64),(R Z166 u8 8)⟩,⟨Z962,Z4451,Z7744,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5174 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),Z5711,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z406,Z3644,(R Z6855 u64 64),Z406⟩,⟨(R u88 Z1183 88),Z4652,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1868 u116 116),Z5278,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2531 49),Z5978,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z543,Z3861,Z7208,Z543⟩,⟨Z1383,Z4970,Z1383,Z1383⟩,⟨Z2133,(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),Z2133,Z2133⟩,⟨(R Z2786 u120 120),(R Z6168 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3196,Z6520,(R u1 Z37 1)⟩,⟨Z767,Z4232,(R Z7551 u64 64),Z767⟩,⟨(R u29 Z1504 29),Z5097,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,(R Z5594 u120 120),Z2275,Z2275⟩⟩,⟨⟨(R u65 Z233 65),Z3469,(R Z6706 u64 64),(R u65 Z233 65)⟩,⟨(R u52 Z1009 52),Z4527,Z7789,(R u52 Z1009 52)⟩,⟨Z1760,(R Z5203 u84 84),Z1760,Z1760⟩,⟨(R u109 Z2409 109),(R Z5739 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z472,Z3708,Z6918,Z472⟩,⟨(R u93 Z1286 93),Z4908,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1939,(R Z5316 u84 84),Z1939,Z1939⟩,⟨(R u49 Z2589 49),Z6012,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z563,Z3886,Z7307,Z563⟩,⟨Z1409,Z4995,Z1409,Z1409⟩,⟨Z2173,(R Z5439 u120 120),Z2173,Z2173⟩,⟨(R u49 Z2895 49),Z6224,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3311 u120 120) u124 124) u127 127),Z6558,(R u65 Z69 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4285 u84 84),Z7625,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1553,Z5121,Z1553,Z1553⟩,⟨(R u45 Z2302 45),(R (R Z5625 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u72 Z287 72),Z3528,Z6793,(R u72 Z287 72)⟩,⟨(R Z1118 u24 24),Z4564,Z7830,(R Z1118 u24 24)⟩,⟨Z1819,Z5226,Z1819,Z1819⟩,⟨(R Z2483 u80 80),(R (R Z5794 u39 39) u103 103),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z498,Z3756,Z7012,Z498⟩,⟨Z1333,Z4926,Z1333,Z1333⟩,⟨Z1966,(R Z5343 u84 84),Z1966,Z1966⟩,⟨(R u60 (R u52 Z2648 52) 60),Z6060,(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨Z580,Z4096,Z7358,Z580⟩,⟨(R u60 Z1426 60),(R (R Z5021 u39 39) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,(R (R Z5473 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2978,(R Z6292 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3337,Z6596,(R u65 Z116 65)⟩,⟨Z904,(R Z4356 u120 120),Z7715,Z904⟩,⟨(R u93 Z1593 93),(R Z5144 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2324 109),Z5670,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3589,Z6830,(R u72 Z331 72)⟩,⟨Z1146,(R Z4607 u120 120),Z1146,Z1146⟩,⟨(R u52 Z1835 52),Z5252,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u113 Z2512 113),Z5841,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z518,Z3799,Z7092,Z518⟩,⟨Z1354,(R Z4947 u84 84),Z1354,Z1354⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5371 u84 84),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2748,Z6106,Z2748,Z2748⟩⟩,⟨⟨Z611,(R (R Z4158 u39 39) u103 103),Z7499,Z611⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5047 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2230,(R Z5517 u120 120),Z2230,Z2230⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6392,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 (R u52 Z3072 52) 60),Z6444,(R u65 Z20 65)⟩,⟨Z696,Z4210,Z7536,Z696⟩,⟨(R u93 Z1492 93),(R Z5078 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2254 60),(R (R Z5564 u39 39) u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z176,Z3413,Z6676,Z176⟩,⟨(R Z985 u84 84),Z4471,(R Z7753 u64 64),(R Z985 u84 84)⟩,⟨Z1723,(R Z5183 u120 120),Z1723,Z1723⟩,⟨(R u109 Z2361 109),Z5719,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z429,Z3651,Z6865,Z429⟩,⟨Z1192,Z4667,Z1192,Z1192⟩,⟨(R u109 Z1905 109),(R (R Z5285 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),Z5989,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z547,Z3874,Z7240,Z547⟩,⟨Z1389,(R Z4975 u120 120),Z1389,Z1389⟩,⟨Z2150,(R Z5401 u84 84),Z2150,Z2150⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6184,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3202,Z6533,(R u1 Z41 1)⟩,⟨(R Z774 u80 80),(R Z4238 u120 120),Z7562,(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),Z5104,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2283,Z5601,Z2283,Z2283⟩⟩,⟨⟨Z257,Z3488,Z6727,Z257⟩,⟨(R u29 Z1051 29),Z4536,Z7801,(R u29 Z1051 29)⟩,⟨Z1765,Z5210,Z1765,Z1765⟩,⟨(R u16 Z2442 16),(R (R Z5753 u39 39) u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z480,Z3716,Z6950,Z480⟩,⟨Z1304,Z4912,Z1304,Z1304⟩,⟨Z1945,(R Z5320 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6018,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z567,Z4056,Z7312,Z567⟩,⟨Z1413,Z5003,Z1413,Z1413⟩,⟨Z2179,(R (R Z5446 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6238,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3315 u120 120) u124 124) u127 127),Z6564,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4319,Z7688,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5128,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5632,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z291,Z3538,Z6801,Z291⟩,⟨(R u88 Z1122 88),(R Z4575 u120 120),(R Z7845 u64 64),(R u88 Z1122 88)⟩,⟨Z1823,(R Z5231 u120 120),Z1823,Z1823⟩,⟨(R Z2487 u80 80),(R Z5803 u120 120),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z502,Z3761,(R Z7030 u64 64),Z502⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨Z1972,(R Z5350 u84 84),Z1972,Z1972⟩,⟨(R Z2705 u61 61),Z6070,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4107 u120 120),Z7390,(R u16 Z584 16)⟩,⟨Z1430,Z5027,Z1430,Z1430⟩,⟨Z2214,(R (R Z5481 u39 39) u103 103),Z2214,Z2214⟩,⟨Z2990,Z6360,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z6610,(R u65 Z126 65)⟩,⟨Z926,(R (R Z4392 u39 39) u103 103),Z7728,Z926⟩,⟨(R u88 Z1637 88),Z5152,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2329,(R Z5676 u120 120),Z2329,Z2329⟩⟩,⟨⟨Z343,Z3613,Z6835,Z343⟩,⟨Z1165,(R (R Z4624 u39 39) u103 103),Z1165,Z1165⟩,⟨Z1846,Z5259,Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R Z5858 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z525,Z3813,Z7126,Z525⟩,⟨Z1358,Z4953,Z1358,Z1358⟩,⟨(R u72 Z2069 72),(R Z5376 u84 84),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2757,Z6120,Z2757,Z2757⟩⟩,⟨⟨(R Z616 u80 80),Z4165,Z7514,(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z5059,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,Z5526,Z2237,Z2237⟩,⟨(R u63 Z3018 63),Z6406,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3151 93) 109),Z6498,(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4219,Z7541,(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5082 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2259 60),(R Z5573 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u72 Z185 72),Z3427,Z6682,(R u72 Z185 72)⟩,⟨Z992,Z4492,Z7764,Z992⟩,⟨Z1736,(R Z5195 u84 84),Z1736,Z1736⟩,⟨(R u109 Z2365 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,Z6876,(R u65 Z446 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4688,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1924,Z5292,Z1924,Z1924⟩,⟨Z2575,Z5994,Z2575,Z2575⟩⟩,⟨⟨Z555,Z3878,(R Z7247 u64 64),Z555⟩,⟨Z1393,Z4982,Z1393,Z1393⟩,⟨Z2157,Z5422,Z2157,Z2157⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6196,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3209,Z6538,(R u1 Z45 1)⟩,⟨(R u16 Z781 16),(R Z4256 u84 84),Z7583,(R u16 Z781 16)⟩,⟨(R u93 Z1529 93),Z5109,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2291 u124 124),Z5608,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3495,(R Z6747 u64 64),(R Z270 u8 8)⟩,⟨(R u93 Z1083 93),Z4553,(R Z7814 u64 64),(R u93 Z1083 93)⟩,⟨Z1789,Z5215,Z1789,Z1789⟩,⟨(R u16 Z2453 16),(R (R Z5762 u39 39) u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z486,Z3724,Z6955,Z486⟩,⟨Z1316,Z4916,Z1316,Z1316⟩,⟨Z1949,(R Z5328 u84 84),Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6024,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4079,Z7317,(R u16 Z571 16)⟩,⟨(R u60 Z1417 60),Z5007,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2185,(R (R Z5456 u39 39) u103 103),Z2185,Z2185⟩,⟨Z2946,Z6254,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z6572,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4336,Z7702,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5132,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2316 109),Z5653,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z300,Z3566,Z6807,Z300⟩,⟨(R u88 Z1132 88),(R (R Z4590 u39 39) u103 103),(R Z7851 u64 64),(R u88 Z1132 88)⟩,⟨Z1827,(R (R Z5239 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2498 49),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z506,Z3765,Z7054,Z506⟩,⟨Z1345,(R Z4937 u84 84),Z1345,Z1345⟩,⟨Z1976,(R (R Z5359 u84 84) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6082,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z594,Z4124,(R Z7397 u64 64),Z594⟩,⟨Z1434,(R (R (R Z5032 u39 39) u103 103) u120 120),Z1434,Z1434⟩,⟨Z2219,Z5488,Z2219,Z2219⟩,⟨(R Z2994 u124 124),Z6369,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z6624,(R u65 Z130 65)⟩,⟨(R Z932 u84 84),Z4427,(R Z7732 u64 64),(R Z932 u84 84)⟩,⟨Z1645,Z5159,Z1645,Z1645⟩,⟨(R u45 Z2333 45),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3620,Z6839,(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1172 u24 24),(R (R Z4632 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1853,Z5263,Z1853,Z1853⟩,⟨Z2522,Z5958,Z2522,Z2522⟩⟩,⟨⟨Z532,Z3827,Z7177,Z532⟩,⟨Z1368,(R (R Z4958 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2083,(R (R (R Z5382 u39 39) u84 84) u103 103),Z2083,Z2083⟩,⟨Z2778,Z6136,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4174 u120 120),Z7520,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5064,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,Z5533,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),Z6414,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3181 u61 61) u64 64),Z6508,(R u65 Z32 65)⟩,⟨(R u16 Z729 16),Z4227,(R Z7545 u64 64),(R u16 Z729 16)⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨Z2269,Z5587,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z221 65),Z3454,Z6693,(R u65 Z221 65)⟩,⟨(R u52 Z999 52),Z4515,Z7772,(R u52 Z999 52)⟩,⟨Z1753,(R Z5199 u84 84),Z1753,Z1753⟩,⟨(R u45 Z2386 45),Z5733,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z462,Z3691,Z6887,Z462⟩,⟨Z1254,Z4904,Z1254,Z1254⟩,⟨Z1931,Z5301,Z1931,Z1931⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6001,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z559,Z3882,(R Z7277 u64 64),Z559⟩,⟨Z1403,Z4989,Z1403,Z1403⟩,⟨Z2161,Z5434,Z2161,Z2161⟩,⟨(R u52 Z2846 52),Z6206,(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6544,(R u65 Z65 65)⟩,⟨(R u16 Z789 16),(R Z4277 u84 84),Z7607,(R u16 Z789 16)⟩,⟨(R u93 Z1533 93),Z5117,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2297 45),Z5618,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z281,Z3503,Z6760,Z281⟩,⟨Z1112,(R (R Z4558 u39 39) u103 103),Z7825,Z1112⟩,⟨(R Z1814 u103 103),Z5220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2469,(R Z5775 u120 120),Z2469,Z2469⟩⟩,⟨⟨Z492,Z3737,Z6984,Z492⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨Z1960,(R Z5338 u84 84),Z1960,Z1960⟩,⟨(R u60 (R u52 Z2642 52) 60),Z6038,(R u60 (R u52 Z2642 52) 60),(R u60 (R u52 Z2642 52) 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4087,Z7348,(R u16 Z576 16)⟩,⟨Z1421,(R (R Z5013 u39 39) u103 103),Z1421,Z1421⟩,⟨Z2189,Z5462,Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z6274,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3327,Z6582,(R u1 Z102 1)⟩,⟨Z883,Z4343,Z7708,Z883⟩,⟨(R u93 Z1581 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2320 109),Z5657,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3575,Z6814,(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1136 88),Z4595,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1831,Z5247,Z1831,Z1831⟩,⟨(R u113 Z2508 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z510,Z3774,Z7086,Z510⟩,⟨Z1349,(R Z4942 u84 84),Z1349,Z1349⟩,⟨Z2044,(R (R (R Z5365 u39 39) u84 84) u103 103),Z2044,Z2044⟩,⟨Z2734,Z6094,Z2734,Z2734⟩⟩,⟨⟨Z601,Z4148,Z7493,Z601⟩,⟨Z1451,Z5040,Z1451,Z1451⟩,⟨Z2223,(R Z5504 u120 120),Z2223,Z2223⟩,⟨Z2999,Z6376,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3376,Z6640,(R Z162 u8 8)⟩,⟨Z941,(R (R Z4440 u39 39) u103 103),Z7739,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5166 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2337 45),Z5696,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z392 72),Z3637,(R Z6847 u64 64),(R u72 Z392 72)⟩,⟨(R u88 Z1179 88),(R (R Z4643 u39 39) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1862,(R (R Z5269 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u52 (R u49 Z2526 49) 52),Z5966,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨Z538,Z3854,Z7204,Z538⟩,⟨Z1375,(R Z4962 u120 120),Z1375,Z1375⟩,⟨(R u109 Z2115 109),(R Z5388 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2782 u120 120),Z6150,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4184,Z7524,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2245 60),Z5540,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3051 u127 127),Z6422,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39299 ok39299)
