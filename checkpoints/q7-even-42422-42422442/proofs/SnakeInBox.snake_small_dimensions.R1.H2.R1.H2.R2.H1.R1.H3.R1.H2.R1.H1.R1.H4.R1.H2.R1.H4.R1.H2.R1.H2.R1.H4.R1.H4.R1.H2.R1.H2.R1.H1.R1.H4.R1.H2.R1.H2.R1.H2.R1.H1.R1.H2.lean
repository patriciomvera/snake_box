import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 7084369463003828371480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 114360216150052) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 114360349671456) (lf 7449927719) (lf 7449927719))) (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318390292645) (lf 139650862661696) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 17181573243) (lf 130305886871749) (lf 130305886871749)) (node (lf 24696963180) (lf 1098975077108449316) (lf 24696963180) (lf 24696963180))) (node (node (lf 18143082831885) (lf 16913031292) (lf 18143082831885) (lf 18143082831885)) (node (lf 103916265447573) (lf 7822284272944942678060) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 891809492369981448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023609) (lf 936857587298123844) (lf 2023609) (lf 2023609))) (node (node (lf 14429642887) (lf 105562780467216) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 1130533257969762312) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 6789077440436839301140) (lf 17114603743) (lf 17114603743)) (lf 3416479))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 9298122867041077215256) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 1130537658029604902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 114361557778464) (lf 7047028777) (lf 7047028777))) (node (node (lf 92919001325701) (lf 13087408144) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879669903) (lf 123159664394326) (lf 11879669903) (lf 11879669903)) (node (lf 7449862215) (lf 1108019656671526939) (lf 7449862215) (lf 7449862215)) (node (lf 64328208916533) (lf 9076861023945032040484) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 792713258540826760) (lf 954870334661230632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424767508503) (lf 9297978767246163886132) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761433) (lf 1062963870396416008) (lf 1761433) (lf 1761433)) (node (lf 2089211) (lf 8781695123058330501190) (lf 2089211) (lf 2089211))) (node (node (lf 10330428900450345582600) (lf 7084324422609508073488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548467) (lf 138002669092878) (lf 1548467) (lf 1548467)) (node (lf 17248821457) (lf 1153011674492731412) (lf 17248821457) (lf 17248821457)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 100067101294636) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512069) (lf 138002669436984) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 1098987168514752544) (lf 8389501035) (lf 8389501035))) (node (node (lf 909820592747806859) (lf 11275624488) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953460905) (lf 7379517376979811090472) (lf 12953460905) (lf 12953460905)) (node (lf 1728595) (lf 1153002877594271752) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 114361558761528) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645284720658) (lf 1144008874291871788) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1107986675685277862) (lf 9371846814931498893376) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608356753915930) (lf 1062926485121400844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 1818774) (lf 98966247473176) (lf 1818774) (lf 1818774)) (node (lf 16980123837) (lf 1130538756333289492) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1153051256911921172) (lf 1925315) (lf 1925315)) (lf 3260711))) (node (node (node (lf 4764852231) (lf 3195253) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 140754334285892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598604) (lf 1108016358136594464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918813498284261508) (lf 13423370312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 9298077839840896450600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 1107960283042938888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783975) (lf 1108015262517346412) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832446984199) (lf 1135017070347386952) (lf 47832446984199) (lf 47832446984199)) (node (lf 11511025036863824265240) (lf 9372081019704308629600) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 9076861010750892507148) (lf 6241820749) (lf 6241820749)) (lf 17249067233)) (node (node (lf 88255274378863047984037892) (lf 6641602569237720039448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 108856349032475) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 1044949472826425366) (lf 15906709733) (lf 15906709733)) (lf 3326265)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 9371765728147973521432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 1130534359360454692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 140748628738080) (lf 16040927463) (lf 16040927463))) (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 123158724870216) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1130537662458789992) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 1153022670682914852) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784712) (lf 774711497837576227) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702859460773) (lf 7527172396562072010796) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 140749300629512) (lf 14967038151) (lf 14967038151)) (node (lf 2007273) (lf 1062963874422947908) (lf 2007273) (lf 2007273))) (node (node (lf 18143619768341) (lf 117657408552976) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 140754333794312) (lf 12953526425) (lf 12953526425)) (node (lf 2089183) (lf 828743699054985236) (lf 2089183) (lf 2089183)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 138001864065092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 1098979471933243424) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261177481) (lf 1135014318145765392) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468623) (lf 139653010145376) (lf 16040468623) (lf 16040468623)) (node (lf 1504262753647902734) (lf 6789032397843495747592) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16980549875) (lf 1044931881714122790) (lf 16980549875) (lf 16980549875))) (node (node (lf 936845489248239752) (lf 1144006675268616232) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93696104730989123407855638) (lf 9298077846437966217268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745049) (lf 1153049057083326472) (lf 1745049) (lf 1745049)) (node (lf 14020088513050675347516) (lf 1062977069367787624) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101715094462601) (lf 9371720687753653223440) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 137998641659924) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 7305739396888977145876) (lf 942183) (lf 942183)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 116559775957036) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 1130537659237564472) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 129756331606048) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217707533) (lf 13087637548) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751766673) (lf 9297978760649094119464) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309199059) (lf 1153003977105915912) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 1044942877501489220) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 792723703766220812) (lf 2056413) (lf 2056413)) (lf 115457101795695841518534718)) (node (node (lf 53328528744465) (lf 112160387203096) (lf 53328528744465) (lf 53328528744465)) (node (lf 1135012671898681516) (lf 138000521674774) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8929278100447367282850) (lf 828744798566613014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440941))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (node (lf 1417387) (lf 112162400469046) (lf 1417387) (lf 1417387)) (node (lf 15772262603) (lf 1130533262130511942) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 140753998102560) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401540) (lf 14228414548) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864357) (lf 9298122875837170237480) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416773) (lf 6789140484234552836104) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 1153029269094957112) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238889312262) (lf 1135030264486920288) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 138005084799003) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 738668406630514702) (lf 16980386013) (lf 16980386013)) (lf 17249050817)) (node (node (lf 95119098552453) (lf 7895981166252251250712) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620096901296) (lf 138004547862560) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 96768029392928) (lf 16443613413) (lf 16443613413)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 8265006119719660945432) (lf 11342766215) (lf 11342766215)) (node (lf 112713432342661) (lf 138000521805862) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 13960085536) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 117661435084876) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130537662727225452) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 8781541981979301953572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 864783498371137576) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 8781478916191355863048) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105529) (lf 9076861041537218084932) (lf 2105529) (lf 2105529))) (node (node (lf 31338296188951) (lf 6641584550441164013584) (lf 31338296188951) (lf 31338296188951)) (node (lf 499763) (lf 138000521592844) (lf 499763) (lf 499763)) (node (lf 1585320401457348640) (lf 1044916484389994516) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 109962437656616) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 138004548419692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 114362363183136) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 756694357796782104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96768433111182) (lf 8264916056523206393896) (lf 96768433111182) (lf 96768433111182)) (node (lf 123709085556937) (lf 6051198663690790535176) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706483601589) (lf 1153022670817132582) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 900814494413422636) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008923978503880856) (lf 1153002877862707212) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224719085) (lf 1108015264664830060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268876937) (lf 7379517363785671557136) (lf 10268876937) (lf 10268876937)) (node (lf 4362575925) (lf 1130504671472320532) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 936856484565254164) (lf 1990885) (lf 1990885)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222793) (lf 139649520484396) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399365) (lf 1130512371275055172) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 1062977062656868384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 12215148598) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 9371810772940340330536) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 828737101985218568) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 1062958375522631750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810731505810817156) (lf 1008913531129298998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558569) (lf 9298167929425630068808) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 8560036924712169029644) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1130538756467507222) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1098960780235374614) (lf 7047258181) (lf 7047258181)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 1925291) (lf 138550679928886) (lf 1925291) (lf 1925291)) (node (lf 59928551710789) (lf 140750776483867) (lf 59928551710789) (lf 59928551710789)) (node (lf 909419) (lf 8560036937906308562980) (lf 909419) (lf 909419))) (node (node (lf 9731956875) (lf 14362001475) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 6715425585324827770924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 792724803009429512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 1062963873617641528) (lf 16577896681) (lf 16577896681))) (node (node (lf 10268893319) (lf 6715299469142098378768) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 137997836353544) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232471756) (lf 1107963581577822222) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 125905424130181) (lf 6715425574329711493144) (lf 125905424130181) (lf 125905424130181)) (node (lf 1597507) (lf 135248185573408) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1044925280483049504) (lf 16443547813) (lf 16443547813)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 7896125281440327368728) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 138002669289510) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 135251742343200) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325703) (lf 1597475) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488486540) (lf 117661971955796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 140754334613612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64329148440629) (lf 1098992669294493732) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 97316510998665) (lf 900827139132686376) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 1761493) (lf 1153029265873731592) (lf 1761493) (lf 1761493)) (node (lf 1024123) (lf 1062963874557165638) (lf 1024123) (lf 1024123))) (node (node (lf 31337759285257) (lf 8264898028930557345808) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 140754333827084) (lf 516123) (lf 516123)) (node (lf 15101321425) (lf 140747420729364) (lf 15101321425) (lf 15101321425)) (lf 3260685))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 17181925552) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 140750642249760) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 900809545872900120) (lf 1006739467) (lf 1006739467)) (node (lf 130853293572238) (lf 7379508369780556333096) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912656949392) (lf 936830095480487944) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443547861) (lf 1153049059096592422) (lf 16443547861) (lf 16443547861))) (node (node (lf 945853788350218387) (lf 1008900885470511148) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669463) (lf 7896125297933001785398) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 828739301008474124) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 9076870070726705397868) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221203) (lf 9298077826646756917264) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 1130531059751780372) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 1044949472692207636) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 112162266251316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15638077641) (lf 1130533261996294212) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590605) (lf 1071986461069115424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787525) (lf 12886237248) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 8265042157312772997160) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1044909887320227848) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086115580952630) (lf 129756332163180) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 954862087049461892) (lf 1008913531800387648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542169) (lf 9298113888429124780108) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (lf 1148555360443678942)) (node (node (lf 1466531) (lf 7084306412609045069848) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568160) (lf 137999849668640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 936838892513165334) (lf 7315693605) (lf 7315693605)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 116561118134336) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12249124504285601153036) (lf 138004682899566) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718439) (lf 891809494249029668) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171595) (lf 15033172035) (lf 1171595) (lf 1171595)) (node (lf 134702591025331) (lf 9297969755648862617644) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672326) (lf 8781397851398063046664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105591) (lf 1153049060304551992) (lf 2105591) (lf 2105591))) (node (node (lf 118209782161559) (lf 92368640737296) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703145) (lf 1130511267736879112) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 140749300678670) (lf 8523620447) (lf 8523620447)) (lf 3260675)) (node (node (lf 6641602578041397330052) (lf 7896017195049270280216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 138000521789476) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 140748494503968) (lf 7449944167) (lf 7449944167)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 138002669273124) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1044926379994693664) (lf 7986798663) (lf 7986798663))) (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 112163608428616) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 17181925584) (lf 112713566560397) (lf 112713566560397)) (node (lf 24696963176) (lf 140749300858916) (lf 24696963176) (lf 24696963176))) (node (node (lf 18143082831881) (lf 17046986878) (lf 18143082831881) (lf 18143082831881)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 114361021562888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985321) (lf 8781541999571487998020) (lf 17248985321) (lf 17248985321))) (node (node (lf 14429905047) (lf 109960827043856) (lf 14429905047) (lf 14429905047)) (node (lf 12416622745) (lf 1130534357481406472) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 1153003977911222292) (lf 1843423) (lf 1843423)) (lf 3449251))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9298167903037351002136) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 1130538757541249062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282128667113555558440) (lf 1044936275599491104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261111941) (lf 900827137522073616) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040468651) (lf 138552827412566) (lf 16040468651) (lf 16040468651)) (node (lf 7449665551) (lf 1130538762775740532) (lf 7449665551) (lf 7449665551)) (node (lf 13724936101522781798484) (lf 1153051257985663012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936828446616682632) (lf 963862690173468712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 9371765743541136310324) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843413) (lf 140751448113160) (lf 1843413) (lf 1843413)) (node (lf 2056435) (lf 1153049061244076102) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 7527046280379342618640) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1130531059349127182) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942032) (lf 114361021661204) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 105564659515436) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 1130531062167699512) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 1107994367903711264) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (node (lf 11879653521) (lf 7822239234749645635624) (lf 11879653521) (lf 11879653521)) (node (lf 5839167571) (lf 675614713043927048) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 1044936280431722552) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83418980840614172431630340) (lf 819754092724666420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675685277846) (lf 7896125303430559924288) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827037) (lf 1098955282677235724) (lf 1827037) (lf 1827037)) (lf 14093884496544902529118)) (node (node (lf 1818766) (lf 100065759117336) (lf 1818766) (lf 1818766)) (node (lf 12685058221) (lf 140747420688404) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3228021) (lf 2617434119) (lf 2617434119)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 114362497417243) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 140753461166112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7527046280383705464964) (lf 13691543628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 9371864816135868874792) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 140746615422984) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783959) (lf 140753327489132) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632912558071889926) (lf 1008918479804039244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511056563710483300376) (lf 137998641618964) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369941) (lf 1153051256375050252) (lf 8389369941) (lf 8389369941)) (lf 17249067201)) (node (node (lf 88255274414891845003001860) (lf 6715389545532692463640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728433) (lf 138001997414432) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443580645) (lf 140751448227862) (lf 16443580645) (lf 16443580645)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 7527136356769936703512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1130537657895387172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 101166881374240) (lf 16577798375) (lf 16577798375))) (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 138551887888456) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1130538761970434152) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 936856485638996004) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971768328) (lf 774711505823563816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702322458773) (lf 8265042159511796252716) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 936849886690082824) (lf 16577650887) (lf 16577650887)) (node (lf 2007225) (lf 1098992671441977412) (lf 2007225) (lf 2007225))) (node (node (lf 13745439023113) (lf 123154966773776) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 1130484879725854732) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 882786895388737556) (lf 1843297) (lf 1843297)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 98967321215016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 138001998282822) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241449) (lf 1107986671322202144) (lf 15638241449) (lf 15638241449))) (node (node (lf 110512261243017) (lf 10939990040) (lf 110512261243017) (lf 110512261243017)) (node (lf 11476983951) (lf 139654889193596) (lf 11476983951) (lf 11476983951)) (node (lf 1504262754990112782) (lf 8559919828922833928200) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16443662549) (lf 140749300875302) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 8265105214304626065460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843401) (lf 9076861008551869251592) (lf 1843401) (lf 1843401)) (node (lf 14020088513050675216444) (lf 1099005866386817128) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10268893321) (lf 6715425569931664982032) (lf 10268893321) (lf 10268893321)) (node (lf 2056363) (lf 1130493676355878932) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 936849887495389204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 117659287601196) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 1130538758749208632) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 134154378182688) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797105876965343236) (lf 12080930868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751733905) (lf 9371765736944066543656) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 738665108095631368) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260759) (lf 140750643134532) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516071190661) (lf 954870335466537012) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 9371954901322555981888) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 936838891842076684) (lf 1827027) (lf 1827027)) (lf 141304358953199)) (node (node (lf 53330676293657) (lf 116558433779736) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592311) (lf 138002669158422) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 891795194289324054) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 10134560903) (lf 3162487) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 116560447045686) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 792724804888477732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 9298167911833444024360) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295802005) (lf 936838891573641224) (lf 14295802005) (lf 14295802005)) (node (lf 140204310421687) (lf 936857586492817464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10268893331) (lf 83572547584016) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 138005219033115) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 891790796242812942) (lf 14832804045) (lf 14832804045)) (lf 141304224555201)) (node (node (lf 125905692598437) (lf 8264916047727113371672) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 138004682096672) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 828752495148040224) (lf 15906676933) (lf 15906676933)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 9298023787849274884120) (lf 15503532199) (lf 15503532199)) (node (lf 125908377215173) (lf 1130504672680280102) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 127555160834080) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869320014209030) (lf 3473791) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6936768500368374268044) (lf 123158993305676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1108015258624950299) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1044949473765949476) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015049) (lf 900812289282998307) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002839869819446395028) (lf 9298167914032467279916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1153022668803866632) (lf 122609976533143) (lf 122609976533143)) (node (lf 1908921) (lf 1153051260133146692) (lf 1908921) (lf 1908921))) (node (node (lf 31337759301641) (lf 6715371526736136437776) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 1130512367516958732) (lf 499755) (lf 499755)) (node (lf 1585320401457348640) (lf 1062930883167911956) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 112161460944936) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575395639430) (lf 138004682637422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 1044942872669356064) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7379454317793297612932) (lf 774708756306296856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130853696258214) (lf 9371720700947792756776) (lf 130853696258214) (lf 130853696258214)) (node (lf 114912724066449) (lf 6789068426640514777096) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549861) (lf 936857585284857894) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 900827139401121836) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 738667307118886924) (lf 778333) (lf 778333)) (node (lf 141304224653501) (lf 140753327751276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393365) (lf 9371765723749927010320) (lf 12416393365) (lf 12416393365)) (node (lf 4362575917) (lf 1130511268542185492) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 936857584076898324) (lf 1876163) (lf 1876163)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 100067638165556) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 114362363183131) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 1099005860212703264) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 12214362166) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717969971) (lf 7527172394363048755240) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 882780298318970888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390102) (lf 1071965574777389126) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 954846693886673028) (lf 900827140743299136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 9371954905720602493000) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 891809492638416908) (lf 2056403) (lf 2056403)) (lf 1153061709118619886)) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 35738356228129) (lf 140747555692566) (lf 35738356228129) (lf 35738356228129)) (node (lf 7047258149) (lf 1107967979624333334) (lf 7047258149) (lf 7047258149)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3309943) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 140754334302278) (lf 42336231399437) (lf 42336231399437)) (node (lf 909415) (lf 1153012775078117412) (lf 909415) (lf 909415))) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 6789149491433807593480) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 1071971072872398904) (lf 2023669) (lf 2023669))) (node (node (lf 12282175639) (lf 7379382255796850196496) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 1130494775062216712) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826911) (lf 140747018076174) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 138005219033120) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1062939679260966944) (lf 15369543845) (lf 15369543845)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 9298077831044803428376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 1130531060959739942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 17181311008) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 878285499884830736) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709974640019669132) (lf 123159530176596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130537662861443182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300565) (lf 1107999868549251108) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114908697043081) (lf 918826688060915747) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 7822239241346715402292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843415) (lf 936857583271591944) (lf 1843415) (lf 1843415)) (node (lf 1040507) (lf 1098992671576195142) (lf 1040507) (lf 1040507))) (node (node (lf 31338296188937) (lf 9297915697060171284496) (lf 31338296188937) (lf 31338296188937)) (node (lf 1007679) (lf 137998239006734) (lf 1007679) (lf 1007679)) (node (lf 17248821471) (lf 792723704303091732) (lf 17248821471) (lf 17248821471)) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222823) (lf 138549740404776) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259986953) (lf 1130511270958104632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 114362497417248) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 954852741401444376) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 8264952085320225423400) (lf 11879686313) (lf 11879686313)) (node (lf 123159329734800) (lf 8559955857719852957704) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443547829) (lf 9003074048749571244070) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9298167919530025418806) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 891789696731185164) (lf 778323) (lf 778323)) (node (lf 9445872513900345000124) (lf 9076897092324469669996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221195) (lf 9298167898639304491024) (lf 221195) (lf 221195)) (node (lf 8389107757) (lf 1130533258775068692) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1098992668220751892) (lf 1892547) (lf 1892547)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399305) (lf 1130534361507938372) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590573) (lf 1099008059235991584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 9298059825442386935848) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 1062924286098145288) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783987) (lf 130855843790958) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087250813060) (lf 918844288233209928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638497305) (lf 9298167931624653324364) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 1153022669072302092) (lf 6510321749) (lf 6510321749)) (lf 17249067261)) (node (node (lf 1351717) (lf 7379454317788934766616) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702560) (lf 16845766688) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852564549) (lf 936856484699471894) (lf 7852564549) (lf 7852564549)) (lf 3178809))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 11068532857727317475340) (lf 117660629778496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 138005085552756) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 114361021792292) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1171591) (lf 15033983072) (lf 1171591) (lf 1171591)) (node (lf 99517816152213) (lf 7084369473998944649260) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 1153012773199069192) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001657) (lf 9076861034940148318264) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 106115288703129) (lf 1130512367248523272) (lf 106115288703129) (lf 106115288703129)) (node (lf 778327) (lf 1062963870799069198) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 8412526040113757855906) (lf 8264952076524132401176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1130504672546062372) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 96768163627040) (lf 7986815079) (lf 7986815079)) (lf 3227973))))) (node (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 10846928731713944436742) (lf 8264961083723387158552) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 1130531060825522212) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1062940778772611104) (lf 7986798631) (lf 7986798631))) (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1130533264412213352) (lf 121510062301381) (lf 121510062301381)) (node (lf 24696946792) (lf 936849888569131044) (lf 24696946792) (lf 24696946792))) (node (node (lf 18143082815497) (lf 17046683715) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702591025317) (lf 9298023798844391161900) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134471) (lf 1044931879700856840) (lf 14430134471) (lf 14430134471)) (node (lf 2105589) (lf 1153030369411907652) (lf 2105589) (lf 2105589))) (node (node (lf 7896026202252887867526) (lf 112159850332176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288604825) (lf 1130537656016338952) (lf 106115288604825) (lf 106115288604825)) (node (lf 17114587351) (lf 747678904554356756) (lf 17114587351) (lf 17114587351)) (lf 3482023))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 9371954879332323426328) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 140754334040102) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1062950674377408544) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001391241) (lf 918841536031588368) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879637135) (lf 139652339056726) (lf 11879637135) (lf 11879637135)) (node (lf 1504262754990112838) (lf 140754334679156) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 13724936101522781798452) (lf 9076897052742051069988) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 936845489248256140) (lf 1008913530189774888) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93694038668630720082395158) (lf 8265006135112823734324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745097) (lf 8707908112678497615880) (lf 1745097) (lf 1745097)) (node (lf 2056427) (lf 9076861042636729712710) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 8264916043329066860560) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 140754333843470) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 1062946279015677972) (lf 843877) (lf 843877)) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 109962706092076) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399367) (lf 1130533261190987832) (lf 14027399367) (lf 14027399367)) (node (lf 68726792478797) (lf 140750776483872) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42332338626571) (lf 11544059948) (lf 42332338626571) (lf 42332338626571)) (node (lf 12953460881) (lf 7896026211044618059816) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 6789077433839769534472) (lf 5839151123) (lf 5839151123)) (node (lf 134705544077493) (lf 140749837828152) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981059645284720644) (lf 864790095440904244) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1107986675685179542) (lf 8265105220901695832128) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810643) (lf 1107962482066194444) (lf 1810643) (lf 1810643)) (lf 14093884496544902398014)) (node (node (lf 14899396750) (lf 105563317338136) (lf 14899396750) (lf 14899396750)) (node (lf 16980091061) (lf 140747421474836) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 747680004065984534) (lf 1990851) (lf 1990851)) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 138002669551686) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1108019656671526944) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891648401546) (lf 13690830915) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 9298113868637915480104) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916741) (lf 6125057697579801018376) (lf 14295916741) (lf 14295916741)) (node (lf 17114783927) (lf 140753461706862) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777027746147745798) (lf 1135019269370642508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115288719541) (lf 137999849668635) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 6051198666989325418510) (lf 8389369933) (lf 8389369933)) (lf 141304358772929)) (node (node (lf 88255274414894044026257412) (lf 7084324427007554584600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 16846028832) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241477) (lf 9076861016248450646038) (lf 15638241477) (lf 15638241477)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 7822284261949826400280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 1130538757407031332) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 107763951239200) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 139651399532616) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 140754334580840) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 936857585150640164) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 810740302842593320) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 7822338316140471222316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 8560117987306438590472) (lf 14430036119) (lf 14430036119)) (node (lf 2105577) (lf 140751448604740) (lf 2105577) (lf 2105577))) (node (node (lf 31337759301653) (lf 138548129792016) (lf 31337759301653) (lf 31337759301653)) (node (lf 7084382990303170461848) (lf 675616911731638284) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 193520556818524) (lf 891794094777696276) (lf 193520556818524) (lf 193520556818524)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 100066832859176) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 16846028976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638012073) (lf 140749836845088) (lf 15638012073) (lf 15638012073))) (node (node (lf 6198790635083801870468) (lf 10201096216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040419471) (lf 7379472340983537303592) (lf 16040419471) (lf 16040419471)) (node (lf 1504262754990080014) (lf 5534689829625983565832) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16443662517) (lf 8560118003799113007142) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 9298167918430513791028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843353) (lf 1153052355618258952) (lf 1843353) (lf 1843353)) (node (lf 14020088513050138345532) (lf 140753059315816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416393367) (lf 8264952072126085890064) (lf 12416393367) (lf 12416393367)) (node (lf 137451571396778) (lf 1130494775867523092) (lf 137451571396778) (lf 137451571396778)) (node (lf 1892581) (lf 8707691946493453205524) (lf 1892581) (lf 1892581)) (lf 3326231))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 123156845821996) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 140754334187576) (lf 13490512009) (lf 13490512009)) (node (lf 8389500973) (lf 135253889826848) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 12080144436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446778294416) (lf 7896071247040891846696) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16309215443) (lf 747672307484590088) (lf 16309215443) (lf 16309215443)) (node (lf 65428660084791) (lf 114362498285638) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117110136316053) (lf 1144013272338382900) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813353) (lf 9372081002112122585152) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 1153011673955860492) (lf 1827019) (lf 1827019)) (lf 141304358887647)) (node (node (lf 53330676293649) (lf 117657945423896) (lf 53330676293649) (lf 53330676293649)) (node (lf 8523358271) (lf 1130531059885998102) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 114359275880470) (lf 7315726437) (lf 7315726437)) (lf 3522861))) (node (node (node (lf 11208302727) (lf 3211639) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 117659958689846) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1130537660177088582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 6789149506826970382372) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 14228676692) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 9371954888128416448552) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 8560027915313891016712) (lf 16443416725) (lf 16443416725)) (node (lf 9372058511608756486326) (lf 1153030368606601272) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615582834835) (lf 6198790635077291409424) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719529) (lf 1130484879457419272) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 114358739009550) (lf 16980353237) (lf 16980353237)) (lf 17248821441)) (node (node (lf 99517145063557) (lf 9297933715856727310360) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441906352) (lf 138005084799008) (lf 140750441906352) (lf 140750441906352)) (node (lf 15906676901) (lf 891802890870751264) (lf 15906676901) (lf 15906676901)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 127004935774343) (lf 9371810764144247308312) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377247941) (lf 1130511269750145062) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 129754184122400) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209028) (lf 3506559) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8707709976289488486564) (lf 138552156323916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1108015258960576620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329415253) (lf 1062963872275464228) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697059465) (lf 900812295390167080) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 9371954890327439704108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 936856483759947784) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 1153052359644790852) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 18143619751945) (lf 7379454313390888255504) (lf 18143619751945) (lf 18143619751945)) (node (lf 516147) (lf 138002669076492) (lf 516147) (lf 516147)) (node (lf 193520556818464) (lf 1098959680723746836) (lf 193520556818464) (lf 193520556818464)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 138005085290612) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1098986069003108384) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399558) (lf 810737553325326360) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130853696258190) (lf 6715425583125804515368) (lf 130853696258190) (lf 130853696258190)) (node (lf 123709085556881) (lf 7231790284410349322248) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549845) (lf 1062963872409681958) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9298023804341949300790) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 747674506507845644) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 140753461969006) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416393353) (lf 9298023783451228373008) (lf 12416393353) (lf 12416393353)) (node (lf 8389140541) (lf 1130512368053829652) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 8560181044298291658772) (lf 1876131) (lf 1876131)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 105565196386356) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012101) (lf 138002669535300) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 1108013059601661984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 13087719478) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 7822320299542938452008) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 891787497707929608) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386258998) (lf 140750777352262) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 954862087250813074) (lf 954868685058244672) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772715033) (lf 7896161338824648720460) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 114361021595660) (lf 2056395) (lf 2056395)) (lf 1153061709118619870)) (node (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568160) (lf 140754333909014) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 140747554947094) (lf 7852630117) (lf 7852630117)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3342711) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 109964048269376) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 138004280246376) (lf 59929625468997) (lf 59929625468997)) (node (lf 1040495) (lf 828759099465728036) (lf 1040495) (lf 1040495))) (node (node (lf 9731956871) (lf 15033172003) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 8560036922513145774088) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896633) (lf 140751448506424) (lf 16577896633) (lf 16577896633))) (node (node (lf 14429659287) (lf 7526956208386795044880) (lf 14429659287) (lf 14429659287)) (node (lf 12416639145) (lf 138000521560072) (lf 12416639145) (lf 12416639145)) (node (lf 6510338135) (lf 792723703900438542) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 125906229502117) (lf 7379508360984463310872) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 17181925408) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 1098968476816801824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 1130533259983028262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 882806686598234144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454789) (lf 10939924496) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488437388) (lf 138552693194836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1130538762373087342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329300533) (lf 140751448342564) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114910844559501) (lf 918841537642201128) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772698647) (lf 7896026217641687826484) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255833) (lf 1153030365385375752) (lf 15101255833) (lf 15101255833)) (node (lf 1007723) (lf 1107999870830952518) (lf 1007723) (lf 1007723))) (node (node (lf 10330320810210796666888) (lf 9371702673355143708688) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 417835) (lf 1130494775464869902) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 936838892378947604) (lf 15101305041) (lf 15101305041)) (lf 3490065))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 891813885987192859) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1044943972181000224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 1134990677302861848) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 9297969753449839362088) (lf 12953460909) (lf 12953460909)) (node (lf 123159329702032) (lf 8707529810309797806088) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443416757) (lf 9076861025044543668262) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 1135001675037114412) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 9371954895824997842998) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 114358604791820) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 1153055660864077932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1228942) (lf 92369177608216) (lf 1228942) (lf 1228942)) (node (lf 12953559221) (lf 1130534358286712852) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 140751448211476) (lf 1892515) (lf 1892515)) (lf 3162407))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 8560081976655523119240) (lf 117659824472116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 1130537660042870852) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 1108015258624950304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 13087801408) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 9371846801737359360040) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1071931485487104008) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 17181573296) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 954873083104755784) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 8265105231896812109908) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 1062963870664851468) (lf 6510321741) (lf 6510321741)) (lf 141304359002337)) (node (node (lf 29140078370853) (lf 8264898033328603856920) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669792) (lf 138001057775648) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564517) (lf 936857584211116054) (lf 7852564517) (lf 7852564517)) (lf 3211577))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 123158187999296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323595) (lf 138005219770486) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976937) (lf 1044931881579905060) (lf 7449976937) (lf 7449976937))) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 8264961094718503436332) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 828759097586679816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023657) (lf 1153051259327840312) (lf 2023657) (lf 2023657))) (node (node (lf 14429642899) (lf 98965710602256) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 138002669043720) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 9076861011850404134926) (lf 8523604055) (lf 8523604055)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 9297969744653746339864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1130511269615927332) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 828753594659684384) (lf 7047274567) (lf 7047274567)) (lf 3293509))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 10847144912192706764834) (lf 9297978751853001097240) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681079912863791333380) (lf 1130533259848810532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1107976775717404704) (lf 6912794663) (lf 6912794663))) (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 117661166649416) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1130534363923857512) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 8560118002699601379364) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784716) (lf 17047249022) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103915996881045) (lf 9371810775139363586092) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 1062946278210371592) (lf 14430134423) (lf 14430134423)) (node (lf 17248985273) (lf 1044949475913433156) (lf 17248985273) (lf 17248985273))) (node (node (lf 1253401) (lf 116557896908816) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 1130538755527983112) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 96766955618324) (lf 1827031) (lf 1827031)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 9372080980121890029592) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839069255) (lf 138001058758712) (lf 5839069255) (lf 5839069255)) (node (lf 15638257833) (lf 1071957873766367264) (lf 15638257833) (lf 15638257833))) (node (node (lf 110511187435657) (lf 954852740864573456) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468647) (lf 138553498501216) (lf 16040468647) (lf 16040468647)) (node (lf 1504253957554880526) (lf 140754334695542) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 13724904574675183108148) (lf 828759099599945766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936845489248256136) (lf 1134999476013858856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730989123407855654) (lf 9298023803242437673012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295834777) (lf 9003056017858387312648) (lf 14295834777) (lf 14295834777)) (node (lf 2072701) (lf 1153052359779008582) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 9297933711458680799248) (lf 10268893333) (lf 10268893333)) (node (lf 1466539) (lf 81366008160276) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 7231952420594004721684) (lf 942181) (lf 942181)) (lf 3162391))) (node (node (node (lf 10000375941) (lf 3260771) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 112161729380396) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 1130534360702631992) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 127557308317728) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740152582149) (lf 11543273516) (lf 24740152582149) (lf 24740152582149)) (node (lf 106114751766697) (lf 8264961092519480180776) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 936831194992132104) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 891820490170613828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516071190675) (lf 900818892459933748) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986125593821334) (lf 9298122889031309770816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 140746883858444) (lf 1810635) (lf 1810635)) (lf 14093884496544365527102)) (node (node (lf 35736342700049) (lf 109961363914776) (lf 35736342700049) (lf 35736342700049)) (node (lf 16980091053) (lf 140754333892628) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 96767089836054) (lf 1990819) (lf 1990819)) (lf 3391789))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 7181017131) (lf 109963377180726) (lf 7181017131) (lf 7181017131)) (node (lf 876619) (lf 1130531063107223622) (lf 876619) (lf 876619)) (node (lf 1135037413930401964) (lf 140753863868448) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 8265105207707556298792) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 792723703497785352) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 936856486981173304) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 1135030262339436640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 16846028827) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305037) (lf 675618011578810382) (lf 15101305037) (lf 15101305037)) (lf 17249050849)) (node (node (lf 99517413531813) (lf 7527046284777389129752) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115490054320) (lf 138004279394336) (lf 106115490054320) (lf 106115490054320)) (node (lf 15638241445) (lf 747687700647411744) (lf 15638241445) (lf 15638241445)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 1204357) (lf 1204357)) (node (lf 12282306727) (lf 7896071238244798824472) (lf 12282306727) (lf 12282306727)) (node (lf 125907840344261) (lf 140754334023716) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 108863462883360) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 116561923440716) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 1130534364192292972) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 8560181053094384680996) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015053) (lf 819747502097350696) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 8707691939896383438856) (lf 16577650839) (lf 16577650839)) (node (lf 17248886969) (lf 1153049061109858372) (lf 17248886969) (lf 17248886969))) (node (node (lf 18143619768329) (lf 139647641436176) (lf 18143619768329) (lf 18143619768329)) (node (lf 516157) (lf 1130494775330652172) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 114359141662740) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 138004279984232) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 891820483057057824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040386703) (lf 7527046293573482151976) (lf 16040386703) (lf 16040386703)) (node (lf 12322920488879004368910) (lf 666607513789169672) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104664576181) (lf 8707691956389057855526) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 9371954894725486215220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1646745) (lf 936830095748923404) (lf 1646745) (lf 1646745)) (node (lf 114852565098911132447113276) (lf 1099008065410072684) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101715094446217) (lf 9297969740255699828752) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 138000521658388) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1153022669609173012) (lf 1925349) (lf 1925349)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 138550008840236) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 891820483057057819) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 17181573152) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 96766150311944) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 1044943977013116998) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283269) (lf 900827140072210486) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 9298077857433082495048) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 6789149493632830849036) (lf 2056415) (lf 2056415)) (lf 140204310388959)) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 1130534358420930582) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 1044917583901622294) (lf 7852597349) (lf 7852597349)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1400971) (lf 123157516910646) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 1130538759688732742) (lf 1679437) (lf 1679437)) (node (lf 8523735147) (lf 936839992964333604) (lf 8523735147) (lf 8523735147))) (node (node (lf 9731956875) (lf 14362632278) (lf 9731956875) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 9372080988917983051816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1153011673687425032) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 1044949475108126776) (lf 17249001717) (lf 17249001717))) (node (node (lf 118207768879251) (lf 6641512492847125954576) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 1130485978969063432) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353229) (lf 1062927584633028622) (lf 16980353229) (lf 16980353229)) (lf 1157564759124213952)) (node (node (lf 125906229469349) (lf 9371720692151699734552) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441873584) (lf 135247849324571) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443547845) (lf 114360215437344) (lf 16443547845) (lf 16443547845)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 7822338305145354944536) (lf 12282290311) (lf 12282290311)) (node (lf 117111747289221) (lf 1130512369261789222) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 134152230699040) (lf 16577781959) (lf 16577781959))) (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707655931444491223180) (lf 139651667968076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1130538762238869612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 1071971071530221604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114910844559503) (lf 900812289283219496) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424645268) (lf 9372080991117006307372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1044949476047650886) (lf 2056315) (lf 2056315))) (node (node (lf 31338296188949) (lf 7822176171160722800656) (lf 31338296188949) (lf 31338296188949)) (node (lf 516139) (lf 1130531059214909452) (lf 516139) (lf 516139)) (node (lf 193520556802080) (lf 1107966880112705556) (lf 193520556802080) (lf 193520556802080)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 117659019165736) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 138005219508342) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1107993268392067104) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793767399556) (lf 878307490654584856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130853696225422) (lf 7084360464600666636328) (lf 130853696225422) (lf 130853696225422)) (node (lf 123159329734856) (lf 7305577260705321746440) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549813) (lf 8707908129171172032550) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 963864889196724268) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 7896107283534492270646) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 96766418747404) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 9076861061328427384936) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828746454143238280) (lf 8265060158517142978576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 138002669142036) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1153030366190682132) (lf 1925351) (lf 1925351)) (lf 3260709))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 109963242962996) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 1130531062973005892) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 140753058463776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 7896107275837910876200) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 114358336356360) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798700558169410289718) (lf 127557308907624) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230218758660702340) (lf 1008911880586788928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 8265096220299510841420) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967398977738) (lf 140749300662284) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1153061709118554334)) (node (node (lf 1400995) (lf 6715371531134182948888) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 137999715434528) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 792723704437309462) (lf 7315693637) (lf 7315693637)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 138004548681836) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 882802294994272292) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187983) (lf 15033720928) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 7896017206044386557996) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 8707610875103090622472) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 8707908139066776682552) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615582834823) (lf 8264825971336519286800) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 1130504670667014152) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 936838891976294414) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 125905692565637) (lf 7527082313574408159256) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 1130494776941264932) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1107975676205760544) (lf 1892455) (lf 1892455)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 8265105198911463276568) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 1130534359494672422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 891813885987192864) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499205) (lf 9664225296) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669927) (lf 139652204838996) (lf 11879669927) (lf 11879669927)) (node (lf 7449698375) (lf 140754334629998) (lf 7449698375) (lf 7449698375)) (node (lf 68727329169461) (lf 1153049058962374692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559497) (lf 954855490918711336) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424767508519) (lf 8264961099116549947444) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761481) (lf 1044949471886901256) (lf 1761481) (lf 1761481)) (node (lf 2072827) (lf 140751448621126) (lf 2072827) (lf 2072827))) (node (node (lf 10330428900450345598984) (lf 6641602564839673528336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558540946620442) (lf 1130512367651176462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821469) (lf 8781388850795878055956) (lf 17248821469) (lf 17248821469)) (lf 3522833))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 98967589650476) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 1130512370469748792) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1062958370958917664) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 1134996726496591896) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 7084369471799921393704) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 9002677715489687502856) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461525) (lf 1153052357631524902) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182836929063844724740) (lf 1135014320024813612) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 828762948696850582) (lf 8265042170506912530496) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 680011) (lf 1044912086343483404) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 1153056760375722092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14899396750) (lf 94568200896536) (lf 14899396750) (lf 14899396750)) (node (lf 12953559213) (lf 1130537656821645332) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 9076861015148939018260) (lf 1990891) (lf 1990891)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3178869) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 123157382692916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 1130538759554515012) (lf 15638012041) (lf 15638012041)) (node (lf 139104127393965) (lf 140753326932000) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 774698310208405636) (lf 13423108168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 7822338313941447966760) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879364) (lf 1098953083653980168) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 140753059053672) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447000599) (lf 1135017068199903304) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511056563710617616424) (lf 9371954913417183887446) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389402717) (lf 140751448145932) (lf 8389402717) (lf 8389402717)) (lf 141304359002305)) (node (node (lf 88255274414894044227608610) (lf 9297915701458217795608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187618913452064) (lf 107756703186971) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6778560549) (lf 1153030366324899862) (lf 6778560549) (lf 6778560549)) (lf 3277113))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068532865973856010252) (lf 138551351017536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082829) (lf 17181573147) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522370664) (lf 1062946280089419812) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9346855575561) (lf 16912449603) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 9371765739143089799212) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 882802293115224072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577798329) (lf 1153052358839484472) (lf 16577798329) (lf 16577798329))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 101716973658265) (lf 1130531058946473992) (lf 101716973658265) (lf 101716973658265)) (node (lf 1040479) (lf 675621310113693716) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 9371756720948718764056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 114360215437339) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 891803990382395424) (lf 7047274535) (lf 7047274535)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p33000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c27b8428a13741bc02d9099909e425e048909590661e42849c1ab00d602ca848c61700de10c2847c05d02c9423602e80b9001140760e7901ca10f0744843508b8a1a10c2844c1d1044a082481c8090a10f17fc031820aa10b0ff4215508383a204b40c6831d0416059c840c7c120ff21543d5425784ae117c05a507d80ea10ba18bc1ed029e0c4e18b83a106253ece03d8fb2964f142c2154af3a0fa2c9c1dd8af2a0fb0ed41d883b315f141ee3728752a0f341e483d8df10456388a83dc22f046237aa83cccd919a208b466550779cce37e41768d98a0eb32bc66f82ed199541ce0e9804903f141c61ad834d06ae2802335c12f02a1199e33585af0ccd1f2e42e87ca8f9b1fd43e6506f8bfa188a836c5f3040141ae33a8780a0d302ec06f50678b06070a832c0c91ab93bce7778ef30cfa3bc2831c84b10f241863de8208a0bf03245494eb38bfa17fc75941e1839e00d413b81e0a0bb04bc0ab505b8176038a82ccf89075a1a3c17050579db23b6c76bc67d1dad413616383bf20993dee7bd8556a0ab161c0c25053870e0fba828c329209f22443ebc8770fad41361c383e68e7b1cf40e681c91389412e05d80e089931324348486190f62182135c1d704d6009a824c31f0415411e00c85c8a08b0fec20f800d08d9410e1fa8067085141063db886590aa219281fc2d5075940f60d58ffaa077075430a85c8a0733d843c64507826e141c26947b58f6a21ec3c750379ec2212a81ac269056140ce62482e7177d40c626f902f9106206643b88189eaf1c647ab502d87f6115c0228420a0571724391868d0aad1dc600487b310f21dc2814c3b50e51409e1f98406a04b21e440050239bd2384c1118dfaa0430c7c560501f839e0782394c7190e5135560828d549b0306540c7819b1b011a2e391868b0aad407617385d30072078a80dc36120331ef443c87daa02f1b0c39d5015825e054a809c587038903a62c4875681cb039400680e8a0231c8436d87630ea9403e1dd86510e5940361da855f0aea402e0e690098b260f6c803c83d107e1fc27ffc5811ffd401613482bd0569400e38f856d0d6a1cfa800c5650c963d5a7ffc7210eca1d5a7fec54303851cf64e781c714f91a262b7873c82b71c7c39d873d0d1217a42e4415582aa003c0ad40b783a6010c2f88305049607fa05ac0b7001602d27fdc06b01693fe6027841c8eef00243bac7770ee902f605e847f01c53fbe03c8fee9fef1c8436d87550a961a427fac5930e8e3fce7a988349f230af47c84ff190721ebe43b87ae9fdf0ff428a861708653fb62f2841a9fd7179c11c862e8f77174c0f0477d83aa1df23d1c3fd0f751df611d8335043504fe3dc813f0efa1e8a2d3c6d70b4e188a7f4c2dd07593f9e2b584989fcb0b541a04fe3809e055a3eecfd70fb937fe43c884a9b8b04bc0c24d6b87663d0a3acc7210eb11f7e42a87de9acf041402b805900aa35ac7f18d671b8a0a946e34d6b820a016402d80551ad6383c1528dfe9fc73f8c02c810500a638047eac3fd1fa93f8e08280551fc638441528d6c9fc7186c02984451f953f8624384b89fbb3f743114fdf8efa219a7eecfd710993f6e2f98051083d3f6641987fc9faf21ec3da49d5869627527eac50d088a10b27e9c4471fa318347e547bb8a1a1114218477f8efe1eea3d2c77f0f493f3e14f83ac9f9b0ff42164fcb87fa10ba7e4c6130c360aca7e1c3fd1f853f1e2f686649ebb15e438d8675095a1d1c409cf5d10253f1631a867a9f87186c21748119022223441a4fc187fa10ca7dfcfb10b253ef61fe8b498c3610ca437c7610ec61d6c5a444c7898e13c23cbc86f0f2d3eee1e083ec9f73223440847a190aa1e823e9c56709291e263c487d29f6f1c7c39e4fb590f61fe27d9c61b04352076446881c8f0b1e1440947c791021f1a7d8cf55106d209641f88248f071e0c41047d9904a20fc3ec4faf8ffa20cc3dc4fad877e3e1a7a2c5ab1e8a1fda3a9c7210ea53eae3118fa98ff221ec4264fa79f2e3e9631a86629f470b047c7488b91161a027d0c7d110ee220a7cfc6110cf53e7613482b29f3709a432e81eb05293e662dc85bf0cf53e5e2d685af0cf53e5633a8f930d06222e445888d10ad216e3c2885a9f271c6c2bf86750e853e461df83e69f1f0e141f34f8d86f63d221c8c39106513e2e1d382b89f13075c0ec83ac9f0f09a414c4f438e3619d47a14f858e3e0f1c32f873e9f07088c6fb4f6987963da23cec78b07ad1e1e3c3879c9f030f0c13482bb03ce3dfc24582949eff079c1e182929efb03ec0e14f7b826e07023e7c8810f9d3de61ff84010aad3dde16882f29eeb130c2714f73898613f27b8c079085d3dbe326827c9edb0b5443f4f4d876a2a2a43fc26907860eb23c5cf550fd51e0638c83bb0c9a1a0442b88590f161e04408887f0e5a14cc7a64f6b938e071c4c14f6985a20ca27b3c17303813d962f784209ec71ecc7b0c8790f793d7e44b884387ae1fce3c487f28ee71dcc42185aa9ebb21744494f5b825e009a7acc1ed04bd3d5e340872d10b23d56440887e9ea722344454f5187ce0e841a04f4f9116224c3c5878510fa204c3968f4d8a6e12aa7a5c3791e930ef41f34f4787860a527a2c87910853d0e1e6857f0e8e0f6c2cbc88b111a1fa21efc5770b250f761ef838f07b916562cb85330b293d061a983cb07b9) (ReplayFast.packedGroup 6 0x142c74d85fb0642059c3d687e710ea1b5c343910c90a3069421a8e9319d610ec7468e851b3a066421e8e8b1bb2445c1fd861f0862185c30d8e9b068a097c19081b713ad205e41b868b9102205a2d3c23b222110ce3458557026e134a19bc07b1f79069673d8ceb1d26300c0d284f30a16143474d8dd908663a143c883370fce1e4c3d685a68f230c641918e6f047643c22d3d0a5214d10ce1908193066e1f9c88e43378bf6169a0d2cc031cf633ac21981a500b2444c11d8e6e834b10cc6018ceb1d262d246ec83370f223a6c2fd90c900f23a4c0d28319066a39bc0e88fb304151e4619b8c031692376403c843319d6185c19c90bb213d0cde6018b491bb201e421981ad07fa3a4c3c98791066e1f9c4198e6f10a21f0c0e885ff04160c640c2800f0c4642842e585cf0ba23a6484c8e8aa1731374831c3f308112d262198e9320c639bc2ff8b491d36428c7d9c7c50fce214431185cf21a12d266758b491806185c7d9506399d62d24601861b1f67429484f4b4988663a4c3c888330f860cdc73790a30e023a6a19bc7930fce21442198c0307fa39ec74981d500f6186c11d84311f660cdc87b443398060ff46758b491d263a148318e9b0bf6300c219861b1cde02543e28e9d0fce214431185cf0e0a3a62831ce7b19d6449c6018617086710cc6759063213f300c1fe8e7b19d63a4c000809101fa00c4016909f1d16367422084eb1ff210c424890b91d6510ce73d8ceb0866449e02c80551cde0a946bb443398060ff473d8e930f261e443f3883310a21f0c2198079224e3a6c2fd8095214239bc30d8430a24f3a4c30b9105214217e42ff8e97054e39ba884c1d1041510ce3c888330f861e4c3f3885118060ff47498dd921b639bc03d861b086610c487bd1091d35436e0e885ff21b510ce2198c039d1a42c460150d18e163a6285dc1a521a1300e8908e6f19d6016c8938e8519d6418c74291211cde43dc6ec8ceb00b63a4c2fe8c030fee418643c9060980733ac02d83f518060004048800b2176427a893c1d11d2617f43c888330f86082287bcceb00b6064c87b831d21ea000c3e0912590aa1eac0b1512381fe023a601c05b1805448673d90cf854a0a9c86750bb81fa39ec6758e93002a42e485d8eb2a23f1bcc74c45a790a221d42d3511d8f261eb4853511183aa4442601c00118060242219c61707fa10ca5a4c05300b22d24737511b9d361be474e511980f210b288bce9300f642f473790c31d31444e02c911303aa39ba219c07b086544562a08821904221dc416511380b2015c7378dd922230cd47d9510f80ea3f02886ce990e0a3a72885c5cf20dd43266ce802d21920242884c5fb214143ee0d790faa20f10d47e5444b80f2112a7b8cf711bb144161fe80790a2a10c2841c063210543be11280590c0a43ba217c3fd00f610ba881c6090c5d44060cc82eb203543fe2ed84dd0d4d406e112831f2036025287ec1b121f7010405944558bca115287cc7c50d4e1f9c43450d980ce436222ac4eb08a91f8e44687e3073d435e86b902d1d1543de0c990f68127178404950f7844a024481c90f5863a4332879c1b1008202ba878c1d51f6543be04a86870dae434c3e250ed8dd20d12875c1a3016543a66ce8e851d320c4c17589f4a1cf36740c48deea1cb0fec21050e39b3a065c6f750d9a19a025418c90d91d351e9e43c87a6a1b70c74105487387f6012c86d4805900a21cc36b50d789d613b486b8e8aa1c30a841d6430186020bdc1d6409583a202527a2c6311e89437e0968166889718341fe844b2115437619983aca1830fd4191909d219a430440250db8922107a247c48f0906155a86cc50f0309435e2ed8e98a1ab1b6c2e450d38fce21d2422c87b108a16aa439c83310e53f7e0ea821a8ffb3f7c3fe486b90f221aa868cd9d219306546f7504983a2016404ac6052091024e31a86648003024c00080949b8b0fcc0188408834b06946e2445587f6115236cc27107591b5636c85a90da93a4e8648e92a19f3a5c2518d7688ab013c22a50cd83a2181c10550c98e1a3a7222ac4550841418e0cd8dee9d6703f48318def1d6610d48648ceb00da39bc73d90cb1d0a089c8548e9900da39bc0358dd90016005c18e81912186421c6ce87bd036213ac43c81570fb60b8c1b050c9820610ec6bb80751d193ace83180fd00a64324675806f00da39bc75990cd043a089c74281b508ae02d2866d06110f2212c31150cb836a094405a50c99bde3a540818d771cf619f41548e96a18f16240e0506183a24182862c84f0c45430e18e82eb2036421a85ec00b003617bc84cc4e90841418e0298e8b20c633ac018843d1bde040c6bb807300ea01c47378eb31d1a376411490bd031e4262840c1d103220c7411381632102082a860c8330f85418e0298e8b00de3a340368eb31cde418c11390bfa1623a12831c1d120c642f621b8622a1770a34071846f09223a2c0188406a173002c00a85cd1d2a17441468e8b0922038a85bc5cd0c4542d631190b3a04a212a858c7111d39300e6f780fd005a367409780311d160fec84f80291806040c73d8d770176009c0ec81d7075a0a2e1459068a15f01ec7e150ad9d0a42ae0c88deea15317bc274902c9ecb0fec7b250a780ae059c0018090a14b063c6f750a38646421a850c4350882188c2e88e8aa13f00bc0158d4aa13b)) (q (ReplayFast.packedGroup 6 0x10a2104c1d10411081e0e882068e931c6c3a447458e361d123a1c71b0e851fd615d8f9a8e571c64395472d8e321cb23a3c71b0e8d1e7e3fa879e901b20fc41e47e7907e20323d8c83f0f611f863f387e08f271f9c3c9477b90661dea405c85d10151e6e42e879a8fa321dc3e84633910218ca3bcc8810ef10e7e440839e9013220440447e5911a1f923eac88d0fa91e5643d87948c67214c31945ab909216aa416c8470b5515064188540905720b42a04829905e15023f2c8290a811de64158540873f1f941cf40098ef200223bdc77b00113a362df866284af06d412b4e8b80ce4332742c3fd20f917660e9906c89931c8c26441e18bb20782283c4010a0d1a2638f86889cf708b480e4e6f87f63fe26ffc0791fa937be1fd8fec8efb01dc3be47a380f21e8a6ecc60f1fd51a4639186908ea31c843a847558e421d523abc7210ead11b61ff846c8403074c10041ff83a607fa0fdc1d303f507f60e981fc883b0fec20e442387f6108a31ec7250c791cee38f873a8e731c7c39c47378e3e1cda218c3fd08610b860ec82e089a7100426941f983a607e239fc71f0e7d107e1fd841e88370fec20d4d9d8c2e4412074c72101d135de1fd8fda9a9715bc7c244098912107a0d2c3a7068101860d28e8d0812019c73780611aee0a9473d4775847a044c7fd442d82d6009a14ec23d022602c20d2c29d07fa06943ba806b0a1a10b23edc6b50edd0a7622681a4841717fc0e8885504150a5e14b83a305391dd66a581a50eea01b46ec80650fb63a326a5c1a50eea01b420487db8c3611347e547759bb239bc3ba87da99d7094408980ac8eeb0694031840900de11343ba8e7b034a094487d90e68eeb06940318409089a1dd46bb88731cf5300e1fe84f3085921ce08990ca8eeb069403184090ff23a6c19181d11cf606940da8409089a01bc12890cb21f602cc08c8d9d005201146a5812d1d160fcc0b1908d0eea1ea23edcdd91cde3a14749822700c61f6c21a8409034a1fe41a290ad10e606c46ce90c3221921ce7378e85063a3a4c113861f13ae096c18e8e93034a018c204822713ae01bc74e82c30e0a43cc74c90c31b391f6e6ec87db10e5300603788018c263f2a3edc1a5036a10243fc8e9b089a1f6c0378e93100207441918c01043a43f405980b51cf636740148045007e044c0968e8b1a9637bc6bb83f3211a06248928778980317ec42a90a290030694204844d00de2002439ce93034a10243fc8e9b0bf611343ed806f1d0a21c4400cfc31cdd1fe622683fd0a16424226cc5fd09b237fc83747ab8bd621ca204d0b108123a347498e850f5610dc74590e3034a3a140c384eb17fe20023d5c7ab1d0a102474687f921c521e609a818490a3185433d4801a15637623edc1a51d26173c2e88e9921523a2a3e2c7e70f891ef611390da89b307441fa87bd1002082c2148319085713cc0c2440988123a3485f8e930bfa214421a84371d1613ac0d290a91d3210ac73781b117fe37640208227063a436c3de88790fb60d841718e9d02ae1be409584d91d352ffe0209014885706940d8804108552d26235849886630cc41d64851a24239bc85f87f98ff206940d88e930bfa089c311884b10f21ef486d8dd900d604bc86c4407806e032420347f9834a3a4c2e585d121ad1eb602284572125102685884088f2316143ac442f8af23fd2204ce851b3a3a4c74685fd034a102421b8e8b21523a6421781ab1bb204b426c911a89b7089c86144d98d0e0c8427b81670dae434c3d6442f9b3a3a140d28e931d1a10dc74590a91d320bac18989c0885701b421780b288133a146ce8e931d1a17f40d28c0117fe10ac6ec81ab10a23a2c2e887911cde089c438906f00760fd4426884b10f621e43fc8801080e102421484db09b215ec23288218a82208427e4871844e025442ad0370c4521460d290a908ae43a2215ce851b3a3a3421587ab9cde1e463c88e7a88573a4c113842a8f23433c746442f847a39ea215ce932182430c88f8e9a88430c8427b8b36834b3a4c67581a5046242fa10dc1d504360cc47e741a599d63a4c0d28435087a10ec7458e8d07f61084029805900ae39bc6ec861b211510866758e93034a10f474583fb08763a3421a8e7b085e1eac275804f084216b42f585ef1d2a3a6421584f30a16143474d8dd90bf61e4434386d710e221543e090871cde19f41538e968f5733ac74981a5087a3a2c21d8e8d086a1eac28683fb22311eae6758d9d005a10bc74981a508763a3421a8e7b1bb204b40c5885109e6142c74d879102ce1eac42a87c1210e42bc73748519d2633ac0d2843b1d1a10f4745843516923a6c6018075217a01ec6bb8e991cde173c42890a298073a4c67581a508763a3421a843d1d160fec2164b4987f62c9e30b8b2690a31ef443c878d01163acc07f85eb10e6352a217cceb1d26069421e8e8b07f610ec746843510a213ac02784210b5a3dc46758e93034a10f474583fb10a213ac21a804f084217bc74c85ad08763a347428b4909e6142c74d832121de10bc7374b4999d63a140c98e93034a10f474583fb10a213ac21a804f084217ac2d685cb08763a34218807b1d6639bc2ff90db0f7a21e46f7878d0116000c8404851834a10d46758e93087a3a2c21d8e8d07f62144286911890a33a146758d9d03320694749843b1d1a3764096885109e6) (ReplayFast.packedGroup 6 0x7e2874c0091a5643a475082211d7a01ec7e950e98c1a08742f38f31088e18ba873cebd044a438e77d90db8e1e3cfa86cc00921b234aa86bc0091a56128c6be90d71e6e43661148ebd054a3b8286bc21d001234ac64b8ee1054a3af411082251d423bec2f381ff03fa0a06142828121a70bd41d650d182063972867c18f1cb943362518d7ca19301b405950c380760b9c0f150c180c60c7488450bf8a1a3e6a856c819105542ae2f881fe9fbb00f421b8fdd03c50316062884ca11b423405850a58b5a3f2a80ec5ad03f905be0b78138a037179c0fe4fdd9fae213483747ff8ffe1dfc0f14fd39fa63cc2004c0091dc1110e2e88f1086c70b9c73d81cf8fba0d8a0bcc4891e6104fe7ef81ff1eda07f2051c5f303fd002609f8ebd054e3ce40518d7d0012406a0b3c04508a602c202ec5f303f9002609f8ebd047a01b40048d61007e046485280b0801304fc75e823d21e20c6403684431b7e028c6be80b900663cc408f84491d2a02c405a84f3008a010c0c381791e223a846f283f3039e0174096800902cd26c614381fc853b01ac0d480ac827f407414e813e8f53010c0fc413f814604fc05a8777835606f209fd0cb1df604fc2218dbf043a09541238f371d4217fc0b1ce7b0ba63f7209fc0a31afa017c2218dbf086a3cc408f90cb1df604fc788803b0eee3a842ef821f05ce078c3d98f6102c602d412a8f370bfe08220b1c7771d4204fc78885df086a3cc408f90cb1df6087c2218dbf00760b9c0f187b30f4e028c6be805f0356379418e81628eef110c6df813f1e2200ec1f984351e62047c8658efb014635f402f81d10086091c058909300de3794792812d063a10dc0b18f370f52179c3bb81fd01720a1c6b0413f886a3cc408f90cb1df6080c0518d7d027e3a846bb824709121eb46b08de5068a397418e810112fd04fe2218dbf086a3cc408f90cb1df642a479d82eb014635f402f80390bba087c0f187b31ec226c479b8255027d26c64d887bd00d6379280dc4a31e49280e3868f3e8887110c792806f089a0a748794443853a06c402084431d7a407487980b5219601ac10e8255048e3bec1a28de51e6e3a8441e85d30f7e3f5c50184371e623c447d984eb1e761074174848903c600d46b04a03863a280c0c88e5c888701b411e80ac853b047c79840c59fae078a051c0a3043a044c034829d1df603140da80ac818b0a9475e80c50146010c75082231e6e1174798429d81460a7479b822721610a7622f80c580d2028c10e81130162010c75080b5054a3af410f81b51df5028e0898069053a095411e82511e6e3af477d90bf08863c4405180c5086e3cc479290f31b7e3f346ff84f321063792062c0a308863c4414e82471d42095479b90ad1ac200d42e982511df6044c06280411e6236fc73d87b91fb2409c23784b88147110c788829d086a028c0624443853a095479b90bf047a3af480d843508863c9485590bba13a212a80dc29d04a23bec12a8f3700d2044c11e8ebd136301140578187215243cc0d590ba853b044c034829d1e22011422b80b0853b044c14e8029008601047508dbf0bbe407409fc0b52196061c0d58efb1bca0b9c096813f03c51ede3d087b6853b044c03480b1086a03160898069018a3cdc12a845f0161031680d83f3215a17446b08037036206d40d58dbf1df63794096829d1d7a0d140e880630f7a1efc7da8777204e031480e89b0853b407414e50bf8bfe42c280dc11300d202b412a901b1e6d407622d8f30a037406c79844ed89da055a80dc113047a09441238ea11d7a3bec034901b08923c9484e901ca037174c2ff80af203636fc7ee8e7aa037068c6f28063063a406a856d0ad1e6142ee6f28dbf09b63cea856c0bb007e044c85690bb1d420a1c06f50bb844642c2856c11300d200fc85d90ad016142ee21a844908a63c94788901d213a42c61528ebca03b174480e50ad847a3af42ff90ad086a42942298f251e224274425906ca15b047c79f85a1097942ae1238ea1214f174c31150a588923cc2850c2a91dc1427e3d981e2893b17fc1148208892f125c2a3849ca13b181c033906082c704b40c68162a133130c84c509b86de0f9a84cc5910ef220da7f1c12f1fc5424613885c8a11b14bc056508b87ca0b32844cf990dd9421e2b4873686670ccc0c2508180c61ef283fc6131f8141f62c481c2a0db1744311501d909641ba80dc5d10415405e0a48138a01f173c31150018bb6418a7fdc1911bd13fe627590e49feb15342d14e999d3239d27f6c551092926c618e8227158202944d84feb86ee0d127edc583037d3f562e7820a9f6713bc7b24f9b80de3f327c2c06f1d253dc62c481c49edf11ac0604009a0fe00227b4c77b0f853d3e2f0862e9d6718ac37e87090d22172274ec6090c5e1d847cb4e9b80d606ac0574e999cfa089c7354e978e1a3a0a74ac61b08613a4e306843099d71c647a744339ef210ca10dc23b0435223602c9088910310ec84d487b8e324002203c3f3080d21c62ff887090ef016480d485d87763dba204c3fb08110a76039829c90a701a4675484980b24402145c10f0515211e03390c0907f0fd484e483d80ce43d23ddc1cf0f7520ce38c900e90631c7c80b472f8e321cba0efc1cf03bd07960e781e483c7073c0f1440b87e6102a417c34b1ed108360e8820c840b0744102442987ea))) (q (q (ReplayFast.packedGroup 6 0x34ac1128d7d00aa08241028607063a3c946f284471fa13fe67fc8dbea03b3f4c6be4ff9801234ac6be90d121b63cdc77087b71d7a17fc0048d2b045200b46be80551ff2023c84a884f20da3c44405c6230b96174c2e78ea11e760144405428b8be60a2a7fcc0091a5600b402a8111086a10ec7988f250c261e8c8428de509e604b40c5808b0f1a1e9c8474fd38012434469547b78f6e3b827e5c587038504fe2f98051027d3f0e03b83351fbd3ef602685f1061607fa7d9c81f09f13ce6025841c992711047fc4a038b9e00b44abc1991101144e2898fc0884717cc02884228f6f0a9c08842858062024210dc55702cb04cc269411192ae0a146f280091a56324c0048d2b043604446b08165109e42543db49579e72086c0b28a031e6e255c75085d31e7f17e431147b780561eda64bc02b00aa448a4abc1651e72280c79b85f90436255c84a884f192e41b47884c979e72280c79b8f3112ae425442781650bf2086c2f9805108a24394274900f1e75255e1428de5001234ac4ab8c9380b2016c75e8f2519263cc264ac50d08823a52649c61b0f45255e0b280091a5604446b0802b04361ede7e9808e850b05940048d2b02223584015821b00ae1edc1428f309017091418281fe850b0a14770444389d20a2e02890e4850b1e347b080091a56015c0b281111ac2086c79c84431afa128c1428f251d7a0a2c2228fc288871e3c7da81170886168479f444394063cdc25e880b08a2110a405c165001234ac0888d61005612ec25e846f08a2409c78847b7a19e02423c9cfa9204d05965018f370f2637943db8ea10ba605923dbc0091a561e4c6f280570222358421a8a031e6e3cc421d8f25087a3c4485c802b0436325c2f98d7700a211ec24290e5025613ac6df818b01163f343c68f6105151e4e5018f37001234ac798843b1bfe3c920b2c1111ac2002469590b90056086c02b81650a0b433c0454165801234ac5018f37087a3c4421d8f251e6210d40888d610056086c64b878f0f1a3f5c7b081e305160594282812b08f63f2c2d685b720891426006846c8a0b1214273841b1cde17bc6df82ed1e750a2e5018f37001234ac03d895682cb00246958a031e6e10ec79284351f9904ae28485050aad04465018f37043600246958111086a10ec21e8f311e4a3c4402584890f2635dc20e85cb0b5a17bc75084d509d61e8c79d802f1b7e3794176818b025a1edc0f141119dc20024695811100aa35f402c90b0822304445018f3702563a842e98c931e7217e410d80091a560244098d0952189044679881111e4a00246958e5d031e37fc6f2412b99260444792821b001234ac02481311b7e04ac6be805502ca02440c581991bca3bec7988ee1048a1e8c143901c82cb04ac6be880b1dc104ae0988dbf0092074c64981111e4a0ff45018f370436002469580bb00ea009c0958c951f6602443c68f610f4e0a2c279817d02ca37927d9c0091a56015c02c8de51d7a05f47de4c9580124364695413182223c9464a81311af90a2e03a80091a563f0430d8956826301241fe81d300ea02ec0138131192e3b8414590e0992b3b840048d2b00aa324c10d880b21a2023a405c0091a5601540248a031e6e1e3484a8f61109e202c4ab4c9382223c940048d2b00623c440178ea10be63cc43c9c43f0811044679c8793094635f40888f308f271e4c014804b0092011c7888ea11b7e086c0048d2b00b6324c84a90d90121324e5018f371e7e3b842e8821b001234ac3e187b921861eec77d827307ca0b3411d8957893a3af23c9cf390f264332405cf3914063cdc2fc821b050e08cc0fe85cb0c451e4e0048d2b1e62444c79c80091a56016c5018f370bf239743c984a1093e10a479880c30436324c64a89571b7e0654048878f1f6a202c78884892095255e79c8a031e6e17e40048d2b00b639743c984290942127c79880c30436324c64a89571f663c442e88fab10153ece2288fb29017174440549579e720024695805b14063cdc2fc8e5d0f26128424f842914063cdc79d85cf1e62030c6498c9512ae21347da880b1e221224228895989d639ba4abca031e6e3cec2e78f390bf2086c31147939e6202ec0048d2b00b6086c4038793222e023c048819b031e06540e381c91dc23bec6f28dbf00e204bc79f85a107ca255c4ac8026a22f00246959113805e00c47508f11222317cc22884089053013c7d9440980961022405d063204e15842618479101620a2886c24d0bce441618181fea1eb0ba487a5101801234ac047808b032606646f28dbf0896115479284391e213f4603c8fd0a1ef177c81342858c0200ac07f8284a1eb17740f150ef85ce2ae231ec4690c79439e16a8342a1af1f741b047b78f6e050a81cc60104110a1604790390411086e79c90d71dc2086c79b800b001234ac14290e6a1b3065472e50b9801234ac7e9c1051cb90a161528d7d09463f4c792421b8052002c0048d2b045208bc75e8ee11d42014402680491e2236fc6b0821b1e4a128c1528d7c843717440048d2b087a08bc7508ee104623bec1148ebd043a325c86c91110c3635f46f2821b00aa03fc0c5828505fe02340fd878f0be23ed485c8f3aa1af435c79c50e9a1de086c2d681ff05eb0bd47e750d7801234ac10e8c9721ae3c948748f37045208c41178ebd1df63b84750807b0c36086c877c28505fe) (ReplayFast.packedGroup 6 0x2c2239c4730fc9114e2f5804508a646728ddc76907d946e62d985c10cc93d3e3078f4ea36f1ba41a1472f827a1cba8dac75b0e751aa6354869093eb066417389f4a367401c1ef5187809a461a8d8c6090cf541b684a884f20d946be228848709d2106a8d6c05b085146ae31a903aa35317ac8ce51a78c6a1d5a8d2c5b70cc9468e2fd8622a34307cc149519f8bd611448cec487083d466e2228800a33311dc21e9026a1bf13cc18c80570316437a8cbc50b06854656098808e906315b41e28830827f186c03d813ea3270c140fd51918422084c7e0432587960c948c7c3d90faf1f5c3f6518d8e4a18ec2ab518b839625aa8c4c17d0302009a8c3c30b22f5461613782b48d83157489b46af8d5e1b042e451838106042a8c0c587030607020dfc173037905d62c38175037d45fe253902f8f0a208a783c58702ea07021c9c17f037909fe3cf884084f709fc1c9827a9a3f3c1c68f84391e2d1cbe2b1869f0e5e40bc7ba46378c6e11b28bec2c3024d45ee2f88200a2f31b8c2c28754906715748478832a2ef083c1a25175841e0694159427584ea00228b9c64f226545c62c087610ead45be36487588ebb15a42c0875d0b4545b64488744a2d7165c3a2515b8ad2456a8b4c38922cf1da41f546f58eca0f042b486f50e7545961e08fb6a2c70ef41bd83ea9107367474a83409033206444151618ebe0faa675c67519d5457e16283e6a2bb17b40fe515b8ed63eda8acc5650e59455e1de83eaa2ab1adc187515386fa0faa3e4c3b70f913af61c38ebc8f930b441a681dd05de1f2413f51519d063b8c8a7c5ed03f545363728754a2971b247c951499ea6451e1e790cea28b1d8c1f7514387460e8410782b30e960d028a0c1fb0be217b439f513f85820fb289ec3c10ed23c9289dc2c51f1944e632691328fa3159441947c98fa21f2289bc46508f144d63b38f36a2670f34898c6750afe222a40cc81909c544be0ae84fca25b0f5c895c7e922533d4c8675127842e0cfa892c3cd0e89433e2bf90cea24712d46be5121a112225288fc3b90d3e1caa88ec82509f9446e08980c0a22f035c88b511986ae0f5a88bc0d1004d444e2f590e490371e7439542f385e61e2440d510d87ae441e3c5872ca20319d444550e38aa2126286dc3c70ece15a439d504fa09e1d127adc3b91eb61caa86cc87d1f7212aa86bc4cb027143461108ea8a19f19d43a350cd87120f9a37ac58107d61bd43aa50c58e620a5285cc1e7061d42c61df82bd07d9428623284aaa13b0e241f74ceb99d61d1a847c887211320342c6488b91161d1a822c611211140761b883e6a0030f047fcc37107d53f4e30b90849fa315fc7d0c46510253e167a987449eb73e8417948138e8e204c2554f3b874e0a5279bc6b70e753cc635a873a9e4b0b141f64f118da21d1277dc0f720cd3b861c28ebd85960fba750c0f7056939767cb9102904b209444a4de58d921d123f3c7e7110d36fe2f881fa9afb11b42ab4d6186ca3d22695c04d03f1223610782b09017179c0fd47bd80f23f323dbc36f07d51e562f3878d808607f22d2c44f1f09141687a82e921ad13be0388f5a893b42743d9444780b21272088c5810ea9002600490a1022105e603a880082b3179c31740cb89ba4002045c031110100260048d2b0f6e3af404580cb044205640268ea082d317fc31140cb82d200246958d7d00aa032c7888031203a023c84a884f088e05e48368f3682f31c4c0bc444782f21edc75e85ff0e263cda0bcc169001234ac6be805501963c44018901d011e1e347b087b71d7a05e418c834522123a2c2234179837a05e40e1808b025e05a40048d2b1afa01540658f1100624074047878d1ec21edc75e8587030a01e4792844b8c0e08220bcc08b034e06f20b4cd7d001234ac8688111001234ac0658f11087a3cdc30484391e4a10d484284f3089637943db8ebd1afa01540bc878d0f4e39740c78169063a438a0bcc0cb1e22002469584391e4a10f479b844b1bca00c46be80550a09032e04587b71d7a00246958d7d00aa013c0658d6102b211542758f3709de3a8401785a51fa6023c21a81791cdd169602a878d1ec21272277c08b09d6032c6b081790845056604587b71d7a00246958221044a08a47508efb221a3cda065c5a51e6e022c02781590f6e3af42ff80091a5608a46be80ff01720154275841d08de032c3df820881970024695802b0f2a032a0acc7b71d7a002469585a51e6e17fc6be8229086a325c3c68f6100aa442484a884f02b21ef477d41598f6e3af42ff80091a5608a4045804f063a3794311812f0ba6173c7508f3b061613bc0ac47bd8f6e3af40048d2b1afa169479b85ff0452325c7709095109e202a2d2c4550115111e2ff8f2508963cda221c04903f9022e798808b0b4a36fc0048d2b1ff23bec0cc87b71d7a00b44468dbf011600246958ff91df61edc75e8225005a35f422184471e6d110e21a85cb0ba2174c2e78f111d42110c79d408b9b7e00246958ff91df606643db8ebd044a00b46be80550f7a434404547bd8f6e3af47e88f370bfe36fc0048d2b1ff23bec0cc8225005a35f402a878d212a3d8442787bd1bca41144408f24a08b04443098079220e188a7e8cf311b7e00246958ff91df61edc75e8225005a35f4223cfd10f1a3d842234fd1801234ac02a90d12201111e3db8ebd0012)) (q (ReplayFast.packedGroup 6 0x44ba931cf7902b549860f6830ca4bf07b4189525d8cb21cfa92dc679056647de30c92289bcb12ec71045038706140a4b1c1ad0381140e1da850305aa258c1e68de507b5435e10791ea92c7140c8fb8aa88a070ed47a180fd0e4e0b8c2098a8924b60ed44b18a6f07960f6c3f487eb0fde20747aa885b1552193447d88f70e5a1ca434085330a6a158c349866d1536254491490d7062e2a84364887b084e3dc40ae850292c7258c526525b81fa1c9c171841301fa12f4537925b1471051613783ac8283487444b4003828a000c0a04de58fd23d4c6f250d7829a0b5c86b525b86a2388292cc1d90a11258e92b89629bcb05cc1a1857f1bc9258e554896323ee0f2c5374963876a0f6c3f58f550e42492c1e183b51f12258c3f3907d11f621ea92bc3b51e8546463929190a4ab0f0c0fa86bb061d1e1e3c38108885b05c42165253882603f4928c4bd1c21493e2138e3aa1af05ac86b524d884e129a925c2d710fd21ee07d887a8fcf07cc0a583128acb1f443f38564a48f1a1c3fe521f8b123d9a293c527153515962b28651243d490e7ef82b8a44f01dc0e2520f8c7e1a028c8c26d0759104e20989251551383e1d383a3212138361d383a3061d21ee07c80268fff07047bd81848beb0b6434844139552297c921887b0cee104c2fa874b0ffe198c2f4840f0bda1784189851f0a5e483c9138e0d05520a9c12f91dd1ee1383610e825b04c6464422d80611c2638347ee8e0ea44f0b3451c89cf06ba382a907c2d506820abc83e47fd8ffa00ea8ffc02d21ef06647fbc23111011ffe5548a5f248617d420987ff0a5e293432689cf14de0d4c7124ee3861e0c4402681fc96af216c3f747ff8e96104c16a8341054e083c297922713d62ac41ae808323fe3b022fac87b08de19dc20984350bea198c2e5840f0bda17843ff82cd054e097c22d8e4e8fff3a0c7628ecb1dbe43dc01e822d0ffd1ec63d887f08beb3fdc43d86770cf219b420985f50c521aec923920f0dca07bc29782cd1dc63b143268b0f95fa0d4c4f545f5876a1c842c488f70b9224ec7bc864d0be921ee3368413076a21ec587864d1eae158c2928b56a49319345874ff785b21ab47fb49638d261af439585631535254637187908827104c492c0e90e9b1be4914450985ae009a209c7210cf219dc20985090e9a249432e88fb248924964b189250552070a492c7210cee19e413483c3052a079c7058f6d248a25441a889248a13104c284865d12c707d431486bb241d142633b86791c360aec3908f6d248a25449248924882719dc33c83c30e4248b43a684130cc216c42f481f5061e0c4c28f85250a5e0b5c269857102a614242ab45f58ab23d5a209c66d12c6104c3149244882709a41e1887f248a0b5c0fa86bb0536104c2fa8313009614bc0a9524986a238b2923c6bb0e2949161e1887f1f120b642e44963876a21ec4b1524394be486c5545241842203ec15b47878f0e1fc291fc2b3240e0ad291ece4700c2088c70050919f1242441d6523b8092406a91cc58903820ce43ac5237809241a2903c0731fbd1b1616c83ac8827104c36285f48287481c18a4007800e050a915c3c3245548d600e81849ec73d8c0f1523380d23dc290dd21b14f91d4e86a86790ea5484e9098680a4370e041a483dd0fde1e6c1c1921b139d48c625d8edca45f0b3470d522d8976393a915d0d3052948a62c48758a44f193470a52258e22386a911c3b522b1486e90d8a38a44319e42e4521f819244da90ec7f307b1486e0418109243303ac83e52178576386a90ac6e523d9484e33680e8936301244d851598c964562908c1ef04c5483e20785f4a41b0d741ee520b8b92480c10c8340a413193472f5207874e0a6a902c2690535480e36f86e70b9148065128353167947fe22d8cfca3d3079c13150e9846a43a2217c71b085d3f762ef8fdca3b315d47b951a38b9e468a8c5c5dd23b11cbe1dc872ea17307348c5471d878642e2199c135066518ce38e863289b7063426d51df857647fa788c3cf1e21464e1e291e8a2c301bc8ef50f7807a43da7a7c23f1e9d112e033844aa23f17c48c94c958ac6447a065c3c122c100ee01d80ca8a27184c2894c93809e324a593c079192920fe1fe8b2680cb019441f405d80a201728adc3c122b51e5612787949d2b01ec74a45d980a217628ffc67904263e728fec55d0b2544062bc9100a3f7083c19f4f118afa3c428fcc5790b2147de16a817306d21b941a151f586a20f728f9c1cb0b2947c616483eca3df16447f98744a3db16243aa51eb82e60cfa8f4c6b70e7145a61e09168a3cf0e9c1d081e705293cee1e18f3b061d479632f8688a1ab1b8486a448d80da08f405844818086091c8e1432d890212342ab432b865a0e5419551e38af6130c8bfd17f09f5478601785d31101477e224919ca0c700f42ef9062a3bb01ac09781a30309476e309867aa3b30bb40f151af8bd646ba8ebc2450621475618e820aa3a7121c33051d1815e02c40da825aa08f006c8235097a186066484b87b8a187177c86151cf92fa04f44b551cd8ba2409a8d4c43f2351472621f91c8a3973efc39651c9890e35da148c0490521471e02891c2a1ff1c2c388873a8ffb1ff487f51c5834602b2148c5ed052207f28e1c28922b947063898310a37f179c124862e8f6b1ed473d51bd808e037a8cec11b007e) (q (ReplayFast.packedGroup 6 0x13c2209caa705c603f4293850312721d0483e8b0b082612f470882a525112c2e2938a7c92730bdc293850305aa460407e9245059a083c1a086c9127229f45548aa11ec60f342be8f849273495c58a45038a4e24e43a085890382140c17180fd14fa104c25e92731c4124ee15480e88a0703f478385030a5e2d1459f84bd0f7a493a49cc5270ede38b449c893b25f22cf249dc2f7161e0eec7a19307166524e617b8f070a062d145818b33169615f41e786750c9a222a293c3bd07ce149c16a89390e42438483e4939877a0f9c160852705aa4ac449c82f70db24bcc89380fd11ee28e44e780830c9a336c47d80ad25d60104188493985aa1b6489382f701fa24ec49c92d3162a4bac33a8ee306220c3c7cb804d015a3372293c3bd07d61d8c5548a6f0a4e0f3c31f91308a4f149c58583bd07ce0b045378a39139e0d543268e2496170ef41f382c105ee27ac57e8ab125a62c541aa8cd10cea2f7471382a90546070c0de83ad0b0e4a4a293c3bd07ce0b047838b0b14de2aa45508f111ea6149a585cf07077a0f9c16082f715fa2ac458a8b110da23e54310852f1615486e977804306193d8e1dd87e9257629f2129d21b05ee0b8c07e876f248a0b3411d825304a2091410e8e091cae338c6fc84470ba600bc7b152f996960d4c5125225a44a0b347055225a44a2ccc5088355159d149e29392f8a617152c0e252b182e647ac15292b11f9d33ee1138cfaa5e74bcc96253098a6a13f2983c2f716064c163269303879e44c2980c3cb07a94bfe29284bca5fb099415c52fb8f2a0c4a97cc85714722a2432692f78c421a12293c3bb10fa1934293872ca4af495c581512782fe449a97ac76f1d894bce2f48662828305043a352f183ae075415952ef861a4b2c0fe52ed8bda198a3a4c6d10e914bae16a86bb0d5a482a36cc7250db14ba6155833ea5cf16dc33145278ac6149a972c17f02f6009a971d2dd25c301dc15850d785aa435a362c7230d894b7e0238049062549861d3826f01be011c93052dd856a0ac496dc6151fbd4b662b791b5878a1adc8da52d799b233341118ccaa5ab417c52652d393d6020c55852d18ade1a243299262a59f48cc0574b0f961e2c0a0cec32103394b361d983da88874b2c221830ca5970c342f883108f3f1e7c08552c980f20612963c30f075a076c1328278a58b0c3c2f68ee2a58717b47d250d1a1a21cb292fc14b24bd4aee1e683daa5671d8c90a529f80d202b229fc57b1f722074255853f09f94a563b19162a48b1dbc70d523d8c9e3572868c5330e8d33d62c38183038933ce1168ea899cb33cc672822d19e9379694a8cd11bfa08a471147538b123de236ac609253d0bde17b83810daa4aec6a592c3256629f407e82f70e3a0b549398de48dbb09a415d829485ef1b5438f86dd0ea60bdc43f47538daa1c7c95990d1247a18fc14486b714fa195432d83c3062a076447d924522662aa43ad8752a573116c05a523da1a21b7436a871f078603f435b91931a961cfc3878543038612ec14082a5247a28e2868ce1b0e221b72735ce6b1cfa43446824e6ba57208a41178e6a902715fc40946dd8daa4acc96186dd0daa03f435b8d4b1bc91b769629225159e284436e92c58e3e3db2961d2b32583140c53e52bf844637f295ec4bb1c214aee35b86d482ef05dc89352638e3e47b407485890c22498a959c37d25654ae6673822319e14ade2dd85c10cf54ad6009802502a54ace36a876907860faa36ec3551665133626686dd0d5a17d2915d22b0cf54ac62a781c4a55f03a437d92288dab4aac36a522b8e4a18d491552ad886e346a955c37d1f214aa616a833ea46701ac91952a790fa3d4c78852a58a960702951cb75184e08c461752a1845a3f7294fc60b0eb14a761d38292a53700fc0575279a4f233ea94ccc4d191a08b46075297a52e08ac1128de6a52f333410f8ccaa52b4a54113822519b14a56701823119994a4e16b928685f70bec1d6529185ae0eb2947ceb119f608ac739528d85b20c3a945c22d1bcd4a2616a86e506811b5636a8a7ca31b134c8c6528780d60612942c6fd04bd4a0e0368fdea50310d4311527f80820c4a36ac3d10da949f63748183068549ee0ae81c0a4f333bc1118d28a4df0b5492a8f6d0e4649ba93bc3cb06a60f6236ac6d524ae2a9a912d22506ba0d4c5635225940a0d444ee46d595521b54912836b24ed410682086a6a4ef1c8492585030b123df40e081c3030a0aa44a846d595521c847b687212496140c2c48f7d0382070c0c284f312a21b8c15782a91c3237ec705831f0daa1814502887506ba1f14103527585ae04bc1865273939e0d4c5374751876a1caa281c7510a063d0c895c3b31499140e1c185030d6e1f9c6a583c501fa09a489581e70e3a0aec16c91e70526196c32a80e1209600848c2903b056144ae281871f0ea23db41e68a6f147244ac8fa52718c7e44ca937c2d51eda1c94905526d80ba0c4a935c6bd24d3053418951a78c221bb23a8c50315520f1435b8383030e03f43ad91930e76150c2b787570eaa19dc25d8751234e024c33285ed0a5e06c441f907900c238ec72391e119ad1d4635b83c50eb61cec2a187570cee15148c983830cb61d42933c4bb0c9e39228d3c3130bda469c332475191f623dc86a87510e2a17d430485c88a07140c55352658d7607bc189512f8d92) (ReplayFast.packedGroup 6 0x2d2e7af8f1096072c0c3268b4a96231edc55881bf01d62c447d0d13914992c468358b0295fb0f3c2bf86751f412ac682a873d0f6f42c48a88389154e45448b18a5f07de1edc8a88f07231e49245588afd16220d3416886751dfe4144154933ea493193498d47b7a2a20dbc3db83ef074247928a8d26122a146f68de8858a2a32a9c526864d2492454452f83652635454655392491472293432682e322a20f847fc931ba60629ba924ca39149a19341f583bd14be0774924835b139d41565549055265e4c6c53e532984523aaa98dd0b12099494e07e92308e930f3c3a45209a65a273a826d209209a03f41e8922ea0bf36fc8a790730bb234ac281482f83ba3a0c41781fb262a417a8a8c1dd22a219345535209a4124152924cefd229e3a22904ca7d149a41340b0814503ba48241e08df9242f36fc8a78738a41305840ee81451bf2453c9048aa6a3cb47ac15281be87d30f041f4514387823cc2826c21d02c118062ff86010cfd40ae16d886e9c2f1fa47a9929296b70ed43964b138c2e40aa4b4c13d1ee9259e8c3825e90df0dd48fd439f8a3e12fa172c7c7073e0b9413c47f58fea2d6c3278b128feb192c924474d878e47920b0ca39242e0584994874d0e42259c15d814501fa1d6c4378b2d12d2384425d87f5269a2cea3ebd3010fae0caa3a6c1612652413453e872705761d0407e9253265216240b0904d242e07040ae874d20fa0abc3a5866d14fa03f48a183b5242e058415d80fd11ea23e4537834b064a384470c83dd1c1612f430287ef0e1e1c1c21a885b1c26385c8d186810d3a1a5c42686411089450e83e80f90b12070447d872106ea0aec8a18f8904d24b943fa81e926351fd615d820f26821b941ba931f22860b743fa922092cf3e241e38966a6a30f1c1d65217a42e05829a7c20f06e647aa9a6c34b26971c447055349826e155a35cc34b0d7110362b5849b081a12629a3c5ed0cc1498e3908f8924c63eda3acc6e50eb1103620684bca68b0d3c19452638caa498a97cc3bf058e4be2241c56b0aae120c27852f98ec64be29a1c2dd06810bc616882f0a6830aec1078f9c82830f340a044d189a21a4299fc15d03794cf637c933c864b0b44192533d8e0a1a4299dc4bd1c9d4bc62de85c30cf64bc299ac2bb04d2083c44682db266a3e72192c34b06494ce63828d4aa66f16f42e1867aa66b4adc43d531b85264c6c12c4f5b8d3e158c09e8f5aa66719b43a147498afa1d22998c6b51a954ca65549329028a297c997c3b11e854cb609e8a9aa6570ee48ac5329a09a29f2993c1d303aa096a1f4c76906e20fa2798c56d1e6141368268a38a64b1da497c532383d2037414b531b807e0382826d04d02c14bce0af9050a5530efc1f64161949a4bcc0a28a5f076e4c6c0b0875b255229f27b4c3f51ed14c861e583cd16794c6e979931aa63f0dd41a0531ba636386a98ed31521a94c6e0a28a5f076e29f498b92a8a63310d425e53158ade4c52912c25b244a098298bc0e9055241f298ac6590d661cda989c60d0b914c461d08342a61f1ad439b530d8eb64852983c0eb19e94be61c383e8a5e74bcc51c46898c7e193c3448a92a5e7058496ac3870ed24b4e1e083ea9ed3019c7b4844aa58318b413052b1a562223295fc7630ea94ac61d391fa82c30584553514585b647ea0b0ca39228a29f4526864d20aa0ee438c92b114de0b441a5930107961fa43f587ef0faa3d5442d872d0e5214e434e86970fc6099c95488f911ea162434086850cda17e43ac8951108a1b2455087bf064e0ca40b08208a56341541dc837525621dbc2c486e50eb24afc0b99176a57f29f44e781c306b20aa470552b194fa4854954cf43155145165538a39228a0e1c95486f91ea3083c1608f50a55328e4930c387231d4896021917aa28b28e452682c1070e45145379305155141461e786d120a23c428c7c2c107dd422e16d83ac9aaf0a7c0d2482f9aae41cc74146b9a31e20ba355c6b90d564882051c051014541560a28a5e9e6f3cdc58f835716653cde1a68351164924ee00780170159094e95f8e22828b41541b5905505aa051410783410df2094c1e2893b0ade3cda17bc3c51e6d051607e82f704a61c7c1e2905505aa051484582cd1a6e4b54900c6b70ade3e12845d2c101fa0bdc12983c520aa0b546b083eb127615bc7c2873105aa15bc7c286c30e3e0f140a283ad1f9e0a849548f630386153424c849b082212f249dc253078a415407e82f70e3e0b5491281459276051282ad08b20aa094c8da856f2449422e845905504a60f1435b92c1244a15bc39f863f169648041ee87e91ea64a4c554522585ee03f4958508b99ba094a82ac25301fa0bdc072856f078a1c7c35b8cdd0e761cfc24592c120aa0e048458e10a0ab489493092df075a037c83482d7002a070c82a81bc96972ccc9818b4aa583094c66e92c0a5634b548b3c4bb1a7933761e2837d22cd05160a28cdca5270f348675273876609e2900d1332401475e8eb8314a44319dc91052578ba6078a927c3b304f946f63e3827ca1af0dfc86b50e18016054a7c2c3c5258a1cfa7b1d01525dd389e188804d061d33768de8442962b010412c4b0f802a002c0714b0b8042004c06f493ba4c20eb2293c3c50d8615b439f4413807e1232129c4130a4e094a49cd07d12760fb2293c37d0825140e2b5849b0aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x19d41ef8abb8d02216c41d4979a61e260455d898f079a25e431f910092f345148be855b130e4c3c4c08527200625f41d0835706960d644bc897f269e25aa8a2d17d228a156c4c386b51a9625ec987898107662aec4c7912d879a44b255dc55b130e45f444e88a1228a1a3e3ad8abb0d1e47b298dd0070b294c3e2ad8987228645f297ac34b07ad450e3b4914295632ac40ee80608c1b18348424ec78ca618f235fc6590d7e1cfa40ccc950d3e2062682cd05087a10ec763528983f207ec00585ad1fbd3d461b68f50a4bf0dac94451e1845e47820b0c3c702c105b61b9816c8827046420951f186fe497a8c5c039231513461df91f085bf0b7c268451380f2144a26cc06709b13ace3138eb2a5df157c8e5488380f2220a969c50d24c94b463e88a42a4d70e0c935416f828e05ba95dc4e9062126863e889a0a4cb01e42184ecf802a002c06f4ec98c361722682cec908723b3a0a1c143083934063f583d699ff341467f84371a013d7e7af84f0a4a70f1439f52498af20f3480452358b2a489680383dca41304cc0a948b7839a22da8f7d2df209545f62af898ca2a3003c16b814925dd3cd62658f34a28b15744c25131810a067a709cccf1c2608a46fd44c985b2132286bc0dd0286125a869c3b52575133e2f6866882df133c0b750979aee106c73785ef062541662f185e7061d41560e489bca09f1794872432f879e413c19750538aba156c547414380a2050a826c3c50d5e1cfa80bc57923dd259e4b38e109f43074c0ea825e9f030f2c8044ea983a63aa27afcd7706253cde06c80269e6b0b5c80b478d8bda1e320b7c2d702dd3bfe02e84f08d63157c2ae8a9489931ac4264425384a637aa75fca2f039a25e2756c55f0ab62a72754c1d504b13a1e6f582771c4939c62f5841a8dd71bac9a14b0988ee2c22736c3b3076a293a6b6cd6d1a7a03fc66b4d9f80de010c0584d0d85fe434a676c721207d33966768d9f1a1a088c1178ce49b3f33b4118822719c9343667482291cd933b66768d0d043e08ac6724d0d9d5a08846864ced9d0e39c41128cec9af3162c85c873d1301050e1e1804b009e050a6b2c3a707460c52678cd651d4e3aa41188cf09acb3594682822719f9359611482251d8535562dc84d28a133e2428483ac8f171e2c1ee47878f0e0f72681c57509f12cfe00a9234916f072445b4b11814a45f255dc56d261d2ac602e914f20e6125a397c64d0e5d17862f085e90e2924e60189096834b0dd410781a5111920be3338f328d73176410085ed09251a2679b8ac715760d2c56743c98702499219ed21522f2061219cc33d079102ae1e586b881271a24049882f12721cf447d88f7067202ac51c858901d241f415791ed03821b6c5818ab124412c0e0b5887a956307dc0d586fd1cd502ae19c882f127223dc47d873d0d1203a483e82af23da024c1c586db015609640f5922092cf355468140ab905e24e439e833901fa02ac25e8edc927342c4049482f8672386a3dbc93b250d06a602180ac82c3196c359873881271edc8268967147203f4344931720fa03a439e8589055e07048f6816101261bfc0d483831cd641cc0fd8ab1262a12ea049c7b7209a259c51c8689262e03a40b08093105e0f148c989390c6a3f1a417ca39149a20bc52f4093a0fa03a439e85891ece0abc0e08a4d16060f1435b9193062624e40d180931cd52c0e52f8f3703ba39d2558cd551a11259e34487b7209a4c5c83e80e90b120abc0e091ed0e7a03f437e838b04c214bc0508e9a92731c847c492d08d1f194c98e43c9826a1a3a0b0c68902c21edc8f680e907920e0c34481610f6e16247b380fd12720b3453e8b111d890f262c4872120fa3d9c0e082ad02d60f2249cc7b702c21a2439091ed01d2162483e8f67038205ac15683c90b1207040b580e920fa0abc98b893911f623dc43d493986fe07b4050825887930f2482c468f8d1e0b823e4c389262e0fba3dbc161213a0ce698b868882c303f419c83d10e7a058410e922e867329f434480fd23da03a42c4907d1efa07043db8a39055e24e498b83bd07de0ce48bc86ff030a003c0fc80ad1cd51ede344931720a51a265548b03079a1edc07e8689078e1d3492984bb0cea44c479a863f05523ff47db4689960623dc47d87c9167e0f343db80fd149a44ac89890cf0c7e1a243278897078a2a4c3f98a5f0ade0f5c39b834b06ae29bc51c896715612cfe82a87c90e792c0e3e48a7c956305cc1b990d7041e45dc378922492cf06fc0b982cd054a0dcc0b6834510f61bc40508967036d1f263db9169216241543db92d3078229341f682c114721a248008a6f06fa3cc452f921702aa48240ee87c90202359433a82a91b3d1ede3db8aa690870ecc89647b790860d2455887b714f92ac61e683b52259210e5538b0315621edc59f83b51af20f3455887b71472433c75f88971622210a6bcc2bb25e24bd492988fb1ebe29bc76e834b1f02297a59fcab11e0e1edc5a28d79159e3afc59986d11f2a18842978b3e9d7f19d40b981bf1d7e4bd477282af1d563e841a24ebf8cea0a941548ebf068a3bfc7d0c2270d923e526bccb0320aa19d46bc8ab09ebf0aec0b99341269e083c1a28f97266a480c31a93229af30aec07e8ee51dba12f40558d09020635e4157845904c12c465378351147105b60b6914496071edc5888fa11605) (ReplayFast.packedGroup 6 0x2dfc1248b7483731c9439183fd262500069b8824b0c3e098421f800116e62de40dc8b7b0a1a01e412593931f8106ee0248287021e416a0dcc21d26be019c2ff938c800310fc125861f04c24e2c9b8815d043a1c5c00083f50bfa016c21d820b006217449af8881109a212c427819b1f6a3d848128dc5204e10a42b084c308ca15ec0dc882b0f0613f48248bd8837306e40dd8b6503a21dea105c43b0bfa3054105805b0bfa4e32000c43f26e200046288dff18a9082e85b92ed18b100069c59371043a174421e80011406082c7da884d0c4605a49b58fef1845082e10e937127160004501843d0ba2371426a820b212a213c31181690b5230845b6935d1759082e10e937127160004501843d171e255c1058c2100762eb2105c43d0ba21c8c390805904160a1418c81990a2a2ed25c7c5d1087a371426a821d26e24e2c0008a03025e2db402c820b050a0c640c3819b17c614349644b6d825e013439285550a9e15240e98c1718460ff46ce8b130a5e07bc0ab4a03887a17441d486c90bf60d04311884d10963ed47b09049182e308403c803b175a143402ac12f034e0612000c43d0ba200c410e87250e461c7c2f88a030bf6188c426884b109e3ed47b090951b8a409c82484d508de1b1c0f681e7061619a45d68c1d033246640488001171e015407e905b1739280e2f8843d0ba21c942aa87230a9e152438f81d314060ff42e48b130bee188c426884f1f6a42546e2895709aa0c2c3634a038de631ba4abcc231782016426cc199050910fe21f8b6d08764e2c10e84d912ae280c61087051849280e9b68611184617dc2e7900f0d0e21344308a030516114460c4a0389aa13ac35382eb1759255e212936d0c3e18743798c210b9e3064228911105162e3c275802b12ae2eb226ccb6d087e4db4125861f04c24e2c9b88ca30c221bcc9b685f7043a0e941d484d923ae176414490bb14052e2e015802d1715280e64d8a03177942ee21d90f92176403a87cc67d1921136621d812f034e13ac145845118f231ec25185cf174201c426c4ca3887e2db421d805b26da17dc125861f04c24e2c10e90f9230e328c9c6900ea30f1c1465350f98876016c43885cd0b9e4bb464882bb0bb2461c1718bbb033221da5b6c43f0496187c130938b16e62db43828b8896db019c9b6824b043a2e142e79395051613542758b6d05d64e445c380950d0e43e29cac45116f94e463089390887f4db4125861f04c210fc5bd93938c264e469c08b82887f4e2c125861f04c2100e9b692ed0806305c63480590b9a19f4635861118de21c421a828b09d613a45da884918d9100e9b685f307f61c942aa854f0a92074c58986130806327433e800888074db43098403191e307c2e6805910e210d414586e709d22ef44248c9a8807100c33e938718ee10fc14586e709d22eec4248c90a71f01649c6d06110954e2e125938b04c21c7c3908c4d18821684160876ea71709246135389887a188a8ccc02b0b9a4662841c477204d300e005804d1772300c84153879832305460b91c918394e1602c8870a5db1c9438f92eca7071c9439091daa7031c9438f867d17024bb614492ec850b10f41424bd180b20ff439287230e42074c9b685c90b964e049c1937f23aa2f429c1c7230e424e0a9c0c7230e424e049c1d37f19154e063918721087a317c9bfc50b0dd94df621d843d18a142ce859935e81171744045537b98c210e45c453698b42324e1f3876e979331bc21b8c5e8dcf17cc649424ba6e22f2421a824b049f14343de424b848e08dc1258bc9049e087421a80430dce4dec1458e9b0a1e13ac9b4537b886a4de49ba8e9a8dcf10d402183a90dce0d048ee8e9b26d24dd49bccc65086e31529bac54f26ed4da69b5843500860eac1d283a90be60a2c20f90a909aa0c4410080db053218fc2298c7d26f24da49ba8c19176e31ec18f868722120bac87c46e78dce1be463946e7886a10dc373936d0df23182373c6e70b5a010c1d583a5075247743798311040230a4616845308120a629bcc5cd0b9e4d9463d845319214dde08a81c2849f093c1238c2e9793093c1238bc9185d4dc62a781c09793087411b824704962f249b845158c2e145437653759832019c63253738a9e070a5e4cf611822309c8408bc926e630dc18f8e8b185642fe22690bea6e73d843fc844b18554dc61238237049e08744258c2f182217fc8078c350c4617448548c28a6df1be4646536d8e4a1c8c0e983fb0be617229b5c5fd0bfe305a9b4cc4508a631029b3cc6718ae10e45bf53658ba2173c62e536380da010c11b80b0a6c3192c97749b98c9e19344dc535f8ba210dc837535d85d61ff27f6c56b1fda13c26f3d2d7045e08a46f3535ba00e4c029acc3bb0c9a4bba89ac3c50ad244d29abc5830381079601c85dd03c943ae035804121d54a3e07e84b899df4a3c112821f19dd2c6e26e8b1aa6ab087c755535380d202ba9a7c117097948ee143805c811b00ac082808ca0870a1c91d46078c0e410a941c31925054d361768daaa66b37ac6fe822119a14cbe01e81e4a2d70f342be916b21a54c766ce8e95067d4c3e0ee835b1ce9438623b827715e93dd600b90e08e730f0439c48178ab615d47ba88170b1d4bce16892f287db0f043b583ec9607162483e8b030381441e1da864d220e4b32929c76922c945f635b9252a28b)) (q (ReplayFast.packedGroup 6 0x12e2067c0f726e500ae9768b74803b000422e8795003a02d429684bc803b0eac1d28322800b00ac0028001014610d41458455019d001601580050a2a00ac00e870d26f51e6600085550a924bb4821849a8dcf00042aa8549092a0a4424940cf874a0ea435e91c0805700ac00e8005086a00049b38b7f00ba028c6bb828b04e60b8c23784d518ea44442758b9717722e2c001cbe7020a065406780030f421e62015c005003a198421a828b0a4600aa330d37d16f610dc5bc402b8056001400e9319068d175697683e68b531cf46bc898a868f2df421d8c64805700742a78347087610dc5bc802b16f90d1e002801d0a9e2dec632843d18a200ae015811703850c8e08d811f053108360038d76803b0074034854f03e301ac0e2402b8002082c02e401d80860014000801d0b6607fc21a80b301620fec9ba8435074a0ea49bc83230e1231d200ec4350002010c05983a50752007401580a2803b000421a8043016207c400e80b3074a0ea40e990fd036a083488b844303f108360008043086a02cc2aa83ab016207c41a381b521fa1c941d285490e3e0ea406084950226083490d92cb0cc20a621a3d19d022a03020f8c001008610d41d4855303a607c20b7c1d11ed1001621a8001075615541d4855303a60ff400283470086367c037816f0232044c06081f183e2009a0b7c435000a0d1c000804300de02cc6cf83fd075615540e98c2d22c204540608027041a05bc7cd420d80020eac1d281f903fe17b414c41f1a12643f409c402ba1520c8a002c20d037210d400081f118ae35dc145802b238e001c64280050baa13a4644402b837230ba003c0010aaa15248e3923b093100160f881b9041a315c2f9843508122e5c015936d0c26321c8e48c850c62000402e81d30496306c0e8854f07fa152439285551626322c14584d51aee11bc2fb80a305c609cc37384e91772322434386a710be21a400287730f4a0214003400590be218c3b98797000a03320f8c20d086a16a431081f0880701ec8cd41f187fa109400087250aaa153c2a481d316de17cc051936d0516092c58982e30c2613545c781f118f232742748c9b0d0e1a9c42f8f61214637fc5e741f183a617cc1258425000219f40f891c7080632643888c44971f4e1c33e8c1e96df4e0c62d867d16db31649768c288b53083421284350b524d943828c608b530004051828b0d7a16a21a3c20d16f210d45be936d0c262e0c000805d0be606e45bf83ab074a47242049381053108361fe872507561c8c0e9820d04961724309834700ea0ae21a3c347087a074c106843516da1c8c39283fd0b92184c5c1938116e92db60e983fd00020eac2aa83a90aa6010c6cf81fd212643f409c8027222e0304089811518590c8e87e81b5062108361a3843d086a17c42f685d107e60ea4852805300f201ec0378b6f16e62e045c285ff27062e0c318820d170e1c0419f8b62841b074434383230b561f141064347837210d41a38b7f00de429400081b9068e2dfc21a806f0086367c1fe83ab0aaa0ea42a981d303fa424c87e8139004e445c88d8c2e8373074c2f381b8868f10d40008c7516da37fc1a390f127062e3c03a8fcd185e045c28d84bc971f0eac15c43478e020ea4857834696db10d46ff8c4300020ea45e681930116306c19f8225063a2d8c64586051806089438f80011592275c43b852905c62b0c855869f19112d8e39187210c2e4dfa045d0f1232e3a52000c00101162d8c1198c2a96cb015c0c9828496c7074c000824b0bda186c1198239185e30c439287210cfa19ec6194a039912315c6458bb912af1a1c9ae424b8e4a1c8c1fe8ec88117092c045800104662dd2185c28b09d64aea045c001046608e40458c2e849b4dbc645408d8e4a1c84428408b800208cc10e85fd0876022c2f9808d216e07c6392871f1862474c616408d83e20004045843b00b608cc4279095185a44445ed8b91033602320f8c001046a08cc613408b800208d41198c2703e210ec2fe821d0e2e255c018830b16d2022c0cc824c86171744018821d14060c2c4408031087617f438b819916c609369af884d10963ed4812824d239a46b42b084c309c611942bd90ac940717c4391871f0d8e13549af8fa90499255e0008233185120ae3798c5e83e300041198c29043a000411a843b00b608cc885884f212a0a1461380010466066c5ed4001800209140f88c108ef710dc01d41f18496000412281f116e909362e8843d1b8907c6000824503e230b41c0877a83e30004385824d1ec2212c0f885ff048a4d9410e938918511dee2ec820b80a20eac1d2820a8b5317342e78c9118f64724636443f9f5205a2126c44703e1082e888919f053107c6000824d048a30ba000c24b07524dc49c58001041610fc1308c1b26de0d042d48c6726de0aec03c8c8b0e461c7c4158bb910921dec644800f03da07c436385290a320612415c12f0a1a069c964477b8332212443b8c8905c645ea2d4c21d2716000421f8c1b0416092c9b78c8b20921f0c84a8059084a16a462b936700621dea2d4c43f0002082c9c5824b04c2306c9b782bb1916176417185a910ed1dee04885a983362f9a21fc62703a6179c0dc824904164e2c392872326da172421f8c2a8a2b1c34639443f875210fc21c86fd068230dc316894f063e1c34612443f8e1a3182105c0010496) (ReplayFast.packedGroup 6 0x2edc27884dd161a19345ac47978f8230b2066c08d049a31d463b80cd0d9b19f463c40cd811a03344108b94819b023463b82730c32093463a85d1027600141d583a5018600dc23b84d905321fec1538797183208a41138b7d18821b345d080b9019a04045f240b7985a1f0463b867d18f20a9c60c8229044e02da415c5f1000207f488f8043188208c45be40b796fa02dc6204821850e30b23e0c7250e3e17b414486688d9b010c0da88528c33023462a413b811a04ec62a4425a04a3d841fa81d11d16181c36686d10ee62bbc3228ae2827704ec126c08d104104ee3e0824d0276023437380010a921c7c2a984250be213c463d84dd0c3110960468c750f82175c0468005000220ac4d88b95084a1362415c08d18591f0604686e70e4a1c7c22fd34718ed10967da884d26bd0936000824d009a02343738425000a117c3e08b9510421184569847718ee470c61647c1800202341488c770f8230b2410c70d19051f0604686e7084a0014000871f13620a1c2f3846115b62b4c3288aac88bf02343738c2d08be2e5414387a58232039222fc08d0dce09342108c7700023ef463d85db000a11dc26c8ad31f6a213422f935f18e91866572864b15bd136601b908288431c9438f9346853b43ac0e041f180d207c2126c08d176d033e33a8c8e811b0934210845b053a033c2e787c1011a001438b86f916d6317c62584d9170e4d7c426884b109e3ed481290950c31108606787c1011a0014000871f0e4209342d084210df2136662582310baa2e1a210cadb15ba2b642af85790b1a20d441b8f531eaa1d143a1838f0cfa1cb2126c29d019e173c3e08c4d18c22fd43d280010a9e10845c440cf811a033c126429d811a033c14e8c890de6322a14ec08d053a17444159364853b1f04046800500021c5c2a78851109a212c4278fb5204a425426c8c4916d2317414e861908422e1230cc5fd006237145b291ad204e130c2bd84650ac2208226cc7c1011a001400081d30be23ef449584d918be30ec5d9861908b62de4016c05b005a066404846199ec21c9439189190b9218642258c1489b300047de854f0de6312c5e084d908422e1a428c5fd0f820014428892b0c45136602d84d892571f04046892b0de6312a495c2310baa1bcc5c34851800a3124311829d8462089c5c28c21053a30d23e0c08d0e021c44653449f893e1f92191c1c90b1d0a7622d811f26c5023600287250e420c8c14e808d0f82316c382871126ca21445b647c1853a1c44046829d0646180c00283a50e3e1c842ea87c10b421dbc1f382a71256304c5bb8229271e4d7a495c5d11256280c5b947c18ba22dba2eac54f000210862ea81c0811b1f0414e83230d92033c21280050002153c1d48553190e1c44621808d0baa2f3428b83430841023662186c907522dfc0468c1b0fbf0d0411290208f830a7419186c9019e000438f872107521684382845b0ede1c4429283d112ea321c6448b7f1886023460d8341044a145418f87c115922b0c3ef869f06bd25d614e87110e42116c38283230e4a4d944ba8b8b10a2316a5c5c7250e4221445b7cb83188e1e945f54975853a1c149b2871108b600144ba8b6d982a24ac61d497592ea2dcc6098a038f4a2f624bac92b16ee111c1148f6110964d7a495c06710e100ae0158b80915317442e68b6c900703f4295846f09751756021845b21250a7619180cf191a327c6308c390baa32643908f9705391fde0da8862853b17440028001100626c45cc8477239a1fdc7da9025109a01948378bd511520a741538c24853b089c1148c4d1712047c14e48a98e4a1c8c009804320762e241148c2490070004014803703fa0a1c5cc45d5a5da30e2191c3230baa19f461c92ed193118c602691048bab0c8c38f87210b421c143b787110baa18c23d0cc4504622e02318d3650cfa2dba191c6c9019e0c8c2d680050002323438287111886280c02681fd10061c44390871f0b421dbc1d283e7190a1c4462187210e3e16843b78c57000215542a482c911520a1c5f384bd16fe2e5c24d819b020a14bc23b89748bab0e942ea4323819e0004392872303a618c42e49047002607f419187a10e0a32323d0c67d0e1600047de80cf171e24ac3d092ed050e31646228bbb1716174487b4b8f8026116c0588705023e30e23d0c00117450c8e00081d30e461c942e4801303fe411c06783a507520c8c33e8b8f173a0c443d08ba397024bb44954b9d8cfa0b8c1819365000a2e725c7c00526ca19f41718b8f06062e765b792ed175e30a49238c34971f0004067807d12564bb49b28b6e92571c84951867512550c8e000801303fe0b8c0fe800518ae322434387fd17721e845bf8323117b3214401d2ed185d1e8622d81b101650c8e31f85550a921c7c3908c8d185e16843b782c9050e2f9c5cb849b020a0c8a318c6030d92033c1fa80050002153c38f81d30b9616cc2f685f116de19f43188c571912323461786870e22310c5f38a03009a22a45bf803103361e8440188bd16eb069c0e048bd9f6a2114813864b11792dbe06780050002321462c8c910d0e30c464c8711188a2fa49ae8bbb0f4a4e04454c45b0362218e08f80b48f4b08c4018819b11011e8603284a3179a2e8c097887a819f11640674515844a4122191c8a90c962292067c0cf064600042f391030756376415943238f32))) (q (q (ReplayFast.packedGroup 6 0x179c0d98b750002303c1fd8c6108022f1c278830283670c540d9830e8bcf0fec6308001074a0ea401280130bee135426e85e7178e055c1878001181e0ff463983fb18c216ec00d836b0e260e046468fdf0be23f722fbc3fb18c20ff463980250036004c20085f709e214940a88001181e0e941d482e3061e1c4c1c090fb191a2e241178fdc8bef000460783a5075216ec00d85e712960c3c1b58713070232344908fdf0be3088c61245e78002303c012801305c60bb40ab8bc68baf0ffc2008ca50aad175667182211c11173694b93348a170ef4467428d8b8216cc1ff83fb09261254146866289b320dc7aa8c9489af0d5c1ee44cf8af2449223ac6f7245111c63278d4088bf0af47d6413b8ad21c7c09d443f8c9644ca212c64b0c9a24d2210c0af1d7a02ca205ced11cf209dc6a9435f812a0c7c80c835e87e31bbc074430ba1ea1f741af43058e6a198a181c4dd05da252a148c55f11aa163441a88371ea63d548a3801d120e23243b184d0849b45e43b1875b11ba24041a983b526b61652106c52f09aa1c341fd820d1c66137495a8d90841b14bc26a871107f609341068e1d09ba4ad46c4424d89aa0ff41fd8e2f09ba4ad46c6420d8a5e1c1438885fd0d2a1a7c34d843509aa0fc401280130c82193444c88af02a6233c46487730786212c18890b705aa0d5446a41bb887a4ab2096c12d17ca06ec727420b858a35820ddc59f0b363de20dcc3cd07b104ee2c18f78825b16842cc859d17ea3de2066c4dd081502de31a8639056902362d691a4811704f451a405780da43ea019c057005e064c11580908057341467f401d877619342af872c800f175c26c4005825a1dc2001c74f0cf50006000801d01460e941d48003000a11441854005800e001463d40078e0a320a002c003003a000405183a507521a4c18884eb0846001c6164003803a00042f983fb0e4a1c8c002903b000600ac63c867d18ee471c616402b803a001439283fb0e4617cc81d8711193e0074028919f0e22000c33e8c98800700749b680050c1e000402e8003041631d2002c001003a0174002820b185900163808001003a028c1828713000600ac2288711000a1fdc5c440058002007405183050e021c4c001802b0e2230943898003000200742288005045228c2015c001003a471c9b685f701460b8c002871f0e4231ec60c820d000e31dc63e85cf0d0e115c220842316fa319426a82290d4e109442f400380020074051805d247617cc31882e304e631d45dc8b9708a217540198d7705162dfc23784d50005007604680b7005618fc045813b003a319c0668b7e803b06e400e8b7a8277022c05b808d0276319c0dd870f18e506ee04681bb0c4a023461f85e700561c9439181d30b92093461585e7011a314400087991362247423b8b92849b00040e987230e4a179c2e480132036023462882251856305c3cc82a513622e7c5c982bf08ee03fc45241bb800a00040dd91bf185506ee61f83a90c16183c63787df182d04ee05b854f1bfe0702045c13b016e022c0dd808d0baa2dea125c06b238906ee06693831705022e09d80b7011a022c635802b0b9a02340028c7318560a9c60b80590e2230fc43886f918dd022e09d808b27061c4464f408b827602dc01585cd2706111430f800500020ea4623823103761e8c045833f179e307c560832117a106ee30d8617183e4e1464e413b816e19f401540cd8002153c066402b811a00ac63492ed185500ae0dc88bd0e4a1c848ed800500020ea401592ed1152316464783f3027611140dd8c9104960024380850b263a2d8a125c72115ba244c2fc91a30d0e212c337877283774bb43828c9882774bb4000803717021e841148c1d0c361df49b840378892047c6cf402b83a600dc015824b0bda30c2015c0010a9e3044114802b019b11249bb8d9e806f30a401b85d1000a3cfc6194037800a00044268fb518620a445c88037239a11bc21040b78e4a1c7c373845f011a31940dc8c750d9a0334620808d18ca06e463a80b718aa17440028471185a0a1c1538b95183210fc26c40cd811a31940dc8c750ff6023463280cd18f6315409d81b918ea1c8433e824c827706e463a85ff03a217441f983fd000a000439285550e46153c2a481d3162618c42e48c7d176e184c343803b1e8a31e2066c08d18ca06e463a83fd0e4a1c8c0e985f10b92184c36640b798aa023463281b918ea1b9c00280010e3e03345ca81bb18ee11dc05b8c7b10562b843268aae816f31542e8847707e604ec620867d18f20c0c05b8471844e30b41538c1886071c7c5708b4f046211345be41bb8e4a1c7c267413b8e22320a066cc55000a0004024907303fa0b8c2f88c7b019a0c0c5db87fd0d0e31f437d8c82819b023463281b918ea000402481fd0be231ec1488c7718aa17441f98b670dce001438b871f0e42310409d80b715b62bbc570844d0a5614bc292847108ea147c5be8aeb13be2b9457485790326135c88a84fa816f320c05b86f918f902de8d186870bf6212c05b8aaf121219143b940b78c8e194448d8772811b000404686e70f2e033405b8b95009207f4616872103762e84251824d9f2e31e209dcc4104622df43d28c2c816f0234373813b0c32093463a80b70f2e033463b80010f8234ac1818c41044e1fee60c8c2d0cfa0a9c63c47c188ee31ec2a4871f0aa6) (ReplayFast.packedGroup 6 0xad2451c3b106b20f623bbc6e90f411d4e2c388508b673bec47d820d841a004c2d988dd120e0f342ca912910691d3e00988dc8dcf0f3434dc675085d16ee66b8e210332363a2d9c0130dce2372126c769213908064b183ea8027004c1df824d0b760802200c7690e99080615e82691f2240741c3923e8277020c0844025857a3e7200dc27f0b1d004e00d88af02760f042d98025002610041008151119e450c3b4913f11da230c09e869b1b4117563af80e8880304ec3b4849308020bda148c75f0ead04ee2ea801b027623ec148890111921ce62bb935885230a4445745d5827623ec4648577227a0a3448045c1858a0fa2249c76923250d961b290e6884b49e4110822f1d710ffe2ea8df886670ccc1d643fd9d3222a410f8cf281c70a9407140219a7637b413b8e3e803714bc010801b027612f2010c021059609347d183a31d410086162802087f70ef48a94021a13a1da4297813b11f6008449989610aee0a362af810fa11e0072010c5b30b7618bc00d83fd07f600ac08a87768037006c29783fe803700843a7813b11f6083401083ff084a124c1fe802500360fec08c810f08c2070c0de8fcb0a86061438690010519124e12689070cea3b6a1ffc8e10b7616cc1ff84930ea6228c31744938e9e00821ffc0210e9e008421285c10b660ffc1fd8119021a1ce47fe849311aa198a451c70d1d791ce60108425021a004c84981bc884b0ffc1fd84950802125a071d3112135008639c85bb0b66038c3178387084a46e40718021047e3b62010c4252372038c01082551db111de2518d7a804311dc1fd842523723c241fe8f190e72096469082cb0872008223bc4252372038c1248ed881c717042d98665084a1ce41fe83fb1e323c24794843700420b1476c402192b624cc009802101c641944514425884a0b0445b88bc884b18fc21280130b6607f423b48b7916e1ce42dd85b3084a18bc46ac3c1264922de31f87390b7616cc212862f049211de3b4847700c11ce62e085b307fa004c1fd86650e72118445b806103fa091c76c88bd9dae093476d48b78b8216cc33284770ed20fec1fe87390b8216cc332842511aa3c647848f290e221c1477888bd1e5d11de00983fb00423ccc0738477116e357a46ac5c10b66199446a47398e1a17042d986650e7223562128f328e7317042d986650e121ce245ec2e9254122de13b893482771db409d47fd87561ff209dd2610a5a146c012801b02760dc40d9c18526ad04ee09d85b300260fbc1f583bf03fa3bec833852b0b3a16ec2d982a50c5e22da09dc13b036617162c185a28367148c2d985c50b3206cc38591570d8d22de00d80130a56423467287531231175e2b184c3027a20620d9c1b30bad22a675382231d85229607b8cf491370dbc7c848998af21d0a429c3cf085d208668c88211a39214607b81c290571d7c7dd481b8ec2168a334d1e11bf1093695b85890cd2009400d81c110360932334d2b70cd2167c1264821886e34a2200c5c10b661004332481b8a5a0cf2212c425127e193c4b24811957616523fec00105291fee0b49037040d1fde7868f1f086e3cb23efc66126cd1f7600083ab074a0af414a47c1857a40d23d2c7691ff11d3e2e085b307fe0fec5858495092e10062b7866285230724450424d91f60836012801b0efa162410687630e9d083646e87a50b121df4012801b041a1d6c3a7420d849a19a420086690ab20f7c41b8f550b121df448083b50e561a4c1068290880315641ef88371eaa1002106cf55041a10062b589012446239a106cf550ab2162c298890111da0ed4395820d0e5909362c4877d07fa1004371851703061e94457824d11a91e963be88b7039641f407b889a8f470ed480447a186ea45da23ac47501d11df6328877c8f33156c476475387fa0fec3a9477d8f2e1df483e858912c614bc2c584bd03823d9c0d587988ea71d4c68f84370f3b10ec68a47998f32228c4a7879d0ec61d6c4a98961079640323cec0e9262e0abc678826112311e6621387528f2f1c3437e91ec8efb148447947718eb61d323a9c3fd07f63c040dd8f168e9f0cf40e047359022163238bd00707b11b9e0e588ae8d9b150c278469b83ba232234ac56b09e119be0b990e68cd31c843a9465181ee41f2323c69f1b29191634f8df48c831b24873450b877a142a30cc6b7078a0c42305c43919b117de107928522ed17c61da881a8bcf0ee43ce8c9488ef3c3423b8d5e8a170b541b2831089a30ed493b437985aa0d9419f43038aee20ca148c1b306060de414888af0a1615a447d81c90396228426888dc8a1722bc47680250026054c480869f119e0f0c2f388fb22a617c2148c379004a004c0a988ed115e179c47d81c90396228446e85770bee240434f82910a163fe22fbc5c10b6615bc33287388bcf16746de43798bce0de42e085b307f623b445788c909ba04f446785f711ba072c47d85690ace240433488e70ca23c4a2fbc3bd1e490de600d801307f623b445788a109ba06540cb813d038e346477488cf11ba0de405645e78bee23b426e88af0bce22840e488fa8bef23b426e88af0bce23ec26885f1839623722f3c52b004a004c0a988ed115e23842f3813d119e0e040f3831286070fec1818e388bcf22bc00d801307f602cc46180891a310c0e012801302a623b426e8d9883673de41d483a50002)) (q (ReplayFast.packedGroup 6 0x1c847ca8adc839f153c0e081cf0a1a3a520e7c07703aa00046028b7f005e310c1158c6700b6059c0e7818701221e3c7eb90f50e0a32220e7cc4302ce2dfc276844682cf00046028b7f005e08ac38f872102ce16843828be70ede32240cd83d105d2073c87a44ed80020e941d4851509da20a418781f1809e07c2276c001180a310c1d283a9061a13b228ac001180a310c1d29275025e13b64fa8bb8888f004c5bf8c6700b60004602822b0a9e315c3ef8939177204bc2238b97008e009c05d81c2888f4dcc63a811717ce066c0828972885708542a7842b088e13b43ba81c289db00046028c430a9e306c10f849d001e01040228bb918ae430c3d98f6109da4a1c2878c8b012a019c85f8c6689db310c0008c051836087c1d4831906823a2c6ce8c66893b01ac05781130385111e2158001180a08546218033074a0ea45e6844705c60c3c18688290082315c24e85df007a306c10f806303c61ecc7b080950dde322a223c42b0002301410a8c430a9e111c17482e719122ee402084ed015e044c0e244ed8082005c276449d847a4322223c42b042a111c11e886318e9111e5e68c4307520cfc60d831d13e206445f3442b83564dc2209c119219508fe00085d30b9e302a10ac711006506be9bc8c7482cf0d1c63a410d821a1262019c03302ce3232019c0330e0208fc10a8c730066153c2a98ca7035e2e2421d841317aa145c27b884715ae10ac6124413842a31cc0d78b89087600046078ca7047e174c2098c2520de212c7b084468827000460785d3042a31cc0198721066a104c215c23b1871104e21d85fd15ba2b0436890b5235906be61c8033036a06bc641423f80660004607854f045e30e45c488730385085664182151bfe2f5210ac54f24f506be128886282cf1c4c019cc4d02ce2e2410a823f191a00cc24e8001181e174c115802f087641bc4268fd7035d00ce0008c0f047e32342e98215006631340b38b890456329c2fd8413215e31cc21d91e120de061c0c9819910962f545e39025025e10ac8d64413847e329c38a8c8d189a00046078167171208ac612825f0a2a23cc3df843d1fae318473d8829178d08fe47d8013042a00cc6268001181e059c5c4822b005e1c941d485530e12329487a87b31ec2145461281d50c1e3acc7ef4215842a08fc6398e950c360ea496991b6847f004c10a81d50e4a1c8c2f18c8d0c1e1724209823f187106be0d781e28bc700046078167171231348f0819b17e9085618c8c4d0002303c0b38b89045600bc1d48c2506820cfc6ce86f0806731340008c0f02ce2e24115802f075200cc18c82150bc6309419f80790de331cc74587bf1fae43d465286f1035e495c64645e38a9e01cc9134413989a00046078167171208ac1d283a90bc6179482c8ca526f60ba455c421587520d0403b8342806731340008c0f02ce2e2411587250e46153c2a9803300f601dc6398bd50326104c6538517064213dc5628b37042a4dec21d90470bca3232209c07b18e62e240008c0f0dfa478464640338066329c209849d96c631ca209cc250066329c6268001181e059c5c4822b005e1bcc652849d21e900ce6128053189a00046078167171208ac01787250e4202543df8fd721ea3294019807100f22e9463987f9094623cc64f91b104bd00ce6268001181e059c5c4822b005e309402980950f7e3f5c87a8ca50f8642545ea80330ff2104c63947f9a17a4dea209c54f00ea07120b3c167187106be0008c0f05d21bcc652416782ce06bc12a8c8d082630944768c83023e31340008c0f075243cc5e38e7b0f663d848408bd503563a6c007804518c210dc63987f90a1a20f61a0818482cf06bc12a8c8d082630940b388ed189a000460783a50752005c005809900de01ac6398bd5086e20f463087bf217a3f5c1878e7b178e07c62758156835f153c0f881671906047c6268001181e0e941d481af0161104e0b38c83023e31340008c0f074a0ea411e848d035f01045e3830d05ce28aa0b3cc83023e31340008c0f075615541d28549075208740d79299043e2f1c1868c2505ce104c0368f4f1732059c64c829b0936438463048ed9906047c6268001181e240410e9299043e3094209806d1e9e059c47649019906047c6268001181e0e941d48901184a08f42468041178e0c3487749019906047c62682031226323412a8900922731340008c0f0ba617fc311884d10963f5c7b08e7b21022f1c5ea8909808201ac0d180ae920f01b411e90fc920323cc47dc6fd194d23ce1d486c9068240820d7c21d0002303c0d78c4d0456087c5c48c2500da43f20d7c21d0002303c61c81af171208bc3898c8c835f06bc4318c8291db318464c8001181e0eac2aa83a50a922e6414d849b04ee2c22473c3a707460c3213dc1dd04f5238600980d31e6d237646e8dc919a2062c6c448dd9b0232cc0c48cc4915f022c5154881802617b48d547998c9e29323bec3b122311d3e99c874c8e8b05cc1b490e6825b174444040138e9e004c09688fb0efa241c2bb92930a5222543cc90888b6709a4750449f81ee06fa106c57d0e36130c2ad858d106a3d4c40e87450e8613e41cc849e825b14b4009c20d11f6004c2d9812d11ba071c45748cf8c7e2042450c6c923b116ce2d988a091934c6c96648c3879a15e43d1c55f0f4522f641b8594916f03dc454c269057e) (q (ReplayFast.packedGroup 6 0xd240ea81d923d5095e48e825687c30774322425781fa095c07e83e1043a0754008801903b2074c48d43e1843a03f41f0836f05990f8610e80fd00220064056892107c222ac0418b711f11248607e821d0599246e48d933484af382c0ea8dfb03a637a40ea90230442095c667491d843a03f40ea8011003207640e98349252e246e8f580ac84b30b449a241e9814207a412c4919868e41f2489c20f1fc9243e0648a50856b26e44d1864b134d042615a82330561006e00d810887db160c7be935720ce1c7c1e0876b07da0fac15083328aab160c2aa490184e23b1a40dc0f7037916062c0881a91f70b047a5413182621d52479c5750bc52206943800f1d3521ee2bc855b1f7e325242ec26910b921c613488a9057e21761588f8711020a4a42ac42709f51ec62c087650ea90f660d087b107b121162c18f7c900b160c833801303811fe631f9252851f0f3480b428385060a3c1d6478d8e76150c3aa8f89047d1dd605d804700251abe1de915e8d5716dc1b582d50b7216b4115463580ba1e3424b41318c223edc31a81308d1f1b94088466180ea3f322f1c55b0b21172e3908f7a8b93130c2ba84fa8aab159c25a85a289df0f048dd406580ca13dc4024013802613ba2a9c0130d1d15260098b028a2b004c826450980264962276c0130a11127600992e4885b004c21643a980264baa1b1c01324410d7e00986aa868f004c43d430b8026424214ec0131c1d09ae009926e847f004c86a4233802646aa115c01324150856009920283e3004c8c441df80261aba0d7c013222d059e0098eb282b7004c135413f802640ea098c01302b5031600985c8804f004c01340918bfe01642e9822b005e04fc884813101220d3c06281688263174c098413f8bfe174c1158854821b04bc0d3850d25922c9c1a3836b1fc90336119813e806f091c01b403380661c141af87f902ce085408681df006603340d781f10cc106be2a7829d075200041d2830f0a2a1272066c23f035e168428a861f00021c7c39083a904be096c08f86f9097e1dbc1a0846f07a213b41b1830b17f631245d88c3b0072462c7d780cc86c7187c000825f04b6153c2f181c0861700041d483a5061e14542a4855309e2073c1b18bab175a2efc5d9803d063e0c2a1b1c001032e0d8c5fb8bfd18160c7c58d44ed8002312c6068bc900de43cc3ba8bc086bf08540b3810d0c3e00042a784ed008a155412d835f0381155627687ad26e113b600083a9074a08541878167021a145430f825f26e20d1c24ec1cf14550d1e27581a71fc506be0d781f1849e4dc20d7c61f0a9e30641a381af008a42a424e835f03e206c42e541f1868e187c0d790a9008a15542a4871f0e4213b40f880af02320b2c3b785231033444c24c841c83e300041d483a5068e187c0d790a9061e005c0f885ca89db00041d483a5061e0d1c30f81af008a02cc00b81510b9512761a3861f035e00042a7825b0f5a07021afc1ab0939077e0ef803306be30b401985a1042a077c1af83a50e3e1c84649435f97ca16849a741df842a059c08680330e0a1be428a800103be0f445ec8bd717ba2e6c5f984ed00be0d7a0efc705047e00041d483a5061e1be41a085150e3e1c845ec8bd717ba2e6c5f98bed03a217fc276805f063e1a1c04a8b1912862c8459187bf21a63f5c42287eb21ea077c13387c7006a21723fcc10d02ce085401987f9103200045ec8bd717ba2e6c2e9805f10e223ea40cc21502ce043428a861f0002206412f87f900662f645ee88f311f71be45f948ed8abe15e48e54819842a059c08685150c3e00cc00083a5075201a4476825b21fa2062476c0690ff2085400083a50752044c879830d17ae2f745d482e714ad1fe608681670c3e0854000854f038607043fc825f04b606ac08982c1108f3dac53a4819861a2ae438281ce8ff308540b3810d0a2a28c23bac19706c5043608682a526e50436019821502ce42bc30f83a50e3e1c8408683e70eea4a8c3b7800107520e9410a80330e0a0c3c0b3871f0b4214b428d8523068e276c56b8ad51572175c56d47df8ac620623bac215074a0f9c08680330756153c3ba82b50e3e1c843b7852d01ee02d23bac2af03850436019821502ce0844109877507560ad43ef861f0002098c1d483a50e0a0c3c1f3810d0362055429187f8821b004c10a83a507ce1c8c39281d50b9200041d480330e0a0c3c0b390af0aaa15240e787f90a5a148c42385eb008a02bc086841c908f187c0d78a568ff300cc38f87210edd1f7e1d2871f0e424da23bac0130e461c940ea82130eea17223e1c04508391dd63908f968a2b00043ba851517f51dd6000822d044e2fda378c7f30bd30d2c98045e38082068c24e45cb98f631045e584db176d145e15d82bf016114561168223182513b65ee82e917d9111e223864d0c962bd2223cb290c9e2be2215c64d12bd059e019870d02cd073e00081cf17f6302c1758baa839f40cc17482ed1761059e61780130002301410a8c4300661c943918721075210ac5bf822b005e073c12f8c1b00b2111c0b384ed19160d0418f8095121e2b2c3df8fd721ea322428a85c90c2619d464345158e3e2b240008c05005e172c2f4901f0c9a3212276cc1b000230140178c43045636745e68193063a1bbc2828c88888f085462180330856073c60d8001180a2dfc115825f11e6) (ReplayFast.packedGroup 6 0xca4481888982ba431a13ac52904e9171e2af83de84eb09d448188e9114e234429685c711ed1b1e1e5834b0bcd17c629688f68b8f3c1c477831b8da2083213ac8fd11d2158c45388d1079607640e982750d261a7c4658383061e0f0c46291ed0ec223dc88381cd20fa03dc44e427591fa23a42b185b50b8e09d4363838304ea229c46888fd076a1cac44487f323da0f2c3818761040a23dc1eb83db06a2073446080a5113909d645388d1079623f413a83490be109d645388d1079623f41da87190b8616d40ea81d90e5621f42f8835106962304465871d118a09d4331842b1d7509d62e185b503a60c6c18f8ea519421f8c3318274914f07540ec837723d520f6388870d264d022604488aa8ff7157c8d9475185a23d6a399c55f0ea11cbe2bc87468c8f1c048f6464585da39d22e2c3bb26c110860ea81d31d064d5476243e18c9a242a1c4c5c511810cfe0e98e82861b07540e9830d264e0ff4460430d8e1a0fba0d9c389015905461e08f88811323dc0e588d8804736243888d98803f14b445580110a5a0c143b680190a56108429680890a46004401181570a36007c38986fd0e66360446e81910117065c656401f860a007c1c38fa0803f006429680230a3606cc00f83050a46146c3b681d503a60dc47fc8ce5077e249c48f890d12461cbc4854089860a0cfc295876d1d7a1fec296801f0b6a171c0e985230d8e022445a88bf116622ec1f088b08113008c00881510b6a171c363808b061a16d40088019086a022405990e50c89022e2da85c70d8e249c48f890d0116191a19fc52d003e16d400880190046171c0a885230a561b1c057830d21ca191419f88aa8ff70c141df80230a5a0c143b68ff90032146c0d9473383aa006401181d910790c161828efb113919160e98cd3195e41d466f84dd12910c36008802302ae16d42e386c71172257c4a3895d027a191a182c52d061a0c1407e81d5002200640e987110a561c34057825f19ca22c40e38910860b0c3407e852d03aa004400c802303a61c44291852b0e1a055c05784a104be2444486891511620d640428304861b14b418688ab038e2362186c5230a5a008c00881510c8a23a41868d988c8b14b445545c58b8616d433181d3119610ac46281dd1d4512866f392d71c0608846f8444f82ba4142215c8fd0c9a23121c5c38b014a3aa21f3c76122f1095e3688258803f148c28d82570ece171c01184d30ad21c7c00f430d827a232a00fc5c3003e17142cc912284af14ac46f852d0046148c2958011003202bc12b85bd0a3610c42da90e502ae22ac0e988cb027a0c3419fc08511390c3665b8cb5196210dc65d87130e1232cc1748cbe84af148c2e380230a36134c008852d02ae14ac3b385690e3e00640e988bb129225742c183ed0aae25541ac8257015e229c04281c7060b41d43858cd084af170c00f855508d9081e04281a0840b07540e98ce504be23020a9c011004607640e9830f061a1af40a9402181fa0754008801903b2074c00f83190042081410e820704ae1a4c182833f07ce0c4c06f81a31a6634d405785dd086a34dc12a8d3f0bfe1fea1f3c205040e0f9c0ec81d506820c148f580fd00220064057842b264e1174708442b925a0b044a283b31e861b944a643e781fa004400f81d30042081c12b80df1a660ba469c4305840e08140e981d504be076437e834084af095c0ea820703b21bcc1a0425781fa004400f802101be350a103c375040b2304102802101fa004400f80df03aa074c6998d35043e34e2102c021040a03f41b882cd1a6d081607e8011003e037a07fc0ff19c5008618282050042095c07e83e70856081c2e185b503a6198c16683751d0d10ae18292f087cf1c7c7c48903075e0f047a188d8860b08142da81d503ae074c182893305664c347d24305a432008410283050b8616d43318721262e1ccc7c4430583a63a1c18282a924710c166b482771add081e16088c0840b095c485837503a600846f5803503aa37f45ee82571216170c2de85b50b8e076418c91fb06160d0410287bf1fae078480f8e250bba0c1471442059d16081c1028e1f0bfe359c6ce8e23089e3342010c2570b8616d40ec81d306920084485842b07ce24bc33184a1125a0f148aa44a1869207640ea835923d622ca1f3c5c30b6a0b041f383c10cc510ae1a481d503b247ac12b802112160d2407e81d5002200640e98319116610ac057893104be021466d8ccb199a07843d98f611d1633548c08e9288570d240ea81d90682008412b890b08560d24160862d264d10ae36488b303aa075c0ec892f06b224b492f86e9128224dc8b5893d0e3e0f141d640218692095c0ea81d9063219141a0833f1242074c48e80c7018603f400881d70032076448d83ad125612840578d9d004224d413b8ccb1272021421549398c9a22fa49ac34903aa074c6f98e0519b63a2c3df8fd721ea396c3848fa11ca210ec48a44a183ae246c0ec81d3075a1284499ce1504ee37a2250c0c901860ebc49588e303a623f43268d6f1c920aa42588e591fde23dc01084a125dd248632285c30b6a246c331892b1f11247607f80fd0b8616d40eb81d912360eb44958663002200640e9892104ee332c48e806092570f141e088cb11560d6446c49218022006466d8e49123b116c057491b8b8616d40e9871f17ae198c13b8be88c8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c031807b8f7e112a031c57b007a17447da8fd7239a418c3dd84650ac2130c203879f0a81014611188070f8a112a016ce0720723982002c005005a115472a402d881200b2017c2a71c3100b6002804f105239942e7802d00a2018c0488ce1017237dc01790f51fae21340669113001219f4730810d20de390c03d8800821b10ec72184031c990336275800481730014275828a8123018c00289071c31018e00288291cca01442e78e0709d60a2c6fb80b900c602446e98ce10346015a05cc00509d60a2c6fb8e0700a200b44148e650172338421d802f1c8643d408687b31ba63d8484040b99c0e001427580510362015c6e990810f7e3f5c00284eb051637dc0279113001239bc01681e10172351202bc04f2029014671580398e2239a2016c005043a00b471580391bee08bc1118ce100ae381a01cc5f30c6100b610e8005009e08c4116822719c237dc70387550be60a2c0a681fe800b22d472a8e19000a38ac028802d043a08c4116822719c237dc70380450be607f40368516805b00e47218051019a374c0e880051c56386445a8e551b2e00b473291ff09b633847038045017a1232016c0510072390c0028e2b116a39546cb90a909d23384145843b005a1ed46fb40518072390c02880051c5622d472a8d97086a115c6708231005a4254427900f1cca1c1473440cd819a074645a8e550ba6173c6fb88bb1cc903360028e2b116a39546cb80391c8638648ff8ce1008a074201cc0051c56386445a8e551b2e110401c8df7019a0a2c70384e91cca136c039c24f1ba500e622080051c56386445a8e551b2e00e4116807319c201148548e6503a2374c26d818d1c0e141430d823d2505074674d80bd823e3932039c051000a38ac45a8e5500e6381c05e809080e7110485740519c3222d42fc8e54800b386445a8e550bf238640028e0703a237dc02880cd0d3a390c0398d71054e22e20e8ce19000a381c11d824519c222d472a822f03a109160228457036a43220e8c1d10e1639920e8ce19000a381c11d88b51caa365c8c587b30f4e0744122828119c1091621a823b0876390c2d390f11d2a437c6e941d19b2e462c7eb884d116a429c72a4005916a39546cb81d1048a37dc1118277000a338402c870b1cca23148c5440988a2393205cc4891c9900166cb80391c32011422b90a904a221cc0da87ad0166104c48b8e651ae2374c0298d45231602e40024277848a37dc70c80bd19c2094414040bd886a22d472a822300b210ec7218e4d017a012c6a288c51b2e462c0f08e65235e002205ece1917e646a400488cb04e609dc6a28409091204742d68f39161e02f4273812b0861232e45a8e550446365c01c87bb118b41843d94281886a218a122ce1900a217cc12281fd050207fa431c1b510c639322fcc5ff0bf2381c1538e6082c708b40b148bfa15e381a45dc4e9051522e62518e60916b1c3473448b388b63932438c2a70cfa39823fec6df05ba0d0a272c00b1f99107e20f90e5090a11ec27285568f17003c00581848eab010c86446e987761e2c396461184d20ac410b871f078e184484581ae8c230f1c38f82691fd221c22c2c5850dc61d6c3aa406380c61ba21d4c36b07510a0e00082828b9716242e540cd80020332001c6110005092e1a792f28483010412540578482015a35fc56f0d7d177e2ef932e83cb0bb40f2468f8ec21a3a1d2c3a50ff911262248c009163000460348ab80023022453c00117f122760008c0e85cb0edc17247ff9efa1ffa38bc57f19d51ba611391d4828739c40a140ab876202aa192c3b106491b1e2bd924c85030004140426b86d609aa34ec00121d11a5e0008d0c87570f1c931429d87560a72348c3c102610a4616e869082631d7c09882908b571d6c79844cf8ec645e2255c55f14750ebe0e6859487171c5c2c841d983ae076439083ac81131c7c9a8401f803e0e2c044433f83aa0cfc75582231dbd0086010889c82a33e0c703402182a2007c38f81d703b2133c2d583ad075e0f1c1e2802111b2232c46885771e860d2c1e5890307ba402483e8589218e1fa429b80eb02ba3ee425580ab0cda45ba2f8c3cb116116f635b8d4a8b57007c47b44cf91ee073446c44b189a635f2250c4e50a0d007e89a801e82a31c7c0a8442b8d3a1a5c2d542758e021bcc189420586ce244a0a9c1531df623f447b855f07a2081404488ab04ea232c182c359053746cc1ee427591fa23dc2af83d1040a02240a983b503ae074c13a83dd0fd63d548ac8b5b11c618fc21580db07860a6a13ac8ab03aa07641ae83531182234498f925f0d921ba4481916b11dd054e10288ab11fa075444e81c702a623dc13a88410fe613441ee90d311a20d64481925f1195054e47e82050942227445581c7076a0f442e185b503aa0c140a983c30cc610ac7a1890324be1d8446883531df9128644e88ab038e0ed41e885bd0b6a004400c834907ba1fac3f88f55101a4564471827511ee0c141c088c1015a020c250862f0e1e12c469144a18022006405681d503a6128213ac1c70b8d081613a88a711a223f42f8889d0dfa133c10280a7014a237c460862106a21be477c44cf899e23a41c186c7119517c62f888fd114e234413a84cf11d2158c1e583b5039a22c68d983da899f1b241e583b507a2074c9358305119623dc1a582d107ae1fa47a987d5099e) (ReplayFast.packedGroup 6 0x1e0c41c858c893b157c24e41318b1204c224ed14311fd123624088f888831dbc04943f3890223e42ad849d0afa1c6c1f983f909ca11042468407102a13e2220c4d509e612041f983f50882314c62784450a61110626a84f309020fd4273844118c5139e22884d509e6120429844e5893a156c2be84d509e6163c41a848d09020fcc1fa8be108822f7a24ec49d09ca241224ec48111f21274273890489f3062427044e783961d8c46d449d89020fe41fa88f9093a2412220c4410a611396074866d23da1b241fc83f507ee15ec27c88230f0a4864257449d8aea178c41a881d111213ea240c51b11e212041fa83f720ce12749ab44db879e1b4427c878322d912760ae80eb23c512361fc83f70e3615f43f2433f87f20fd419f44818a4623aa22ac469004d101e1fc83f5080d01ce042807288930aa476a443187e60fe464a869f20610cfe19f8fb2885b09dc5ab8684884b139420e44218cea0502209c15f0155102616a927c880f0cfc40f84fa880715fc1fa83f70cea12920f5c2bf03d50f8633a881287b3020c1ad81a087530ef481f4389841e0dd40d28d5705710d8e0a881c484ff165413f918286bf3be469482251d710d1e1a38f0f08723c8a1a3c43d08763c1219fc3f707f21de2186cc950fbe221c29d880d0bc5025610f809485ff173c8ff42f585762232143c58303460702140c4871ce109de1d983d684d70b048fd9177041e0e9c3649333056509162ae91f8847f193c8a2423d87664922098c3c10ade04c2115c11904de0302110c0f7056d085642b88591ea63d5486841ff9b1207ee52b89c7027a2a120f9c2ed248d078e82081e283e308dc3aa402f8b9e1a9a008c011005d07ae00886108263004409841e180221a420efc0110ee90766008880483af004448c41d580221aaa0e9c01111c1004e008801283a300442a941b3802215220d7c0110a29068e008849c82d30044216416780220ea20b1c01106c5054e008835e82a300441a3411f802209aa086c011047d03fe008822a819f004410a40cd802207c2062c01103bd02f600881ae817300440b340278022031200fc027002302e4388801103aa007c0e983fd0e1a02e600f8011067e1c4c2104073838e0f6200fc8c1003e004441e80111c35007e00f88c111b20e1c00f88d900220c3200fc15300e60f444608011003d02c632680b8802302c432880108173157c7ab40b1a66e00440ea81d701ee0ae2048ccef1d623a241108d12811f109493c8e7304523a7a03dc64d1ead00862af908f192900661e18cec8023008447e80210022006202fc5750b1900660a988d8802300441df83bd07c600841608388802300842da85c3057a198c0ea81d91f12153c008801900f619344a081c3055219d402f407b9162307410f8c448033153c15e82c11252242c0e1864d0552033a008c0210b6a170c15e866305820f9400883e1193100460ea80110032309444e822103662e22039c02102a5017e4558c47043e307a02cc1eb0db901466b980ff1a8d00f62b7873e80731d9c843403783e61422017c0fb01f2009c24e902a805b0984021825a80130cec1d640078e1a393a002c0051c6e22d472a8007086a10dc21e8e431c9a33840048e19215e00dc0a84009916a39540028e37000e10f46708e4d086e390c0048df7006e3862004c0391c56001c21a80051c6e22d472a8e4d086e390c016843d19c201bc70c90af023e381c8798d971cf61ecc7b090c100e5001e72680051c6e002445a8e550ba200bc72185fd1f560144670802f1c86016c00480051c6e00c401e808f116a39540038803239900f645a8e55005e390c2fe80051c6e0024836402f888a001a004c02f001200f40288ce0807b00f4703821d116a39545f98231045e386471580591bed01464598006807b22d472a82290446338401e8df6805f386400388b51caa00bc703822911663382017c8b510e23952003c00719c201445f9821d116a395470c82311c5608a4703822f1bee0164004867d005e398202cc5ed051207ec17f82f480a3014472680591a8a22d472a80051c6e001c6708031109a3ed48e6846f1c32047425c4059916a39540028e37000e3384018884d1f6a4734237884f212a017c7218c971c9a35c4742861b1c0e0164947808e80bf001471b800719c200c445a8e5500b64d7c426884f1f6a42548e6808f08de03f405c4051800a38dc45a8e550ba241bc3118e43005b22d472a85ff117d001e70c88b51caa001c703802d1c8601446fb823d0bfa01b487e8d9700be058c715405f800e381c11e886280a302f49b1402d917e001e45a8e55000e38641138e2b017a432a003c02d1bee001c004803d89023862003c02d1bee010c0028e371c3239341238037023e390c058807b1f6a001c6a282871d9d00b645a8e55044600b44268090805b014472180051c6e00f445a8e5504463ed47eb91cd0f7611bc13980cd10963d840868009011a393410184491d0a35c402f802c821b22d472a8223000a38dc01e8fd70f763ed432791cc819b22d472a8091800a38dc2e8816880a3001471b88b51caa088c8598e19017a181c27988b51caa386411180051c6e01441288e2b007a02443df8fb5239a11bc05cc4b91c99024645a8e551d16420418c8dd300c706ac44040519c32001471b88b51caa088c03e8bef17e2393408f899500a2)) (q (ReplayFast.packedGroup 6 0x200c504834b13fd18a63128629004d200e1a9835916450c3609e830c90030a948764347868e20823fdc15b1edd17a61d885e88ff30e7c72747f18b0e070c0e0817d02a11f7e2bb80208ea30d3c3a845a78b163c1c2d385a88f9b162c2f984f90e9a0eac15e92308f7f1b247a8469191ce4314189461b83ce3dfc14b87311c1917ce27c87690755055e00b800b02ad0fce7f883d8858f0b1c46a43ab87e60eac4c4852d14f6071c4e643d58ca6033a1d5c4f907e629ec1ea83ab0fba13e21d5c4f907e629ec1d583d5a26a1f3434843ab87e613e44c48a7b0ad20eac34e868f226a186c3ef868f0f9a1efc1ea87ef0f36042c2f947df8a5a27323dfc35306b22c723cfc5ff10951dae20382b08eaf156c2ae8b548c63039434e8d4687e726243188b450eae18c45a28989028a2cac1d8879f09f218c41f989888c63262431881cd14f518c63b584f914f61efc1e386310ade197c801917d154a1f34924855b15311f361d88a5c8c631e9c318476b89f2262453d876b0f9a1f763ad80e923da4c5423c47db8eb60584074847923d91f36525827d15210eae3ad83aa8f7f292c1d9869088f31b6c0b1427d87661574064864f0f7e47f429e8479101e1fcc3e6827c8f7f0ecc41b88410f8e1fcc13ec27d0f770e5c966423f8aba08fa3dac595229220d213ec0c90c9e09f2346c68d026e134a3b5c76b09f11e9e2ae8a908f3f3d0c5af47918aba1b9a3bac65b0caa009a3b9c35324691dae3ad874d24591bc642083b10de11d5e0e68aa089f313e455147558b623a3239fc3bf058e3e3a27cc73f0a5a13e239fcaa10e7e13e43aa8aa50d52292c33a80b08eab1cfc27c85890d52292c058866d0ec61d5a39fcaa10e7e29ec4c481cd0abe18c61ef863110691cfe27c8a7b0b123d9c4c481cd0c360ed43fd83da8dd30af47c646ab8976357a354c3bf057a4332051c0a309351a9e1188cfa8d3b2a440648a4a89f313e45514611816a339227cc9cd05c213e44c48611076a071c348cf43154918c67a986308cc71a9c303c8650c0d18c69498aa48c370f2c53646118c22262230bc52b097118463b081c708574c5c70d41d183a210aa303c1d1105917fe0e8877289f313e453d45f9877e09a486e8f908be714ac54344f985c2419c07585f3154a19d43c084f9149517ce83380eb1ffe1d94336878114960aa495445c38c7e4c8a085c08502150b861708aa085cb3d5438c8b5b205214e417243af803a0ebc44345b586b248921d7c80d075d0b864e682e11546262439e85b50e42170a2e9d24b1eda06122e1c55f14f60ed42bb85c726b240244208a4b07961fcc53683dd1eda0d6452e45b58e7a157c53d8aa5076a49222a0c78b09d90b865508aa30a8227344c485890e424acc3b190110b6a0efc13482bd25f24aac1d682e1127628dc0418d088b6b15dc0e49359149515062a089cc81630eec05845a7a16215263888f908a832624551854903924aac15e8269077e157c5528a5d0af219d41ef83b926c24bbc4298835152218fc5368f531f0e1f741b88f9301aa03741d686c903460b6c2a083448a93152452545618ec60fea2a9c3b926c115260e493590af22a922a0c217003d14563b190b08a1f0b548f244fb879a210a05dc2870176419a1f6c3cf220108062c183c10ed608041f644f98eda42c226dc2692682223433680eb214112be3a687db1a95120619d8407826a101a218c7f92289101e03b818488070df47a443f78c2e0fda1fcc5ef08350fde7e08fef00ea3dc216ec2dd0d51028671381a2813302840b68099003d03362c380cd03890fd636492be86cb1934374433fa6360f6a0e8c33f03a223c42018785112646048a388d2867f24140e888f1067e236c1fa848106ca23e21fac48111f2072c78388ac86cb165441a8fb920fa03ac1fa83f70aee129a19fc1d111e2120447c8fcb218e0d943af88ff0abe15dc19f43658a1e47b219fc1d111e20cfc2878790867f03ac24088f90cda0fd41fb8735095d07461fa83f911b6074448290c702ba101c2c492bf0ec63fbc63841d187f2236c0e884f9090223e438d84db067e234c364916902e60d9447f88cd086214a4475440787f2236c27c848111f215d40e884070e3223fc3af80cb035a2f4a1fcc4f9090223e40e883f9120a136c27d8515113e1fc40e6880d23f10fe624088f90aea0fe41fa83f7218e41f40ae80eb22fd145e364875b23d9145627c848111f20744482871b079a0cfc26d86c911a605cc1bb90e7119a0ec427d889f039a0f6a27dc49f11a513e624088f90ab623ac29481d089b715f41fc83f509b503be07980ef003d12760e68f80891b05440de44318ac610c21f9c75b012507460e888ac872703cc1c941d189e60fcc246857503a2057c47588d3093a236c8a188ff0e32157c9598905067e1b2427c433f8aea0fe41fa8d03067e1e0c1cc916c89f3236c1b8855f02ba0d142c6855f0e320fe41fa83f7106a1f942928e95187a06445f0449d83a212340ae83f5218e06f424e890489cf0f347ae449d879a03ac7ae41d187e612341fa83f90aea13ec3c18839104e1fcc475849d11b6072c27388ff03a224141e691f90aba1ad44728d4b259a231a0e8c57507ea0fe427d87831072127446d81cb09ce23fc2c8855d03a22392273c55f0b21127624e84e683c315b40f044e787ea0fe42ba84fb09cb) (ReplayFast.packedGroup 6 0x22a411a88669153214440d854f0bf2219e89e8866905320a4444c5750aba21962c68835106e3d4c7dc84f58e36119433a8f93219e129427a83990ef120a60838aa5020e29ec2bc855d020e20a45369121228d20a608385790aba214440d854f0bf2292c327858d0cea2aea36ed14714d908d607b82c5077e09a47c890050f820c0c7cc8f97046608d436e430381ee4b8c40d42998606292a083c10713920a643a9810700a621942f8918114d20f2c2bb882920110a6614c810714ed21961d98a46909f3d5400e42998532041c4e4482b803a20062bb908e85330a6408387530be10a662678107152e041c14c47d781060d540cf46d78ed20bda14cc7530af21b8c2c988351ea6014c5239359152a0a648a38a688be307244c243e1857e22a405e83c71f32217214cccf503060fa41b8880084db1a4c1db884e820f1d4c1368107099e35e2083c1070b0e070c075918108ca274c4e183cf07c109b613687530b1612ec029810701ca25ac0648d3c84db1d4c02981070aba0f7c41a88371ea63ee47aa826d13de133c4f2881f0b0a27b2136c675228e1dec98389e2820f041c3a98053099e16144a8866d0532072c0e4907d111203ac1364299820e2544336907d01d615dc14c91fc8a931754154882a847f0d4c3eb4107847e072c3a98865020e152413e81070a920ecc0e5855d0be226ca2a4c1cb00a615748d98548820f072c2ae8cf501d622c445a80c90dae041a45ac1cb0aee47f442087f30bea48344ce48b199ea03ac0e58053135215dc00d85f51161219611f87778aba072c373423f8b0e08fc0e180eb230207243a9897f15fa263a2fac1830eed0e7e8a38afa847f1d4c029858b01ca08fc1cf80c922cd0e7e3a98053073e290c3a9805314a21da41e0913f2286014c2ae857919ba219211fc7530bea1d4c11f898e8beb014c4bd437987520aac1bc439f8ea6014c2c5866724ce1d4c02986670b1617d43b78b050c960e7c79945f58b0e15740e185f501d60f7c41a8fb90cea1dea238c0c908e122ce799864b149d22c60418ab284d70db4135415b8c2a404c0be8181078e3e640ad48ad87960d4c90e46f18de247f2455c1dd1cfd128e2518e449147083c12f489f8192193c89b489d879a4b32444c9a1136922061028f8490eb0dd4161820f01524b02439ca410fa229c2438c55314c521b60928127007e039a136c26d10f91c8e33a872290d741544b6486795560c0c52847438af244843a1486592f628a45248179147d1b8e37186b090c70efc164901c8dc7450c82945f5899e014c333858b0dc60e7c7244299906a09b67dc877a83ef192c32789ec82b702f43ba8299052e09b40ad81f7004d031606285f4860f243c4c742fb860e0bea12bc3cf04ad201e0e5880683eb0ec40fa47cd80a61f3216ec6df05b90bd613482f48cbb3e4413482bd077e19723c6c75b0f1917de1ba85f684af057c12b485987660e2a429c55f076a0e2a427c34f1eed20f659a87d115f520b62ae855b142d20a628c90528f133d0453947358aee1c8e39a877a8dc7192c58b46d38aba405a2a4c9ef1e822bfa029c0532162152402946058c0a384a1d2c22f1d0505666f281590b990cc61348219074a0cc2353cff122611a46174934c870b0e141304217842e1f0232ec697052518160d490228bbf079c34843a58e46195c1d2425384a6177c113928a8bbf37c410f8e0286bf0d7c3538d1304523ac20f9ce311b1e01840f98e4a8b4f064c65744298a86153424d43f38b6216e4317431f9c42335c1128e00852b157c2ae8a1a83eb0ee453f4179827a0fcc2c74143827a163c17787891081025618f8e5680a720a428c80530a3e162c0bc876f0d6e16f4393842880a7147c0bc8951099a058c35d81f50dc61c84925874104d20f0c2d3827309e6162c25e80610286197486b9205052a0354153801f00a600147258e010d0e1814369886d10ea3f5c3e281e5012a363c1808e2082871b8c3a082e304e613cc0a180051c9638c434385df0f6621ac36985fb0e1a391a36bc79b10760f7a25fc6b70dae1862214c17905c6169c279858b097e050c7258e310bb61be4388870d000a388472386870bf610a435248298b4e147c286482786221b5e71390148a1b162c99d442990be219c430902510d63f6442684290dae38ec190850d1b9917be1da93608287106c2f78142835f15bc0d748238aee1194253460394ca451c54040658c0601920bcc51f02f11fe62af8a7e8eff156c53c431f886e39120bcc5190b4e05e42c285210e9e0c7a0fdc269011105e62c584bd0b4e05e43b78e4e82f31b8c8bc907d245205e478381551c76363c0fd870d1c8e1dfc21d92cf19ad1dfe71d8e47086e10ec718804519ad182e3bf87f9086e182a3fcce3d087a33523bfce2f1c6610ec669431f82aa162c27984bf0ff2363c37c876f0e1a1c1438881fb000a1c9c7238e4b1c4217ec2e7868705d61a9442f886910d61dfc36b8e7b06420c7c0308dcd1c0235dc9b1850d03751fee3fd80d5003d20868e78986903f192c5ad477b8aee4282214c43726be1dec21491ad043a363c02990fd19ad20561ac83dc90270ec433a83590281203e1a5838a88130dac20446578cba195c01347fb8ff6007a403c3cd11451a9e353835e900b1c1438883108f3b20d47a98f9285f7000417d41bb9a3e06ec3ce8f009007))) (q (q (ReplayFast.packedGroup 6 0x27c2320c9c306a226f231cc9df06a2281a311ce27241117c615f8f868b8b146c100453f85862232268c6170eb911c61a589c2871335ac4df4059878e196c02c433392d603244df42cb85962352170c3330b1d022617080890a7e078426883c508e20a3c04485c50aea1d6c8da85ab23da1564364838889a30b84044853f0b8a1ac417080890be22a5405088410fe602242688a768be302242388a68882746cc98042e183c2158414741e18c4611c41478089020e0b840f083ab0a2e104a0f0c2e1051e162404486230be211c4083875f0dc6078495f81550d9218e42ba8389814220d440e8a6907122a3a31cc9890f9a1cd434e80e51a610b8604486230be211c4083858b05c2261452c86b1014220e43d78a69152a057c3a8834f22622a3c2928a82882714fc52c8a69082629da311c651051d17160838089152111c6147808908e2072c9598a7688e30a3c986828f0e42022408386b108e22a4405088371eaa2a5453b85c5003a3db452345c58d62028442087f3102a2962238d2b3051f022454b808908e20a3c29f8089020e171453486078af20f3c36884730a6a405a2e2c5c516850a3e0448471051e14fe0e58a76851f11c429f871f0112181c1e282d5207e0dac1418a7720a612fc320828e8c0f15e40448a77102629622e2c7a70dcd11c629f8089020e17143038a690ed20fec23846078af22ce48a38895101a450c3ab858c8507149c3618639061e0a0c7e345ef8ada1b0c7c245c58f4a14fe04485c5039629dc04481070a7e15e43588a9114d217568908f108a7f171404485790d6217c454a853f0b19171635880890b8a2a544618a768b8b041c0448a91014220d47a98f1114d202240838a91152a028441b83711eaa022400e8f91148d14fe41b8f55003a218c52344739e22057c444447184962962223c2fb072309bc00f438982be3dca199c53f10690c8e0af86d11ee50c1e3ec8f7285331a7c4b440a18aea1642044c0a1060e1d6c14c80890396041c19180e90cda193c40843238eb6072c525857523fa20d442087d50fe64c348f68a410d920d4c1e5815f072249da183c2990112072c050855d020e39b419185750b2220dc4208f550fe649dc43986e5245219b42ae81cb0b2220dc7aa8e6d10821fcc93b8873106a3ee43bd9361241a03ac5278a3b0c9e0c1a191c1cb14960ccc551429981421f6c14c42ad8ed63dc214cc08903960284390810705320c8c15683c304d240fc3b98a70855b15742ba81cb0b2220d442087f31f720ab4906838914750c8e2ba85ee855b21043f98a710bd2298214cc1cb0aee47f441b8f551546157440f4089820e022407e82ad07560a640e480a10b16032c23942ad81421624083808905320ab40f080fd01ca1d8c0e4855d0b1612ec69e8c8118fe1a7406485751492119484c42ad8ec6072407e80e50b1612ec3338471116500be2e78607005d0a66050808901fa15743e68575064620d47dc89250cda03f43e6857524324282065c4bb0eb6393a044c0a10b1602241568777019602842ba90c702ba41f407585890aba163441a8763257e03a4364866d0a7d032e050810701960a6455142ad8112028408382ad088e29ec2ae85750b2220d440e8473078a4c34532815f0eb63cc48f688a114f111ce2ae8788888f188c15643338aee1712156c0890142157408382ad131203944c085750b2220d441b868b1eaa25ec3e8898d0ebe16240f081551042261c5e28d311786130c23984e0855b02240508107055a1e3453d8a430aba15d42c8864f1076216c3ad9212855b02842c48107218e3df406586670ec64acc75e92bf067a397c3c581f9025e1bcc83b8446819716247be90c720fa1c841e085d501960ab4199478d8aba29ec3c4c5750b2220dc7aa92d114fd1cd652e813d1531022604487350142162c3bbc6510b51022604480a10e42041c2c490c71efa174a32ad0c7057e1c8413480f7115105861e187210eb61adc8c981610caa1e32323c79719e118c638886468c47158405040898c62028408387350aba260453d857504d20afc2c888371eaa03dc7b882b10c4601dc43c80888e6b1454050463181421b94914866d0142157483e80eb0e69188e52a932b14fd09fe137903e8143188c13f81cb020e02843bb86310ee629ca3bbc27d14a118c61e880fd075647cc0e588410fe6483451e88351f7215d41c440a18c4609fc0e5855d020e18c40508aa514e629442ba835307962162050c10704fe188c31881cb0aba2a942ba8591106e21047aa87f314a21f44555871f0eee0b541e2903f04de0f741a4835d147a1adc050886e8eef072c2ae8aa50aea164442087f3102a298a318c55d0c622a942ba81cb0b2221043f987888c632a944c7855d0aea072c2c888410fe603dc17a920d147917be0e585ee8c471ddc13fc27f0c622a0226dc79f0c450e2615d84da860f0e24336881084ff20a4318827e858f057c3eb427f820e263c0e482c7060e22d41de8aa514a215d42e2827f155621c451e48b5820e263c163830703922a9453185750aa609fc55588b1a5aa28f2438c769227d0b1e4c787cd0aea4aac0e488b1147a0b1c4388aaa916307242ae8a630aa605e45559143153d2226368911c8f4b0f043d24631905222240838989039226242f987cd0c61219e792871122bd20a64148867150122a697085d290cf) (ReplayFast.packedGroup 6 0x40541894587859a33747e584f7854a379446a44e78e22162c7a4876f078a15bc2de917d0e62194c32c83a705b2009c273860f0c120aca273c58b1e921dbc35b856f22fa16f41e287310cb210fc07d82d702a206a41d3865305b2009c7e480eb11e207042c384e6835306a493f44e78be6162c7a4876f0d6e15bc8be85bd0c7e1be42ca80050b4e013483c89bd1b8e057c27b8acb09ce2afa2d3c31303b61eec46e88f7031b06342d348f79ba2373c6e58cc305fe35fa478c58b0f16147c92848ef86d60b54462876f078a15bc8be877b0e6123ae1c083c917fe4842474ce271ec5239e23087110e0a49b2312c6251cba183c15c45e38bc62a12472c77f228a2d02471c3cb14111eee41a883710823d4c3e387f30a7e20543dd9272902b278c78889ee8a7f205450a41ed83da49fa1b3c53f06cd238607289c9066634f21c8c39125b9236e95284f0900b378c77a818d1b790d9e1b392b08a7f083c29f817f06ce05ec13788db003d1dde04488e10eee2012470c089052a164c41b8f55100a456439c89e6900b022414a88050dce284a413c87313a115062c481c31efa431c07c82a1207e1502141c3c50506209a156c3a705aa0ab246fc5091ec5236e0f68b1511cd23664c98f111339122e093848b0241235651d88d38e7228a23b5c3a70ed523460b1922888b3116422d82aa919b0abc8fb9206855703ec07c826305560982465c2131eb10aae15581ed09d9231e07b833704420ac47cc8f970c260a72462c0f7057e09a41e185b301b61b1442e428980f20a22460c26f1edd1bb62d885ad0dd922fe2af89d091773bfc18947938ba24d7c0188792917318b413148b593ca4d6450948b38abe2a8a454c0db052d22860448a0e8037064c00d488d94c24d6451f488984c200b474d43f7938207244be40918122202c1af428987ee41fc914414d906205341e1837f0512177a440ca7f148629e453d801d1f6223ca43cc6210d0521ce39c89be90e333c41fe923303511b0e4c680b112f50a263618527051249a241ec835106e3d4c7aa8f11107a2cc242cc98d003a25ea414c84f14a1209644a880d103f15dc2c648159e2228020f0c1e11381204e05889be882b072c20a481182f63cd2402c089144d1f661a88a3c8faf2a44534831b151d1e9e0a488048f3f157c530479989ee39123afc6d11e2220948ec46eb8a52261a372c0c91a6d19be5288f111481033e1e1838305aa19bc92a9191019d1a2631f917c8afb14641d544558ade0bda20ac57507960ed42af83530715011e3358047008204821f0ca05144a1b4450f41a5841e0dd437286eb034a45dc8ba931f02c603c407a81350c56007c04e8260870b1c341c243239dbe4ca46844307a0e61e62001c2c514fa297c161830706b2000c34443078ca20ec48968aa88593125c7f3841508a909366878e25032a36b20f5c11720f9056e0ad81eb044e08c467b41eb9d6e0894692415b9dee343c1148eae812f027c04b801e821b093408687db03d60afc13481871d4203dc0fd82b102b6101c40d41eb821a03dc0f5424d821a1d3c086875f07c20b2412642598afa0c8a12bc57d04ae1b440af8306824b0e4c0de825902491e3683987a9024110b62b783c10859043689e810c8b0b12cc2088494821b043453e442d8ed243fc1f5425982f6074a086ca4d225610b43c6810d155229bc1a987890ea62a82086c2590ade16243c6842d030e1c7c3ad858523da4c5408684690ffd096612c8a928f1b10b4895865115520f3486788970fe60f5c1ae8a390ef703dc161820f0a7e0694110874184e23e7a36dc36b0e8110b689583d107c215bc36d80f70ea6206c3c6877b02e205ac0e984d1014e1e7c8be863f22664c8459e8aed16a60d44310842c8f3f4c841e8868910862aa23ccc5d9229e126a053c0a70966048a3bdca25140a287c78887890cea224c1a5885b0ef627ea3c6c81b01ee0f441f0856f225606fc51283cd219e225c3f983d70692000c1e282d50db212fc35f8740800703dc0df885113f60d5c4ee82c3041e14fc0d2822104e2000a3bdd20f22f91b6e9868585218e16241e883e10ade1dec0b5875b0a524c548f680e90db64634086477b8b1215bc38f87ff08d21d6c98a810d23d91d0635b82d5019e22020d7c659035d096612c8a4c8bc3150c0e242598bc21d6c32783b307a211bc1f0871f261a29bc1e5835307ae1fa43f587d50f8e16148f68aa10d92057c12c832914be0b3c1e286b70e024b1a2f0c77b155110fe1d382d902110b961da834b05ca34021f0ca9314fa17841f0843f154d0f8653e85e104021dec3a083e08f130f345a547318e624b123bdc79922650b763ad82dc8cf309a415f881b093e03dc0b58171060602f4268464b8a5e12da1f0c81b01ee05ac0b883e08bc3194455444d1814a0b0c0904147828e052c00f42dda29a1b9483d83770a96150c33c867705ba009c35985e10e6d08064e784d10ebe146c4e4876d0402274432590b10cce03941998d628eef0eec4df475da54e1f42268c9c9138a273c3af877720fa1d841f384d10eba03ac07483ab0ab22744336881f08ca15ec86c477793a60f3433a906701d63f423b9d29313a51d7e77d89ce8ebb185c2c04717879e1c5a3abc54310a11cd64e186d113991b8e1078375019e4d0a358c9bd06ae270232dc65b06a2275232dc9d706ae)) (q (ReplayFast.packedGroup 6 0x2240838577052a164c41d885b0cce1ddc86381eb139207dc340828908ee3c620b3c1670e3e0f1481f80130076058416182c5057e15dc82985931076216c11782210eb618fc909422f8112041c05489cc82c3004c04481070aee00ec11783c3023e0aec95587cd02c20a542c9883510823d4c3f982ab0e4215020b1c6bb02c50aae29f83dd0c720ed446188e307b50586955803b0576047c009857702c202248298593106a21047a987f30a7e19041ee422f8026162c0f2c4bb011223820e2c089052a164c41b880913920ccc0fb86c082cf004c2bb803b04d2059c16282c306020d2404490530b2621043f983dd1389059e01d82a104e209a4009808902ce0e040e283a3074e1adc18e8fc7061d059e01d82a104d2004c04482cd06fa059c0e2c269104d059e35b82aa815302242c988351ea620540f289bc807708bc009803b04d20f0c36280f70b66217406b811f020e195415886150cf61c948c8924b080e123201dc22f01ee02a41588ea10026041c0b383810076084435781c5020e15dc2c585710eee1c842c48f710cee2cfc0c2846d2691071615886150e3e0f141d68407055a071433d8543016e45f20b3c22f0152004c75080890aee19b40b382950b2607be41d885b139207dc340416781ee1c7c1e2903f030102a613883a3074e08bc07b8013020e162c0b3838101520de4706831103de199418e82f9202a3dc217cc38105f10c761d3917d0a860a0c0e240a987021aec356829d043e02a42984167845e19440b342218eb6464a0b3c22f06020df400981670b1649141b580f7063a16b47cb82211fbe3f0c0058f75038a35942a1915d22f90c7613886650eae45f2180c01302ce0e8c1d380f705560be44748f7085f31abc2bb877685570e8c1d38f8511d217820b3c57704e21a4c35d86b70d5a059c14e82ab05f20df43bb42ab85561b848f642f98d5e02242bb82950b2620dc7aa858b0ede22d471687330c71058e155816301d108be009858b2579087e109862704c10816134818083cb15d42c988410fe620d47a9853f23ea08f450441d59f92443a08ccce31cae08a41178e091bf20a7c34b407990821fcc1ee8abf15a2181c4ec406795822b7430389da803715148714013802610ac009858b0036047c16a840906d6075489380c51f82391403380f7103621440bd85430a9a074c46081a30b0a14c2033c3190a1a10d4917821d041e08143168e090de6395c0338fd51ccd00ee1618366806f1b640b3401b802611541fd801b069200dc42888c50ea615cc756859110821fcc1ee8880806f006c009850d006e10d41c08bf504e609a443f924b00a61a5c18082f91bf2366473381e50f661ee47b08fd9007638e42088151091a1fec3db8079080e0ffc722844b1c1100de009801b07020fec917401b8026006c01b82c31c3500de10e846f0a1a10d43168e571c9e114422d84451c72338c3c98e4480370e940098e2d17ea0b8c22a8ead023209a446287cd10fe014c2ba84bf01d603e407d82a5081e00dc7048dd51bf20c7410f89930036275a25fc1bd0f6e1e2c80a840719c6366470482b9033221dc82280048233004c22a83a51c5a0fec2c582cd10361d4c3c590150a6212cc46a81191cae406c116c7090625046611682311bf2338c08c8634874b004c70d4181a5c606f20becedf074a3422066c0f7202606040be80cd092b074c4604475856e0ac4304829c82b30e9c1d1815886f30e9c1d18e2682b3416477140138b16004c08f80c502b21dbc2c4907d24be0abc3ac415986d60b541e29201097e21ba062c36b05aa0ef436c81670a16389c187901500020de40de4013818a1c842c4856125b2194483e90c71efa103c00983810e1e2334166860511a9004e0628797018a4b64155815920fa004c11bc2a91249004e155907d01f216247be90c711d611d40f681d7002614241898311046e0e8c159874b05be058a23ad07d04c20abc49241598e42194486385891efa103c83e8561119a0b3446a887108ea1b5433b8159035306a405641598b9a056480d8629099a1e2a207c0530ba50aae35d86ad0dde2342062c58b081e0e0447d876f078a15bc8be8659018a03dc40d82c30b0d03162c5840f11f61dbc2b7917d0cb2194c35b83c50702031422c82ab0c4e0924946802688b3091c0f6830f06261fc416b91dd09190aae20780c50b1623ec3b783c50e3e0e0415581bd01f203ec15282a11eb213b2155c40f0b1623ec3b7856f22fa196432983c5070212fc1d382d905ae009c10988cb02a20ae433688ce818b162c47d876f0ade45f432c86530d6e0f141c082ab0dee189c01382d9018a188c30c42ab8b1623ec3b7856f22fa16f435b83c50e3e0e0415581ed0fe2237c0de81c101f61534057906908b2115c24a48dfa50e477416b8618855719641e2871f07020aac0de8587887e12fa207c58b081e206c42888c50ea61e2c2a190150e22139e357876f0d6e45f48ae8312881f162c27384f7059a0df420744f78b7a0af43b7440f8e1a103c49d84f7037a123407d8705035113de05a851f0f6d103e27382cd19ba103c27b81bc881f139c2c382cd19ba0ef42078705258a0e9c16b878b080e0544307cfa70571103e27382cd077a1c142c3878b167e169c46f80fb081d169e2c58530881f070c2a68543167e1e2c2d3840f01be126a2d3c78b03fa) (q (ReplayFast.packedGroup 6 0x4666b9830905fa0eb4221812102460a8c6ff811881f736647168e6706261a1c424805d1c1238e4878935d08723912078c01301e2047c009838301e204e483e80fb01f2051c1898129124a1f7411086771f8d04e63568162825303c400983830f2e249415482af19e2098446a411f8356431a07ac2d502e61d141b481771ece06fc2a580f9028e06dc09c848d008609d2078c01301c203c42c5852f0ede1432078c72701c2004c2c586b70a4203c407a852909760b8c009821d0706061c7108e4f1c9614bc84b8e310bb61be438680051c8e1a1c352886910c21f84426836126be0c8471d87bd1b9903d62c584bb059a3842078c0130a520b8c00986b701c203c48f8821d078a00f422a852107560e0c39381870b1614bc37c870d0b2a12f48898005106a38847238e311c961a1c7a9881d0b9e1a9443488610fc221341b0935f1e220c842e48a9e81e30f1435b803d00ce115400985210706162c90082cd074e0b5c21f80f901f605440ea814706260174021852f0df21c3425e80050c1638846c78e3112ae392a070c01306f63e342878013252a004c89d8f0722c645a42948ead01e20384520873914e103c60099169227614a47568f0722c617cc2ba8593106e3d541248aaa81c317cc06bc6d1079e405a068ca1914421f444f440c1833a0682054c26f01e211ac06980c0812f12cc04b8127025203d40e940798e722902033c5ad0b5e06ba009c58b00261af40338079011202a415d82bf01a203ec15284bb060206a418f89bc81a3019c009807901520afc1808067002601e405482bf0f9a15d404482bb020e047c2c5816720fa06f40e1859309761e2c3db8b3f0a9e20d4070887f1ea635b4203831f11b102a608383c304d21b1405480f70caa16cc158885d0c2a035c068922b04d20ac435e81490e3a08442844149823e09a415886150d7a4b749718fc5002e0d8c7a3854b0a860bec2928f5e8153041c08f83c304d21af405481490d2e0a4c825814f0f16012c0e0854b0d9905261e1826923de46840a440a9823e02a41c082048153041c08f86bd015101e6033811f078609a400986bd00f205840c080f901f60544276828917e90606462858b20fa13dc155416180ce231400980530d7a047c03c830102930f0c13480a901f203ec0a884ed1e6a000493a40a984d206f40c0876b0e3901e62b58417029e131c278878b2549019e009814901ee07140338079015207ac1e285aa8153019c044814902ce01e416181c502c215d40f7836b015107be0a480790586004c03381c50112059c0b085750eee08bc16a85ee82cf15744e4407980ce052400981610aea022407b80791ee2059c1b5838125c60e8c2d58295255e164c33681ee82cf019c00986bd029203dc03c8f71020e0ab40b386670112162c4e481f70a4a12dc76c41678e3e0f1414183ac80f3019c0a481c5002605842ba80f70d7a1ddc1e285270ada02dc04686651f8a17b475090ff1c19019e03386310292019c03c81668233128c7314079802614642bb86bd01ee0dac11b83490586071438887130a4a115403c881b2126046203cc4ab0b2201e451b406782921944033415980ba13ac189406780261af40a480f702ce0794161852500ce056472e862505723f7c03b881a83cb15ac0f28417029e13c42a5885080cf004c292814902ce0b0c28c80f70d7a08dc03390931035019e00986bd029203dc28c82370a4a059c16181c50b160b643b787150dda20fc0fe831309d641e403342d980261af40a480f70a3208dc2928167058615ac2c583c51062149c35f86530e62139c8e183a705b213ac013907900ce42bc30982b880cf182c0334167829219440a4858b038a059c92242378ad6105c0a7878b261613c2033c06715ad079607b82d51022449c24a801e838b0df4357414983ca052408384f90aea07120a4c1e50026162c0a4830b05561dbc11b907c86170524009858b077a0df41609151043e054483e80130b160df410f85190d7a05240f2821385820ef48a881510426070c246854d167e061406f8077081a4b141d3860e8293004c201814906031c44155414983ca004c2c5821f029220440eb82f98ede0aaa0a4c58b0026087c2b581e50d7a0be41d083a306020aac3b781d724b6172c265814908d20f2499e8026860306040a884cb029222ea17cc0130b16087c0f282ab0ede0a240eb42ab8a4a1432144c2d70f4d092600e8a50843f1af420b814f25be149425e8fec84270ef416a91270a160c3c713844683cb162c0f2801322860f1428c83ab0d7e15b429386530db6087c16683810d7a18fc2d5845904920aac16c80270426189c144825e85570f1400986bf0ada149c32986db22860b341c086bd0a320eac31f85ab061e0a260ed87bb0b29092600983c507021af422c85270ca61afc18b856d04920e9c16c82d7004e054410986270386097c2a582fb09e214947f085ba84930f1428c86bf07021af418b88310e3e1e9c1d68fcf061e1234151824925921be4264861d0615087e2c581e502cf004c2b6852710620f1435e86bf0ca61b6c28c81670f4e0a241e2871f075a09bc2d586bd07020c5c30c848d003e4774920821f0cf50a261e2856d21fe48020b3c3c50d7e15b429382d7087e03ec0a88185082e053c46d4161811200ee08389cc802700ec009816101ee0afc162816703d7) (ReplayFast.packedGroup 6 0x45cc4c2419d8ca2082c0529053153e3c1c54c85790b1a20d424f8f530339082e03380c5041608662bb881b093e057410c821f9e0e00848b48aa28433008410c875f22d229c210cd1691555082e03380a5018a3c1c24f814b154a29ec54891731495052e2bb90530b1a20d441b88411ea63ee43f9814b041613d43eb420b94e62a041a583cb04ed03165318f07093e297418d8a52814b019c052855b1d5a03144bc916903d503162ad8a5b018a194454f40c59d5a03142ad849f14d6082c7838a9884170b441a5905102ba206a0a3d1810755043e33a8742814b02947838147130e2a640f5857522d22a740878a48828f051c05290c702ba3c1c2c4820b09f20384109cf0709f215d4033816100420562105d0c702ba04c41d58575040b145c27291d8828f02940a38a9f130e07ac52481fda2d22a7433a807a83df45a454e417783de29c20a3c1471e0e02940bb81e5a2d213e20bbc14700ce15d40bb81bf06de05cc8b4818103ab083436480e381c60d120c0c18114c505de78380a502ee058a0c0c0211555058e0c0816282ef45a40a3c0a5028e3c1c1d54147814a051a0b0c97d039a29520acca7f039a26320a3c1a90af216340d788371ece06fc0b98f550a860834364814701eb0ddc07a414790b20734096c159148503d63fe834506860abc10c83a11202009c359925c81c315d42c68835103a029e1fa91d8814b029404d881b01ee0b140b8816b03a60482052c651103603dc24f817102d6074c268857700ce1634046c835011a3d4c301408d906a21047a987f3252628f45398a6307961df2033c0670aba0234052808913910296052808d00ce157c2ac80a701c225e40e486d713a103860e280a7814a0234033855f014e22fc0e58a7e814f02340528d790ea6194407080670a6a14cc2ac858b106223bc0538a65138a2a042398a7a81c3023405280670ab614d429989cb0392072c4bc877f0ca21d4c1058a9f153211cc535408d8a520294033808d12f2073475680c5a2d21dfa046c06722761944294877f0ab615647568a9f24e245f2033c0a5018a02340338d7881a302240838577106a20dc7a98fb90ee6228450584f51429019e046806701120314052865110a2150c05389c480bf16340838089106e3d54068817700bd019e04680f70152206c03381a3013e1d4c1b585a70d7a079204fc0d90966027c0914067814a023406288510a8619442bb80a700ce163441a88371ea63d540ac80e080cf0294046858b018a1d4c40d878b10a2150c8be80f701ea457435b82f7078a1944033812d028e149480a41478f16139c18a870f05ae4a1c96488e6825b162c3a9881b01ee21442a1917d05ee0f1432880a70f7a29d42988289250e048c248870d0375019e052808d0b1603143a9881b0f1621442a1917d01ee03d48ae86b705ee019c1e28651014e15dc25985310512061494390ff0e1a01dc2c68ee31f16339441a866d159a2b4455f8f530e9103d61c082c311be122a053c1cb137e274c89c91330d122742046c0c501ea3c1c3288851103603dc24f85770a8605c40b58383011a02a40e98147014e13442c68835106e20ec4208f530f8e3d5442d87f3025a052c0a4801d03dd04b635b917d062618fc0ed812d02960ecc939839707ae4a4c3ec8a72825b03840969101072e0e3c13c412d96824bdc56840e1873e2c1a046c58b014a03d40468383093e194478380c501c204b4333858b0ede15dc2c68f331dea20d40ea864f07a63d4c8678a96825b15dc2c6883703aa3d54096883d02c22d1a046c383103605c44288543093e03dc32886b722fa02347e2864b16223e147ef8f8a83df2a8c7888aaa83ab20d47a9814b8cde292a07ac383018a029407a81d5027241f40d991f102960b3475f88cd0626010c32341eb839a29e20eac0a5018a3c1c07a81a9075606be2ba85d514ca07344bf41a9931e073454040c5838a15840624177906a20dc7a98f55102a3c4400e8a0680bf289c02f89ee818b02940bb81a119ba06bc0bb80a5034207541be8f4919ba162c0f580c50d7a087c10940c582ee02940d08cdd018a06a20f5c9bf0b16039433389c909760ccc91e41d5814a33747e580eb035e26fc83589d0835f072433a86c2835315e44df858d106a20dc7a9814f079e19d439741a193a607244c740978152025a0bbc37b02ee3c1c7c6913b0a1e15840c0c72709f2060439384f900bf0074443880d00bd06767888a6a830315d4890866e80f70eec03d417786f60ef42b08f07219a0fac0e291690a1e14a42f98a9d02c72aac18d8a7082c320cc5a14159803a29fa0a7cf5502930074538412d803a2d32094c3cf0d35047e9ac8a9c823315e41e6900a81f7157c52740f189d20562052c0f1014a004c40d817102d603dc26881d3162203862c5864a814b004c078881b01360e0c05286b710a2150c8be863f05ee14a4328857701c2061c2c5852f034e1be4386824f0626139c002805d0052182c2f188e510821fcc1ee80fb0232047c6c68d910b9e3fda08fc9571c5e0bfc71941199ca6390471a8231025903ee6698caf12ae337a052c01301e2026c1c188510a9e206c24f865101ee03840c3858b0a5e069c127876f19c639140528709023219a472b40a59b3238b473380fb05fe001437e8e568137206c0b8816b10a2153424f80f7013602940b4822b0721))))) (q (q (q (ReplayFast.packedGroup 6 0x3ab20fcc081047a01343e68249010201343ed8a7e83c30d6410f4107820e014c026419f809a2712040c6510101058e41b884f147d04c6033873915ed020628a808100ce01340b1813103c1058e02680670102133c27c83f702c505f603389fd0e7227820a5c06714c103a64cf857726b226ba040c515010208ac07481c910b225e440040e9809a020483e90c70b120b8c3b184cf242a4afc98b83ef0f161bfc1c3929f10d607e40be40818456067c2c4814b0ec6133c90a92bf01d213e4364866d2162165441b8f550102052452040818b2a20d440e8575069e057c984808082971d8c858814b104d067e115851512f61ce44c6416f8fce06ca076c6a707bd02060af857507be0b6441a883901da1f5440e87af065613f428082c7033e1314040816e85c3156c202858f106e1a2c27084df05da01842118e3080eb3f343de807503790b7609e8a7885b315d417042d7949e29840ee8a3a855b290c52a81dd145d0aae8a18a8082a7054c52842a38b6a47ca14ac05f118a019a0fbc65101cf039c14a81f68533149453a427d84fa0b14428854d0a86206c0548393203a05ec0d183a303a6105c7508fa709350a5611e89d3138a19d413e881283ef07dc147c289047a2742144c7dd00bd098606d865f078e17c20fbc1f7047a274410cc42d00bd07de073823d1389049607b82c50249039e2ba823d13a61dcc33a88930f0a039c29b855b094a272c2138525138d039e11e88250ee5034606d865c80f703144e1405f80be0b14130405f81a2039c11e808903ee08f4044857704321944277807b04fa017a068c0e710a215cc328823d0112086406842838b121d62073c261047a022407381f7838a2702073c81b01ee08f4083858b228609f403d878b167e039c436812108b612da03dc23d0ca20b8c13e866701ee40743bd83a30f1a3a84336816701120a0c0fb807b143507de0fb88ab13790a0e04489be84fb194413ac8630469098642885730ca208f40b380d181a21632079c0f3037a01ac093424983aa14a453c423d8cf201320f2c83710823d543f981e502d908de1b4850e834b0b0c0d2422f8b621b8a115c54920f908862b18298843f073491a4219905a08020b3c08902cd084e0c3828e8113061c04441438ab6050a0bcc55b02f108361e185de83c717740f1420b88a2107a102c74f009907961d881e483fb0ba4173881682ef0edc0ee817683df073413e41818af206020f2c3cb25e904661d8855b0231075626c88f283030f341c54177869a0bc2065c7dd019505b65388c9514d5054e53181dd147903d65218a55156228ba070d0cf14c502962b786f90de64c541ea8736811b02340a99228811b054c1f8406594a24d64555404d8a520384052804d011a052c580852100ca03d20a5c7630f9101962ba8065014a038453c9169023d0386290808d01ea15d4052804d011a01944c38a4926b209f454e87dd151d0296290814b014a0134046806501c205b452140e18ab601342c4808d22d2070427c815d01c105b6033816d0ab60eac479883710123d5464a8a7f0fba227c53b416d94aa29748b481638aea22320a5c065011a0f441d588f310821fcc41b8f550986156c026814b192a17a40b1921f1481058e03285e9011a0f441d58575009a4b341cc839b0ef2487c53884650fba29a20a5c065011a0f441d588f310821fcc0268067147e4b34053c3cb243e294a052c04d0b120234032898911e620d440e80a5130207040ae80a6814b0194046898911e621043f988371eaa0134033897d192a17a44c682dd12fd0136783804d153e2a640a58a7900ca058c05283de82c720d47a98f1114d605cc0df914b01c5052e0268a9f149201941e688c881eb07941d5409986e645da026c08d00ce3c1c2bb804d14ba087c1d5404d8ab63c1c2bb8065011a164442087f3106e3d5441a8f5300ce058c7b381bf02e6150c026814b192a026407a8a42813305cc0df809902d9038e1b780e282db15dc8b4818081eb26045408a7f041a1b241bb80f5068a29dc07282a50dc9052e5318a5501330dbc0ea404d80ca019c0a583b1009a3d0c528404d80ce01940a585770b2221043f9889d09ae06fc07c8173147a05b404c8373091a06dc02685f68297052c51f41638ab6019c3378163033a32540d7916902ed06be5408f1114c906765318f1114a5058e0a585e9113a29ca0a5c23d14c50236328808c818b3c442cb85e8814b45a4756408d811a019c783809b1036127c2bb815d14b62a7c5358a9905a21b44828832f06960d341018a79146a0b141c28ee0811b019c04682190189023640d816b02e23c1c2bb849f01ee156c0328067011a03140a58a7b14da1bc4548408d8aee019c0e984d1011a164a032c19d00ca29240528a8f130e07ac2b281ee80cb0194863815d1e0e16240ce80a520a6058c8b480e109f1058e78385770756084c863815d040901960ce8065149202948298a9f130e07f40f54065814a0674072858b1e0e01944c485f30d3a1aaa032c577033a082c052905300ce08840328163037e03ac8b487230301058e0529053033a3c1c0b180a520a60674105857722d201960338221098603940d4898114861c6c0648465041a16340d786d10d9620d40df81731f721f9407586c7104601945c6422194b229dc01091691529082e0ce83d1035206740e6897b014a) (ReplayFast.packedGroup 6 0x20400f8159148602648c08a7a8133235c39384d50b16451408786490c861b3c36585ff10be1ad435192ff1c95020603e8023003e0784044816702b2271203ec529003d008e00f914300ee14a44e9816f131d007e0118ead010215e42c888371eaa20d47a9801f02da3c443e680d51d5a15e42c888410fe617a441a8f531e2207bc01d87cd079e405c16888390f5e20dc3e7887b13a22634527813d069e0edc1ec80c1040e0bbc51d807d1516076c1608387117100ee0f589c4803f02042bc8023003e1f3406a8023003e13e47568081013215e42c888390f5e21ec4e8898d027a0f642fa8a3a803f008c7568081013205640aa85790b2220dc7aa803b029629e454e83b911da1cac31f869306e2073c00f80d5823e292200fc269077e117c1d680dd01aa0b6c0a88217003d052e04c8ead0af2164441c87af106a20747a9887b098627444c68a7f027a0f64164826b225e3d4204ccead009a07bc04c83b1079a060421783570cda4d041644099809a026444d8a788133013443d889b14fd02060118077153e2aac18681d503de274a011c03b0132052c04081ef00460ec408c931b037104661ac8470804702640a580230ab61ed45354023807602640a5808103de05542bc87cd0ade164441a8f530232008c0b0914714d505861e0803b013215e42c888390f5e20dc3e788351ea6052c04087cd0ade04f40b083d90ed244fc39d8a2d04da28a20b0d14712fd008e53282dd069e008a08cc5790b2220dc3e789c3138a26fc1e08769227e1cec4de869302ed020604080c512fe046453540818ade01dc2ca8835106e3d4c0b0868b035e3c444e183c114d6156c0404161809a01dc7a98401035d052e0a587a5028d052e04c814b076205820acc3cd076205620b0c3cd067d05662bc90088297052c0aa809900761e940ac4081810225a20acc4f30af21c6c2c5877f11ae27144c08a790b220b740b084c3106e20e46cc8ba70d421a643bc87af0a620294386846707b210d40028d910d9e136a0a5c2050075026603b808d02960ec404c815903de200c03b841314e505661d8808d0aea0a241e5880e8133052c1e88077019602640be89d28133032c0a5803b009a352c3a686ef043e05cc1ab80990491052e01d814b03de01dc54088bd00ee263c54f89d303ae14ec0bc88b082971c9c03b8a81034a274c200804c8077041c829803b09f215d42c88835106e3d4c7aa814b1e220a3c026815907620f340c0842f06ae19b4164934102d90b2651a81d51475056601d828f009a1aa40ac428f820e13e404489d103aa272a0acc10709f229e40ea8a7e829701dc0ac8aaa8077414c0a585790b2221043f9803b03fb0f341d883da807707f404481ef007507f6829814b0af2164441a8f5301123c440fe8a6513860f0402682bd237507f60a58089051e0f0414d83e90ed20dc415e82c1242e03944e483331a9a356c0fe89ca8537226c026428fa0a615e42c88837106a3ee47a984f514ed0a2603b8a72829702240a5858b097614bc1448089029607bc2ba8077153e2a5c26182e0851301dc546424980ee28f2115ce17100d07e61ad8dea83ef01dc29f8a0b1fe609120f7c04d047a1f320f5c8410fe6201c53c830d14fd07960b98fea83c301dc2c584ae83af0f0403b82130ade060c046868b153e020427141a580ee084c5558a9f0ade0f040408160830704f454f417d80ee05be0f08a8082c304f440b415983aa01dc54f414b80ee274a074c0770aba2a5a066c0771501032e03b898e811b01dc2ad8a9e81031a4c3b4873a80ef1c8403b808100ce1624863907d1efa19449258f6d02a2014c0c2838302721f9a040c08d010219440b0407780ee019c00980a7870604e40b7407782b2032c04680810f3e029c11e807715e605f406680e907be1ce442088ad15e104c639c8a3e81d3032c0ac808d0f3e029c03b823d02fa033407b8cf50262058c05040cd811a0a6c1a9835d1642069455e4077814e02340ac879f019603dc7b88a61076a01dc1ef88410fe6483493b8a2b05ea294a03bc269057e03dc158807700be08f40fb89f90aee03340c192ef0b864b72053c08d02b2032c05380e902960ebc51f40a7811a05643cf80cb0f9a15d40eb859310821fcc053920d218e41f407c8a61076a4bbc20a863f14a628ac15d93230345029e04681e51382032c04681590f3e1f340f580a7201907ae1da87cd0aea023490f8f8113550796046815914c1075e3e68575011a05640658a61076a4d8452c415985121f74065808d0fb6022402689e112de07bc4fb40cb811a020452a408d8ca202040658187011a35e4151408d8102032c04487dd03ea061c83e80eb218e16246bc82e30e42260453f85770b8e1ce418692ef1076290c53c863f0f3615ac046813b145e0aec8ef932303ae19ac09b81350b96149424184f108f6143499e82c8819702042c480cb02b221446bc41598196020411e804d0fb605640f281cd0fbe1baa0f2c0cb010208f402687db02b226043ef852903d5032e0f2907d01f2431c065855f03f20ec417185770b8e1ce4804855325de21044df83cb139218fc3f989c307ba0a0c0d186b105524c8a065c28f03ca162c06589d083f3079404089c483cb07e490f823d009a1f34115855f0fb615d42c9852903c908ae026823d0fb60ec42ba898d243e29c41e5900b0a52)) (q (ReplayFast.packedGroup 6 0x10c04e82d71cf1009600f8025043225e43d2897f104a451a012c01f130208f44e2829514aa0094532824b0ea629ea012c29500be15bc00f807723020e4c53d86750152206c13080f710a2068c2a6809f14ea3f34213877b145e0ab418386211d223974747401f80ee2aac009801f039203f403b81a922d2274a00fc0771556032c03b8a81052a01dc11e89d30782017c2b78a630802450c3b482cb02aa060c8a081531b41004e00f801303de15d40128059079a1e8c02c8025003e004c0f780651e22225444b880d0fe623cc12291f500f214a454e4079803e019c00985bd151e05345194065804a016400f80670026033c53885bd0f2229a202cc0590abe009400f80670026033c0f786e901ae299202cc025003e019c00980cf03de1ba453f8a650b7a0f3c36886d314ed00960128059076a157c00f8067002608f406781ef0aea01dc4c7849d14e5016600f806700261ba40664025803e019c0098269047a033c0f785750dd20f0c03b8aab150229cc0fd85bd01d2164c42087f323ea0f7451e834903ce0aec02c8f4705261adc8f7843e803f007c0328a61004a01dc03c8a5510a204c42a7881b0bf208d203cc01f00ca1e7c03b86e714c5019600f802500ca44f452a4065803e009402f8261147e01dc6b58a62804b01942bc808900fa01e42af8727003e01dc4be888d13821f3410985930c0e20ec529879b00490226040807d80ca01e400f88c314a901e603c801f14c2450c03b801f14c629541e68079067e0ecc51f81e1011214a44e0407980f2157c39380650af2007c03b897d111a1f342c9883510763d4c3cd819d118629541df82bd21362704109802581821f0401280eb0cda04ec3a187bf145501e600f8a6100f201dc00f89c1042615bc032857914b6156c2c988351ea610c400f807714aa0f34070407980ca007c52d804d0e9e007c2bc855b0b2620d47a981ef106e3ee427a8a5880cb007c03b8a628047022408389cc803f0194011801f011a026403e8079079e181c3a988b30d3501e603b8a71046a01e204cc01f004601940468579047a07d405083cf01320d3c05184210ff1028e00f823d0046019404680a10af20f3c04c834f0c0e028c2c8851903d5028e551885314f502664e88099138902862bc8a7114ca0f3404cc11910a5023689e807d0af21c6c046853901320f3c1688607069e028407b901302ba028c1d8880702820c943f4866d04064bf43f140a38a321dfa050c05f04c229ec6b58a4a813301f41158a64811b01f42bc859110821fcc403812914c901960328023003e01dc555855f011a2a0442885730b2220dc11a8828811b019403b8aab0772157c00f823d13a6008c539834f08250196011801f00ee29cc032913d1501019698d85e88047007c02f823d00ee162c0328023024a1d4c259827d0a6101f611e803b80ee039c3a989cc8047007c02f803b0ad6019401180770ef601ec03e81591ad603ea03dc0f7057e036c13488b705623e647cb813f046611a405188a8807701940118579003e08f4756815900761642032c07b2286019400f805f04c2008c03b877b045601f602f8a2f0b2a03d433a883b0966216c43c8a7480f7007c2e0801f00ca017c13080230af201dc2ca883510823d4c3f9880714f2290c1db90cf072a1dec51782ad06b6050a032c01f004608f403289cb00f6450c4e2407b847a017c130838880cb008c00f823d0ab605642e089c48047007c03b8023155601ec1dc855f00ee08f44e9805f014220dc4208f550fe61cb400e863f14a2036c22f8a81241a1dec51e402380ee007c0118065055501ee4528aa480cb01dc11e82a313a5008e03b801f004617045404023811a01dc11e830513a5007e00f802300f6007c0118065013203142af83b90af2164441b883b0f3620d47a988ed00fa14a403b8f1112fe270c061814f0cdd030e061852514cd030e31f845f0186042a062c52913a229c4303807a80fb15e4294807703ea01f42af8591106a21047a987f3018a06bc03d40c5823206e203ec9d100fa29fa04cc01f00460194294807713a629cc4c78aab069e02642af807702be03b42928a8c81031aa402640658046007c03280dd00f7146427c406580ee01ec040801f004601942bc80d5077203142af8591106e3d5442c887304260dc439588390f5e0b04469905f06b6020c1ec82ed0a4a02d467440dd80f6020406a83b9003e008c03280c50abe15e42c888371eaa2164439807704260dc439588390f5e20d440e8f5301ba417c469835b0c8a0f6206ec3710af2083c7a8826b0d92057419c889909fa19b426082b304e2149405cc0b91111035600f802300f6020403b89d104260dc406280d5058228ec16b905f03f1035600f802300f6020403280c506e201dc4e8821301aa3d44364879d0b2903565278a3b20be4c3a062c3711f2103061df82bd06623e42032c0771556019404cc7cd0e722942032c37100ee15d47c8806481030a6c03d407da636201a03dc023003e01dc2c582f88047007c8a18023003e01f4040807b018215f412580988183299408c92348133270c062819e80f71f34998808900f607da040c1ef00ee165441a88411ea61fcc0fe81ae80fb007c8a1802300fa020400f8099028e03041e6859510821fcc40392cd137d030629b85790b2a20d47dc8675094a109c14c40998046) (q (ReplayFast.packedGroup 6 0xfac1de8a3f0d1e29041a7808c8113032c044808d8a5a26fa044c0cb01021bd452783e70ac2148c3478a4b147e292452083b90d3e0b44110813d05e50206521808112f6017c4df81c701960f9c3478a4b1482057c1a98f410fda1ebc29591311489020677d80ca80bf14b406540378ece293a004c05f1489000616080930132036c15e80cb006e04ec0338009006e0234000801d03ba37ac1a680e1010201da01bc00900020b1401b8089015a03b40ee8061097a14bc06e40ad803a1934056812926061d8c07440ad8c9a0eec00e80ad020201dc3b18717007502b6326827b0f962214072852901c1022600480e1003a02060df81730df2038a01bc009011a000400e82c50ec6038401b864d01023c1c11b85f302321b447ca86210a5e022201bc01d0ec600dc056807681cb0eec39680df8ac6028a056d3030075002600e82bd0ec60024065803b00b241ac33a857f0c9a0eec080888b0d020e5c8de4009830e0b14000808d003a020c07283e3015a037c00440ad837a0a9438682528013061c05a8435003a1edc0bf8241015a011400482530dee1c0c22e81f300090026152829f26e60022072c18707c62dc42e682a51f9e06f47e5848081bf1c3428f80b520f1036e16080248133054c0494037877a0b5401b830e81270b14050408d858a0232000c2c5000202361f28049803a0282000c2bd011a0004024864d0195012600e876900b10006046801d057a01248a783e31a561ea40a587a91016453c000815b004900063d48d2b00024a2414f8009036e0382046c2bd009236fc8a782c50126036c098864d011a0f0401e409380920b1407d8099057a36fc3d48d2b1016453c000815b25120a7c0498efd1b820bac79e409387c6052c00481b70125012616280a1027605840ac83bd057a017416280e500920534012404980023b3c02489b1246e037c2d685af20fa09bc13f867b248505360008497097a10a40e182a1054a0aa40a686c505f60eb431e804305fa140c314816302a2354465582251ab105461528151046208a46a741518002053402181511951058e1528001029a010c0ad82a1075a0bf417d82a9027604140b181510cfa34420b1ccbb1a2e349c26e80a282a300040a68043054a187c113815b00020a94154814d008619f467c414d85424a440a840e5827e009407284bb029a3574778879502023ca46bd82a5044e3ad20b0c49302b30af48ae800b0bda000466e92c302b203ac1de83eb019601648358763007505663aa814f053a0ae41d48fde82a71da400e414f8b5a4b9a045c8dd029e022c661414f833236046bf4131856a456c098864f01b5052e0a583e51b4a38540ca8d06829b03f425d8d211c9204146ae414b849a052c66d81971979052e0cc819b1b25052609f86671db1051e1d0929c828b0ed4886401380260f820a1c0132659000e0098002821b004c08641418026080209fc0130fe904ee00981448273004c4f54131802626da096c01316b904a60098b1e823f004c599411980262cea087c0131439042e0098aa0820f004c50840fb802626b207cc01313f503d60098b2481db004c59640e980262cba073c0131409038600989ce81bb004c51140db8026269206bc01313b903560098ae681a3004c56340cd80262b3a065c013149903160098a7c8187004c54440c1802623d2058c0131525028e0098a9a8143004c4c5409f80262bb204cc0131331024e0098976811b004c4dd408980262d42040c01316c101f6016801080f703e414340798ec2044423c917080ef004c53740678026297a026c04d00cb04e48f881b280bf15ec261885480b3004c553404d8576004c04980cf1e0e0f0c0f3837f01fa013435b820d0c3616f479d8e0d23de1b140de877523ba189c8f4404d80261cfc220403b80262aa2012c0131471008e009844080431b7c148401f8cce22aa00ec0930027004c00e81cb003e00ec00f80132172007200fc013003a073411e8077131e25e44129292803b01dc00f855f00460094026801d004209d40b1881e8043017c0688066803b013402f872700ee01643a9857704ea01945528a4b003a008443e8a991ea609f436e406580ee09d42af87270bae01941258079148220040a4407980ee09d42bb805f0e4e09f41468a4880cb157c03b882b14a1016601d804c80a70e8c80e404d802601341fb92ab00cd013600980770342013400981c90772157c393805909f2014c8c08fcb12f625fc075864d0e2d016600981c90af2092c2c6897f106e0dc47aa8f9110b1013600980770342157c3938675016226fc02984f909e6004c03b81a11f220dc439a810e804b008c00f855f0e4e004c03b8d79138a2a0402f829514aa21443a9854314f6092c40f8a65106e1dec7aa807b0259008e02686a9003e157c03b8a81021e007c11e8727009a014c27c8077150219d42c5876f0d921b4453281bf03ca0a941578ee4803f004c01281c9003e27440408a7e803f004c01281c901fa007c02c9169004615bc3d29253138618fc1f640238af22724011816710c9016601280fd002635e4026805900ca1d3c53b4065804a03f40098d79009a014c1d5801f0af2219202cc55d0efe078453b4025803e01dc012898d14fe08f402f89d1052a298405482c504ea206c07b8753118e2a8c1258a71024a0e4c0bd81a30966074c5458121084e) (ReplayFast.packedGroup 6 0x3c1c001895120fa028426780b302aa017c1548d86811b023406140cb899e0f9c07280a10166032a072c3e70005038e2f983ab22ca13e206dc5230b3a166410d4085810a00da01ec10d0079025601b80951c71036601885d1087a465206ac5eb2059034e19b910f0561031e21380368057033401580a08187039c1a580f8816f11840dd8036807b028409d803d19ba1cf201ec3c50e3e00f41b4903f037e05cc05b403d807a00047c6403d8a42028400e85f300ee031400e871f0eb61adc1c1803d00760024026887f24961f9c01282cf091a0d44227403d803a0f143ad86b700764c0c8b9863f007a02c2055c5010a7613fa049c75b003901764be805d14b1005684285b90b6e3f3400a80170961022e46e808b03220632039c3551631017e070814300cd00de061805f151644d452b852300e6260c2e2852d14ea211c4e3815506b2024c38580370072436c518914f016a020c83a405f815629d406180c70186034c543805f138e175c06a40d3818646045338f07138e034c06ac5231509034e0558a7501861d44063c08914ad02ae06183d100e602ac063851d108d031e0638a8d01560f9c06140ab81562a3406980c78e4e3d347a140ab950e017c4e3872101a601cc4c187271e9a030c347876122e2299c8f6866d0796057c93b83530d921fa43f587ef015608fc3ea87c71eaa216c52b8329073a0b3c16980c710fe2912063c64d06ca493c814867f24e6158c063822303c5034e1e8807300be211a068c0030b51033677d8002819704ec05040c9841e07a40084071a18e01c483e40bd80ce0ec406240b7874e4ba200cd2b30b1203ac3ac866d00b21e0400480f7014209a400c80c5016e007403383b11e8600ec141921f055203841ac934a816f3d9c39e40b39e0e1cf2056c2b10e820ada054c06706ae009204fc195031e360a04dccc10312332204cc2dd14a9025e10e86108127211c0ff408d86a60d64094408181c21d4403b405d81920022015c5a90275007e33687808007000c0048651010203dc0158679003e0bd4070805d0049007e1da803b01c201dc1a9912c8007007c00180c48103007c06240038ca200ec40d815d10a215cc32880030ea600ac00f810d0ede0f3432683bb252619d4421888f1122085433f83491eaa1e0c30f90290e5a1a4c29a85630e2a1b2429284fd0259007e08680590ca20234040864d04e6000c0868001080603dc40d806702f621d404b80250f1a007a046c0810ca2000c16287531036071401d8067021601dc3ae824b016203840b580968103194413a800880eb18ec24c405d86ba0ed4896803a80af11347cd405589d6015a029c65b20e227ca023c5471fe900ae08680588007020402a805d01ee000c40d88510a9a150c13a810d008e12dc054802b072605ec0d181d30242011424d80b7029e19ec0298ea08057017402a8003005619b475083a310cd00ae42885730056187c34188571ea600ec3a383cf00ed011e07b80031036011c428854d0a861d4c13a810d01e638440a48125024e368c3c580b30d720e1c0308ec1032e0b9c07c402b80ba01cc02a875300ea21442a6854304ea00ac3a980ac8057000c0868ed31d9a3e5c25b8fa5011a046c244802a811b126c2ec840b00110176086876f00aa000c07b80931f2e3e64046826905620424857808100e6017445484b71db901760f88dd900b9024e02a8003021a1dbc05f8ee480ab02fc07e80550126100a046c009021a016406291390075015602a810d0ede01cc40d87530f7a02f202ecd091daa10ec76f40559f323e5c07b803300aa0afc134887f1eda04248f3830280ab206c42885130a9a150c7cb810d0ede02040398fa500aa01ac02e8e5d0166011401f849b096e1fda02ec10d0ede1d4c40d8f990a620e0435e877b234e477497d871480ab206c42885130a961d4c7cc8f9701ee04343b7808100e601741618127024212dc24480a901b20d1c0d1853108ea1af410880550d29017640d88510a2604343b7808100e639741a3805d0ea6043429884eb01e213a41a4836b1aca0c0c153808f019a035404f80d11cda1e22040c52d021a1944046849f0132026c40d913b02e205ac0d6876f0102397496d835f00490266046913b01ee1944296810d0ede01cc0ba809900163f3405e80bf8cea00ea05ecf27015b109c08540998a5a1944086876f013202b440d817102d605a405e8123015212da05ec10d023a074c05e813f105d02b60d581130379026604d8098811b026c04640998a5a03dc40d9185024e04840b480d9096d02362968003011a12dc07b8126811b023406c80d302d2206a046c52d000603dc090408181ee134458881d3096d01ce77d80c280bf14b406140378b061d9c2b485a30e3e146c38583750072419c3ff80bf08fa18da004c0cb011a032c28d800900e6292402f80cb1496175c01b40738a46032a02fc0cb0a46032c28d8a4900120b8c0408a510196160c525805f137e055409e82571482070c0e0852b148a175c52785690b8a168c52183cd07620d640398daf12f60cd43898375022e04541918a288013032c2918a490012026428d8a4a813329040408a51019619bc448878304b20232004c099148602045288a3f0812292c94980cb0b06148c52481c102ba22443c1852b0011026651f80cb01131db41fd4081819602043b280890692)))) (q (q (ReplayFast.packedGroup 6 0xf40268059004a0ed41a8802b014e00ea011c001018a007c03b83cb00ce02f41a5802b004600ea015c001225a0312011c01d0012000406287db00b2179c29480a2803f0074004921f037e033c1bb801f0576032200fc001018a00ec05e80a922590076000801d00ce00f400f80030046028200ec00301420074016802f00761d6c017803b0056006603b801920f900be0158077000203140b985a91ad500b600080c505c600ac03b801f004600ec27d9173015202c405287a0803f00ac03b930d050641f400f805880570004062802b00b200f4086806701420d2c04984fb007500ae3938001018a00ac1a983510696038401280670006028403280228057193400080c507960ecc13b81450fd6158c7aa87290056000406283cb04ee1fbc42d8035000203141e582770fde216c3408001018a0f2c13b87ef10b61fa43ea80c1017e48a436486710ce60c9c34282d105a600ba015c001018a0ecc32683cb04ee1fac7aa87290fde216c3f48fb9028a14cc29b827301821804016826504ce00ac0e887c5006a080c15982b9000603ac166821d0896129a01ac66d0d0100ae0338001018a19341e5814501be14a4015402d81820004062864d079609dc3f7885b0c020ecc3f58f550e521f1c3f481450ac614e429b8719249e03943f18279006a0b4c2ee802d0ce2198a016c6010c6619fc2ff8223213d000600080490e4e00b2000c0010805012600084ef00b100b6066802d009100c67778ee701a63baa016c76300b200b403b803b00624c140044031805a01dc03386a901c2017c1258519021500b60018001005a00940508d6100ce01f407086a91ece426c00485430a9a0f040ee805900620c1c043407d805a009400080a11ac2019c1ad8083030e0dc467e92b91d8100b6000802d256600741b6820f1ea202b437b807c80bf019c02f80a30102016202fc10d014200743b480bd01a2055402f810d014200743b48d8f097a01fc0088f43020d01fe08680a1003a1da406c8d890df60e343878707000a08746c88d950bf6173c6c3928104a208ec4258caf1b0a3d8403f8208810b38ec71880d31c8d00de69180f11e3d00b600180a0802703849ab80e1002603342e284f88027004c3b680e08027004c066852b0091004e06387bd005a03343b684bd0df21c343b18f1d1e2e004c01b8f5101ad00b60ae87bd018e0334024906701d600b44e986751e4e1124833402d9ffe1ec433686c9018640bc055401193a600b44e9921902820334050801d0ec600ac07c80b9020e1dc406e80b309f209a404280110576039c046809f0796179c0878525097a0422042c141019a028400e8763005603e405c85a9020e1dc406e80d706ae0f743c387eb010a3d5464a8525021d02e605c802d027103d60638e44817300b400180a10172024c06e40b9924a41f400fc0eb003d00b62c48f7d038241f405987210282159c347852b0ec245c43c581850ffe155408886310f2e0aa415792cf026e04d423480b919e226f2008c2bb06ea0bd4076820f00224c8c01686270cad02e638080b881b3023408f834f01e9021e0588565001101ce1738dba80df014c0378abf069e2ada037d07100e501b67cb90e480b7016c6698cd901a6335201fc03f0086051a02dc05b1c6603c471e405b81e603dc717403180da14bc74b8e7d00da018422d8ce708a239dc2228e7900b601bc01885fd010e0362018c0310ba20a140a0878f08de03ea043c06d00c2116c6738de9020a040c0ca818f1a92021c6ba406f80da018422d8ce71d2e39f4118811680db0184036852d023239dc0368e971cfa01bc73c80f319ce06d40d890a91cea366c740831305d6019a037c1191cee044c23d8485114e04ac74a8e9700de0974735802480df046473b811308f61214453812b1d2a122474b804500de04548e8411980da148474b8e7d01ee339c06980571cf1044e74b8e7d0226339c08c8e7701a639e4036852100ad0466036811319ce14a43e1411380da3a5c73e80f301ee39e473b81130a421092089c52900db3a5c73e806d19ce03cc73c812100da3a5c08c825d1cd639f4673806101ee39dc08984891a92046c0c78de88237035c25a8de9020a25b2089ce971cfa01b467380f71cee05044ac811282333a5c73e806d19ce03cc08e406d80da045e73a87111d0501b6030811b06923a5c73e806d1cee034c73c8123215e049a036c11902360d2474b804508a6122473f8297024a375c7fd8139024e01b4057810d022d049e1fe825b01ad04962448045022a3a6a08cce971cfa05040918e7901a639dc4ac811882473fec090c24f1bad046e1a48e971cfa01846f4811b028206440cb8dd71b3625648758e7704b6034c08ed0af1cf1046e73e84b5016a096c03690af015e39e402280d31ced04666cd81971bd1045e32680dc822b04342438e7f052e0164326800881f73ed407d41138316366a005c00b21c9021e6cd81df1bad0216043808501ad04260638ecc8203184c93240fd81a63c2a07dc435204d00de310803681ef10f401b4087810e00da079c43b006d03c621c803681a710dc01b409f9f92034a04dc09f0135026604c89c480f701ec8334055834e0152076c5bf045d03a6288868c81cb0f2c1724091843a0242065c35d06b20d4c55a40538cb6014c4ec40b387ce146405940c3895a14f425440b38196) (ReplayFast.packedGroup 6 0x6440424007800201bc03e80830282001c013801f002a023401080570032064c026401580ce01bc03e800700fe028c00a402780de093c003402180de01f40038e930b4a020c03f808d1eea009a00fc07d003e01bc3068006803f001c000806f00fa01fc00f8103014a02340338014803f001c03e8056803b033412a80b4800f007c037800100be1c3400e801f01060504386805f000e01bc03f80cd0076201200fc05f000201bc042806f0002017c0188007010605040c88052800f017c003400980ce0234052809f00fa01fc084400781060504000806f00fa007c03580cd1d3602d403189092536010c010802f0e121bf412a800904860d040308007007e00b402e8d2e805f03140cb8084800f020c0a0806f032e001c042402180de020c05a800100621c3412a8edc803f01bc000806480131bf400482391fc900363cc8dd480030004033808d014a027c037807d00fe007c0e08021001a11ec084402180ce0234052806f00fe37bc2f2847b0aae141c2dc80ed0c5d007e00080a500de01f4041807f003e0084827401f81060004052807d00420004046809f00de01f4041807f21ca3d9420e871508f61bb42e590c700e20cf2000c08300fa0004051801f00431e2c0e0401f80fe020c03e806f006600040518041019a007c14580131eca0c4c7be80af004200bc12f8263054a02aa019c0a30066013c73790e5222616c40228165091d01160438b4901650006051804100de01fc000404180de01fc38680cb1bdd000600080450146070414588a300350006889841d017a02ec000402380221b444b8401f80fa01fc037800a802702b40118077010601f4009806f00fe01b40448155014602ac1f780a107d6033404383a1016a018c3e1888304aa0214018801f008101d64cb899b0d3e2642036c083004601dc03f808902aa0164013402380ee020c03e801300de01fc06683ef015a01d4044815500f60e841df83c109f2024c05582a50972008c04888ae8047020c037824f00ce0234052807d00da0d043ff847b0046025c0cd80c7196d025e6c58d8d01e232ba036c08d014a01bc03f86fd01d201b423d80d6812701dc8c7407b80ee0faa02fc0cd00bd01d61f780cd058202d2036c08b049e008c02d819b197632d40698cb680ab28bc0e389bc8043342c77580f31ddd006e03e801b020204143d6802100971c4407e402180fe006c08280b90042012c0364021820a1eb4066807f00aa006c04180b90516009c7cc8f97004201d404b89bc8037020c03f8105020e0154145801b02160fe43828059810e03ea00dc105049e041c02a87ad021a024c38887050df20164013801b00f5009e0a0802181f2033a00dc04b0932106400d8469004203fc013833b0c39016603f810d0e2203342f980a700660414127810700aa1eb473887ab03860cb42838059054a259c41080dd018e36d2086c105049e1eb407e410b86d60c4a084c557086603a438a40dd81ba36ca05cc0b9020f01f40848107008e1c140848107008e041403f828b01061e2c88990e5017e1c4403b80551f2e0c4c0178ef28213041403f8087083a020c3c54107820e041403f80830f162062083c10500fe012c79c90e50b62141c01980a3091d0416066903d049e02da081ccc71bc203dc6ed40fd9e5a3c7c0798d2281f7028c05040cb810e0282020c0cb00823bbc065819120ba3782067cd0b019e335a07cc0f91b56066c6c740f9832a066471040d980ce02340528959009e13ac23d820b01ae16c407c81331e0e134a006c08d014a107420d800d0b6216bc25080d881f3013c90440ef849e039e05281c080173f3484285ad001503967e69085002e3552070c4570f85037e06690ca81bb03cc65c40db8a0e035a06cc46d01ad03460688f231e0a03dc68e40d181a2034c0798d1881af019c2ab40d19a5203c478740cf832e32e2065cdb9032e3bba064c0ef015503160628db880e73cac07e8f1a803f05040cb8073003d03166d9807381a636c2016c69100e500060168000805700ac00040c381b60002060c7d3000102260448000808f011c000407b80f6000203cc079000102ee05d8000817f160400040bd850e000201cc039000102e634780008167076400040b1908a0002056d357000102ae833800081533f6c00040a78b360002052c5990001028e2c180008143168c000409f8b420002049c59f000102362ce8000810f159c00040838a5a000203ac0010c2a159c1198075004d020633a801080ff148c000407d8a36000203bc76d000101be295800080cf0004295803280cb02dc386801c80bf185c00040539bb637740698de0805f00bc02940598dbe4d0a026ccd70322342a024cf9720ad00f60cd8197032234746db89091bbd00ee7ba90f2806f19d479340359daa034c765402f819601ba016c567169100ae72e8e9d0dfa0442012cf151e4e03c46964023996636a40788da6803f05040cd81971a3636cc0209352803b00dc78640199dce342c07b8eee80131c4c116400399c638e40788e448003000c004803b0002028400f813b017a3d0c06240098142024c00c80a1003e04ec0338001018a0d2c1e5801d001217a43f687af0166042c01182bb004a1f6c02c85e7014614a416380e08047007c00080c5014204ec033834b0c62382a00fc001014216a4000801d0012031400f80770046)) (q (ReplayFast.packedGroup 5 0xa2c0098009028211ec3ff80a5019a0004388871301060dd40e08335011e01544b640098026000403f806f0e160a0401c828b019a1c44389807d0106026c004833506d60dd4007808f1b86015403a4013800201bc03e808300fe0dc400480ac80230004388871300de0342007c099038e2082006c0010e221c4c03780d901a1001e000806f010601fc05a8381003500160008701000a0334388806f00fa020c003800f016a0e1c00683aa801f001c0008701000a023406687110e2601bc03e807f00b60a0400680e2800f0334000871300de01f4041807f0006016c0048371000d002604680a50f16439420e85b108f6036a003c0cd00fa0eac03780010e2203d2001c00100de01f404180b506ea018a000c06f0002005404f80030012025400a800700fa01bc004800f08fe004c06683ab013e020c03f8e9500ae093c7e686611fa63dd41a2800501160144011400f8012000c0038015014a027c043800100de01f403f80d701ca0252004c0cd002601f41d5806f018e007400a80830006004c03e80cd07560294037807f001e28340e080ab02ba002407584630049003e00a800f010600442bf866d00de03bc04f8001079a1d1c449885b0d0600d415480aa801f004c03e80cd075601bc063807d00de00540778003013e00040078017003b01bc00a80cd013e03bc01e8eec802f020c040400f801e3c8407b8f02801f3c9c02b8d2c80071bf403e806f002a1c24052808300060b7c1f980ed038202c40c240038dfa007c03e806f002a1834066809f0002020c00b800f0006007405a917500c5003e00b815d002a001c041807d00de004c306801f001e008423180cd0756027c03f80ab01d6009c00880c7006d009e0138025130d009e0e38a79004b031c8f1401781ce0052007c01f00fa01bc00a860d00ce027c0668001010601fc2a8850709a6030c0078017015e022c008867500490086052808701ad007e0038015014a021c304801f0cf611a406b8015003e3e64052807f0a0e070200fc06f005618ac03c4015802a1c3402c80068037055c8794015800201bc00a80b7049e01bc03e8001002a02dc00cc6610151005600c8015000201bc03e805700a600c400f807d00de000402b8031002a014c00c801b013a00bc09780c8803f2424017401980fa015c009807d003203341d5401980de031c03780150002014c00d821d00d600c403e80831e3e03347668705015e018c123807300520c642828060802b0054034933e802b020c0378015019a4a6a00ac015000e0004037807d010603047e68031008e1c14066807321e602d405780c503da0bac4e04015800201bc03e80570062) (q (ReplayFast.packedGroup 2 0x1c44389806f00fa020c00780cd000e000c008805700a60624062400f8002001438980b7001e01bc03e8018802301640a0400f800a000438980b700de093a006c00500de0004389804a8013001400087111c9d0016002806f01dd001606680050006039a002c00500ce0234052806f00fa020c03f800d0022) (ReplayFast.packedGroup 1 0x2000c037807d00fe002c006400180060014000871300de01fc06f80d5205a038404380bf0091000e00480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33000 : (runProg 6 (evenMask 217) (s33000,get4 s33000 0) p33000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h78 h79 h80 h87 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u87 (R u79 Z1593 79) 87) 93)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z4991,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6371 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7415 u40 40) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z152,Z3875,Z152,Z152⟩,⟨Z1122,(R (R Z5147 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1956,(R (R Z6627 u40 40) u64 64),Z1956,Z1956⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7509 u24 24),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z355,(R (R Z4184 u14 14) u78 78),Z355,Z355⟩,⟨Z1345,Z5457,Z1345,Z1345⟩,⟨(R Z2214 u44 44),(R Z6820 u24 24),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7733 u40 40),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4757 u14 14) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1454 124),Z6012,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2411 109),Z7177,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5045,Z992,Z992⟩,⟨Z1762,Z6440,Z1762,Z1762⟩,⟨(R u56 Z2647 56),(R (R Z7436 u40 40) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z181,(R (R Z3980 u14 14) u78 78),Z181,Z181⟩,⟨(R u87 Z1177 87),(R (R Z5178 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u39 Z1994 39),Z6701,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2966,Z7559,Z2966,Z2966⟩⟩,⟨⟨(R Z400 u80 80),Z4288,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1370,Z5596,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6858 u40 40),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7783,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z591 u44 44),Z4802,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1485 93),(R Z6140 u40 40),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2478 108),(R Z7214 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5090 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u108 Z1846 108),(R Z6504 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2736 56),(R Z7458 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4126 u14 14) u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u87 Z1232 87),Z5353,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2083,(R Z6763 u64 64),Z2083,Z2083⟩,⟨Z2990,(R (R Z7635 u24 24) u40 40),Z2990,Z2990⟩⟩,⟨⟨(R Z482 u14 14),Z4366,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1408 u95 95),Z5716,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2312 45),(R Z6941 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R Z4908 u14 14) u78 78),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨(R u93 Z1530 93),Z6228,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R Z7286 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1040,(R (R Z5125 u14 14) u78 78),Z1040,Z1040⟩,⟨Z1867,(R Z6568 u64 64),Z1867,Z1867⟩,⟨(R Z2781 u120 120),(R Z7484 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4152 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,Z5388,Z1304,Z1304⟩,⟨(R Z2158 u44 44),(R Z6791 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3030 124),(R Z7680 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z532,Z4584,Z532,Z532⟩,⟨(R Z1437 u60 60),Z5868,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2334 45),Z7029,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z906,Z4953,Z906,Z906⟩,⟨Z1643,(R Z6313 u80 80),Z1643,Z1643⟩,⟨(R u113 Z2549 113),(R Z7371 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u23 23),Z5001,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1736,Z6388,Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z1134,(R (R Z5152 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1963,Z6664,Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R Z7521 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4253,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1351,Z5464,Z1351,Z1351⟩,⟨(R u108 Z2220 108),(R (R Z6828 u24 24) u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7743 u40 40),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z566,(R (R Z4762 u14 14) u78 78),Z566,Z566⟩,⟨(R u124 Z1458 124),(R Z6028 u64 64),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7191 u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z999,(R (R Z5073 u14 14) u78 78),Z999,Z999⟩,⟨Z1789,(R Z6456 u24 24),Z1789,Z1789⟩,⟨(R u124 Z2668 124),(R Z7441 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z186,Z4044,Z186,Z186⟩,⟨(R u87 Z1184 87),(R (R Z5186 u14 14) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R u39 Z2000 39) u40 40),Z6720,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u124 Z2973 124),(R Z7572 u24 24),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4310,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1383,Z5623,Z1383,Z1383⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6873 u64 64),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R Z3180 u64 64),(R Z7803 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z599,Z4812,Z599,Z599⟩,⟨(R u93 Z1495 93),(R Z6176 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),Z7239,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R (R Z5095 u14 14) u78 78),Z1028,Z1028⟩,⟨Z1851,Z6524,Z1851,Z1851⟩,⟨(R u56 Z2747 56),(R (R Z7463 u40 40) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z263,(R (R Z4132 u14 14) u78 78),Z263,Z263⟩,⟨Z1241,Z5361,Z1241,Z1241⟩,⟨(R u109 Z2115 109),(R Z6778 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R Z7646 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨Z1413,Z5745,Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6947 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3237⟩,⟨⟨Z795,(R (R Z4912 u14 14) u78 78),Z795,Z795⟩,⟨(R Z1552 u78 78),(R Z6248 u24 24),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2521 113),(R Z7296 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5129 u14 14) u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u109 Z1905 109),Z6584,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R (R Z7488 u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4162 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1322,Z5406,Z1322,Z1322⟩,⟨(R u108 Z2176 108),Z6795,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3035 124),(R Z7696 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4704,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1442,Z5942,Z1442,Z1442⟩,⟨(R u109 Z2358 109),(R Z7068 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z921,Z4960,Z921,Z921⟩,⟨(R Z1654 u95 95),(R Z6332 u80 80),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u113 Z2553 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z968 87),Z5007,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1751,(R Z6404 u24 24),Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z165,Z3883,Z165,Z165⟩,⟨Z1140,(R (R Z5159 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,⟨Z2942,Z7535,Z2942,Z2942⟩⟩,⟨⟨Z383,Z4270,Z383,Z383⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨Z2231,Z6835,Z2231,Z2231⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7761,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z571,Z4786,Z571,Z571⟩,⟨(R u29 Z1469 29),(R Z6056 u24 24),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7196 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R (R Z5078 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1815,(R Z6476 u24 24),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R (R Z7445 u40 40) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z190,Z4058,Z190,Z190⟩,⟨(R (R u87 Z1195 87) u95 95),Z5322,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2067,Z6750,Z2067,Z2067⟩,⟨Z2982,(R Z7587 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4330,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5654,Z1388,Z1388⟩,⟨(R u108 Z2290 108),(R Z6916 u64 64),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3195,(R Z7810 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u108 Z606 108),Z4839,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1501 29),Z6192,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R Z7249 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5101 u14 14) u78 78),Z1032,Z1032⟩,⟨(R u108 Z1855 108),Z6536,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2754,(R Z7474 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z276,(R (R Z4142 u14 14) u78 78),Z276,Z276⟩,⟨(R u29 Z1255 29),Z5372,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z6782 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R Z7655 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R Z506 u78 78),Z4496,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1418,Z5781,Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6965,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4919 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z6288,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z7304 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z5136 u14 14) u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1930,(R Z6597 u64 64),Z1930,Z1930⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7495,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4167 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1329,Z5431,Z1329,Z1329⟩,⟨Z2187,(R Z6806 u24 24),Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R Z7707 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4739,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1446 124),(R Z5972 u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2381 u78 78),(R Z7080 u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨Z925,Z4979,Z925,Z925⟩,⟨Z1659,(R Z6343 u80 80),Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R Z7405 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z980 87),Z5023,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1757,(R Z6420 u40 40),Z1757,Z1757⟩,⟨(R u113 Z2616 113),(R (R Z7432 u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z175,(R (R Z3902 u14 14) u78 78),Z175,Z175⟩,⟨Z1145,(R (R Z5172 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1974,(R Z6688 u64 64),Z1974,Z1974⟩,⟨Z2956,(R Z7543 u40 40),Z2956,Z2956⟩⟩,⟨⟨Z391,Z4276,Z391,Z391⟩,⟨Z1360,Z5587,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6847 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7771 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z579,Z4794,Z579,Z579⟩,⟨(R u29 Z1475 29),(R Z6100 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2466 108),(R (R Z7201 u64 64) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R (R Z5083 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1822,(R (R Z6492 u24 24) u64 64),Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4082,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1200 87) u95 95),Z5342,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6756 u40 40),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2986 124),(R Z7622 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4350,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1396,Z5674,Z1396,Z1396⟩,⟨(R u45 Z2301 45),(R Z6935 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,Z7844,Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4874,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),Z6212,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R Z7266 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1036,(R (R Z5118 u14 14) u78 78),Z1036,Z1036⟩,⟨(R u108 Z1861 108),Z6552,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2777,(R Z7479 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z286,(R (R Z4146 u14 14) u78 78),Z286,Z286⟩,⟨(R u93 Z1287 93),Z5377,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,(R Z6787 u80 80),Z2145,Z2145⟩,⟨(R Z3024 u60 60),(R (R Z7662 u24 24) u40 40),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4536,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1425,Z5800,Z1425,Z1425⟩,⟨Z2329,Z6986,Z2329,Z2329⟩,(R Z3263 u95 95)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4941,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u64 64),(R Z6300 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2529 49),(R Z7312 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1117 u24 24),(R (R Z5141 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1948 u40 40),(R Z6616 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u87 Z2831 87),(R Z7503 u24 24),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4171 u14 14) u78 78),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1337,Z5441,Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z6814,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7722 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z548,(R (R Z4752 u14 14) u78 78),Z548,Z548⟩,⟨Z1450,Z5992,Z1450,Z1450⟩,⟨(R u45 Z2385 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3323⟩,⟨⟨Z930,Z4985,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6356 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z4992,Z936,Z936⟩,⟨Z1712,(R Z6372 u40 40),Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z7417 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z158,Z3876,Z158,Z158⟩,⟨Z1128,(R (R Z5148 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1957,(R (R Z6628 u40 40) u64 64),Z1957,Z1957⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7511 u24 24) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z358,(R (R Z4186 u14 14) u78 78),Z358,Z358⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨Z2215,(R (R Z6821 u24 24) u40 40),Z2215,Z2215⟩,⟨(R u124 Z3089 124),Z7737,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4758 u14 14) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1455 124),Z6016,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7187 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z5049,Z993,Z993⟩,⟨Z1763,Z6444,Z1763,Z1763⟩,⟨(R Z2652 u60 60),(R Z7438 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z183,Z4012,Z183,Z183⟩,⟨(R u87 Z1178 87),(R (R Z5181 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u39 Z1996 39),Z6704,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2967 u60 60),(R Z7560 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4290,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1380,Z5597,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6862 u40 40) u64 64),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7786 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4804,Z593,Z593⟩,⟨(R u93 Z1486 93),Z6148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2485 u80 80),(R (R Z7230 u24 24) u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z5091 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1848,Z6512,Z1848,Z1848⟩,⟨(R u56 Z2738 56),(R Z7459 u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z247,(R (R Z4128 u14 14) u78 78),Z247,Z247⟩,⟨(R u87 Z1233 87),Z5356,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 Z2084 45),(R Z6764 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R Z7637 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z483,Z4423,Z483,Z483⟩,⟨(R Z1409 u95 95),Z5719,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2313 109),(R Z6943 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R Z4909 u14 14) u78 78),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨(R u93 Z1531 93),(R Z6229 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z7291 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1041,(R (R Z5126 u14 14) u78 78),Z1041,Z1041⟩,⟨Z1871,(R Z6569 u40 40),Z1871,Z1871⟩,⟨(R Z2782 u120 120),(R (R Z7485 u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z296,(R (R Z4154 u14 14) u78 78),Z296,Z296⟩,⟨Z1307,Z5389,Z1307,Z1307⟩,⟨(R Z2159 u44 44),(R (R Z6792 u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3031 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4604,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1439 u60 60),Z5886,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2335 45),(R Z7030 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z907,Z4954,Z907,Z907⟩,⟨Z1647,(R Z6316 u80 80),Z1647,Z1647⟩,⟨(R u113 Z2550 113),(R (R Z7376 u40 40) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z5003,Z960,Z960⟩,⟨Z1737,Z6392,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R (R Z7423 u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z162,Z3880,Z162,Z162⟩,⟨Z1135,(R (R Z5155 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1966,Z6668,Z1966,Z1966⟩,⟨(R u113 Z2927 113),(R Z7523 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4254,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1353,Z5468,Z1353,Z1353⟩,⟨(R u108 Z2223 108),(R Z6831 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7745 u40 40),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z567,(R (R Z4763 u14 14) u78 78),Z567,Z567⟩,⟨(R u124 Z1459 124),Z6036,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2435,(R Z7192 u80 80),Z2435,Z2435⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R (R Z5075 u14 14) u78 78),Z1003,Z1003⟩,⟨(R Z1812 u103 103),(R Z6460 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2669 124),(R Z7442 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z187,(R (R Z4050 u14 14) u78 78),Z187,Z187⟩,⟨(R u87 Z1186 87),(R (R Z5192 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R u39 Z2001 39) u40 40),Z6725,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u124 Z2975 124),(R (R Z7577 u24 24) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z406,Z4312,Z406,Z406⟩,⟨Z1384,Z5638,Z1384,Z1384⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6876,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3181 u64 64),(R Z7805 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4826,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1497 93),Z6180,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R Z7240 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R (R Z5096 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u108 Z1852 108),Z6528,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2748 56),(R (R Z7465 u40 40) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4138 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1244,Z5362,Z1244,Z1244⟩,⟨(R u109 Z2116 109),(R Z6779 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3011,(R (R Z7651 u24 24) u64 64),Z3011,Z3011⟩⟩,⟨⟨Z499,Z4444,Z499,Z499⟩,⟨Z1414,Z5746,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R Z6951 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3242⟩,⟨⟨Z796,(R (R Z4914 u14 14) u78 78),Z796,Z796⟩,⟨(R u29 Z1554 29),(R Z6264 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z7298 u80 80),Z2522,Z2522⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),(R Z7489 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z300,(R (R Z4163 u14 14) u78 78),Z300,Z300⟩,⟨Z1323,Z5410,Z1323,Z1323⟩,⟨(R u108 Z2177 108),(R Z6798 u40 40),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3038,(R Z7697 u40 40),Z3038,Z3038⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4733 u14 14) u78 78),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 Z1443 124),Z5946,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2360 109),(R Z7073 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3306⟩,⟨⟨Z922,Z4961,Z922,Z922⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z6336 u80 80),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u113 Z2554 113),(R Z7400 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z969 87),Z5010,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1752,Z6408,Z1752,Z1752⟩,⟨(R u113 Z2613 113),(R (R Z7428 u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z166,Z3884,Z166,Z166⟩,⟨Z1142,(R (R Z5160 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1971,Z6681,Z1971,Z1971⟩,⟨Z2946,(R Z7540 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z385,Z4273,Z385,Z385⟩,⟨Z1357,Z5501,Z1357,Z1357⟩,⟨Z2233,(R Z6838 u64 64),Z2233,Z2233⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7762 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z573,Z4787,Z573,Z573⟩,⟨(R u29 Z1470 29),Z6068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z7197 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,(R (R Z5079 u14 14) u78 78),Z1016,Z1016⟩,⟨(R Z1817 u103 103),(R Z6480 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,(R Z7447 u80 80),Z2705,Z2705⟩⟩,⟨⟨Z191,Z4062,Z191,Z191⟩,⟨(R (R u87 Z1196 87) u95 95),Z5326,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2069,Z6753,Z2069,Z2069⟩,⟨(R u124 Z2983 124),(R Z7597 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4332,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5658,Z1389,Z1389⟩,⟨(R u45 Z2297 45),(R Z6932 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3199,(R (R Z7811 u40 40) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u108 Z607 108),Z4848,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1502 29),Z6196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R Z7257 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨Z1033,(R (R Z5115 u14 14) u78 78),Z1033,Z1033⟩,⟨Z1857,(R Z6537 u40 40),Z1857,Z1857⟩,⟨Z2768,(R Z7476 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z277,(R (R Z4143 u14 14) u78 78),Z277,Z277⟩,⟨(R u29 Z1267 29),Z5373,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,(R Z6783 u80 80),Z2133,Z2133⟩,⟨(R Z3020 u60 60),(R Z7656 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4516,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,Z5782,Z1419,Z1419⟩,⟨(R u109 Z2323 109),(R Z6973 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3259 u95 95)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4920 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1612,(R Z6291 u64 64),Z1612,Z1612⟩,⟨(R u49 Z2526 49),(R Z7305 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5137 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1931,(R Z6600 u64 64),Z1931,Z1931⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7500 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4168 u14 14) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7708 u40 40),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4741,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,Z5980,Z1447,Z1447⟩,⟨Z2382,(R (R Z7081 u64 64) u80 80),Z2382,Z2382⟩,Z3318⟩,⟨⟨Z926,Z4980,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6344 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7406 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z5027,Z986,Z986⟩,⟨Z1759,Z6428,Z1759,Z1759⟩,⟨(R u113 Z2617 113),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z3976,Z178,Z178⟩,⟨Z1146,(R (R Z5173 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1975,Z6692,Z1975,Z1975⟩,⟨Z2963,(R Z7544 u40 40),Z2963,Z2963⟩⟩,⟨⟨Z392,Z4277,Z392,Z392⟩,⟨Z1362,Z5591,Z1362,Z1362⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6848 u40 40),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7773 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z582,Z4797,Z582,Z582⟩,⟨(R u29 Z1476 29),(R Z6112 u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2467 108),(R Z7203 u24 24),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1020,(R (R Z5086 u14 14) u78 78),Z1020,Z1020⟩,⟨Z1828,Z6496,Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R (R Z7453 u40 40) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4094,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1228 87),Z5347,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6758,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),Z7624,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨Z1400,Z5700,Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z6937 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3207,Z7846,Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4896,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1509 29),Z6216,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R Z7269 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R (R Z5120 u14 14) u78 78),Z1037,Z1037⟩,⟨(R u108 Z1862 108),Z6556,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2778,(R Z7480 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z289,(R (R Z4147 u14 14) u78 78),Z289,Z289⟩,⟨(R u93 Z1292 93),Z5380,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,(R Z6788 u80 80),Z2154,Z2154⟩,⟨(R u124 Z3026 124),(R (R Z7663 u24 24) u40 40),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4556,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1427,Z5809,Z1427,Z1427⟩,⟨(R u45 Z2330 45),(R Z6991 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3291 124)⟩,⟨⟨Z883,Z4942,Z883,Z883⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z6304 u24 24) u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7354 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1118 u24 24),(R (R Z5142 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1951,(R Z6620 u40 40),Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7504 u24 24) u40 40),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4172 u14 14) u78 78),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨(R Z2211 u44 44),(R Z6817 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3085 124),Z7725,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4753 u14 14) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1451,Z5996,Z1451,Z1451⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7147 u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3325⟩,⟨⟨Z931,Z4986,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7411 u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z957 u23 23),Z4997,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1723,Z6380,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z7418 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z159,Z3877,Z159,Z159⟩,⟨Z1132,(R (R Z5150 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1961,Z6656,Z1961,Z1961⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7514 u40 40),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z364,(R (R Z4187 u14 14) u78 78),Z364,Z364⟩,⟨Z1348,Z5462,Z1348,Z1348⟩,⟨(R u108 Z2217 108),(R Z6823 u24 24),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7740 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z562,(R (R Z4759 u14 14) u78 78),Z562,Z562⟩,⟨Z1456,Z6020,Z1456,Z1456⟩,⟨(R u109 Z2420 109),(R Z7189 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z5050,Z997,Z997⟩,⟨Z1765,(R Z6448 u64 64),Z1765,Z1765⟩,⟨(R u124 Z2662 124),(R Z7439 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z184,Z4016,Z184,Z184⟩,⟨(R u87 Z1180 87),(R (R Z5182 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6708 u64 64),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R Z2968 u60 60),Z7564,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z403 u80 80),Z4296,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1381,Z5603,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6869,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7789,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4808,Z594,Z594⟩,⟨(R u93 Z1488 93),(R Z6168 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z7233 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,(R (R Z5092 u14 14) u78 78),Z1026,Z1026⟩,⟨(R u108 Z1849 108),Z6516,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2742,(R (R Z7460 u64 64) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z251,(R (R Z4130 u14 14) u78 78),Z251,Z251⟩,⟨(R u87 Z1235 87),Z5357,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 Z2096 45),Z6768,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2992,(R (R Z7642 u24 24) u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z485 u14 14),Z4426,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1411 u95 95),Z5738,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2314 109),(R Z6944 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R Z4910 u14 14) u78 78),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u93 Z1533 93),(R Z6231 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R Z7294 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5127 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6572 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),(R Z7486 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4155 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1316,Z5401,Z1316,Z1316⟩,⟨(R u108 Z2164 108),Z6793,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3032 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4616,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1440,Z5902,Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z7039,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3300⟩,⟨⟨Z908,Z4955,Z908,Z908⟩,⟨Z1650,(R (R Z6320 u40 40) u80 80),Z1650,Z1650⟩,⟨(R u113 Z2551 113),Z7390,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z962 u23 23),Z5005,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1749,Z6396,Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R (R Z7424 u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z163,Z3881,Z163,Z163⟩,⟨Z1137,(R (R Z5156 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1967,(R Z6672 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z7531 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4262,Z380,Z380⟩,⟨Z1354,Z5474,Z1354,Z1354⟩,⟨(R u108 Z2224 108),Z6833,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7747 u40 40) u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z568,(R (R Z4766 u14 14) u78 78),Z568,Z568⟩,⟨Z1460,Z6037,Z1460,Z1460⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z7193 u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,(R (R Z5076 u14 14) u78 78),Z1004,Z1004⟩,⟨(R Z1813 u103 103),(R (R Z6464 u24 24) u40 40),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2674 124),(R (R Z7443 u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z188,(R (R Z4051 u14 14) u78 78),Z188,Z188⟩,⟨(R u87 Z1190 87),Z5317,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R u39 Z2002 39) u40 40),Z6748,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u124 Z2976 124),Z7582,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,Z5645,Z1385,Z1385⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6880 u64 64),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z3182 u64 64),(R (R Z7807 u40 40) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u108 Z601 108),Z4833,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z6184,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u113 Z2506 113),Z7243,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z5097 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u108 Z1853 108),(R Z6532 u64 64),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2749 56),(R (R Z7466 u40 40) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z270,(R (R Z4139 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1253 u120 120),Z5367,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2121 109),(R Z6780 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3015,(R (R Z7652 u24 24) u40 40),Z3015,Z3015⟩⟩,⟨⟨Z501,Z4466,Z501,Z501⟩,⟨Z1415,Z5752,Z1415,Z1415⟩,⟨(R u109 Z2319 109),(R Z6958 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3245⟩,⟨⟨Z797,(R (R Z4915 u14 14) u78 78),Z797,Z797⟩,⟨(R u29 Z1557 29),Z6272,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),(R (R Z7299 u40 40) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z6592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z7490,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z4164 u14 14) u78 78),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨(R u108 Z2178 108),Z6800,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3051,(R Z7704 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z541,Z4735,Z541,Z541⟩,⟨Z1444,Z5964,Z1444,Z1444⟩,⟨(R u109 Z2361 109),(R (R Z7074 u40 40) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z923,Z4964,Z923,Z923⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z6340 u80 80),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u113 Z2555 113),(R Z7402 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z5011,Z972,Z972⟩,⟨Z1755,Z6412,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z7429 u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z167,Z3885,Z167,Z167⟩,⟨Z1143,(R (R Z5163 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1972,Z6683,Z1972,Z1972⟩,⟨Z2952,(R Z7541 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z386,Z4274,Z386,Z386⟩,⟨Z1358,Z5502,Z1358,Z1358⟩,⟨Z2235,(R Z6840 u40 40),Z2235,Z2235⟩,⟨(R u124 Z3100 124),(R Z7765 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z576,Z4789,Z576,Z576⟩,⟨(R u29 Z1473 29),(R Z6072 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z7199 u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R (R Z5081 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1818,(R Z6484 u24 24),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z7450 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z192,Z4070,Z192,Z192⟩,⟨(R (R u87 Z1198 87) u95 95),Z5340,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2071,Z6754,Z2071,Z2071⟩,⟨(R u124 Z2984 124),(R Z7607 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R Z6933 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,(R (R Z7814 u40 40) u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u108 Z611 108),Z4857,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1504 29),Z6200,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z7259,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,(R (R Z5116 u14 14) u78 78),Z1034,Z1034⟩,⟨(R u108 Z1858 108),(R Z6540 u40 40),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2769,(R Z7477 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z283,(R (R Z4144 u14 14) u78 78),Z283,Z283⟩,⟨(R u93 Z1281 93),Z5375,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z6784 u80 80),Z2136,Z2136⟩,⟨(R Z3022 u60 60),(R (R Z7659 u24 24) u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4526,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1421,Z5796,Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R (R Z6974 u24 24) u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3260 u95 95)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u24 24),(R Z6292 u64 64),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2527 49),(R (R Z7306 u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,(R (R Z5138 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1941,(R Z6608 u40 40),Z1941,Z1941⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7501 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4169 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨Z2203,Z6812,Z2203,Z2203⟩,⟨(R u124 Z3082 124),(R (R Z7711 u40 40) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4742,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u124 Z1448 124),(R Z5984 u24 24),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2383 45),(R Z7083 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩,⟨⟨Z927,Z4981,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6348 u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,(R Z7408 u80 80),Z2574,Z2574⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5037,Z989,Z989⟩,⟨Z1760,Z6432,Z1760,Z1760⟩,⟨Z2626,(R Z7434 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z179,(R (R Z3978 u14 14) u78 78),Z179,Z179⟩,⟨Z1147,(R (R Z5176 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1976,Z6696,Z1976,Z1976⟩,⟨Z2964,(R (R Z7545 u40 40) u64 64),Z2964,Z2964⟩⟩,⟨⟨Z395,Z4280,Z395,Z395⟩,⟨Z1368,Z5592,Z1368,Z1368⟩,⟨(R u108 Z2275 108),(R Z6855 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7774 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z587 u44 44),Z4798,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1477 29),Z6120,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2472 108),(R Z7207 u40 40),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,(R (R Z5087 u14 14) u78 78),Z1021,Z1021⟩,⟨Z1834,Z6497,Z1834,Z1834⟩,⟨Z2731,(R Z7455 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1229 87),Z5350,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6759,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),Z7625,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4362,Z475,Z475⟩,⟨Z1402,Z5701,Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R (R Z6938 u40 40) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,(R Z7847 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R Z4905 u14 14) u78 78),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨(R u93 Z1527 93),Z6220,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R (R Z7271 u40 40) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1038,(R (R Z5121 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1863,Z6560,Z1863,Z1863⟩,⟨Z2779,(R Z7481 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z292,(R (R Z4148 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1293 93),Z5381,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R Z6789 u80 80),Z2156,Z2156⟩,⟨(R u124 Z3028 124),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,Z4562,Z512,Z512⟩,⟨Z1430,Z5838,Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R Z7011 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3293⟩,⟨⟨Z894,Z4947,Z894,Z894⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6308 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7362 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3582⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R Z1119 u24 24),(R (R Z5143 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1953,(R Z6624 u40 40),Z1953,Z1953⟩,⟨(R u56 Z2841 56),(R Z7506 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z353,(R (R Z4182 u14 14) u78 78),Z353,Z353⟩,⟨Z1342,Z5449,Z1342,Z1342⟩,⟨(R Z2212 u44 44),(R Z6818 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7726 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4755 u14 14) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1452 124),(R Z6000 u40 40),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2394 45),Z7165,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3326⟩,⟨⟨Z932,Z4989,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6364,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7412 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z958 u23 23),Z5000,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1735,Z6384,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z7421 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z160,Z3878,Z160,Z160⟩,⟨Z1133,(R (R Z5151 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1962,Z6660,Z1962,Z1962⟩,⟨(R u49 Z2895 49),Z7516,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4188 u14 14) u78 78),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1350,Z5463,Z1350,Z1350⟩,⟨(R u108 Z2219 108),(R Z6824 u24 24),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3091 124),(R Z7742 u40 40),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z565,(R (R Z4761 u14 14) u78 78),Z565,Z565⟩,⟨(R u124 Z1457 124),Z6024,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7190 u24 24) u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z5056,Z998,Z998⟩,⟨(R u39 Z1770 39),(R Z6452 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 Z2663 124),(R Z7440 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z185,Z4022,Z185,Z185⟩,⟨(R u87 Z1181 87),(R (R Z5185 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6712 u64 64),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R Z2970 u60 60),(R Z7567 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4306,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1382,Z5606,Z1382,Z1382⟩,⟨(R u108 Z2283 108),Z6871,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3158,(R Z7793 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z595 108),Z4811,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1493 93),(R Z6173 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z7238,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z5093 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1850,Z6520,Z1850,Z1850⟩,⟨Z2743,(R (R Z7462 u40 40) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z259,(R (R Z4131 u14 14) u78 78),Z259,Z259⟩,⟨Z1238,Z5358,Z1238,Z1238⟩,⟨(R u109 Z2110 109),(R Z6771 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,(R Z7643 u24 24),Z2997,Z2997⟩⟩,⟨⟨Z488,Z4430,Z488,Z488⟩,⟨(R Z1412 u95 95),Z5741,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2315 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z794,(R (R Z4911 u14 14) u78 78),Z794,Z794⟩,⟨(R u93 Z1535 93),(R Z6232 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),(R (R Z7295 u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6580,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2784 u120 120),(R (R Z7487 u64 64) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4156 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1321,Z5403,Z1321,Z1321⟩,⟨(R u108 Z2173 108),(R Z6794 u24 24),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3034 124),(R Z7689 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z536,Z4702,Z536,Z536⟩,⟨Z1441,(R Z5922 u40 40),Z1441,Z1441⟩,⟨(R u109 Z2357 109),(R Z7053 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z920,Z4957,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z6328 u80 80),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u113 Z2552 113),(R Z7398 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z967 87),Z5006,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1750,(R Z6400 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R (R Z7425 u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z164,Z3882,Z164,Z164⟩,⟨Z1139,(R (R Z5158 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1968,Z6676,Z1968,Z1968⟩,⟨(R u113 Z2934 113),Z7533,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z382,Z4266,Z382,Z382⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R u108 Z2225 108),Z6834,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3096 124),(R Z7758 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z570,(R (R Z4767 u14 14) u78 78),Z570,Z570⟩,⟨(R u29 Z1468 29),Z6052,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7194 u40 40) u80 80),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R Z5077 u14 14) u78 78),Z1005,Z1005⟩,⟨(R Z1814 u103 103),(R Z6472 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2677 u120 120),(R Z7444 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z189,(R (R Z4052 u14 14) u78 78),Z189,Z189⟩,⟨(R u87 Z1193 87),Z5318,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u39 Z2003 39),(R Z6749 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2979,Z7583,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z5646,Z1386,Z1386⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6909 u40 40),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3183,(R Z7809 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z605,Z4836,Z605,Z605⟩,⟨Z1500,(R Z6188 u24 24),Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z7247 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z5100 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1854,Z6533,Z1854,Z1854⟩,⟨(R u56 Z2750 56),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4140 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1254,Z5368,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z6781 u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,(R Z7654 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z505,Z4476,Z505,Z505⟩,⟨Z1416,Z5759,Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3254⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4916 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z6280,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z7301 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5133 u14 14) u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,⟨(R u56 Z2789 56),(R Z7493 u40 40),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4166 u14 14) u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨Z2182,(R Z6805 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R Z7706 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z542,Z4738,Z542,Z542⟩,⟨Z1445,Z5968,Z1445,Z1445⟩,⟨(R u109 Z2363 109),(R Z7077 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z924,Z4965,Z924,Z924⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z6341 u80 80),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2556 113),(R (R Z7403 u40 40) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),Z5022,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1756,Z6416,Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R (R Z7431 u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z174,Z3886,Z174,Z174⟩,⟨Z1144,(R (R Z5164 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1973,Z6684,Z1973,Z1973⟩,⟨Z2953,(R Z7542 u40 40),Z2953,Z2953⟩⟩,⟨⟨Z389,Z4275,Z389,Z389⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨Z2241,Z6842,Z2241,Z2241⟩,⟨Z3105,(R Z7770 u40 40),Z3105,Z3105⟩⟩,⟨⟨Z577,Z4792,Z577,Z577⟩,⟨(R u29 Z1474 29),Z6080,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z7200 u80 80),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R (R Z5082 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1821,(R Z6488 u24 24),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R Z7451 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z193,Z4080,Z193,Z193⟩,⟨(R (R u87 Z1199 87) u95 95),Z5341,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6755,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2985 124),Z7618,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4346,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5666,Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R (R Z6934 u24 24) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z7835,Z3205,Z3205⟩⟩,⟨⟨(R Z612 u80 80),Z4871,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6204 u40 40),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R Z7264 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R (R Z5117 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u108 Z1859 108),Z6548,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2770,(R (R Z7478 u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z285,(R (R Z4145 u14 14) u78 78),Z285,Z285⟩,⟨(R u93 Z1286 93),Z5376,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,(R (R Z6785 u40 40) u80 80),Z2144,Z2144⟩,⟨(R Z3023 u60 60),(R (R Z7661 u24 24) u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z509,Z4534,Z509,Z509⟩,⟨Z1424,Z5797,Z1424,Z1424⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6981 u24 24) u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3261 u95 95)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4940,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6296 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7308 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z5139 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1943,(R Z6612 u40 40),Z1943,Z1943⟩,⟨(R u87 Z2828 87),(R Z7502 u24 24),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z4170 u14 14) u78 78),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1336,Z5437,Z1336,Z1336⟩,⟨Z2209,Z6813,Z2209,Z2209⟩,⟨(R u124 Z3083 124),Z7718,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z546,Z4746,Z546,Z546⟩,⟨(R u124 Z1449 124),Z5988,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7087 u40 40),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3320⟩,⟨⟨Z928,Z4982,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6352,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z7409 u80 80),Z2575,Z2575⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z5042,Z991,Z991⟩,⟨Z1761,Z6436,Z1761,Z1761⟩,⟨Z2628,(R Z7435 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z180,(R (R Z3979 u14 14) u78 78),Z180,Z180⟩,⟨(R u87 Z1175 87),(R (R Z5177 u14 14) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u39 Z1989 39),(R Z6700 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2965,(R Z7556 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z398,Z4286,Z398,Z398⟩,⟨Z1369,Z5593,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6857 u40 40),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7775 u40 40) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z590 u44 44),Z4800,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1483 29),Z6136,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2473 108),Z7211,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,(R (R Z5089 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1845,Z6500,Z1845,Z1845⟩,⟨Z2734,(R Z7456 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1230 87),Z5352,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2082 u120 120),Z6761,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2989,(R Z7629 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z480 u14 14),Z4364,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1407 u95 95),Z5712,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2306 45),(R Z6940 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,(R Z7848 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z4906 u14 14) u78 78),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1528 93),Z6224,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z7285,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,(R (R Z5122 u14 14) u78 78),Z1039,Z1039⟩,⟨(R u108 Z1864 108),Z6564,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2780,(R (R Z7482 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4150 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),Z5383,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2157 u44 44),(R Z6790 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3029 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z522,Z4582,Z522,Z522⟩,⟨(R Z1435 u60 60),Z5856,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2332 45),(R (R Z7015 u40 40) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3294⟩,⟨⟨Z905,Z4950,Z905,Z905⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6309 u80 80),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7369 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3585⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨(R Z1121 u24 24),(R (R Z5146 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1954,(R (R Z6625 u40 40) u64 64),Z1954,Z1954⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7507 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z354,(R (R Z4183 u14 14) u78 78),Z354,Z354⟩,⟨Z1344,Z5453,Z1344,Z1344⟩,⟨(R Z2213 u44 44),(R Z6819 u24 24),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z3087 124),(R Z7729 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4756 u14 14) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1453,Z6008,Z1453,Z1453⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7173 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3328⟩,⟨⟨Z933,Z4990,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6369 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7414 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33000 ok33000)
