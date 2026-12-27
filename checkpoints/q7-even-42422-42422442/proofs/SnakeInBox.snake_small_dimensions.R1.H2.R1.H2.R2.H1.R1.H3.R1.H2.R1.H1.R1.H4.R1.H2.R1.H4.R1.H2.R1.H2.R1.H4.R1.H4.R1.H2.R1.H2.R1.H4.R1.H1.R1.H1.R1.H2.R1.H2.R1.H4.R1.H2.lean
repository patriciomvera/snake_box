import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s22562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954873077803057219) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 1153012773199069192) (lf 7046897705) (lf 7046897705)) (lf 129756131000460) (lf 16443662547)) (node (node (lf 9740205152083120300038) (lf 95668786282536) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7583686673) (lf 8560262118987189125158) (lf 7583686673) (lf 7583686673)) (lf 6510288983) (lf 1153061708849987774)) (node (node (lf 5435957263) (lf 131955086458956) (lf 5435957263) (lf 5435957263)) (lf 9076653869361651826838) (lf 1892515) (lf 3408193)) (node (node (lf 1302673) (lf 7896161321232462676012) (lf 1302673) (lf 1302673)) (lf 46734412161093) (lf 62129722466349) (lf 10939924496))) (node (node (node (lf 1138823) (lf 116557896908816) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 972854491232206860) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 8523800691)) (node (node (lf 11476770955) (lf 112161729380396) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1044953867785797712) (lf 12148170899) (lf 12148170899)) (lf 1007699) (lf 3449251)) (node (node (lf 14161191059) (lf 6420241643651337650206) (lf 14161191059) (lf 14161191059)) (lf 101717040857256) (lf 16443613413) (lf 3424599)) (node (node (lf 29140078338053) (lf 8855392014166615818286) (lf 29140078338053) (lf 29140078338053)) (lf 15503794311) (lf 130307497500845) (lf 11543273516))) (node (node (node (lf 10000343173) (lf 6715398548333900709904) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 1153040261795479572) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726248130400632852) (lf 1144050111280234678)) (node (node (lf 11611021453) (lf 100067638165556) (lf 11611021453) (lf 11611021453)) (lf 134702322573477) (lf 8523603999) (lf 3162391)) (node (node (lf 47830836371475) (lf 7896125284738862252062) (lf 47830836371475) (lf 47830836371475)) (lf 1564735) (lf 16577847527) (lf 3195235)) (node (node (lf 88858040197222780681601030) (lf 9371864833728054919240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 128107668906181) (lf 132507192090799) (lf 14227767363))) (node (node (node (lf 2617434119) (lf 7896161305839299887120) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 1062939679261327396) (lf 131403384938639) (lf 131403384938639)) (lf 65426781003799) (lf 1040507)) (node (node (lf 96216999387271) (lf 109964048269376) (lf 96216999387271) (lf 96216999387271)) (lf 93696104730989123407855654) (lf 1585320401323098192) (lf 3326247)) (node (node (lf 963870386419851410) (lf 7896071247040891846696) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819292319) (lf 1080992019110461640) (lf 3252619)) (node (node (lf 1384489) (lf 140750642249755) (lf 1384489) (lf 1384489)) (lf 59928820162629) (lf 7584211053) (lf 1080950779504255006)))) (node (node (node (node (lf 155655) (lf 1080976068271767619) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 972852292208951304) (lf 128104447402149) (lf 128104447402149)) (lf 1958031) (lf 16309182643)) (node (node (lf 110512261111943) (lf 109962437656616) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362444817) (lf 972878680488017976) (lf 4362444817) (lf 4362444817)) (lf 123709622509781) (lf 17249067233)) (node (node (lf 5435957257) (lf 131955623329876) (lf 5435957257) (lf 5435957257)) (lf 3825655861) (lf 1876069) (lf 3547567)) (node (node (lf 1843345) (lf 9371954890327439704108) (lf 1843345) (lf 1843345)) (lf 97926681115943859833552900) (lf 132507057873069) (lf 774708755769425936))) (node (node (node (lf 1335443) (lf 139647641436176) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 738668409583337486) (lf 11611234443) (lf 11611234443)) (lf 14295916691) (lf 7986667575)) (node (node (lf 1155085) (lf 131952938975276) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 140751984590928) (lf 16308920467) (lf 16308920467)) (lf 1827019) (lf 3178761)) (node (node (lf 1220629) (lf 8855211861385427648542) (lf 1220629) (lf 1220629)) (lf 499739) (lf 16443547813) (lf 3391835)) (node (node (lf 99517413531813) (lf 9371954891426951331886) (lf 99517413531813) (lf 99517413531813)) (lf 126458200129670) (lf 69826572574827) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 9371729694952907980816) (lf 11074117765) (lf 11074117765)) (node (lf 129753983303820) (lf 972859988790345750) (lf 129753983303820) (lf 129753983303820)) (lf 134704470319253) (lf 7986913369)) (node (node (lf 13758472325) (lf 117659824472116) (lf 13758472325) (lf 13758472325)) (lf 134702591025301) (lf 1827031) (lf 3326231)) (node (node (lf 10256777044238822162438) (lf 8855446048566051340318) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8523358271) (lf 16577781927) (lf 3211625)) (node (node (lf 100617059377319) (lf 8855401037858544992332) (lf 100617059377319) (lf 100617059377319)) (lf 1044953874296242312) (lf 17114734831) (lf 15033172035))) (node (node (node (lf 1122439) (lf 95668115193886) (lf 1122439) (lf 1122439)) (node (lf 1071961176664260750) (lf 140748494864420) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14564384979) (lf 2097388)) (node (node (lf 96217938911371) (lf 123158187999296) (lf 96217938911371) (lf 96217938911371)) (lf 101717107859607) (lf 876645) (lf 3309873)) (node (node (lf 1220749) (lf 8855337967672552390696) (lf 1220749) (lf 1220749)) (lf 17114325151) (lf 1080992018976014504) (lf 3506553)) (node (node (lf 57727112241189) (lf 630578719991365640) (lf 57727112241189) (lf 57727112241189)) (lf 100344827939109294114947140) (lf 132507192107241) (lf 1080956277062172707)))) (node (node (node (node (lf 286731) (lf 92368640737296) (lf 286731) (lf 286731)) (node (lf 128105521160357) (lf 1153040260990173192) (lf 128105521160357) (lf 128105521160357)) (lf 44535388905489) (lf 16443662549)) (node (node (lf 900799099506311300) (lf 123156577386536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583834153) (lf 1153049060304551992) (lf 7583834153) (lf 7583834153)) (lf 1008925627905638600) (lf 17248952545)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (lf 4362543157) (lf 7852630117) (lf 3260741)) (node (node (lf 303139) (lf 8264961095818015064110) (lf 303139) (lf 303139)) (lf 1026937276964864197) (lf 16175177957) (lf 918813493921603600))) (node (node (node (lf 1409359877) (lf 9371657637358869921808) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 972855590743834638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1089988771796639890) (lf 140204310421687)) (node (node (lf 95117487743115) (lf 105564793733166) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 1153049062452035672) (lf 64325255864341) (lf 64325255864341)) (lf 6510321741) (lf 3326217)) (node (node (lf 14295408787) (lf 9371729702649489375262) (lf 14295408787) (lf 14295408787)) (lf 94905178124558540946620442) (lf 7047274535) (lf 3318163)) (node (node (lf 125906229469349) (lf 9371954895824997842998) (lf 125906229469349) (lf 125906229469349)) (lf 57729259970569) (lf 13503584177088541573222) (lf 12214362166))) (node (node (node (lf 13221798021) (lf 9371810759746200797200) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 7969741127546529169444) (lf 7449468967) (lf 7449468967)) (lf 134704470204565) (lf 7986683961)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (lf 1098979476296319124) (lf 1826975) (lf 3490079)) (node (node (lf 118208171532435) (lf 7895981175048344272936) (lf 118208171532435) (lf 118208171532435)) (lf 4228243487) (lf 7584161833) (lf 3211631)) (node (node (lf 127005875314855) (lf 9371954913417183887446) (lf 127005875314855) (lf 127005875314855)) (lf 1679563) (lf 140203773485231) (lf 17046683715))) (node (node (node (lf 11208417415) (lf 109961766567966) (lf 11208417415) (lf 11208417415)) (node (lf 4362461229) (lf 828753596270444582) (lf 4362461229) (lf 4362461229)) (lf 16577650899) (lf 14093884496544902398014)) (node (node (lf 10671480967) (lf 116561655005256) (lf 10671480967) (lf 10671480967)) (lf 135801968418983) (lf 876579) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 8855446054063609479208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12953575609) (lf 15906726091) (lf 3416479)) (node (node (lf 31338833174537) (lf 1152999579059339272) (lf 31338833174537) (lf 31338833174537)) (lf 130305886871749) (lf 132507124990184) (lf 954857684640227372)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 738667310071709708) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 62128917192777) (lf 16443547829)) (node (node (lf 1138699) (lf 98967589650476) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1044942872669454404) (lf 1466419) (lf 1466419)) (lf 123159866671304) (lf 3195139)) (node (node (lf 3422740499) (lf 6346436652957855711262) (lf 3422740499) (lf 3422740499)) (lf 101717107974313) (lf 15906709733) (lf 3342675)) (node (node (lf 1368227) (lf 7527172397661583638574) (lf 1368227) (lf 1368227)) (lf 1026937276964839556) (lf 16175177901) (lf 10603749406))) (node (node (node (lf 4630618117) (lf 7084324422609508073488) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 8781623034677966864398) (lf 7315234829) (lf 7315234829)) (lf 51132995510293) (lf 140204310192311)) (node (node (lf 112711552835723) (lf 117659421818926) (lf 112711552835723) (lf 112711552835723)) (lf 101716973740197) (lf 8523620447) (lf 3244303)) (node (node (lf 14295670933) (lf 8855256897381701435422) (lf 14295670933) (lf 14295670933)) (lf 12752142506) (lf 16040927463) (lf 3473761)) (node (node (lf 8412526037914533249156) (lf 8855355995265201438784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13490495625) (lf 13503584177088541540398) (lf 13422362691))) (node (node (node (lf 1543577607) (lf 9371846788543219826704) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 1153022670682914852) (lf 96218744414351) (lf 96218744414351)) (lf 1098995421161226388) (lf 7047159865)) (node (node (lf 9961448974183116652550) (lf 117659958689846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 31339772698647) (lf 12986944728738600517712) (lf 3211559)) (node (node (lf 118209782210711) (lf 7895990182247599030312) (lf 118209782210711) (lf 118209782210711)) (lf 12953575599) (lf 128108608430249) (lf 3342703)) (node (node (lf 8486322024707362447522) (lf 90168208523300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1663115) (lf 16040911023) (lf 819744752982736926))) (node (node (node (lf 9740061023700435124228) (lf 123155906297886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452497) (lf 1153022670817132582) (lf 3154452497) (lf 3154452497)) (lf 9076798002144061571222) (lf 141304358953183)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 7010591510958326464662) (lf 1990885) (lf 3506491)) (node (node (lf 14966579351) (lf 7895990184446622285868) (lf 14966579351) (lf 14966579351)) (lf 565315) (lf 15772246187) (lf 3441023)) (node (node (lf 7046766629) (lf 6789149491433807593480) (lf 7046766629) (lf 7046766629)) (lf 129756131049668) (lf 7986913395) (lf 918833285130903604))))) (node (node (node (node (node (lf 90117) (lf 954875282128011340) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 828737103596027912) (lf 7046766601) (lf 7046766601)) (lf 1958091) (lf 16443662515)) (node (node (lf 9740205152083120300036) (lf 98967321215016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4362444841) (lf 8781623047872106397734) (lf 4362444841) (lf 4362444841)) (lf 53332287332425) (lf 1153061708313116862)) (node (node (lf 1140957193) (lf 139651667968076) (lf 1140957193) (lf 1140957193)) (lf 9076653868811560468630) (lf 1990891) (lf 3440961)) (node (node (lf 1581215) (lf 8855401020266358947884) (lf 1581215) (lf 1581215)) (lf 55530505150469) (lf 110016382146554406048989228) (lf 9664225296))) (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 140746884251660) (lf 3154485291) (lf 3154485291)) (lf 102158438002440724053245970) (lf 8523800679)) (node (node (lf 11476787339) (lf 116559775957036) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 1062968266563715152) (lf 16308936883) (lf 16308936883)) (lf 1007691) (lf 3482023)) (node (node (lf 12013723795) (lf 7084324430306089467934) (lf 12013723795) (lf 12013723795)) (lf 105565532897448) (lf 15906676933) (lf 3490135)) (node (node (lf 55528894341157) (lf 8265105211006091182126) (lf 55528894341157) (lf 55528894341157)) (lf 1892567) (lf 15906480301) (lf 11677319203))) (node (node (node (lf 11074084997) (lf 7084333429808762830864) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 738672807629848598) (lf 130303739076749) (lf 130303739076749)) (lf 134704738771155) (lf 1112522164304265398)) (node (node (lf 13758505101) (lf 105565196386356) (lf 13758505101) (lf 13758505101)) (lf 134702322573461) (lf 15101321431) (lf 3211543)) (node (node (lf 47832447049751) (lf 8265105202209998159902) (lf 47832447049751) (lf 47832447049751)) (lf 4362592311) (lf 1958119) (lf 3309923)) (node (node (lf 88859811084653856798556166) (lf 8855392028460266979400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119310502109321) (lf 140203907735783) (lf 14362632278))) (node (node (node (lf 9597689991) (lf 8855391997673941401616) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 1071946878650286116) (lf 855780147877691534) (lf 855780147877691534)) (lf 12618104422856315822162) (lf 17248985325)) (node (node (lf 9731956871) (lf 112163071557696) (lf 9731956871) (lf 9731956871)) (lf 93696104730989123407855638) (lf 17248821465) (lf 3195179)) (node (node (lf 963870385950048390) (lf 8265006128515753967656) (lf 963870385950048390) (lf 963870385950048390)) (lf 17114325175) (lf 1080992019110461608) (lf 3375481)) (node (node (lf 2751782949) (lf 140750642700356) (lf 2751782949) (lf 2751782949)) (lf 44535388872717) (lf 7584211049) (lf 774711505823563816)))) (node (node (node (node (lf 286727) (lf 1008922871206674499) (lf 286727) (lf 286727)) (node (lf 101716168335497) (lf 1044909887320621064) (lf 101716168335497) (lf 101716168335497)) (lf 130856783528078) (lf 1108019665060905138)) (node (node (lf 110512261111941) (lf 112161460944936) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583834157) (lf 140749837041720) (lf 7583834157) (lf 7583834157)) (lf 119311441764553) (lf 17249067201)) (node (node (lf 79724190736521) (lf 139652204838996) (lf 79724190736521) (lf 79724190736521)) (lf 4362543159) (lf 7852597349) (lf 3178821)) (node (node (lf 1843393) (lf 9372026947921477763116) (lf 1843393) (lf 1843393)) (lf 117111747322053) (lf 15906726093) (lf 810727102260609040))) (node (node (node (lf 729663413244969092) (lf 6420178585559972954128) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15772000427) (lf 7969741115451901263886) (lf 15772000427) (lf 15772000427)) (lf 16309215443) (lf 69826975260759)) (node (node (lf 42334217707533) (lf 139649520484396) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 140753058463824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728715) (lf 3211529)) (node (node (lf 1243022085866012676) (lf 7084333437505344225310) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 1007677) (lf 15369543845) (lf 3440987)) (node (node (lf 95119098552453) (lf 8855446060660679245876) (lf 95119098552453) (lf 95119098552453)) (lf 1646665) (lf 69826572574823) (lf 12080144436))) (node (node (node (lf 13221601413) (lf 6715425569931664982032) (lf 13221601413) (lf 13221601413)) (node (lf 129753983254668) (lf 1153040261929697302) (lf 129753983254668) (lf 129753983254668)) (lf 134704738771141) (lf 7986913337)) (node (node (lf 112711552835717) (lf 123157382692916) (lf 112711552835717) (lf 112711552835717)) (lf 134702322458773) (lf 17114587351) (lf 3359007)) (node (node (lf 10256777044239291965446) (lf 9371954882630858309662) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 4228309039) (lf 1892519) (lf 3309929)) (node (node (lf 96218610196615) (lf 9371909871923351961676) (lf 96218610196615) (lf 96218610196615)) (lf 1663051) (lf 140203907735727) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 8560262117887677497380) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967054551) (lf 1999084)) (node (node (lf 10671480971) (lf 131954281152576) (lf 10671480971) (lf 10671480971)) (lf 135802102669479) (lf 827427) (lf 3391797)) (node (node (lf 1212556) (lf 7822338313941447966760) (lf 1212556) (lf 1212556)) (lf 9371810785588483047582) (lf 1925227) (lf 3539321)) (node (node (lf 3825541159) (lf 7969624018563054534664) (lf 3825541159) (lf 3825541159)) (lf 100344827885064449117683724) (lf 141303419363565) (lf 1144006675268616232)))) (node (node (node (node (lf 286739) (lf 94567664025616) (lf 286739) (lf 286739)) (node (lf 128105521160329) (lf 1153049057083326472) (lf 128105521160329) (lf 128105521160329)) (lf 62128917192781) (lf 16443662517)) (node (node (lf 900812293645844612) (lf 131952670539816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583637521) (lf 1153052358839484472) (lf 7583637521) (lf 7583637521)) (lf 123159866687700) (lf 17248952513)) (node (node (lf 79724123619464) (lf 131956428636256) (lf 79724123619464) (lf 79724123619464)) (lf 3825639465) (lf 7315693637) (lf 3293509)) (node (node (lf 319523) (lf 7896071250339426730030) (lf 319523) (lf 319523)) (lf 954875284611965060) (lf 132507057823949) (lf 954842291477438480))) (node (node (node (lf 2483101701) (lf 6346436645261274316816) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1044913185855504398) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 135805995245751)) (node (node (lf 112709673787531) (lf 109962840309806) (lf 112709673787531) (lf 112709673787531)) (node (lf 93089501971846011145191444) (lf 8781713147352444665944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241820749) (lf 3244301)) (node (node (lf 117110136283283) (lf 7527082316872943042590) (lf 117110136283283) (lf 117110136283283)) (lf 1564851) (lf 7986864231) (lf 3375457)) (node (node (lf 99517413499013) (lf 7527172407557188288576) (lf 99517413499013) (lf 99517413499013)) (lf 57730333745161) (lf 110621361578709332567834670) (lf 12886237248))) (node (node (node (lf 7231862348606289805445) (lf 7527172381168909221904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 1153012775078117412) (lf 7449600047) (lf 7449600047)) (lf 1098997070630109380) (lf 7852597337)) (node (node (lf 25840603766799) (lf 109963377180726) (lf 25840603766799) (lf 25840603766799)) (lf 1098977826827436180) (lf 17114587295) (lf 3522847)) (node (node (lf 118209782145171) (lf 8264916056523206393896) (lf 118209782145171) (lf 118209782145171)) (lf 8523341871) (lf 7047028777) (lf 3244399)) (node (node (lf 100617059360903) (lf 9372026971011221946454) (lf 100617059360903) (lf 100617059360903)) (lf 15772262603) (lf 16040943791) (lf 774706001822973982))) (node (node (node (lf 1237127) (lf 112160789856286) (lf 1237127) (lf 1237127)) (node (lf 3154485265) (lf 7969822193439333613606) (lf 3154485265) (lf 3154485265)) (lf 14430134423) (lf 14093884496544365527102)) (node (node (lf 11745222791) (lf 117661166649416) (lf 11745222791) (lf 11745222791)) (lf 105015642742935) (lf 106994141370981130044981282) (lf 3506487)) (node (node (lf 10551960982613777399822) (lf 9372026945722454507560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 17248559295) (lf 15906726059) (lf 3359103)) (node (node (lf 57728185999399) (lf 738665111048454152) (lf 57728185999399) (lf 57728185999399)) (lf 112713566560397) (lf 140753663541484) (lf 1080958479508570156)))) (node (node (node (node (lf 1138821) (lf 105562780467216) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 828739302619283468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 53331750363153) (lf 16443416757)) (node (node (lf 1006739467) (lf 100067101294636) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 140750642348100) (lf 3691421747) (lf 3691421747)) (lf 778333) (lf 3219847)) (node (node (lf 5570224147) (lf 6420223629252828135454) (lf 5570224147) (lf 5570224147)) (lf 106115288719529) (lf 16443580645) (lf 3375445)) (node (node (lf 1400995) (lf 8855337970971087274030) (lf 1400995) (lf 1400995)) (lf 1761481) (lf 132507057627309) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 7822194185559232315408) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238057828838834188) (lf 1153040261392826382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 64327135043605) (lf 135805189939383)) (node (node (lf 9731940485) (lf 123156980039726) (lf 9731940485) (lf 9731940485)) (lf 101716973740181) (lf 6510338079) (lf 3326223)) (node (node (lf 117110136283269) (lf 7527136360068471586846) (lf 117110136283269) (lf 117110136283269)) (lf 4362575925) (lf 16577798375) (lf 3490145)) (node (node (lf 8412526040113556504708) (lf 7896161332227578953792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15638143177) (lf 13503584176538450182190) (lf 13691543628))) (node (node (node (lf 2617319431) (lf 7822338300747308433424) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 882795692287361060) (lf 131403384971431) (lf 131403384971431)) (lf 1098997070629994644) (lf 1693418338862694456)) (node (node (lf 9961448981879765196806) (lf 123157516910646) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 65424767508519) (lf 1585320401457348696) (lf 3227943)) (node (node (lf 118209782145159) (lf 8264925063722461151272) (lf 118209782145159) (lf 118209782145159)) (lf 12953575583) (lf 132506789388457) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 107757508788251) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15772246155) (lf 17114718383) (lf 819741998096760862))) (node (node (node (lf 9740205138888510980100) (lf 131951999451166) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7583686697) (lf 972868784883367974) (lf 7583686697) (lf 7583686697)) (lf 1777753) (lf 141304358887615)) (node (node (lf 9346855575561) (lf 116561923440716) (lf 9346855575561) (lf 9346855575561)) (lf 9076653869361651925158) (lf 1876131) (lf 3522875)) (node (node (lf 12819095695) (lf 7896026213243641315372) (lf 12819095695) (lf 12819095695)) (lf 614467) (lf 1071986469458493610) (lf 3506559)) (node (node (lf 31338833158153) (lf 747672310303211528) (lf 31338833158153) (lf 31338833158153)) (lf 112713499443340) (lf 7986896979) (lf 1080962874132160564))))) (node (node (node (node (node (lf 155653) (lf 954875276826345539) (lf 155653) (lf 155653)) (node (lf 101716168335525) (lf 8560117987306438590472) (lf 101716168335525) (lf 101716168335525)) (lf 1663119) (lf 16577880275)) (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (node (lf 3020234769) (lf 1153040263003439142) (lf 3020234769) (lf 3020234769)) (lf 6510288981) (lf 1148553160883421374)) (node (node (lf 44531361882121) (lf 117661971955796) (lf 44531361882121) (lf 44531361882121)) (lf 1515577) (lf 1990819) (lf 3506497)) (node (node (lf 1843359) (lf 9371909854331165917228) (lf 1843359) (lf 1843359)) (lf 97926681079912863791333380) (lf 16175177963) (lf 711647910458277904))) (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8707836057283482812428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14430150867) (lf 8523800663)) (node (node (lf 13624270987) (lf 117659287601196) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 1071975465952673872) (lf 12282388627) (lf 12282388627)) (lf 104576584825608356753915930) (lf 3547567)) (node (node (lf 14161207443) (lf 7895981169550786134046) (lf 14161207443) (lf 14161207443)) (lf 105565532881064) (lf 15906676901) (lf 3539287)) (node (node (lf 55528894275589) (lf 8855401021365870575662) (lf 55528894275589) (lf 55528894275589)) (lf 1761415) (lf 8855504637150434525356) (lf 11678277678))) (node (node (node (lf 13221568645) (lf 7379481334988652527632) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 7969822184643240591382) (lf 95119165653132) (lf 95119165653132)) (lf 134704470319301) (lf 1144050110474928310)) (node (node (lf 112711552868493) (lf 109963242962996) (lf 112711552868493) (lf 112711552868493)) (lf 101716973625493) (lf 1843423) (lf 3227927)) (node (node (lf 10256632915856606773254) (lf 8855401012569777553438) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4362592303) (lf 16040911015) (lf 3457381)) (node (node (lf 88859811120682653817520134) (lf 8855401035659521736776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 128106595131529) (lf 16175194343) (lf 14362001475))) (node (node (node (lf 10134560903) (lf 92369580261406) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 1098968476817162276) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 12617996333166656897046) (lf 17181868268)) (node (node (lf 10671497359) (lf 116561118134336) (lf 10671497359) (lf 10671497359)) (lf 101717107957927) (lf 140752589668568) (lf 3391789)) (node (node (lf 963870386419851398) (lf 8855301938875533361192) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819226783) (lf 1049465172316979368) (lf 3424633)) (node (node (lf 31338833174565) (lf 118753162035227) (lf 31338833174565) (lf 31338833174565)) (lf 59928820162573) (lf 7584194665) (lf 783718705078321192)))) (node (node (node (node (lf 548871) (lf 1080980466318344259) (lf 548871) (lf 548871)) (node (lf 128105521160359) (lf 140746615816200) (lf 128105521160359) (lf 128105521160359)) (lf 53331750395977) (lf 2007157)) (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583670289) (lf 9076770962947600744504) (lf 7583670289) (lf 7583670289)) (lf 123709622509769) (lf 141304358904033)) (node (node (lf 9731956877) (lf 123159664394326) (lf 9731956877) (lf 9731956877)) (lf 3825655849) (lf 7047258181) (lf 3195205)) (node (node (lf 123158188507280) (lf 7896017207143898185774) (lf 123158188507280) (lf 123158188507280)) (lf 125908377247941) (lf 15906726061) (lf 864780748316999696))) (node (node (node (lf 1089541) (lf 7379409277394614468624) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1153012773601722382) (lf 11745452171) (lf 11745452171)) (lf 14430134419) (lf 69826975031351)) (node (node (lf 81000834017446539126980612) (lf 98967723868206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 8707908156658962727000) (lf 1482805) (lf 1482805)) (lf 14899888330) (lf 3260681)) (node (node (lf 1243039678052057092) (lf 7895990176750040891422) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 516123) (lf 7449944167) (lf 3490139)) (node (node (lf 125905692598437) (lf 8855401025763917086774) (lf 125905692598437) (lf 125905692598437)) (lf 57730333745221) (lf 69826572574767) (lf 12214255651))) (node (node (node (lf 11074183301) (lf 7527091316375616405520) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1153056754604359702) (lf 1433647) (lf 1433647)) (lf 119311307415701) (lf 7986815065)) (node (node (lf 13758734477) (lf 131953475846196) (lf 13758734477) (lf 13758734477)) (lf 828761849185206420) (lf 14967038111) (lf 3408159)) (node (node (lf 84023517546408279781031942) (lf 9372026940224896368670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309023) (lf 1908841) (lf 3342697)) (node (node (lf 127005338443943) (lf 9372026969911710318676) (lf 127005338443943) (lf 127005338443943)) (lf 7181279307) (lf 16175194287) (lf 16107044931))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1153040262869221412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16577667287) (lf 2089087)) (node (node (lf 11745222795) (lf 139650862661696) (lf 11745222795) (lf 11745222795)) (lf 135802102669463) (lf 876647) (lf 3359031)) (node (node (lf 1302559) (lf 8855355982071061905448) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 7449976939) (lf 3187075)) (node (node (lf 2751782921) (lf 1152998479547695112) (lf 2751782921) (lf 2751782921)) (lf 100344827939109294114947084) (lf 141303419363561) (lf 810742501865848876)))) (node (node (node (node (lf 548883) (lf 95667175669776) (lf 548883) (lf 548883)) (node (lf 828755251310133384) (lf 639588118269378572) (lf 828755251310133384) (lf 828755251310133384)) (lf 53331750395921) (lf 134706483601589)) (node (node (lf 900812294115631238) (lf 139649252048936) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583834129) (lf 1153056756886061112) (lf 7583834129) (lf 7583834129)) (lf 119311374647496) (lf 17248821441)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 4362543145) (lf 7852564549) (lf 3391821)) (node (node (lf 352291) (lf 8265006131814288850990) (lf 352291) (lf 352291)) (lf 1026932878649892996) (lf 132507057823917) (lf 1080953530431176720))) (node (node (node (lf 4630585349) (lf 7084306408210998558736) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 1071934784022380558) (lf 3020201997) (lf 3020201997)) (lf 64327403610181) (lf 140204310323415)) (node (node (lf 11610988683) (lf 112161863598126) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 1153052360986968152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1826911) (lf 3162383)) (node (node (lf 12147925125) (lf 7084369466302363254814) (lf 12147925125) (lf 12147925125)) (lf 1564843) (lf 7449927719) (lf 3408225)) (node (node (lf 125906229502117) (lf 7822320312737077985344) (lf 125906229502117) (lf 125906229502117)) (lf 14564270277) (lf 13503521126143666995246) (lf 12885450816))) (node (node (node (lf 1105927) (lf 7822320286348798918672) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 828752496758816804) (lf 7449468943) (lf 7449468943)) (lf 972894631594852500) (lf 7852597305)) (node (node (lf 25840603750411) (lf 112162400469046) (lf 25840603750411) (lf 25840603750411)) (lf 1098979476296204436) (lf 1843297) (lf 3178789)) (node (node (lf 100615985488007) (lf 9371720700947792756776) (lf 100615985488007) (lf 100615985488007)) (lf 8523341855) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 127005875364007) (lf 9372026976508780085344) (lf 127005875364007) (lf 127005875364007)) (lf 13758980235) (lf 17114718439) (lf 783713201077731358))) (node (node (node (lf 1368199) (lf 116558836432926) (lf 1368199) (lf 1368199)) (node (lf 7583686701) (lf 8560118003799113007142) (lf 7583686701) (lf 7583686701)) (lf 16577716439) (lf 115457101795695841518534718)) (node (node (lf 11745353871) (lf 123158724870216) (lf 11745353871) (lf 11745353871)) (lf 135802505322663) (lf 1892581) (lf 3522871)) (node (node (lf 10671546511) (lf 6715398563727063498796) (lf 10671546511) (lf 10671546511)) (lf 17248559289) (lf 16040943819) (lf 3383707)) (node (node (lf 57727112241161) (lf 7969732104954111623176) (lf 57727112241161) (lf 57727112241161)) (lf 130305886871693) (lf 140753663541480) (lf 864786796906020910)))) (node (node (node (node (lf 1204357) (lf 109960827043856) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468488) (lf 1153022669072302092) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 62128917192721) (lf 1103514964915290292)) (node (node (lf 5033287691) (lf 105564659515436) (lf 5033287691) (lf 5033287691)) (node (lf 3557187603) (lf 8707836088069808390212) (lf 3557187603) (lf 3557187603)) (lf 761939) (lf 3227907)) (node (node (lf 10134659219) (lf 6715371534432717832222) (lf 10134659219) (lf 10134659219)) (lf 106115288703145) (lf 15638241477) (lf 3391829)) (node (node (lf 1466531) (lf 7822338317239982850094) (lf 1466531) (lf 1466531)) (lf 1892553) (lf 15906676941) (lf 11274838056))) (node (node (node (lf 4630683653) (lf 8855211853688846254096) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 738671708118220820) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632900) (lf 1144050111280365782)) (node (node (lf 95117487743109) (lf 131953073193006) (lf 95117487743109) (lf 95117487743109)) (lf 134702591025331) (lf 8523604055) (lf 3195157)) (node (node (lf 954862087049461892) (lf 9371810767442782191646) (lf 954862087049461892) (lf 954862087049461892)) (lf 4362575917) (lf 1908967) (lf 3514795)) (node (node (lf 1368103) (lf 8855446067257749012544) (lf 1368103) (lf 1368103)) (lf 14564270217) (lf 140203907735787) (lf 13690830915))) (node (node (node (lf 1543626759) (lf 8855355968876922372112) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 972867685371740196) (lf 131403384971407) (lf 131403384971407)) (lf 1761367) (lf 1693418338057388088)) (node (node (lf 96216999387275) (lf 131953610063926) (lf 96216999387275) (lf 96216999387275)) (lf 65424767508503) (lf 1585320401457348688) (lf 3260711)) (node (node (lf 819742003734659206) (lf 8855220874082240544808) (lf 819742003734659206) (lf 819742003734659206)) (lf 17114341567) (lf 128108474212521) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 972885277557686299) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1679437) (lf 9372026984762366017710) (lf 918821190502998046))) (node (node (node (lf 79791760605864921497911300) (lf 139648580960286) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362461201) (lf 1071947978161913894) (lf 4362461201) (lf 4362461201)) (lf 53332287348821) (lf 1153061708850118878)) (node (node (lf 1140973581) (lf 117661435084876) (lf 1140973581) (lf 1140973581)) (lf 9076653869361651925142) (lf 1925351) (lf 3350935)) (node (node (lf 14966579343) (lf 8264961094718503436332) (lf 14966579343) (lf 14966579343)) (lf 680003) (lf 1941613) (lf 3539327)) (node (node (lf 57727112224777) (lf 7969741112153366380552) (lf 57727112224777) (lf 57727112224777)) (lf 129756131049612) (lf 111830139851395719213236274) (lf 1080969474624847936))))) (node (node (node (node (node (lf 548869) (lf 1008918473160097859) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 1153022668803866632) (lf 92919941079177) (lf 92919941079177)) (lf 1826959) (lf 16577880243)) (node (node (lf 110510650499207) (lf 105564391079976) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583670313) (lf 1153029269094957112) (lf 7583670313) (lf 7583670313)) (lf 6510288969) (lf 17249067249)) (node (node (lf 5435957261) (lf 123159530176596) (lf 5435957261) (lf 5435957261)) (lf 35737953558581) (lf 1089999768121016482) (lf 3522881)) (node (node (lf 1581201) (lf 8855446056262632734764) (lf 1581201) (lf 1581201)) (lf 97926681115941660810297348) (lf 132507057873101) (lf 756694357259911184))) (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1153040261258608652) (lf 11745468587) (lf 11745468587)) (lf 16309199059) (lf 8523800631)) (node (node (lf 909820592747806859) (lf 123156845821996) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308953267) (lf 1108004263508508752) (lf 16308953267) (lf 16308953267)) (lf 1827027) (lf 3383707)) (node (node (lf 945853788350218387) (lf 8264916051025648255006) (lf 945853788350218387) (lf 945853788350218387)) (lf 499763) (lf 16443547845) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 8855446057362144362542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1892487) (lf 1957999) (lf 11677491246))) (node (node (node (lf 10000375941) (lf 8855220860888101011472) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303844) (lf 1153022669743390742) (lf 129753983303844) (lf 129753983303844)) (lf 117112149942421) (lf 7986913385)) (node (node (lf 11610988677) (lf 112162266251316) (lf 11610988677) (lf 11610988677)) (lf 134702591025317) (lf 17114603743) (lf 3277079)) (node (node (lf 10256777044239291965458) (lf 9371909846634584522782) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4362592287) (lf 2023655) (lf 3178857)) (node (node (lf 88859811120685952352403462) (lf 8265105227498765598796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 128107668906121) (lf 132507192058031) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 94568603549726) (lf 11208302727) (lf 11208302727)) (node (lf 1071952929991475342) (lf 1107975676206120996) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 103367511432038939215151126) (lf 2097396)) (node (node (lf 11745239183) (lf 117660629778496) (lf 11745239183) (lf 11745239183)) (lf 105015777091751) (lf 843877) (lf 3178801)) (node (node (lf 253979) (lf 9371810772940340330536) (lf 253979) (lf 253979)) (lf 17114325167) (lf 1080992019110232232) (lf 3449251)) (node (node (lf 22542605918217) (lf 5239505895649074839560) (lf 22542605918217) (lf 22542605918217)) (lf 59928551661581) (lf 13577312605488510992464) (lf 900812295390167080)))) (node (node (node (node (lf 155659) (lf 86871082516496) (lf 155659) (lf 155659)) (node (lf 128104447402121) (lf 8560262102494514708488) (lf 128104447402121) (lf 128104447402121)) (lf 62127843418185) (lf 7852433461)) (node (node (lf 756683911430455428) (lf 117659019165736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362412049) (lf 1153040264211398712) (lf 4362412049) (lf 4362412049)) (lf 123709622493385) (lf 141304358904001)) (node (node (lf 9731956873) (lf 131955757547606) (lf 9731956873) (lf 9731956873)) (lf 35737953542185) (lf 7047258149) (lf 3227973)) (node (node (lf 1335331) (lf 7896026214343152943150) (lf 1335331) (lf 1335331)) (lf 117111747289221) (lf 130307900154029) (lf 900799095143424016))) (node (node (node (lf 872488965) (lf 8855148803294062952464) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 828740402130911246) (lf 15772016811) (lf 15772016811)) (lf 16309182611) (lf 140204310421719)) (node (node (lf 9731940491) (lf 100067235512366) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864371) (lf 8781695132953935151192) (lf 64325255864371) (lf 64325255864371)) (lf 6510321749) (lf 3293449)) (node (node (lf 12147925139) (lf 8264925058224903012382) (lf 12147925139) (lf 12147925139)) (lf 1007679) (lf 7986815079) (lf 3539291)) (node (node (lf 99517145063557) (lf 8855446061760190873654) (lf 99517145063557) (lf 99517145063557)) (lf 48933166948361) (lf 69826438324271) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 8855301925681393827856) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 747687703466000420) (lf 3154436111) (lf 3154436111)) (lf 134704738771093) (lf 7986815033)) (node (node (lf 7527046280383705464964) (lf 139650057355316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1098979476296319140) (lf 2089183) (lf 3440927)) (node (node (lf 100615985488019) (lf 7084324435803647606824) (lf 100615985488019) (lf 100615985488019)) (lf 8523341879) (lf 7584161865) (lf 3309933)) (node (node (lf 100616656707719) (lf 8855446079352376918102) (lf 100616656707719) (lf 100616656707719)) (lf 5167996939) (lf 17114718443) (lf 17046986878))) (node (node (node (lf 1171591) (lf 105563719991326) (lf 1171591) (lf 1171591)) (node (lf 3154485289) (lf 1153049058962374692) (lf 3154485289) (lf 3154485289)) (lf 14564384919) (lf 14093884496544902529118)) (node (node (lf 96217938911367) (lf 112163608428616) (lf 96217938911367) (lf 96217938911367)) (lf 100617327796375) (lf 843843) (lf 3408183)) (node (node (lf 10551960965571011592206) (lf 8855401018067335692328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1441187619047702584) (lf 16040960235) (lf 3219847)) (node (node (lf 7046766631) (lf 639585919246123016) (lf 7046766631) (lf 7046766631)) (lf 100344827939109294114897932) (lf 141303419347177) (lf 864785697394393132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965710602256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 1152999579327774732) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 62127843418129) (lf 16443547861)) (node (node (lf 900812294115631236) (lf 95669054717996) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11216124825265393434640) (lf 972885277557784644) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 123159866687688) (lf 1157564758318907584)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 106115288719541) (lf 107598678076773038304034852) (lf 3539277)) (node (node (lf 1351843) (lf 9371810776238875213870) (lf 1351843) (lf 1351843)) (lf 1026937276696404100) (lf 16175177933) (lf 10940039198))) (node (node (node (lf 1409392645) (lf 6420241635954756255760) (lf 1409392645) (lf 1409392645)) (node (lf 7315234853) (lf 140747018469390) (lf 7315234853) (lf 7315234853)) (lf 48933972254741) (lf 140204310323383)) (node (node (lf 13758472331) (lf 116559910174766) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593222676) (lf 1153056759033544792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510338135) (lf 3211535)) (node (node (lf 14295408773) (lf 7896026205547059920926) (lf 14295408773) (lf 14295408773)) (lf 1466539) (lf 7986798631) (lf 3440993)) (node (node (lf 8412490009117514285188) (lf 7822338327135587500096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15638012101) (lf 13503584177088541573166) (lf 13423108168))) (node (node (node (lf 1006706695) (lf 8855337954478412857360) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 9076626836764408348708) (lf 61026049777679) (lf 61026049777679)) (lf 1098997070630109332) (lf 7852466233)) (node (node (lf 25840603750407) (lf 116560447045686) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 12986944728738600517712) (lf 3162407)) (node (node (lf 118208171532423) (lf 7084333443002902364200) (lf 118208171532423) (lf 118208171532423)) (lf 12953575607) (lf 132506789404841) (lf 3309935)) (node (node (lf 127005338427527) (lf 90165322481691) (lf 127005338427527) (lf 127005338427527)) (lf 1925323) (lf 140203773452463) (lf 810734798842003486))) (node (node (node (lf 1122313) (lf 117658348077086) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 9076626837863919976486) (lf 4362461225) (lf 4362461225)) (lf 16577650839) (lf 141304358953199)) (node (node (lf 6420178585566483398790) (lf 131954818023496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 135801968320663) (lf 1925349) (lf 3391803)) (node (node (lf 12819095703) (lf 7084333445201925619756) (lf 12819095703) (lf 12819095703)) (lf 140750441922744) (lf 16040943787) (lf 3408255)) (node (node (lf 2751766537) (lf 1153011673687425032) (lf 2751766537) (lf 2751766537)) (lf 130305886822541) (lf 140753663525096) (lf 1080959579020197934)))) (node (node (node (node (lf 1335429) (lf 112159850332176) (lf 1335429) (lf 1335429)) (node (lf 1044936279962452104) (lf 7969876222341210996748) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1728595) (lf 2023543)) (node (node (lf 9597722763) (lf 109962706092076) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 1153040265016705092) (lf 12282405043) (lf 12282405043)) (lf 761931) (lf 3293443)) (node (node (lf 12013707411) (lf 7084306415907579953182) (lf 12013707411) (lf 12013707411)) (lf 105565532897460) (lf 15638241445) (lf 3359063)) (node (node (lf 1351717) (lf 8855355985369596788782) (lf 1351717) (lf 1351717)) (lf 1646727) (lf 15906676909) (lf 11544059948))) (node (node (node (lf 9463472261) (lf 9371720687753653223440) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 140747421122580) (lf 130303739125925) (lf 130303739125925)) (lf 102762089264516544363790356) (lf 1144050111280365750)) (node (node (lf 112709673787525) (lf 139649654702126) (lf 112709673787525) (lf 112709673787525)) (lf 99517816152213) (lf 6376054815) (lf 3277077)) (node (node (lf 1237015) (lf 7822338308443889827870) (lf 1237015) (lf 1237015)) (lf 4094074925) (lf 15638257831) (lf 3539297)) (node (node (lf 30239724216359) (lf 8855355999663247949896) (lf 30239724216359) (lf 30239724216359)) (lf 15638012041) (lf 16175194347) (lf 14228414548))) (node (node (node (lf 2617368583) (lf 9371864802941729341456) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 1044925280483409956) (lf 131404458746023) (lf 131404458746023)) (lf 65426915254295) (lf 1693417238545760312)) (node (node (lf 9731956875) (lf 139650191573046) (lf 9731956875) (lf 9731956875)) (lf 65424633159703) (lf 1585320401457315920) (lf 3309863)) (node (node (lf 963857191810515078) (lf 8855256902879259574312) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819292335) (lf 132506789159081) (lf 3391859)) (node (node (lf 8486322024707295297670) (lf 972885279906660420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 59928551710789) (lf 1974385) (lf 954849988058832926))) (node (node (node (lf 9740205152082650513412) (lf 94569274638376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583834159) (lf 140748629082150) (lf 7583834159) (lf 7583834159)) (lf 5973401685) (lf 1153061708850118846)) (node (node (lf 1140973577) (lf 123158993305676) (lf 1140973577) (lf 1140973577)) (lf 9076626847213796245654) (lf 1990887) (lf 3375425)) (node (node (lf 999903581552427150) (lf 7527172396562072010796) (lf 999903581552427150) (lf 999903581552427150)) (lf 1613893) (lf 59930564993069) (lf 1335363)) (node (node (lf 3825541129) (lf 8560036922513145774088) (lf 3825541129) (lf 3825541129)) (lf 1062962225558880396) (lf 16577896691) (lf 954873083104755784))))))
set_option maxRecDepth 524288 in
private def p22562 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10dc129843307ce299451e8a6714320b2416f804716be290a5cbc05b032614f45cb8a670a6e2eee0e18bb3976609445314b9780b6064c1298a5b0a3a158453485ed14c614d45cb4bb98bbe19b42e48a630ada09442db425386f2094a5dbc05b03261abc39886df176b07140e085351766298a129c035070e10d421b825314ca0b2451e4bb388122eb61278a28967b2ec452e805b01021aac3b7870d0d5e1cc436f805b0ca2195c5348a6714ca17fc28d85fd05ae0b64224875f88ee290a2fec1930a7a071429a8a630bda19dc2b0857f873618f208cca611762297429e81990232295458b820d148607740ed805905ae0bac126808114ce1aac35886af0d52117c3b786fd0e621db43a0870d0eb21ba43608149002a004c002820d0a7a19245328a690a362e1c2b183b70bbe17b452d829714c60e142bf8533175a16ca08cc19914c204642fe8ae48c8b08bc19c44498a7a0ea432183b70bfe296c2248a648bfb29845d88a5d0a7a194432b8a6914ce299428d85ff169a141c2d8c22f0af30f5c2bd4575967a1c322b5c0470056028419c4449806a10d2129c035070e10d42198a650a36191208cc2d7176229740cc853d0ca2195c5348a6714ca0bdc17882f50a3617fc521850700b2020435586b10d521dbc37e876d0e821c343ac86c1023213bc129814908ba2ed41d480351765094e08a8117147a094c2388475095a15e419c42538bfe18f433c83d7095a112421841198ad6299c53285ff14d214f45db845d08e211d40a581490026046c08c84ad0aea298c00a85e113b213cc2fe875f0ee21ddc2da85b104a613043384bb78c7a19b433b8a630bc216c25dac53d08ba11fc1d4838717670edc52d4bb18a7a0eec1d4846f08da290c533805901021aac35886af0d521dbc37e87310eda1d043ac86df0d822ebc52781930a6e0b7c0e24baf8a7a0eec1d4846d14ce11bc5218199175e0b5c16e8ae3041a29525d7c53d07760ea42368a6708de290c22e8199175e295410681db0ace09342ef85cd14c615b429985b4975f0164325814914ca29a400a80130a3615842ef85ed14c615b429985b1175b188427943c1809e0f025cacb9514c513663b8873509b12eae0168035006228f452d844d0a3a0f061e08396975317b45344ba7849e070a5d2c4e3092d2e8e5cf84969743045c51e4b9f89c629a25cec5030bb92e6e3ac85b4973305a401744ed89e213b45cbc251038510d61bc8515086a0e1a5cac67714d12cde1dc8b369727039c5144b918bfe149c2834b8f8812298a5c6c4990736124a1e1c52708960f0a5c5ca3d171305a450c403385be2dd2017c033005e2862180c54700d20ea217fc2ff06660c02085c03f02162d625c3c51b0ac92e1602e809b002d2e0e034854308d60ea25bac19316e92e0636d8b7f8ec21ae25bec46f07512dee00c815e96f3070c5bbc70700fd2dd6298806103892dce0c9811705b207140a48b718dba1d5436343c784260f1c04a4ae380ea2b8a573c4cf0b9219f20b2c36715cd05860b2802302c12dbe187831511852db622384ac96d70a344334b6986c20d940ef4b6786be0be25b2c11d02bd2d8e27a84f70bb92d8637e874c96bf047409e4b5d82720b425adc09f01ed2d6604f80ce8c8b17fc30e46418c8213fc3224b578a92077a5aac35915d52d4e3be86fb86621c2437d4b518ef21bc63b386f0969f18a431288de969b150433b863e9697109c3054b49833608a40154b4785b607125a2c29f06712d0e0cc85450a0d1c1e38386a89683082c2a2806703b52cfe0318b2e967b1dbc35547478aaa070c383874696771db43544b39844e098a1e1c3c3166f01141cb47658a0e181425646a18d421d920d3c191034d2cd60328090966707fc4084b31904620640a1880e8c0318042564b2f844e028c07b4b2d8c36199a595c4d306d21a0a594c38b07f52c9e26586390d012c9630b86110a0d127e39d873d0e090fbe2b7809687d70fac24f83ee96470d743414b2188ce2b8436740978cce19a42ff85210a0d025604b801901290e4e02783928d37005c34d8698963f13743398b1d8ee61cca58dc3670d092c6628e8390962f0664174820d03b9143e28781a6962b0d8c33f4b13889e124a588c46d07512c3e22284ac961b028c12c80f696170a9c19c4b09853e0bea583c04f02792c16271818c960704740b14b018ede1af257fc52b00a20e5257ec17502ba009c07b4afb8bfe190a578c11f06711d263a483868d972bc43654af98b4e09a2353c6cb0d4e1ccc26e4af78332077a57ac12302b92bce07a826895e31dd43994aef826e04c40154aed81ea2bae113826895d30f441fd4ae7899e176c3414ae58332152c0ef4ae38a96077238fc7750e3d1b963b886e48e471cf43914ae18d421c82379c7230e7a1bca56fc87d15bb060c47647498e1a1dbc3a44adb844e09923adc53b0ac115a611385a1035a091a2b3c56709ea15a2351c6a30eb509b6181833704d92b660cd819d06712b5e113824895ab168c3354ad383520912568c7010dd71dc4375444188fe10842204acf8842119a566c29f1597089c19c4ac985360b8a563c51b0ac12b16293839695871b54383c76d0dad1a963528706958304740154abf8dfe2af63ba86ca95771dec368c73d0da11dce3ba877295731dcc3ba86fe89c3059c25d834702e1137e270849b09bd) (q (ReplayFast.packedGroup 6 0x29a428d85ff086e1584283820f0bde17b41eb8a4f14c615ec128822f11650ac629e83bf089214540498b8700820ac228aca4314aa299c16e820f05fe234a289c6e114c61bf429a8251173513ae020808e856328f452a8a6505aa0ac4462443794aa159429f8a4f03d622221e2c03f0222023a1e0c03f022202421c2cba914c505f629f820f078a0e1203dc03d086e045c1c381490e1601de3b686c08003297c03d80770a7a0004284817d03c2158a0bec4ed09d6139c0968a4f00b62f1c03f412d8a7a08342b58a5b0a262e5c530407794aa07fc03b8001078229740968a43177e13b429e84eb09ce11dc1d483b714b6145453285ff0c860b5c17b8a4f00b62f22096c00107822974276805900fe1aac357876f0e621af436f817d149e04b45df417d89d6139c16c81c4825b03fc51484ed01f205f452d8169147a10dc08b812c878313b429e8509077611243ab83a90aca299c521845d03c2016416e807f0d521db43608bb70292298432581170a26299451e8a5b089e0f023afc04b17891446226844f0a22296a388c2c9089e187215dc2bb06711afe1e8840a8b6f064c5a344ed96fa00ba16dc2db05b21d7c533407782062862000c00100ee13b20efc117029101de29f8199000207840ee81db06be07fc07f8a5514520b9412c8338800301dc02d805900ae040c5278a43145228640cc8757013e29742028407175e296c58887110eaa1afc0008a3d008e2b02000c009000210dc096407780ee299c07c85b7149e2de450c802f01f628a45e58a4316ee14dc0c981c303be07125bccb8f16fa01dc53385b7149e14dc0c980f9179a290c0ba8b5b049a2de23abc53d0ead2f365be8bcb8a6e064c16f8bc996ee07122dbc103143216dc5bec53d005a00d40188a5b147a14741db8395072e0fcc1d48447177516de2db8b8e8eaf0eec5be45b7820628640cc809f080a101c5d78a5b00fe1aac3ab876f0b6e29725d7c51d00960edc1cb802b085212b25c7c0ff14511d5e354876d0d821ac437e87590d561dbc3a0853d07762ebc5db8a6083bf0b5c1268afc80ef077c07f81031452286421a844914ba1d5c52780770326016c5d98bc914b6094c38987310dbe070c29a8b8e9793146402583b7178b0fdc1ca47578892297421a8103143203fc51480f902fa296c588870d0ede1aac3ab8a4300b201fa3abc2f708ee1d5a0bec17d0ad510d6081843514311e3e28e8bc483bf040c50c81df086b00c43c741df889229740ef8a4f00b6298403b843500fd1d5e0ba816080ef293c02d8077042a15ac03f875714b52eee26484ac976310ec53241df94c214ec0cc844914ba077c0ee856b05ee296c521803500b201fc3abc6ab0ede16de3868b1083bf112452e81990a7603e407f8103145228640be8a5b006a2c44389870d0e621dbc3ab86ab00fe016452182f708ee077c2048641049a298c336856d0bc216da588c03506f2040c50c8387086e1e3e0b48a3c82fb14741db817c889314ec1dd8b1082fb027c0cc804b072a0e5c01583f3085212b4264817d16b6133c0e4864080f7297c03d844909da11240f085090a7e158e2b18565076e296c2898b3d14c1144628a8a64889313ac2738bb10a1214443c78a5d0a7a11245cb8bbf14a92ee630183388893139c27584491763293c02d8bc8889314442f48b3d0d561dbc38681990a1214443c78a5d0a7a15841db8a5b0a2a29942ff85070ae215cc178844905eb11c423a84ac85e30bc417a83388f1f14f41dd8bb08a23142427584e714c214442898a6514b615ac3c78a5d1772299c5dd805b1796293a5ddc0810d5e1cc436f8bcb1776293a5e5c20d0ca229525dcc53d076e0ea4264856114c217fc23b84711486016404086b10d5e1bf439887590dbe2e4452781c505ae2ee431f4b9183322e4458cc3d709591e3e1db844b072e2c64025811987a20ff203dca5f023201ec3c7853f09d92d7e3b7874109e51e3e28c81e116bd15d60cc81dc80f713b43c7857514ce07842b58a5b14ba14f4530819903ba076c0ff82d706be295458b82e51486117c03d457583c215ac52d803514ba2f2c527805b03e229542ba8252979714f40f08199179607722b5c53d076e0e1628e856480f701641bc803500f61aac354876f0eda1c343608385070e05241f38437022a28642b58a3c97970bac5e545758aea01ea5e5c1ff14a91e3e29e8a6103c20eec1d485650ace2e1c237846d09f614745328a4314ce296c2fc805906f21e3c0ed84ec8f1f177c12685cd14c615b429985b50ea21d643b786fd0e821aec27980110f1e2e4e06c8b928007000c06c44ed83da293a08cca5f09da04625dec39b111113b629e84ed14ce2ef452a8b97149e064c02d8537179302045e3c6af0e621b7c5dd4bc194c610245144b978a322e5a5a3c537168d2ef65de8a5d09da2efe3288a668bd30204000808289db2ef452e853d0a322f04527805b01021aac35886af0ede1bf4398870d0eb21b7c5df8a5504a6296c1db85610bbe17a4531853509da09442da4bc5876e15825e0c53d03322f0452a820d17870bac0ee4bc1977a29745dfc65714d2198c5324bbd8a7a0eec5dbc51917632cf42b04b97841a2d7e2b18b3d8bde29a208cca5f14c22ec452e8119149e016c59e8a55010210d635787310dbe1aac3b7870d176e2e5c1db8a5b06f200d41c38385086a) (ReplayFast.packedGroup 6 0x45c096843b00f21aac357876f0e621a6436f81c309de14d400b8a63013210242e48403145218fc5c285050cad04b65d9800a8027000c16b800b00b6064c52f853d00020eac224846d00de190c3208a2909f215842e4801314c6093c29a81c2800b01cc3ab400394be000c28e8a5b006a002c02d8193000a01bc51480ff049e0704008c6d70eda1aa403c40058002297c001851d14b60ebc52e800b00b6064c224812c8007002c02d819314be14f400083ab0006299c29b81c50dae1db4354801114ba00145218073075213b42648473088f01e421dc0ff078f1d3c514400580020ebc52d800b0326016c29b81c50dba1d5436386d70eda1aa41d5845f0292001408b8079147a03fc081804f145228641cb839507e6111c1c2c40709590046005819300b6000c5338537038a1b5c3b686a914be2eac008800b0326016c001812d94ce14dc0e28a5f0eae290c29e800107560ea422e8bab0dba1d5436386d70eda1aa4005805b00f2052408181171715000e00083ab14be14f4005805b032605f4521838514ba0ebc52d812d00de28a412781c10dae1b6c36e876d0ec21d5435486b90d8e000a096c0010756297c29e817d1486002c0c9812d0d8e1d5436e8bb4870b002c02d819314be1124009806f175a07020bec07308ee0ea2001c001075e296c005805b025a01bc51480ff049e000c03c412d94be14f400083ab07521174264847102920ac45d040138dae1db4354800b00b6297c2248bab002301bc51480ff00f1002e527801313e6095c52f853d00020eac1068b8714ca01d40cc81dd05d6299c2fc81db049a05f42b38565025a296c2ef85cd0a320de45318a610a6615b42da87510eb21dbc37e87410d7613cc00580110c9229741e380f91725004e03a8a5f0a7a095c58b8a4300b200041d5820d170e29940cc81dd05d6299c2fc82d703b609341d4845d0ad6159c2b2812d14b6177c2e6851906f2298c53085330ada16d43a887530ede1d843a086c50025095e2738a5d14aa095c21d42db84a22f02007c0610326093c0e086db0dba1d843aa86b90d8e0524383800f01b1095e2738a5d14aa2efc52f851b0bfe29a41c28a4f14be14f400083ab04ae01a41d48477148601842b285610bbe078452a82db0bfa17b4364851289cf297c12b80690892299c52a8713070a293c52f825700d21d5c52180610892299c29e800107560ea422e8a550a362e1c2b081e10ca216dc51e86d70ac61db407c86e709ce043c5d642b1809e160c1ca425794aa27cc52f864b00e601bc5a3851b14ca2cf40008a5f0a3a296c1d78a5d0a32298427c8a5514860e1452782d9145207c402d853d08da18f43368b95032614d412b856d038a0ac42dd4b47870a297c29e800107562d1a325c38514aa27cc52f800116e629943258a67089229741d78a5b042a15aa5b9c0010756297c29e83850a362d1e10a8564963f12e458f4657975e28621c2c0010756297c29e807514aa0e1410785650a3629945a3865714b92d1e52f8001075614f42b2851b14ca29542248b3d8c96299a1c2ca5513e60e144f98a5d177e297452f8001075e296c1d5853d00ea0ea42648471172210ea588c57109590e1652f807514aa112453383850a361c4a1c2c0010756297c29e856114aa07fc03a8757148601642248a6705ba13b41d4845d162228a407f80790d521db435a86c10292003c06c825507092c4600083ab14be14f403a83a908d213243a7c40509591c4e3258a648d9317b42f786c88b070f44256403d80020eac52f85670bbe1594284851914c208e41f3803d0e261cc43a785830ada0e121c4c04101250ac637086fd0eb100f628e8a5b0a120ac401e8388958305d40af4253849e070c36d87610d721c1c06c809b04a51e3e01f8a188e1f043c2b14111947a158c07c81108e0f03f412944e78bbe00041d58a5f167a0a5c530823904a70f0450c408183b601560738094802713cc00981488003297c000870f00de28a403489f300e6290c03a8a4f00aa020452e81ed01fe1c1c2f482df0d561abc533876f0e621c3436f86bd09ce14d41298a6314b62ea438540818776064c29e81ed01fe093c04086af0e621b7c35e81c10a6e14d416b8a6714c611b432086430b9213e42b0470f80ea01bc514806913e601cc02a8a4f14aa07c452182d90e0d1c2e29e878e8e0f064c07f824f0bd21c1c0e046c994c615b453046bd832607b45d346b3898a139228ac5ff0c790ac628e851b1762296a056c6fd0d91000652f800113e602b407c83bf0562084c04a42b18a7a0efc1d48a550562295429e83bf0752117407c8a430d66297428a81e1041e293c04887b905b60184022804114b628f403d84e716e514562b2851b0a291ace52a853d077e0ea422e844914ce158c51e80950ca307841078a4f00c214dc5b945638082024228aca550877195c53240ad800227cc0568a5e886f06645714111832604440878a191452026c127805f038e2e0406c40ad8a7a0efc1d480ad0eae11dc52e8a67086e29541098b870c92299221bc53d077e0ea405682b188ee299c3ab865114b902b629e83bf0562084c5c3856b0ace15945328a5b0bbe142428c837914c2024c0168041007e28f450c843b07ce0e1c389870f0e621d843a786b30472160c056856d01362f02158c53d077e29541588a5d0f6e195c3288a6514ce))) (q (ReplayFast.packedGroup 6 0x7cc2a6821711090bae0af803114b90b6e22e845f0602299a0afc0030002057c12f8a670a5e0b6c3238a6914ca0e1453182eb149e01fe0f7807e870b0ef4034854317060ea4234840309590bae1de820b09c60dd424c861b06490b6e52a800100060a5e21d825f877a11b418042398a461d7a01bc037170907761af8acc8383000c1058067033200042f18a631682151412d825f013207720afc0030002142c2868a650786296a02bc0670416015a096c36503190266172833881070dd40c6400b8a82002a03fc19304a2178c3a340578332015a03cc73500b71dc438e40118c0212b40928430801719dc31e400393e6000c008800b0002080c1d98bbc801704b44f98003002200042a682190016290c23b805983820002005c0010766080c02c800b0002070403a800104060ecc35886fd00b62b9412687590e9a152c000865314ca29a42ff8b4d0c7e298c336852d0bc616cc274855480b7000417581c0806302640004011800227cc00183b3040604b4018805b0022290c0398033149e01e436b876d0d5201fc51e8b0305da0702019c199088d004602d80010766080c0198a4f00f21b5c3b6801080f3000429881930406070c22182da8067066457182eb14ce117c4474031825a00044f980030766080c2a6821900ea00cc52182e900f21bf43588b03147a00c40af808280ff00c403f407980f20002019c07500020ecc14b8a3d047200ca14bc05900020ecc101803100fe08e635886fd00f301e40e0c64d14cd01e63ac8078825b000400180998cb2295201ac0ed005500ce0008203025a17a2001ca5d13e6000400183ab0762296c019846d14ce00043238a6914ca138c22584988067297400183ab1745000e52e800313e6000410181c1147a00c401a8a5500b608e422e846d08de299c521811700fe1abc35480990e621db43f386df0d8200cc0a48a4f05ae2b8a11cc9f314ba000c0e08a3d006a2954018823880b7016c2248199149d057e03980ff145205d40af812504af10141c2409981321ac211cca5d000627cc00082030f362224224807f04721ac453380998dfa1d3404c42398002080c03f85470726293c0cc82eb15c500d60188a5d0002080c32a864f14ca299c2ff846d0a8e190c01a8a4305ee293c02d807f0a8e0e4c527809d83320bdc5714035800210ec01880010406016403f86a90eda1b0435a86b10dfa1d34355876f0e1a045c52e89d913ae187c2a3839307e6293c514819915c600d403a81db01fe0b5c1da824d0292051452d84bf06f214341c380d9084210e404e81c588c6129439087670e55070652e8003086a29540e0846d14ce00043238a6514d20b241ba83248383297421a8a5513e6000410181c1148601cc08e816305ae0ba41768a4f14ce064c298805b038a1b8437e874d0132095c24a40998002080c04c41c1800201640e08a4f047213fc27a85470e2200f453342398002080c5cc839300fa03fc514806f07e608e414b83b514b50e4e000853104061ac435786fd0e621d3436f83f30725112602d8059149e290c223c2e915c5110e29886bc886b2974000843508da10ee3278a66886b2974000865514ca29a422784e309250fce037800107520ed42048a5b14c6143429685e30aa90e4e35e8a2881b7136438e40578a922f0a01ac1990002153432a864f14ca299c53485ff0a9218f433c867714c6178c4b485f10d1a1484248850708862c42001c0010a9a087c10c89f30406000c521807105d2152c2378ae50752058412680f507560ed40b68a2914b6015c07f803501b601f459d86b48563090419c4297806a0004101874b0e621abc096807c838301d42a58239075607045338297173e2e3214bc00104af113c01e41c18332000410182eb0c822d5c2ed816514c6138c29685e30382124a11cc00104060ea4264846d08d2299c256852f0806298c2f18a6909c6126422681c10762296a0e0c001086611342888a5b0aaa0de401a8748825b040c5c4400393e60164000854d043e08641018003075601d41da8a5b006a01fc35886fd0e9a1d6404c8a6708da01e204cc001076a296c28683ab0a5e155432385e514d229943318a6080f3066400082eb16ae190412685db0cda298c29685e30b7100be3588b610aa9000e4f980010a9a087c10c800305ae01d42a58ae507521324236846914ce004c01783b114b601e4000864714ca149c25683d1072101e6000844b007b191c532402f8c4e23e2009c5db16350046354800b80fe10d42f4400380b200041018003147a00c408b80750a960ea4264845d08d2052436387550d5a111a001c0750a9600041d484c908da11a453380030762296c22685830725000e00088d30636072432388e111662994534827f089e23dc3488498800300041d58257000627cc0348a5f04260e2451e856b14b60de429e803d0f1e024a001c00b03da002c02d819314be14f400083ab0006290c039817d075213b453384c908e614dc096843b0022070a001c00305ae002c02d8a5f0a7a00041d582df14ce004c52e83af14b6147438585df013200640378397072a28a407f824f005e0bd43218afb0c82181422b84cf056100be1f983f1143200bc530807904721abc14b87310dd1026652f80010006002c16f8a67002629741d78a5b0e16147416b805b032614f41d583a909da132423882b1147a) (q (ReplayFast.packedGroup 6 0x19623a0c7410e8620e413a884e8e8709c413f883c8e8320dc423828b10851c36026870c8e7b15bc5a1444b88960b4a39dc4bb0e211cc629f807a8b270d1c1b745878b0e164c283472f83360664131472d82a2055c015470d85961c32395c22d04d11ca62c885850a0d1c9e30986190a0d1c8e25c864d163a136a390c4ff09ea1872326c34f0c991c761e8871507f11c660b583c308011c5629383c3072e1c4e064816a895312ac25484788e2305cc365c6cb09b51c3e25c84bb12791c36294805684d7176c133c26b066a099a385c0e70b9a09a2384c1c905fd1c1e30084308dfb1a3437bc5cb0ded1be600182648cf30c4433c423b8c4a08ea37bc3670d051bd621681268de70d5426082aa8ddb0f6405345f98a4217e42d246e9823e04f2373c4ff17391b8e330862705362d4c16d46e18396074c19046df81a22be236ec4af090a135a36dc5290a4a19aa326c4b90c991b662e680e70815119e094843e8477108423f8466815302a4132826b0442042c11d819f04311b5e1ec80df014d1b4e331824a83b7074c5b341118222076a2c4c5950b12141a34ec4bd0d391b3e1a482da8d93094c3b446c3817a1b0a363c22701ce176c1b382688d8b16b415546c3816200aa360c1a904291af614f82d08d77148c1cb46b9839e0be235ac1bd05c11ac637886ce8d5f150404b46ad8ee60aaa355c429024d1aa6352876a8d3f1a44338469d8c4a0b6a34ccb5105c119e6307865a8ceb0e8c283467380da00aa338c5990cd119be24084de8cb30d5416d8abb02e5195e300861c8cab0cdc1234653866a091a328c9a10702266a0ddc1bb0ef5193e1ac82688c5b18b416d464d8c4e0b6a325c7230ef50e4e229804f0725192609f861f05f9191e0e482628c0b2d1430e45fd8aee0ce22fcc5030c3917a602480448b771bcc23343b7876e0e5a2dcc20900a916de301803c8b67013429482cb00a914ae2958051073115fe5c683c88aef15dc03f407d8a0613dc30e4033840a00ca017c02f00f911ae235846909590f0e02783c28adb0b1402a456387a615ea2aac29f05f9154e2a5807a8a6f14a402a452f884a2eea1dfc3bf012114b601f8090884714e4211451784e2204a28ac52b0089144e26486be811f010c04745118dde0b8a287c54515ed142e015814f01ed12461208573092113ce1ab837689e3136c0dc873489df05a416a44ed854e2d2a274c22f0a0d129e25384ab0815139e04984d888a311441cc44d989a205fa252c5770923028403f44758902243a236c3d107f1113e032808e889b1204411444987a22ca2223c133024d110e2ff800a887713441b0817e802f005c06c4387849e0e1a21cc2a1024d10d658086c2884717b42b043f38a76145200bcb7f002d0f1e29181188787114456243b989a605fa1d9c3d5014d09b61af826c875b120447941c380be093c29881c2872b14642b043938a460e521c4c0af00550e1e06c8b8103850e162a583a8866314f41d4430180d62bf2176c36d16dd071e0c8850e82e7059c0b9417182ce05c20b7c16702dd064e0c981c68387064c0e142eb8cc219d216dc6610ce10b66330866e8557198433942978e121bd212fc7090da506ee39e81ba84a71cf439d42318dfa1aea088c7310221077e3ae81de83731dc40dc415f8ee2057a112c7710e2907063ba81c083e71dd4376414d8ede05320efc7450a2d076e3a184f283b31cbc25241c18e4e12920ddc72d094906e639484a4836f1c64211417d8df20cc20afc6f7066105363718224802f1a7400b41118d3e005a049c19916d102060368b0c80ff066c118407b8332076a02cc19903b1015e0cb81ba80ab065c0dc4045832e06da01ec19d0555004e2678012806f151c0be403186c62c9a007c07515c9000e19b833505f500060078003000229742378ba28007000c1de8a5d0003003c00086590c9a194c52a8a6714ca11dc2a382ed15f5003e0078a5500060004018829714b900c6018800f8006003c03381991486000402b820b14ce14bc01b8a5d007a057c2a583bd03b60e240498095049a015451e802d008a00fc07c8a290382045c52d8a1901360de406c86b70d761dbc37e86990eb22e1427885b514c6154c2e687e8807b000c01b8a5d001e082c033819914860174514854b077a020201bc00f0006015c02c400f9486293c0f9803714ba018400085310006003c1d583b914b6143403f8a630a8619343298a6714ca29a42ff86770afd003e001800f05be299c180847508e20f1c00081ef0006018403485310326094a007c061006e297416d800300d2000401e81e116ea1b743aa86c703be052451e8115008202440078a290812037c0738a63005609443d2403d85b6000c03480010712024c51e804514b60de428683ad00f500de001806100d200041de825f14ce0b7c0f78b750dc21b7437e87550eb21b1c16c8a69006e28a401e870f147900f60018117029a05b40878375160900de001800104be299c29882df00d20ef40f78b75007a1b643b786990222000c1de80690326045c1e08037143100f6001800106f2296c1e1803c85b30004001825f14ce0ef4034853108ba0ea42a18a630bc6094431285b883e7000c5218a4f00c2000417583ab03e629741d68a5b008a0b6216dc2db00050b66000800300d2153410b809283e7290c001825f05fe293c52a82d90002) (ReplayFast.packedGroup 6 0x296c3318a63025a0ac2531c23f03522bec1138245036a03e40c6836515b2298a5bec53917c52bee5de8b7c937b18a4210884f897e213a4b1c5cf17f5256e57d8963052626f211fc23f16fa256c5d78afa979f0d9c34b42c180c6019c131423f92b606d407c8bf7031a2b2c56c823f05860b040b58a6394c616341138c01170e03a45e7872703ae098a5fbc95b036a2fda531c4ef14c62fb619b82c1048d13be12582cb02d508fe335823f066e13bc5f682d489df0afc277423f867208fc16746af8f1e1abc5954b7d836a23a24cacb7d11d1256e0da895b12c609e44ca4c05859613be121816a836b06d418e81a9180a0d64113837715a6091c33184ee980f09a439e8262980b06d418e81a90ca6300e4898bf9850222ea329c6930b32194c1bb41b5836a2fe41ba835905612fe64488bff17f10ac6333866905920af4158816a97ff1a4c33841b5836a22425f7c2e313ab04fc3a941b597fe0d641bb86930d16275456582a3033a2e1c1138c0117de06d4123859f0e7906d615181b505821cf43354c0183662f0a4eac22704c603d44ea4bef806a2d524eacbef15760a4c4ea4bff91222ffc1bb869317f12ffe1b986690b322fe25fec4cf0d061a042e7863697f717543934b9b8c3e04fc5cd4bf984f20a4c4d34bf786ca2f225fac0b5014d29d60ff820303da29d25f9c62715292fc63128658942716242bcc5790a0d07e650981f913ed2fbe149894897db05a41224abb86aa2aea5f5c29f05f12fa6597833897cf2dcc26c4be58502244a5f1c53b0d092f865978b5b04912f7e5e6887897bb006c07b4bdb886212b25ccc4bf06aa18b40a18b9894a70d445e64a0186a61a720fdca79140207ec5294bd9836604d41664bcf818e2f3a5ebc03f04892aee113826315b603442d38abb0e892f56032844f17a700740b14bd183aa09925e7c169016a2d34166450f80ce143a5e6c5ad164e2aee55d86f28d73055435c4bcb897a1b125e4c0f903192f1e1138af2978b0d945654a5d8b2a2972579c36515e52f0e06382449783056417e4bbf866e0b325dec27d11752ec626483630c722ec25dbcb490dd92ed619b82d2976718e43424bb18b921a125d7c2270b3219ac163824694c7298c19c4af38b9a2bca5d6c1a904950e9e1d3802a938f105c4e34bab8cd616c43934ba987ae173c2bd4ba7835e0b325d1c3670bae09942a48b029743198c16a4b8b8b922e2a5cfc5970cd12b96572877c973b10441c083ea813f0ccc19b809e97370b6c5cccabb02e1192616d864902e12e5e26885cd172d0ffe25583fe972f03d435f4b95833a2d325c9c5cb16551b7e37986df0e892bb62ed8aec97230ccc1664b8f84560ce2593c4c1164d0b7616e8ae496eb2dd44d34b8b899e1a0a5b9c0f116e525a635f83d101e225a25c4c35102e500d60798034970f0a8456540e981de03a25c2c1350e252b8e069835115c5298e11e8a62970704bc09a802a97030c2c46d4b7f871610025bec31511212de62b7824696ef0cdc15f824496eb034c4a44b7381d600aa5b7c27d052a269a5b6c29512252da6267868096cf0cdc2744b618396022410d4b57866e0b3a074c0e900552d4e151860a96a30b3c168804d00892bb61b38aec969b0a840154b4795962b64151850695f31d1c16946378c6e2be25a0c1cb01de099a59ec3d307aa01fa274cad909d20ce259dc06d0ae92ca61518338964f034c0b944f989f213d43214b2185460b4a58fc04b07312c5e013816292b70a3c13e895a9623028c03f4b0d852a0a244c34b05848e0ae419c4b0389a60da43424b01827205aa57ec5d70a0d2bee147829512e12be6318850695cb1a941b74ae3897e05ca567c0cd02312b360668248958b0d8419c4ac3845615ea560c143097e05c255fc13914d303340b54a67845a191a532c1b10a0d298e0b482cc94c316fc2e2850694bf13242054a5d836a296e11382468b8317042e3850694ab198458f47158a4e1c52362c3530d890f1e1e883c68fcf12dc3f343ad80d62b020dbc487075906561be81b6829b06540a642db89820b6a316c34f0c5925d60328b648b73147c2dc41c383de070a3a9c4d112e91456161875288a3149c228405180a214521c2c0750709293e335859d0b1612b4215850694870d5455e877309820b6c0b8861f027e11e251ec3670bae28a60e68ada943312c420984dc93e72bfc11c824480ab1d1c292805513b304dc0b549d784aa1bca16dc35505b526860e48b668c5b12f4316499b898e0d8c34047158e2a0e4216ec4c1157a1dcc0b882dd05b525d61b280f502fd25a6256854708e20ea249ec4b909b50f1e1e383fa813f0a8404f443b82b210ea427cb2102e1211e25d866109ba2c7c39985a7157a2d540688172907b0f442d183fc906f136c3f4cb1d05b51f9e23e8ace8c8f0d7c323478f89a60da43404775893e13723b8c5c916551dbe19b86738352091a04fc26504d2027c33946558caa0b3a3afc75f08151db60278b6d0d751dae2d186688ecf13540c647618d4e05ca3afc06f16b51d761b385cb0cfd1d5e0978b4887730da41dc47558a421cf23a9c11f0b6d114602784508ea30f44297474f80ca2c0a3a6c06901211d2e0e58262838f2b0c0e34749832e012401547478092149412180448e8b13040b94743957e0dba2a9c0750aa50e1e16f897480bf017c1c346598982)))) (q (q (ReplayFast.packedGroup 6 0x20ce1388277106520e613c826f107126be44e88b104e6206a36fc773157a089c1af86de93570f4406283fc9353061c41243038aa60c0a4d3cb250ccd26260ea85d904cd261e03d82fe815302a40b28c0292fb0fe45ac495b80c62f7404845fd8a4a015a013c027054a17f2358c1ab17851abe1b48ad90d5d0b96013802301ed00f6303803c83270d3435840a9815224520a2c14516e2064a054c0a905ca256a2bbc0c713b10b962bb80a9025a060c4be822706b20ce41bb832105ca2aec43c497d8306244c45d835317bd252e0b585b304890ace37582b28aef02a42bb494986be2b0236ac3f708b5002600486d4856b0cec15a492f809a0912493c4c914851bbe07c836d031902a65b680a88dcb05643a9417d899a30245f340a982fa23a409688cb18ce060c5cf86670cd214842be8599124e25c4182835915b21614306887902ce261c46d829b122a229c3308627067e1bbc37286eb02be0ad41108129067205ac30185070b82155c0e680a88ddf13043bb86cd0dde0bac3a28c4105c1249e09688cb124e24bc4be829b0cc2059c4a589491176229c11186cc92fb262413989a8925f306c4be4927925e09cc4934987869a0d544d8422384460cfc0af494992962c9c45d417d98262f24334866702fa1634601852106b2089c56c83390c06141c0e68c1715b505f6633817d06b2245409688cb10f2236c453823f867e1ad20becc67122a2fe409689ab135e0a6c330812d130e269c5ba89ab12920cfc111823f0e8a059c0be426d81a209b25cdc35f03920d5426089a117360bea5efc91517be22ea642c1ab1909323e293861c991b0d8c2678c870b9e1a12645c62908fe196a644c58d0b3e18da643c4cf0a0e18dc2ea8684990b032c12246098c1210b401e4c83860e28ba640c2a705f531fe0e4835f157531f60e4835f15b530c61a48c30885f10bc3054c7b98ee041c08489ec98f328dc07f8a0c98ef288c0818a0c98eb0aa419c469986121a6416d4c7387da10ac1e584ac82972af43b986de828f169c16c4077867631b2004c077029600240a34c71832e066410b4c6f8356032c1254c6d869231ae188836e8dc71bfc3b9869c8d6b189c35a426d827e187c2d3826c8d6b0d3c184829b02ce130416d86590dc61de406882210de21ad41314c698b4e09925d9c3631765319e1ab831b06ed31962cb81188ee31a1c3b84c638d160dda4c8c5ff0e4218fa4a5c94b13220d3c4d44c5b839209b262cc1c90c8e099c12dc33704b51be61af81c906363164368877b05b61bcc30f85a70df1316618d835509821d140b880d1027e30ce32383371341308e21484270079028e12e80a2983709cc4c84bd38c3e1ad2586c2a506712b0655e87730c920cdc36f4a2f86860dba36fc3550dbd286e1a68ac08d63050c25f82e30d6205c24b8c35906ed14de1248247009214da023c049008e0b322b8c687172503ee50d8a0301f628ba096c12d12e215c45864afd8ba22bf2531cc5b17a6033a2b8cc230ae2298c07c8971031a0d9456c812d18b22d1c33585910b0a17ac5a08c1b18c605ac09a812f1865318e0b48c6298370d9419b8c1a98c70ce4169822d035e033a62cc97114c6308c07c818d0c2618646314c2f82d22be22b8c12d14c625c407c818d184630bc1b28ad90cce19a459686130c3203d42688c1718b216942b8840a985f199c30c86130cd203e45cf836515b21ca42e081cd0aae30bc133816b02162d640d7821898c70d945798c3d039a2d9a61ccb510cd525c661c897098c3010410a4c5f851a229a3a3c1690e8e0b5262ec16917ed316e0108019019d2a563208a9498b31d4c26883d1095a11cc0084c578d16059262ac66b0c32184c60b8265039a2eaa629c4c106aa05c2628c61b0cd51d161aa87449873298c1ac869318720dda627cc1f00860b325c0cb8111d1313626980f518970f442ed840a989308b405b83b2988f033c0b54c458a3e146c16a4c3d81ea30f2621c0f50b9a30ea620c1bd187f169c0688266987b17341334c3b886e099a61cc31d184530de2458425186b0e2c22a4c33805608b419c41db82aa076a586cb0d11d130c657282aa985f30ac09a812f01d21cac13381d70055096e33b825a985b08b43764c2b833606641324c2983a6076c0358266984f0f5c2974c25960204e45fb4c23825a229c610c2851121307e1668be3008930762ab85f098372ca413281cd0a0d30660e6826684b7096c17d4c178ba617642834a3d82aa053c0154971947a0a344894953808e012416a45778aee254c14689708aef0a1414989868aeb09a413185450ae9028e0518576982b0da4269868508ee0ee2357c6690d5e15bc5954c13830623a24b4cb0309a625a2608c55f0be9303e2ac8216981b109422c8457091608e2605c64b08c5302621684ac974f04d45d34b5d8c362d725fdc197033a0b3a33ac40b07ae19d25fbcbe30bd20b32324c4c106aa2af43b9864897c70b3429482d0978305e4008407380e6058a35cc3610d712b1614f8ac494cb04e45ae82d5054629920bec6d102f92d46167852516a12cf659e8338975f034c32c4b478b2e19aa57dc29f1781298e09688bb04e6229a51ec12d114d252e1a58353136108fe1a88353129506d61ae868f171504b60da823f025a199c335859f0b32163457d869706ce28f45a3412d847e06a40da80f915f6) (q (ReplayFast.packedGroup 6 0x24da41cc4b9097612dc4a3472f98a22e32069c0d3178519d60698b888aff03fc07e810113d115e61b583388a57042408389e689cf132433a446f8b221614331874717f62d4c10e854b0a0d0e160ce8384880f121c47c40338d2600ca1c9c3f7123d0e1619b82a30af100ce0198766806f12c4257896a806700dc019817b8bd617142df80eb13fd024e283822b142501be41c8a30806f00cc268806f08160f5c2cc866b0b3217c4075853d0e4d00ce01b80330bd63142019c06f070a05ec26a803306b613642378496806701bc1c2817b006e135462885ef0066314424b846f07460e9426c8093043a2132019c4d108160f6462885850c3600ca1c2c06f09a200dc0bd8c510c36165c2f5840b09560e4c0d7417b806e01bc0bd41af8956115a0bdc4d118a2186c2f5840b095604e422b83b508b100de0c184d500de05ec29585eb09a2102c2558663035e06642a5807509ce1ca401b8b52835f06bc0bd85eb0bde087420341af80de13441ba817b0bd61354295840b07b20f5c2f786630067134435f81af15e6099c3a983650e5e0cdc019807517060b4a0d7c38500fe2b141918219058a06bc623452b8bd6134435f85ef073a15fc33189f50a56007c0278b210e5120ce42a877a8fd31fa426e46ad8d5a1cca1c2c00f08760e12203c06f10662bcc133875306ca1cbc19b822d00e22e0c62e816a82f7101c0bd893511a625fe2e285bf13fd234e203817b126a1344037840b0be20f5c29e89fe82f7060c0bd84d100de102c2f883d7030614f4335872703362d2a42fc4b110b712bc47d4407830619ac16386130c32101c2f685c50b7e1c9c5a1819b04322b14191440780de134433582c902d617c435f840b07ae0f6429e8a05019d03ae0cb80ea82f71734419406f881201ba041c34914a901be0378331010601bc0bd85f11602186c2cb84068543003c10e4133803a0a840998c1e909b186c3a38b0082f701bc2f78c50810713540bd80828d57121c40e44558852111a105c2a308a905ee037817b04150cc62cc8c5082f705ec09c857715b21aaa105c06f02f603d45ef820b160204e4628861b15b23034394839d1749082e580813918a2186c4fe804b08b501be349806e82fb14f42b2406f89aa01bc0c640eb8336091a037c0f101d61354105817d0b3205ec0ba8ad90cd60cc45c18bed018e2dcc093842d00dd1da625884af136d1d8e25884af13391c1e42f840d10b1101e4a98b5887530ec44694387896212bc42d4331831a03ac181cb8302d508de11b8a09020628820bec20b066205f4181893509aa1a4c0c680f501d603c45c1816b16b206bc5d3821f042a0a7c2ab8af686632e141e883310b2e17c2181c4d50d261c1a11bc109020e27aa0bec303063a1354343818d02f62b6407a8bdf02ea0c64182820b0932101403783a308e2003c0be8729035e2e142f8866b0a9a183411b89b5164e210a11bc3a9154e00045528a7b1546292411b8251070d0ea61d484070972197c3b187690ee6094c32684db096221321d4c4151332106c139897e86070dd418143318bde0fe428e839686070cc419184d5053e06340ba80f502f611c41814331841601be037833104ae17c41d48121003a27f2428c5990be115ae5228a8d05be29ca203c83f109209c4428420b89aa15ac2af85f1080a101c1cd820b13ea15fa105c1af043e0864105804f0cc629441694ac389621c8a53ac4d10319281600f89ff8e4e19aa41bc4b9106d27e653a89ff03de08044fc49ff94ea27fc0f58a0494a30a841518bda93fb16642cb8b5902d515ae26a8b8d0ad50b3e5ca82d1059e065c5c1456b963e15ac2f883c913eb148c2cb83988e0f063407a88328ad72c7c1cd839d080e10142f7856b0e0d25f64be89fd03c627d24bec1f703da2942383c7070cd600a4097816b0e4e2b0c4be4b1f89aa2e3458f4b4b95e620ca58fcb85026a2c7c2f883c9123e05aa58fc405080e0e6c00e85ef0e0f12b4383866a95030d541a688de94d704fc4a7444b827606bc2258a6a8437065c0cc821a926b065c49a416f89761a9c0b74a6b827606bc0294a0f8e761c441a888b0937702fc01544478542111a365c4bb0d9605ba22ac6151695014602884550596114a4bbc01b003203da3ffc487090a1ffa49ac19904290e462918390923f148c58f491d926a0c54185891c9233246448f463186c618c4640491b8e76246a4a7c4bb0d9605c20fec481090a24120fac4b709b507a64a781f503d207f44fe41f593ea07d4528494f94d6283c0f38a809113121c444420b8416124c1e444ff890212144dd43a9875213fc218447188e2095a41ac06b00da2faa419c8331069218656c8b4d0671215612984dc9087210c1cd8485090e2152421c481090a218241cc0ff0202282241ac843107220d44a7484392ee255c1428842950709541278a829257166c5674923890a21d248dc91b123f247c495826f12452fe625d83470ec12f7e2818b1116510b861a182e097bb1d0c0b94bc386a21cea49ac91f061a24d24ccc41b082a26624dac487090a26d241ac26f04e620d25bac0c103192dc624288e492431204452491b8e222466490891b04e22462490c27705062482388c4bb068e1c42355c17516e60a843554833964e20cc40a4b6d86162062593c27d162f0a2444b49d98836105447749b1896e118a010c021162d) (ReplayFast.packedGroup 6 0x2b64282835d06ae140431f86cd06b206641df81e30f0e06fc3f141e38332065c3f28627061a29dc0f18a568f0f09bc13981870f0d0efe49a835b143e007c0128187077d1b3656c83570f5d0d6e56c835b0f2e1b3456c835d0f9d1b3656c8a2d15b20d5c36687af06821ea4330816714551b362608ad9068206643bb86cd02e603441a082ab06e60942516c3590f49094612a8251145928ae14d82230f3d289624786b2943f0c746384a1586b62b623f9c289052a1fca509cb3505fd283e34b8668941b18e40094a098b0a19a2502c637162919f631a867c93df0d7c113826906720a9415383e3016a031c015457f8b961a12295c1c91611090e2bf852b13de040c50a41dd83ba28141ac83771412090c5d04a0986b22b2c5f6866a83bb07741ac8acb044e2b4c12281b314122e5407685749413089c122835915ae14945948ad9182e2d540368852940b089c1ac816916ee0ce24fec269185603a24fcc143061218a41a68ac8937b11fc4de47438e8605c24fbc5a3159904ce117813293eb05b45e449eb87de1a024f4c4b712d1279e216815108f126fe31a862f0a0d26ee25d8674888b02fc2688583084e0f4420589bb0a3a11143354713826e1c4a4ddc3d1081614741fc49b78b462b3a1f1c22707c526d61138aeb07c7098c56b83e3048916d611380b501da1bb2118c2310b6926761e08a0c8cfb132c33e4683898e1a041f78682933317542e7850687df15041f786688a3b15bc28e4969895e136a441c4cf07ae173c205404b80960e4c1cc85270cd51cf62e4896887e30f0c1f8866a871302cc4dd40bb81760e2227fc8870622220a1f3c393191e19aa1f2c4ff11d10f8e292873c803b00745bd43e187c60f9451083e1143d0f961f283e7152d0f8e5518a2507c62a724bfc347129d25f619d817a92d70c144a449378c4a1b3a48fc6a506be164c1828ac092371c4412a817c8fff0d5c3ff4919862e2c22362c4b90d89234e20e81fb86a607ea42ec35d18c5214e1ac8ada90a303041224847897215e2419c56d0c99200e3458b228fff0c5c2aa43c98c4a0f223f5c375043d1b763268b1d0db91fa609e816a8ec70d3c52a4759818a2ba21efc35502f90ede1ef84f0857b0edc20982bc893f127c1b747478d0e2e2a398cb9106ed1cbe1c387228883183c22046658b321992371c0c316011ab62cc8a5a8cff1a4c596463d818605aa2e2c3490b8913ce18b84f28b8b0cec3718c6c8b7f1a5c054419385360c243148192837f189c18681bf14ed0b4614f831705a116c61a9817c8af70d2441b4579882a13722b6cb1d09ad15961ac8b3884631d6411880d889cb130c272456386c6316203cc079087d0b9e1a4836e81330b9c04c454b8ade15cc13444fd89ea13f42d2451d8a86141a285c04d0ad911be29e821c88971214257893c83f716b452a41f1861628ba0f2c1fb03e207944fb440181861002082c1051515111e57286ce886312e441986ce879312ec26e8b1d05b50ede1db8857081a21721dbc41b082a26fa1b5c9091226120c47b42c789721fa215ec419083a214a15cc33506ed027e1518c17013d08263498b9e83d30d9c33f417b89be127c636413b963a137a099c58b0ac502fe2ce86170cd502be1aa869c80eb0cec6354047896e120426d403386a620da002c51d0066001434384d5008e17bc2f6866b18a20b241638181017e05ac060810d0e5e01d42af8319041a099c1b583b703fa04ea03ac53d0cd6146c6288565073e0e6c0fe807504ce25f448c80370412283a03ac19917561cc2023c51d09aa1a1c019800500ea169c2e685c50b7e17ac502866b18a20b2430c82c7057a06040b580c1018612941cc8339171a0f241a0836b06320b9c05787ff008e07a40be87ea815f17ac4bf40758a3a1a1c01980050be21664331813302f602bc05d810d02d2060415c82d3043201d45ca42b98632081415c8267092215e2217c45908ae0ed411c438581da30b2154c2a9085d0b162e985b085770d54423421b80d6142a0bdc5f106460a7c617413389aa147434380330be2198c2c28597000a044c580816b01a2039407380e301be2c441628135057627d41a0836b171a0f2418c817b0ffe04ca0bdc13517062e541694005800a05ec01980050182086c2f784ef0cd5086e428800484132a0c4404005800a17ac2f685c50b7e27fc0cc893513f21e6a0bec4b90d5a136a002c03302fa314405f800482fb198c5fd817d01c6037c086830282fb198c5fd85ef094e044c0b4846f05a2151c1518728800b00cc2f8866b18a214f428d8613000a038c06f810d04ae05ac0908b83086224d41cd8564800b00cc33585f10a3614f41c2861318a20014343811302d22fdc16689350abe08243938bab07ae15ec52f8335036e18f4584813b82761d8c0db88af0e4622fa09dca831456094451c4005800a086c26a8405171a198c12b852f17f6109c24b839d0e5104ce48d8047896212bc4014005806617c410d80df01c613540998557126a157c2ad8499092e10941c28005088e00ac023844a826700cc2f8821b01be038c26a83bb171a05f409984fb188a04ec015421b89aa086c2f7872e843717c426a8b8d0e8e086c10e854b0b0a198c5324747806617c408986630e8d14760c38032876f297c1d183d715b227fa05fc3d10b2e0fe408c80bf0be214741db48558c9a))) (q (ReplayFast.packedGroup 6 0x16c21f843d025218340b5866b0726277c4ee81c0838b071419687c2800f001c34441c58cc20df41bd84bd0c4a071200ac3a50121001e00387bd002a118c49582890f41003622f82da800f12fc3e681e3000e00343e8412b868a0d1c3ea400d801a0054346826f0cd21844341854715cd0036006825f0929005625f87cc801b12fc3e684c3000e1f4434686f70d3e1e9c13887a0800f1af426081670692198423d84bf06f20df41bd8489072207043db81d90dfe1c6c3bb82db0f8210fc23d8015001a001c3e3845d00ee189c095843502910e461ee825f06f212cc40688010d2219a41c88189153610443c9448988f612243e347cb8c1a19aa0cbc367032d1f1e1a487c50f870df425e862518161a7212fc18504bd1af60c2879884bf1e6412f846383121e0a12fc4630d661a5434887cd052a1ed20ecc16706fa0dec0ec825f02e1123e24787828d13062c3da464b87361f1225fc189052a1e0a232c14308ca1c9412f8a1a893718a41a68143109d123e14a87cc815f126c32580ae88c711ec246848f0f8a1f041df87b1097e0df4344846315c21de435e80af0fa11a2630f86250fa21a244cd46bd86c6065a2adc169125e04f210fc1ad0ab6087a050c0a1053e04e43a48b00859b2c0409c8c25047a0b32050cb01053e0c645d38ac501421af43c084548e93314430d8af88d7b0a7c18c8ba70d7200aa2f4c29f0d7a0b4c18c85e889ff089c15282470e922b5a176c2ed09fd043e55e8773021d1efe1e880bf0e2612b43108729026610a40c7803518920e9a3ddc5990d0e19a23dbc37b06fa06e224dc49d0936189423147b38c22141c39482f28f5f0c2c18488c2828f0d5c4d0870903920cdc30f814704c90ed60618597168e10041fe8719076a12a23d4c4b1108d0b7e54282df149517b61b38ada803f007c2f642c9803e0b22186c01f06190d0600f834086b7007c1ad4445803e11123d2c01f14091e7e00f89988f37007c4df451d803e14721f7c01f07dd065e00f81968f2f007c4f740bb803e02ea1c4c01f0711027e00f809e8127007c0494795803e27fa181c01f06051d9600f87648f1b007c4d34789803e2e0a3c3c01f19111e0600f8a3c893f007c24f477f803e3232396c01f18a91ca600f8c168e4f007c57e46fd803e258a37ac01f14c9139e00f84e68dd7007c53046cf803e2f9a1b8c01f06e100d600f80348d9b007c5b940e9803e03a231bc01f0c6d162600f85888d87007c52745c1803e1702354c01f0e591a0e00f87288b0f007c2c34681803e1c9a283c01f15dd086e00f86c283cf007c10d41bf803e2c9204bc01f012d063e00f85068057007c01540eb9772199a00fc01f01d606fa00fc7b3003e0a0c0c7401f8f3603ac00f41e583ca29e452c81e7140d19762628a748ca706b452d42f3839603cc13342ef85e60bbc19c401780ba026c00b4623854a1bd2310c4270b0517b61af822704c6074c2f68b0d0d8517b61af8227161626d22d7c311033515fe1af8337054e301a200c5970801096e1b1825a877f0d341df455f897224da295c6871411141626689e68a030d9c2bf44fb86ae2462272c33516cd131e0108a6281272984049449f86c6321a1d3c501074d0dc61b18bfc86b7132c4df86808683132c186c35d05931a2c4f58802856b19bc58e80ae85571a1c5cf419b893e136a0cbc6890d05063e3cf80eb831e03ac3c0418f8336065c428415d86ce0ce2014c0290b25043e4eb874481d72b64087815d032e0d040758a1506e20d6432982aa81d7063c1b280eb056a1ff413e87f681d705742cc80ea821f043c1ae8ad8821f043c0c742b5852a0a043fa41a3800a04b20c7cbc9031e068c14a87ca85571f2c3e787a5179a1e5a14ec2c9063d068e0c587b2831f1a7c0ae40258a9e0092088c4091605035618c852a811b131c37e40298dfe2af43b9819c803f0c340c487c7061a06043cb81bf061a0234014801f063e2b641a0836306be1ecc1ad830506de1bfc55e84e1097605cc02e870504a61c0437587730c1a063c27287bb0c7a04a43d4879f0efe1f3c3d282b5056e1b3c15586210c46035414e81a3034216bc08844e58962136c02384870f860e6c3db408d837e1ecc00f802906320c340c48181060a186c046833d0f3d0236046836f0e0a094c3e387bf0f2e12ec0cc43bf828626f20cec745187e1bca014c02902ba06043c04199890a25a2046c34706861f62014c02902ba007c18281bf0f3e1e5c3c0833d0b261c14129866703121f1c25d8ad90cd6023426d896909621efc3dd819d0b2e1a5a046c7c70332065c24384850f6e1efc046819d0432157c34b419d86c6067418f43ab891213920cec19d032e04e4169435b86760cf43f6430d82ba1e02137c6890ccd078e34886b282bb00a4144879e821f0da456c4029837e1eca00fc01f126a31c40df87b7011a157c0f1402582ba0dba00fc935003e00941d58091021e140463884fb0ac215340df87b30f3e0cf41ad87c7090e00a4137861f061a1ebc18581f102bb1aa432e4029926a007c01283ab0122043c1868025005206040ae430d83360c321adc935003e00940c48090861b191c13887a484df066417f87af061609c43d282670b9617b45f987ce83c7078c3f9878905161e520f1c78d0ffa0a343f741bf95b20d743e78ad906b60d640df831d0f361e94137879e837f) (q (ReplayFast.packedGroup 6 0x11b648680170af206341f3c5970cd62e7c08c83d109a211b43008b0f0a4e12241f345798af2239c245c48b104515e600b868f11ce208c0c685790cef1ea447e4579978e1ccc39f87730d4a193403b827d0af2263c33b898c8d1f005c34789108d37089c29b468f8ee2063221ac0c700550e3621a89468653134c38980bf0c420ca2092c429071901ce0928072802f208c00b88e68d1b0d9c113833918021dbc5c38b290b3e1c9c4fe46898b3e16340c74677863206a414f8ac5177e1ae45ec87568cdb251432fc28d1249192e4e98627135915e62bc896104fa25622bcc28f04f2264a2aac4d7130915464e9828d130915362a68951051a25ba2a6c293050a260a2a3c547134a0a344bc4547850209cc4c145438a86256414989a48a870a0413c896e8a7724b414089448a4726ec55e8733097612c42bc432b89a61884195451b930226144bd84b90db9140634786f689e30d9c3a344d78c4e25ea189c5510626197a25fc4bb0d4e26ea25ac41d138d04860908b06841b08342fa4017852a243a003c007002d12a60038b5e891f001c34d420d92e2089c5aa8853041a14fc04c8b3a820f041c50b443d86fe10f2245c28911490bc6113836509a614042e58ba306722b6c30382f10c85122659b800488d7089c1b28a5d165230042e08b8713f9119e1ec8bf4835f0e2c24b81ae88cb107420a89c888bf17344294445883a243a21ac92d11a625121fac1a915a605a439843ef914a0a1444743e99046229413988b8872f162427f426f8a7617d20b1c26f0889048e091807102c5032e2cc84d115aa31941e883f90c02149c58780cb01260e741cb43dd853e0c645cd4393844e27da1c6c13118690df619a864886f710a40394379884a249a197c6870ccd0cb62158b5286570e341c783298f3e09bc35f430d818205aa03cc4cd0d5205fa003c00700f21f22088c1110771097e2548a5e809f013c38a839302d5032605b80c90055071633b83ee82f7146c057c5190cd501e603c84870902192c3dc4079815e01e43e2412b8412063203cc12b07ba01e40c187990cc205ec3a8832f095e1f020bdc7bd0cc212c4197407982560f7425c817b02521ed40e28079061a1d4406189b718ca097a186c7510f2626dc23241f581863192027c04f07861aec33541c5897219841bc837d06f607143de84b109ae1ccc39a81c1044a0fa42be866b08a2276a0e2c1c50f79076629783a507b2141a0e2c4b90cc212c420a832903e905ee3da832b07ba04ac0bd87510c7a29a40b584b90cc20de41be837b03b2136c278873500b60714335860d087a097e12f880c838b0de41fb83f508d627720bdc12b07ba0cac25c866d000e05ec0e2804b0d2e0cb20bdc12b07ba05ac25c82390872184430b830d09621fe4404845f067605ec20e8c310f22169c08684e6865704ac1ee84b90f6a0cac23382390872183418684b10ff2117c19d807718621c0c2d386a10cbe153421a430d82560f7425c845f0619119e25c8661000e0de41be837b038a012c2788b8d13b90cae3da816b0972198400380c90c7a02dc0c686a90ea20764391857b061a187c182845f06561ec20ecc4af0f260764534846585121fc203cc37906fa12bc03c8968886b17c433185f48473109421a861b18a204e4580823908b10e4e1c9866a8257001c09587c8887305ac606866a825704ac25787c1025612c421c87bc88c7170c33e44398ea210e222bc4cb06d21aa4581840902fd04ae21c812b06821f42095c12b0f6910d6212861b0272122c22b412b8872118c3e884cb02560c3425d81f5052a10d424487e0886b1abc34387cc82570c1418583150f3a1ec431c8363086a03542aa8799025629aa231c43908be1f4418684bb096a118c19d846509121f8414a878508ce07c41b787db141a04aa233c37906fa1c04382805b04a6137c20987dd0ea218f423387de89131eec34386f70fa609c43ea446583021abc343848e88c71f5c0c087710f160a543fd445f86221eaa21cc0af0f8910d61b4863915f50f7600387c8865f0df41bd8167097613c214bc42d02a204bc21c41d9800e071440584b3100d071625784b1100902be0578181000e1f240e284b10f7a02bc22e878303b21f1c3e8829505561f32057c297000e1f240e284af0f8212c43de8799015e1f44345832f0f560e6609c83918c7a0632197c0070f92071414b84af0f8212c43de80af0fa21a2c3da834705561f34188833b052a0dbc3c187050186094c337841908921ee214bc0070f92071425787c109621ef405f86690cce2cb42c586110f56063c1978799015e1f4414b862907210a5e00387c906fa26c4392829713f20e463d885430f490cbe22e86af0fa21f1c0ecc1830f69071600387c906fa071430f81d883eb1e640c08782838b001c3e4837d038a07664d88ae10e6e07d20e2c0070f9212dc22e81c50fa20cbc31487b10d161ed400387c9061a076418283110f821eac14f8b5c865f001c3e484b706fa1abc3cc8b6906c611943d8432b853e001c3e482fd06c21e64194c37d06f6059c278430d86fa0dec26d830d0e660cac19481c084df09bc2c1432d86f20df41bd89e313c213c2186c37d06f6066c196832f09e109be21486cc84bf0a2c3f841e3899e0c32025c04b02d6013c22883990a4619aa0ecc4af0866001c1bc837d06f625a424987330e6a) (ReplayFast.packedGroup 6 0x49e1d181be80b301642bb84d5031a049c0a8814a824f01642bb842509aa063426684d702fe0ccc25683d9074a00ac283812689af0164245c42504ad119e06386a888cb09f409ec295117901ee0a886a9027a01ea229c2270d6111160638041808205aa1f7c13d005601ee05a816a80b3016426a818d047a0aa422984650876264403d83ef088901ee00c807a88cb063415480f100f6079617686cc80f708f4390807b064a031c0b584eb009a1b4c33881e512ca0a044ab445389aa08f41f4843b1322114c1f7cb8d0a090fa61f782ed885a095a128c39b13b10416215860a80b313540c683e9099a08f4232846705da0c9426a823d00fa1c840c681050876016424586970bba2a4c128828f052a2572245c43b0b6e1664245815702ee0ce45a480c702d612d6026824a8917136419a853689132e3412f410589aa063436680f1018e05ac275804d09121a5c50e8105140d12262cc824a88cb135411e818d099a1194233c42d095a2e34202850508762642232c4d5031a114e1f484d5047a1c841f7843b063e111400c80c703562bdc630816a888b04f40b580b5086b0e9401543ef847a1b341f786970cd2167c30e842b04ad0fbe2cc83ee884f006c3f443ef818e06ac12543e989aa0aa61138365047a0aa419c85b702a21d4a1d6c33b19050e36376802a871702d421a42a9844e0d7c58582a90d2e0afe33386690b3e1872154c5990d5a19ac294861c8483166456b423f890a242a11ec6670cd6166434b4235895e12c449f414b8d9a055c3548b4908cd04de25c8910811306a4569824b0cc62d5a005c00b002e2ffc41183ef002e002c349813712e20c741ac8c6717fe122404488771192229446c823f122104de00b800b17fe0fa208fc6370eb9008e0118019027902260da80168017005c08f86690cce14844118089001605ac2a68543018e09044b8835901d60ce41588c07046a0c8208fc0170316208c08f84451219047e00b818b121a005c1ba80891046047c335854d026e150a0a3c64d11b104de0ee869a823f005c1b9868b0112002c0b58489104615342a1859f018e09040a38339054a00d42bf4089802e062c41180890152111400b80890cd2319c411818b0152002c0b58489023e04dc1ac8147071619b20a3c0cd0482052a09bc18b0a4e03342a3411f83c6005a044c0170316208c48684450912005c34588230316243441c837506e6002c0b580890cd6047c09b80490a52015c066823d096a0ce43998abd0ee6051c4dd88b90552191c11ac2a50069051e41c853b128e156c11a8147054a0eb209bc18b0d16243415f81370a8e154437c838b89ae1dec12984df059311d41468920857f14ec52d866c846b0e34323855a826f1a2c0c5890d019a296c293411f9046005c244800b03161a2c486808906ea0dcc628846d09be1ccc55e8773023e0cdc3b988771222193432488d8823f2d142ad872d09150226331868b02d6062c41c8089023e04dc39987730a8e154433686f909ad04de26f84b508f61b5208fc46d09be1ccc28d85470aa2072437c865f0d710226345866306ea0dcc0b5818b019a09042938339057e0a94154400b904605a4164800b0cce1abc00b82c906b2002c0c58667162619a429086a702d2319c28a8339044e08b438687b30c8211b45368a27156e08d42aa400b859205a4411800b0d5e002c00b83750592208c335854d00ab0d640b4822703ba091402a83848017005c1ba86a7059205a4244800b0cc62b5c38680890392085410b897507e61c22044c00b1046122400b818b02d20b241ac86a706ea198c56b870d023e0e2c3088617026e1454486833909d208b40e68507042a0224031868e871704dc23686bb0c96243208fc2c306721914116811e826f0464232411f8f2a1e240e68215042e018c29c82668017005c1ba86a705920d640b4818b0912208c335811f160204c409b82bf0bfa0e2c0e4821512ea0be43848337054e002c132438b921a0e2c23284490af10e2e3358b01026e17f4325847b036e19ac35e859d0716114c611842709d2073460746bd855208b42b985070b4a05ec5b0464b89be1ccc3b9855b09af154432584d705b50afe56a822708ca0aa463e864716160eb40058708855324340a5c839096a1ccc3b9855b0296244208fc66b002e0dd435382c906b205a40c5848910460afc1c286bb0c82146c2328ae90b3a013c583811f05520e7427446bb83921aec10e821502f6013402b46bb92ea010437482f88a3711b448684df0a361ccc3b9855b0c971544146864b05b5156e42a8946870b089c578855a857f005c0c5846d09260dd435382c906b205a42448823025a04d40ee8385057e0ce411682cf03961af435d8579011208da35dc4df0e661aec35c46bd9342019411b46bb851a146a35cc773157a25140ce89d2870b005c1ac882316ae0e1416782c1046d1abe2a6822712951a9e00b8c570593005c0c5848910460b2419a835d06e602a429389f70a8d0b2641182c90a8d15e620e841b13890b264118489002e0b244db818b0af2149e232838d1072149c25a438d928212c41c6468f836e125c33bca2101fa28c22bcc9d1139e268c5298942896b19dc26e84b11395119625a8465139d149e3998abd091726ec45c42c9899e0b22244c183002d11b60fe890c802f239c00b846d0d3e122a091c12304c5))))) (q (q (q (ReplayFast.packedGroup 6 0x41e0838c788003014c5ff8000820f042408089f0807705fc0838554800300043738b630012147433440018012000401d851504f211da01dcc7907360252000c05300120d741bb807b0002084c63c400180a60024018835d0b9e01ec1ad81ad054200042878c78800305a40f08233000228dc53f8aab147e070c01d81c6854300242aa42438e46257a0f2c1d303ca0ce210fc35916aa15941f181d308dd068e2b281d30f2d02e60ea81a28113159437080b880130224029800909aa01ac02ac39b06ea01520f2c2a703aa0e5a02ac1dd03ca109429783d704ae16d45aa85650bb206fc335843900aa072c28341e586b2089c19c8385093205ac06381e5054a00d41c581d30ac9079625a8607074618fa02cc689049100261cd84c900a61a4c00480fb05790026029808900120254349837500b2222426f87330ee6069e44988810d8a2252045c92b13b10226345805280b3154c02c406f941603fc519401583562f5a004c015001201bc1cd895a80df0054004805306e6149c0ba808901160e6c0318091035600fc125859500dd022e04480150012018c293839b012206ac01f824b0bde003c2a64089802a05d4029800900c60dcc29380890116156a0d1c63b05fd022e0d5803f048a092c19b82f903a2167c1dd40898012149c00a839b00c6024401f800f07460e52004c01509160022037c58f05fa0e8c28f406b8306014a004c01500a6149c004802d80d625dc016406b8b4631bc0f2403d87360a82004c39b002a149c02984d50932002410f803d00d601bc0c184c903461684255842b088a0eca037c1ab0fd616842ab832c80d701ac0ba8b2f17c20bbc2f7821c807b014c00484d5093200541b985270602060c10f82e5034600f428d85290aae1544597403d899211e41d2803d17d1002600a852700a6117415e82a105ae01bc0458009005b060c172850b01121fa2004c1e1046600b40d589770fd60854000816d0a7e15842848009034d022e26a849909062922037c06b02ea133426b83e8802b01bc12183bd011600521dec5770e99090e1de8243074a11ba2d0c4c908f2163e1d18633012515fe0ad846e877b0e6c1de457990d20b6c45f43bd80a61a4c29382a087770cdc11582fd0c66063a150c00f07d104761dd83bd054101be08e806e8ab70e6c048451f854e024a037c0530d2601ba237c38b02d2054e0a98622872b06ac2a6839504950fa623781fe80df13241cd80fb074a01bc29682bd090619da037c39b00dd07fe10e83e9042901be15e848300dd07ae10e82150a3e108a02cc05903fe07aa2aac17f146d15460368063043915360d58216811f023c122452786ea014a241c4d509060a041b541038a4e27c40818a168a8f284407f8a3a8a4f03fc07e89ec890722dc24188b283d707ac4fd43db845600ac1ed85268a8721a40fd887a8a170e945ad43c5848a14ec28542c185820f1229dc2490a4a091229ccc7b02fe256c51b44b5899212d419c45298c120ce2293c02b0716029a00ac39b0029146e2158609171e063a28ac41d082a267a26bc15316920bba266c0c712ee090a25ac60908f20e9457a4477883a10544b64471882607ea233c4cb0ded115e6048034888b1bac3af443b890a066a21ac4b90eea01da15fc42b057d0fa628f8560865b10ac04942ed89922ecc2e785d5037e19ac276868885871094264862f0c6a1a240f6cb19037e19aa0a8c84510b207ec42b40b982a202e4015415d845609220acc22702b903ee21a8a6880b3280c0f68a7080a713540c68059099603ec029414b837e10e2029c4d500a60632088c5290495014e0298059077211c4088405380a6047626a8b8c80a70e6c16180531086016426a815905da18bc31a8589031a04741b48467096a052a176c68715cd056626a818d08ee2c0c0ac81b3136e0c7c15482bd15110b0e26a851502d5071625d876080a713540c680590996014c07dc425095a15dc1b4814b07ae0f6409884570872185c3cd405389aa063402c87bb058601643dd89b700a601ee20e84151201014e0298059038a0ee421d846700f60aa418f844501f507160e280c703c9071602c8053038a05ac1b484cb17660bb42ea8257029610ac02686890495071626a82a9063e2e34544407d8b1a01f4335405389aa014c0c641b38dfa17543358689038a0cb2029c05906d20a5c4db804b0296031c0d98135088a014a0a5c14b0d9d0aa6154812685872dc4242829512110aa63d783111181049e3d788d081e30a04475405981e2016441440f189aa063426a823d01e2109426684ad07ae049a078c059108613540c6851b00b2135c1c3893d0e7e1a942bd861f09aa08f416187210552189c293843b02b20fa40788325130d149e03b884a8587146c02c84d7070e15ec26a82970c4e206421d83610d9a03c406382c28a37016440d42dd86921ccc16e873e8a2b119c0c644d789aa135c0c645058b42163c0c7415182a200aa26bc4cd14d203340abc39b02ad10d6066815787a2055a0bfc10101fa288a0abc3fb0eda0ff202cc4d5031a016414b8157016a031c21a415782d613540c68059052e04d436684d5031a13340ab805902fe0cd43768177874a1e220abc05909aa063414b846702ae05dc161c16b026a08f45a482c30671119e05a8466885b106c20a89c0876710b43f44333852a245a0a8cb490765) (q (ReplayFast.packedGroup 6 0x15604185a700a902b6138864d04ee20a445588950b3203045d640058c9a0412001c87310fa12c4041843103f610d431385a70c3e21ec435886d04e209dc43388650b320c6433985f30be2000c1078004814b00c4024845d0e1e238c476886f099212c4330835314aa0b1c0b384dd038a169c399873501a2035c1cd8abd094e297c0b88a43079606e42fd811b08f6135424c808f08660524056819480ab03440524031806222d4102803101ee01520fbc70504a604d626f8111890e0e6c477403183ee12ec25884dd0e7e1a9402a8111026a1a1c3dd8031112e02bc4574135822201540fb8347097612c45fc88bd0516225c02984b109ba1cfc35280d100ea22b406081348223081402a81f704e2044413f88a8822312c45fc8347097613743998abd02e204fc06884cb09aa014c1068bb30c720bb42ea839b09320e942018479181210ac10d877f0d120444335420d80a6137439f86a5018204d4154827f06de0cec46641f7809221a402a804903ee09c443341f780aa01243dd81b384fe21ea052c25503ed015602484d5031a22c40d98bb111d605bc02481b310de0d442658bb30baa0d8c5d8863909aa0bb43b48b71129e04fc1cd8499074a100c23c8c090856086c344804b00aa0f8455080a5137106ce0d982058b921a1c2958ae70cfa025a0d9c1b302de23aa0d9c049036612c447141b390de0d440e2820501a203040d982a9063e044c287824f14e108164378351097613743998abd02e21cdc35081c501a204fc26584d511a203040b5813505520c7c1028685066a0e6c36b88e1090e0832102c20505862dc209ac16b026a04bc1d28bb7060508361d2800f0a0e2e342b542058c3e18d4317865b0d121f2a101c27d0a2d07de51a824f001e29f20d5c39b11ed01260d58181009220520d5c181000206ac024851683cf09c445441e5912e0a2c45e41d184e2227a0e3c42b083e0e8c234868313ca2a5c1db8aa2835b1a5c33486670a4216942818573184e18120d5c1810092206a0b7c2751139057619a8850820f2c9c40a410584fe245a07bc27f120102be19e81f0814b153c4d9409983620b4a047c4b9106501f6163806b8c4e2342024c06b00020122036c64d113501ae0008b2680af1d045938049913a09cc458404180ae0134024816a807f1d3401f804080b31324297865680ab2df401e401596c61472000c0530002005402a8359044e2c2c10f837718ce03b4079827880ab014c000801506b20ddc02a82b100a6041c0004055802a0004029822706b22d542ec808a805b089c0f2401580a6000426a81830d160152000c05317fe0002004c015005a0d541a8884880030004004881504f6209a021c4b108e100260008009102100ee2d685b0805b071400a4009805a122c0168053001200ec15f8256805b0e6c004876b001200b433486670b3e184428e84e6805b135400086ab057a002424c8aa8802b20bc41581fb106100261cd808f0012014c00a831b0ea200b200ac00f0012149c00a805900861d3202cc21707462b1c56a4015874607fa004c05300d600241ab831b011e005402c82e512ee01b40318b3f16b603dc56980a50a5e0fba036c15d042a08740d681a90ab2063c1eb852f00f90056035808f00a600241ab801500b30744036808117c22c2c3444015811e014c004831b06ae01ac04c8063167e00545ad853b0c76016204cc2bd00d6023c4bb80d100a6002418d8001042a08740d6875b05fe04fc0f380a50a5e0e1c0b7880e811f0e6c047401580060bfc00a8b34811f023c029800906360d5c05781d1039e081c082852d01310416296859f049502be047805300120c6c1ab80af035a010c0ae84e7020a18ec509415d8c663202082c00900a60c6c05781ad020a023c2ee856f045609241d283c0820b13245d986310f3d02be18d8217020a18ec3ad8ac7015d041600182ff0afe0912047c39b011d0266122824b066e0eec331868905ee0412047c009011e074401e8009011e073c0e8805306360d5c3f581ad0356135c1dd81090672063c15283da811f014c004831b042a08740d681ab0736023a02cc0590c66063c344815c80b332040018058811f014c1ab875b05f6000c17f82a50afe056c1c64009801e0e6c004408995fe27cc123403d82f61582004c0090a4e0e941d18091018e0e52004c52700790006029800100120d644b882130112089c04781c706420264029800108be02220e3ca5d0b8208320e1c20303ee29ba047cb0b16520c82044c053001200044b88227011e022407dca69019a0f12044c08f00a60024000897106b2089c642808914d22bc401a4089863a089c642856906b22d542b280890a8a081463a81c3031d023e029800106b203ec0798213011e071a13cc22702120d6419c809904f2214c29d8728811f089c160808e838f0e6c109800101f603cc0768053001225c41ac8227038e0ce413cc0c7071621841528320820f089c1ac810684270004029835901f60024633822712e20c74083c52904ad03ee02980010aca00245aa854506b2089c045c2130cd10006000839b099203ea01dc31d05720fd2000c39b001201ac00082790076256c04584c918ee10143af403b8012041c01d803f0e9909e6004806b057a14e4063850b0e9a041a109c0eb0d11071e15e8c768003102400041c384562de2084c3571615) (ReplayFast.packedGroup 6 0xcdc11783230d0230e20b9c4b111d6234444e834d050e071444380d10bb602661b384cb01322c6a093c00302ba061c25884bb09ba1cfc352873303e6132c0b988c30356234414d8127069a071406885db16362f4c13341ab830e09e40014173868e05cc1458075113105ce03a88cc829300bc363800280a7000c0a9802f89aa05240c6814900a612ec2588003005e23b448b841314322fe439f80d10d4a0a2c455801f044e237c1d688cf01822b4c1488894814b0c144a4889a805f00bc02980a50e661dcc16d814900060014036806b067a00e614582dd11b900be02980a50e66052455e874501a2000c3b986f30b4e099c36f822705b614cc629805d01f2135434b80c104f608f4334816b180a114414e894b009a0aa42dc8a8703c2081c50e8a910072281c2f1850d076200ba0a4c053030e000410a8149122e20a414688aa8293135425884bb09ba015439940a5897612c426e8a190291014e00181ab09760294476820d00a60d1c399873f157a1a9427081730b2607c409f80d1060a0c5446f8c331129029625d84b109aa015439984db014a071e1cd82168357061c00084bb09621a4c334857d035620a445584150156137439a822507da0fac1e584a306fe132429784ad047e071a0d5c187000606ac15fc40d082a0e6c40e41ab89aa1a4c33483550b0a25c425d84b109ba29540e287330b4e03440d5826685630c744b8410b8b8e3062031c359037e0ac42e385570432099c1328063021608b4283816a80ab1dcc16d861f0de6169c55e874501a2314c09f8054857b0d7c5a242b989d6313a0d5c2b1171a06aa158c6930cfe1e34153c1d5039a0c82150c1d704cd09ee1138850813309a4395862f0c6a0bcc19b822f09ca1e24340809884f313540d6c35f01ce283400f81ac84bf19a427e804884af0d7c14f8339045a19140ea81d30f2a1a0418187890b2217a2127c35f04ce1cac0e985068483030412040058ee61bcc2d38abd0e8a03440ce835f1292074c0e4872b000a0c920a9c68708cd02f61af82270482007c05e80b101c200ac5788152842325c41ac82270cca1ab42cc824f0a6e08442fb425181ce007a127c59916090836258820d09b5092634984f2843f132c2804111862e0772004c4b90ada0b62001c009116a002400184af043d000e004824f103e000c08880d3030621ca10fc0a511f5086e24288a2841b0e6c203410f8736043a0dac27310cd05460da88be821f121c438400980060024349839b02a2085c3348585021d054600180090d260e6c10d84b109aa05442068415030e083425c84db0e66060c334882d0356029424c41ab8992290c1d1842b0d0505460018009073613543498aa9093214bc1eb810f87461e3200ac4d506d500261cd821b0962000c00481ab0306101c10b847b0972137439983790a85002610d8015122e00541cd824f057a137c10d8003117e1ce435180010962060c10f8151107e00242c08248802b02941cd824f057a137c39984d50002086c2588003093200541288353021e05f412a8183001209cc4944251857a19440258a96849f061c00142498a9e09542f34015955209245518015154a178c55085190746158200ac015154509262f285e115422a945b18422843f12c425f883104e60a044c5421b8682000a10bc487090a23c210ac413082a209a109c485116d083e128881e841b10b438340158dce0052102c47d13d107ee19b82cc83ef0d5c5a241ed8002002a0ecc2270c8d03561af80d4820b0d1c3a140318b3219aa001c1d900060814018839b116a23bc4818873090e029442d810480070e6c018800311de106c0c0881e83b3000c01881d1873623bc20c890081ef03dc45a41ab8826103447b4195868a0d241a38930806312c40018413081a00c40ca81ab073622cc1a28871040a23e40d3847b090a23c41bc86ff03a201d419888c4834f0d1448d4053867a0cec4558053119d06560018415081a0e6c0c0881c82e32ae4326415d8826052620681aa82371a1c2958048820b0d4c26a803302fa1cec4a785a701a204fc30f8055814a1222018c03111c5012634086668063000c206839b11c1000e0a486610236012425d80030062135445a84b1086a10c44568627047222bc45b8485020a014c02a810680a71354029814b818208f42cc84ee820b22f434b828b0cce19a444b8613020905260018031117d0126001804910d1046e00188b0820b0e8c34440d78702012c54d40ad8f1a06fc2f5866a814b309c0ec83a3029501561d284c90472012c0e384ad07b20016181878902a602ea001c0a5068a000c25884af11f608e446381f700e9000e01880a50092000c08d8345097613743998abd02e204fc39f86a504e21dcc5fc80d1097e0014056805501ae041444c411b8976137439f86a5068a01d2082c59909aa233c04184310992169c30f83a304be0e6c25381ed0931035e25d84dd0e6609c406b810f1155035e1a284bb09ba1ccc55e8171027e035c13b84bb09ba1ccc087889481af166414f867303520c6419a822b0caa0bf431d868080ab015446f40ad806202940248003097e12ec26e87330ee61cfc3528005068a01d413b81a7015a035c46781fb1199035e13880d7115207ec45540d7853e0c6425d84dd0e66014c0d4827f122e057432440ad91be07ec46e4005875a001432680ad119d))) (q (ReplayFast.packedGroup 6 0x232c19d831100ee2b4415b40fd91d209c445d403d807a03f4097882501521a2c48a820d041e22ec0de818310f106f61ac822706720a6409688cb06aa2aec0de810911b6189c34c4109844e0b3408481d503a60e2c3448ad6841f00f40978be51049083601e8913025e317c412419783260efc4658b2d120d04be0c380fd807a244c47480fd052a209207ec03d122603f4474830d02520304148827f112222ec113825104f62b4c46d819f11960cec18383ad05360acc3804019861a04bc00c84cf0182220c0cb867b0baa1e543448b2900da2d220cbc40b07b20e7c3c440fd807a02be47489130516229a01ec18b0079022e1408868807b00f404588eb015e22a40cb80fc815f022c4758917115202bc07ec271117902be04588eb1152061443d80af157a1dcc62987450de60b6c09f80d10b4e187c31388dd18b60a0c44940af91521bfc0578077050623341ee88928117022c44e8189049d022e0c4806e811301dc1ee889880df0a2c13c406b8516219a01ec03d00d622f4475818904fa209a035c2bf007b062401e806b11d6224c147882680d700f40c4806b041e206a035c2950522204201ec189007a24044758827032e245c161822700d6061443d8c7f11ba2e64313890f0cb20b6c26180d10eee1de43be82250de21a940f88077064e233407e810105c206a411c81bd14b62424133857d096631cc394406b86220c2c46682bd11b900f60c4820d030a06241748089103621bc20b8c7f00d6234432c8b9901a2005c40d839b074600fc470803d0a9e01ba044c08b09c60624174818504de089c63f829510322e6400b839b01120b9c40e83a3007e153c01e82d885d3065c47682951051083610688e285cb09f441442d995322a841d78a0a8587167c329408b83120a741618185031219a42c68667144a1acc24682d9044e1c84045835f063e0aa40b08a8b148e105c59842d9873a1a02161c18905ce089c33489f305b22a6c17282c285cf103c20b881c85cb0e04472829510410b6633481890b1a2cb43c685770b6a0e9c166831f05520b0c2078a8a859b089c1af8b0c8587238414a881c85830c5444a42bf83120a7614e88b1054b119440a429d84fe0a0440d4279852a204a137c295101d093e146881a847f0a04458421f851a2272107c293110d083614a881e804f19a42c887bb0a560d8c024811f004d006e3c7801b0c8501fe0ac82a502910126343852b009213d403f42078c22185c24f407f8b861e92029c35f049e014a00dcb2b0b7a2e4c3c783690bfe181c332833900fe2c4400d40278f4a170c013878d0d062c2c252842700fd07860c3800a805b0d84113802c83b31a1c2e4832f0cd22b9c2ff826f0d05074618c8bea823f14ac343811f0b2219a20e7cb75160106b61b481230771006e01083b88033006c00c80c7060506ae001800a82e70a7c09c8b0116ba0c643a4417181ce0724135415d8b3e198c2c6878709da127a056c1c90c8e099c085822f0159052622980e903b104d6060831903522b4c5df82290f1202140e786c0810f030404340b5853e0c645d38781134100b60168b0b0b2a16242e08bd0805b089c1b08ad7016a00b419c826301de13fa098c8dd0d8a210200ec7ff09f600740388b65183d043e1748c3c810f15dc0b5813100da141c5a486d680db038c02ac0870225014e0b585cd0e162624253822f037e10bc33540258c4a00ca001c02500a6238c001810e800b0a2440f400380aa0094480805311c6049c00186c7000901560018153000b009402988e3021e00944818055004a01b425788fb0472231c001818110e6014c47180770dfe1dcc002864d11a901b6012805311c60d240d588d50c4e01b416341278516228202ac0251206000c012805311c60904450833d024e0094001818110e6014c4718349000a015437f844b00ea23ec11c88c6824f02f446a410f8002207c14488a0817b05c40f8407d800a1bfa02ac733123e1cfa029c02500a60d044814053804a014c48084d5030e207c20e818310e60154399813480db00940e84053804a014c0c3820e80a7060c0c380010d26000c10f802512e221cc481881f06aa199c33485850b2201b446a80530c4e23ec25782c680db228463382851115014e11c83210082018a012c0bd057e009400180530006009437280bd00da043c0c18289096223b4468834f00f9043e25888290972137439f86a50306043c40d406d8dca000440988ab0f521ccc3b9806c821f0cf41448b6d05cd02f60c0802481330a2c48b40538bb603d460a402f8bd61e52012c02f013221bc0128001101e0a24433402580a602f4017887b013221bc00186c710ce0cf40878a0d00260e6c436861f10e20d0c1858024817b014c0a9800280a700bc001809900a621ec209886f10fa12e425884dd0e661dcc073828b10ce007c326886c80a7014c43e84b910de12c421884dd0c3e1ccc39f87730d4a193403b886d10d602f406a88670506219204cc0030132132c2ed8802813300bc43e84b9030e00044078867013200bc000886710f60a344074099882a02ac25886930cce19a426e857d0e6a08941f683cb099218041d1868280a710341cd8870805f014c26a818d068200ba029c02f00a6061c0ae800309aa052409381ad096205cc5fc80d10bb60262057c8a9015e237204cc36709962c6c13480990c6a) (q (ReplayFast.packedGroup 6 0x41c43e81f1096212bc439839910e9041e13887bb10cd03ae072801b10de006400083510093135402488e5041a00f447688e300db12c40f84049895e0efc0f888d1009223b200cc0eb0002039400d801880b721bc50d88d0803313540e7810700322424257820508fa10840698735104e016c4db80c1061a240403e81290f1210fc1c0803b80da23da00cc4d5039e041c13f835108ba135447583e511ca12bc1028421129e1cec069803b0e6a26dc0a180d1103623b402d88e311a20c340bf8129003210fc1c088e0829723545cc89028263235c5cc890a81e3253c0a188dd11a20a2c44d40eb80520392000c0f103c2052c000818701e1000607880e503660002019c5870231000611c800101d600cc257839b0262218c13a883a826312ec33a8abd0e66137c20d841d138503ae11c81c68067000c1a0800106a212ec069894f09b604fc39980eb0ee620a401986270261052e07880e50036052c0d9c2090005052e11c8875095e08e4491800309920f44256814b06a600ec41b861f0c4e24e423987fe82970d0443e40f1836603c40728211002e13540ec827102962292108c8e7036706cc00141e5968e165c06183fd0e320f541e9830307421e520d9c1b301e207d400b41b38036055c3b34195895e00ea08dc41d097d03c607280f10236032c473415184e2229208dc1570005041e0d9886e81cb22b400d80e5030e041c434811b0356205445a8415056a054208dc209020f041c0d58869102a01ec15a81e3117d041e5c284d5020e186c6288b2d017e08e458081390b160dcc24883f7016e2184594845b031e0e8424b410790d212ec10988b712d21ccc3b981e30af222fc31388af062e041c0fb40eb86ae0a7c3ff8b3d05e9039600d80f103ca22c40758003117221a445a80e5068e12c44a781f1028622fc02488ae81d707944588597055631440ca821310d222dc45f8167095e03ac41b894f023622e20f2c211000622c445c8869117a22d407284b112fe050c0f28291115e04d44404211829e0794458420f8516225a078c01b0ecd039622e80e48037060c078801b116108363438b2c81e3060407840738ea201ca0d7c4ab035d03c60c180f0835f06bc22c420784ea204a078c20700361dc4078881a81d7165c5a3860d01d507c624081f0840f060400d8183040d023e257808e840f206c476820707ce03c2103c4b91036000c471801709621054240856d1401080e31688d0801312043128008804b1204012413d84fe2332072c4811171032e13f890e80e70da407280728037060400d403d8c362cb45a386968037006c40a801b162e07b42408001007a1dc409e403d86da135406588bf007a22d4258857a8197168c0658a0e803709f400d881683e7210c11c844c803709f41a2836d00360a74413401b86da006c1f38003002e1134414881f0c4a12c441b41f18c4a20da0f3c1ed164d07561448898837b0a6c1a582230a2106ee4d586210a090676060866715a6252a049c599033a00c430b8092833b1844018409381261bac60e40af815e00140a7c0c51079046e09f861f076903ae25e847f08421a7407587770796016c21e83f880371a1c0248b2b0236170c00d4097812e152413340af815e07d400240278d0e009a072c36901ca13640ce8155029e0e22057c187015d055e0ab863c833f0e3c1fd407389a20f4407284d900e612b20cec32b15d1065e05f84cf0d7e18843cf4185899e039c625417f8cce19a4290837082af1324061815682df16743ca40418db601020a9c3370546301a04bc52b012e1d7208dc68708c6046a097c66316a1035e34b80d6820f0cdc1be40ff8cd6081c1158ba881af19a42fc86668113089c1b3801f021a2b5c29d8b0b0d121c9c0ea85ec80fb08a436b40298052079c475402984fe05ba002c005031600a201ec62511710016014803d0d3e00a401e807d0112238c45081890009023614288868113022444e818910360a1444386910b9a1acc60885f511c2054c20883ab01ae2392044c189020e023445588130d220614433828f10fe022408080ff0b9a0bcc608899d02fd02263a28659157a189c37f80891135041e0c48185032e06240838289067a04bc0ce86ff00ee07c440b83dd1031067655e877305b6067431381c91031041e0c48106832f0a2440741538cd216143338c110aae06fc24a412f85062042083c08d01fb0a2441440eb8cc210840dd869c80fb01f44d78203020d02ae138889880fb062401440638d260842014c029007a2ffc01480fd0052060c43c8167025e00a401e869312e2229c19f82ad06b223fc0c38825015619a4333857d0b221614020815311b60c841a6807d0536018c48a89070c3a1984260862701d6088437d877d0e2e0bac5ce85a7182223d20a9c8a7104a00a401e869318ce3082097c8bb0052229c13989a881fb232c09689a8805303f4474803d0052209409688cb062204bc2b889150692171403b890d0dfe07cc37288db0536189c5f7412f807a00a40c640fd91d200f40148bbd104900a6097818111d2229c19e80fd10f20d1c01488db170201f448a84c10c4e111a03ec1530d0e065c486402990f203f447488a7067a047c48a807d11960f7412b8995005101f647485c500ee01f448640fd81fa229c097c12f0f762452097c59911d20c34060866b0252092c306819f0596) (ReplayFast.packedGroup 6 0x25ca028c94d0e4624e2022c4f509ee05ba015c045055a00040b282ad00021354010818d008a0ac4032813900560144240800a80a311ec2128c3700a202542b38101111100ae02284d5004206342798065160202dc5c28751001619040b0845500560e7c24b8070808b019426a8021055a00040c6835906ea2c0405b8b850272314430d80bf04722d742c583f705aa116c16782a302a6011424b809d0aa10196156800100ca0594032802109aa06341ba885c80d30a4c14288a880cb008426a818d00d213cc26a80a100d20c5c14f802103fa124c156800106b22e140fb822d00f2072406a81d1027e0194068883501460b3c33183f3033e21ec1ee81170d950196156800103920d640e880d509aa07dc1168021062e07f4249826708860b3c168806502d208dc40783dd105101e6097810a80d302840348061001501a60108b8506ea0ab400083590172020405c8b8506ea0ab4000835900d203b40798079059e08bc331868101c60e7404840e3823a1c72034cb85055a000462482670bb2174c34082cf00d20e7c0f540b9855a00041ac8375170a038c21b80b881c703b407981348173099c13185d90ba60cdc0ac4081839607340408c4900f20b3c117868081430ab400080a1170a02e2040c359010209840e68b290266038a08bc4af139902e626483d108ad02861568001017213cc1588c3b055a000405c82b109e6071c2d384d50736126404a8547014102e61568001017231245c2831d022e0b3c0e5826700d20e6c0f54117855a000430c8613022e193c13381cd09c9045e30c82ad0002184c39440b9855a00041ac80b90cd616740a9837516a102e6156800106b218643098117053e0c5c6248c5d09d20c0c0ad80b8822f0dd43098619055a00041ac813b0e52043e327826703ae1392085cc5d0231041e001890f11ce0a2c4524103852222a207dc22701f504060e181f881df226c31688aa816b080c47640a1904e20a44108819103a12bc20c876280e32d3c55b406188ba19045a7803c80430604010403d89aa124c0fe8ab680430084038803d08ba05b41568001049a135408082d70142124c0fe82bd045a02d4077817504ba09643c48a4b156a2a14520853500c2045c0a240b588ba1354050849303fa11ac05a810f0ea502d615e822d016a0a7c0ed8c5d151e0ae40818b3314210406038813100420ab4000846b172600f422e8101020e2c02080c45d03fa00bc07a84d508ba07f42498a3b02022aa2017c8190e5e20a2010c02100e20ab400080f506ca0a7c322846b04ae099c2e3802e820f131c3a9402180e204c401e82ad000205e40c080f508ba1d4c085846b06ca041c01084c70c8a0c0c3ca85eb168105e603882ad188600020acc12f0f2905562e382a0827715d419b822d18ba0c0a01bc037110a1c8c44a413180e20ab45cb800080f32e144304071855a000407a82ad000201c403c803d08ba13540c0813b02622c0409c815509a62cac3c783b9035a05642e885d709f2131c32187650c2a06ba0aac2ad00021d4c098803d08ba0ab40008079027619041058139160206041b2810702aa131c1138aeb0352098c123875505a50556156800100f205e4098813b007a11741bd858282630ab40008079026204ee53380b4826301c401e845d055a00043a98365020e0d943228bc50cce097c1e88bc0824f0c6461940e9824e238a04ec5590aba063a03cc079055a00043a9803d08ba0ab40008183013a0d9409c80a10646041c0fd8be30c8a098c0748268813b06040388183007a1174156800106ca135424981fd013a04c414f81550c8a1e5c12f413186462f545478a110a8e2cca04ec18103062e14624844f0f0228442a3832316662a3a038c09d0262135401e845d055a00040c1869701ea06043468365077206b43228339027608b433580b50b4a131c0bd81b102d60c0c3a78071043101ee10a807b103d0276156800101ea0ab400081b30772004c04e826a835b0cdc14f81ac836713540c18696833f067c2f085e31559067e55985e5155d04ee30c86130d021c9c60c413586062e5462e4131855a000426a8183189a1a5a091c33705461c9c132411d839a156410e4107866e048a01ec183007903a65948b4281c71e542ce818e80f30ab407a80008097165c5a386190c26170409982670be214fc340403d83020ab4000801700060d9414b8b8501d2312403c401988ba07f424e84b109362352007c8dd077e2422000c0190002039400d800f020e09241ab8317030e0a7c08e803d0e6608140b989091042294c485403d957a19245718828801f00640c3801b01ca000400c8107001e00f201fc13110e9003e22e864108ba058426a82090cfe1a4c025849303fa199c3348ab7153e184c341839d0a7a00fc0078ab114220b7c1d4403d830e117425b84d5023a038c55e8733040a04c409a814b157e00f209ac4b1042a137208ec87b101e21f420e848102762f2a083c1e30031038e50d89bb1031037e1e880e301be0e240cf802a81d7133c2c1403d970a04e45808b2d18a2186c05f837507ee0b54022845b023a125a00cc0e500020064075801b020e06cc24081cf09aa04d401e84b102e6052a0e7c45d03fa04d425884af11f6242c0f28625175e208209ac34501a607c44a788290286237c1388277115604d444a41b383b20062083c34509aa)))) (q (q (ReplayFast.packedGroup 6 0x3c46380030b8a23f2006c06b0076003c25d80030962014c02e88c9119a2e6450c88c10e66094400680391131017603584bb00060cec02e890f14320a2c39982dd114a1b7c46c405d867612c4035805d00e212c4399804680e32e6400680830072029202ec06b06762e642588355049a12ec07c82330182094456b88dd0f5a15f42098a19038a295416387330e6a017439c40538076003c001805300e22322029c4b100d6000c19d807101ce173405e807911b2014c482407189620154035403b80d6020401d88ed0006244448184b1001e233c19d8090807701ac040808701b203dc06a806b097603e425880dd008609c445480c1061a01f404280711212103401d850681bb12c406a806b097603e407287a3117a0cec2098a190516071452a82c70e661cd439c85e100bb16a42d585e3157a0034270805d0105021e0358081010e024e471806d014d021e035800309aa024c45c80a1096201c40d3840d11e60544043846c8127003c04985c5118d024e00180e104e2024c06780dc8127000c26a80c10b3208f4186824b08a22c4c2d983e1012607f2070c0030176039206ec00f015702ac072406b830e003c001818110e621dc437886b096e037443480e110f6286439f86a5075a21b4128806a81c3060443984b110de000c43b80e110fa003c435833b004e21b41a1809081c30604007886b10de000c2e2887681bb0604001887710e612c4007886b10de0cec05940db81d2240206cc8e31162010c47540d5800622e448780430141033e45285c5115502ee45c80b99162171445f40b78d2e0c7c1548b4f152902ce1a2809080bb198402e816708c2050431581b9079e036435b814d0952123c0af8383034a0abc0ef40b182fe057407f40a78006239a051c5df0539026e268809a80f701ec00240a1800623f204fc4bd047502061a38080813b217c0024001855a000203ec0b100f9026e3898162812f104c1e44095895e12dc06d8440810712e40414079868e12ec03c4091896e12042d740858cc20d1c0b38205084211f439981c112361c440be857b129e0f341e7805d0a6608c202cc3d100b1020e1a4819a81030d541a8899680d3059c0a1806880f30c4421d407197f20954041400d957a1dcc0068c52805f0c1c017406986960a6c25b8309090218a40de82e3094216ea032c60f00c9019e290805880cb0c246454061885203aa01bc481006d017e394803504d100e61a3833d0976136c0cd803912d61cca01cc33d097600e426d405586aa07c2028c5cb0d0e025c0f4404987a21b6201bc34d0286126c24e894e805f050c08240218d2625c2007c00f055a000400e8241001e0ab4000801d00421b1c00782ad0002007411384d50d2e0672010c187003b0ab4000800f0042135400e81110319007601084d5031a003c156800103ba00741ba802e803b008426a818d001e0ab400081dd06ea077415880fa801f003c156800109e200740b98036803b00740018021006e003c156800109aa19040b0820b08aa2c0433f8c51031a1a0c05d810d02a900de00782ad000213c400e8003004220e4007885f055a00040fe8049006e136c399873f157a1a94028887d122222ac1a38711129e286c19e80d1027e237c2c9812705810146007801d055a0004010800303fa012401b883910be0d24028805504ae05f441b873b04da253a02ac003003212c426d88370e662d3c3b9814680a3000c43b804b846a07c2024c01d001e1a4c124818700c206aa022c14303e2237a01bc02110de239c024835511d9007600782ad0002082401084d507220074010802b89aa04aa00ec081009603843c440198006052c47e400f804200ac007801909aa0ab4000829f06be191412f8697031a007418c803710fe040c44e4037806e0a0c01fc28b112500de443828711d5007615e822d053e096c6148303021a158c62e4019804200ac0018161001e0ab400084d5031a00645968bcf0039006600181fd003100766288b010272186c22a810d0176152c2d2852505aa2ed43a583228033041c01b8019003900de437806b10f500760788347069a2342007c187001e0c5c14f802b00060084156800109aa06ac03d817303ee07f4249822d09be1ccc38f801d134203545d3813f0c3e033c3f3816b104225d411b401d89e60c5c14f8359003a317461c83030c32184c2218835021d003e007802b030e00be59682ad000206ac0b28060801f1a2c1ba81870056000c00782c903e5003e0158021035601ec156800109be1ccc3b980ef006e003c6288b5d1602186c27e8953013e13dc37a400f835600fc01784af051a003c0284037805600dc4268c50806f00bc0348036805700ac3718071055a00040158081008a030c31e878903a6038407c84d500aa126410b8a2714762a1402f81d301c2099c06a8319010a15040ff405f8136159c558853103de017a022c071012a07f401082ad000200ac04080910c7a1e2407080c3013a0c8c0328367008a019c03c409d81c202140894095855a0004015808102ee18f2032c32309aa015424c8567151e2ac448e8201111a12bc03285e307be259c14589548123061c0154081845a03741ea80b3014d01c601582ad000206140384067818604ec033811280f30d9c0918c390672184c1168727060603841334071805613540c38696803b0a7c00e40658486) (q (ReplayFast.packedGroup 6 0x4c00e88ab051223b414689170d26319c1428894803b05b407c84d5031a0d7c1138b0b059a04240d188530e5200d4063853a801b2c743d440078026001c00e800d030e003c01d88c31132003c017828b11990076003801c802b17144724007800213540038015001a061c061863d00561a5c2248ae90786199a00ac0070002019c0058023000e019c0058013000200540c1880f104e20a415a803700f620644db86f910260a1c4084015800e019c00a800a800f001c01780070002007c011c01503060824407882906aa014200fc0130b9a208c00180178992144c0798016802b005400f401b8b3200c41138c7d0a6d001e1568013049a000426a801b001a06040c380c30c7a039c0a781570d2e2ba40118027008207f42498a6d160e2d945138a3b0322068408a80071495006e156801f0036060c01288230086000a012c821101e12bc02a401b803e0ab400084d50d2e199c3348521002a07b4411805901ad00562e2881a8027004c0c180150026060440a88b103ce004c00d8015000202e200bc3d118120e8c25680c9085600ca00ac0130306005c009802901f20054012800b0ea209f447283e7095e234c4754025802e004c04d845d002e004c014801504fa13541f283e70071005e014801301f2000c00b80150036009425885c511c5009607c8003004a005a014c0130306004c0c0804b0052002c1f38002809700541a98013030200a41f380508053206c13f8826802b004c000818105ca05b40008ade8027004c0148868802700a4009800d030e22c400a88b7005622f4025800c802b03940c380151161012e0a7820e8053004c0178013001a061c4db8028807323ac0ca88e48057030c2cb840102d62dfc1f883fc802b0cec2578078802700544348013002a00ac01c81b51256012c5ff81ed06a60cc402d806d1265016e01284b10b8a24ea025c353009607b201cc015007100ae40780158056004c02d801500ba002c033c751000501761aa805d041201b445a405d88ba039400080ba80b7004c26a805b0a46017409580a080bb016c00a89bb0da21dec500405b86a2004c26a801500b6208c095800280b71354095805180da207a00ac01309aa04ac00a4045873623c2015c0450056004a022c0030016027402a80158002240c45f85231051004e009887b002a004c0454039800221f200ac80f0027003c00a88bd008a00e40238012808b004c01c800b00870f44264839b07460e942568c09009e1b0c064806707fd00e60218039083a0ad2021c043002b016c0098039008a294c00a804700a1016e1a8803913761b443bd869d008901462578908802b00e40228a530026034c00a875108e9005606989bb14a62af4399801500a20e6c4874051840a2422022c0450002245a022c03913762af43998013023610743378045008f1d440054045895e00044854039902a004c41389b7040d007e00088288027004c01c88b50006002c000801e8087000445f40398a4600e452989008073148c0008902802720540008829104e010c40f4001801e000401780130072006c6268047002600e400d80010006205c14482f1113100e602880390003003c0008045002623340238013052a205a023c1e30026230a000c0010026039409e804680af12c446340478026078c00088c28027016c009804700e60032023c05b0ee2004c02380650ee20ca40f6807b0cde1cfc3528075068a2bb4152404780b61dc40f1881b11d6087c02d81e310361dc447581e315da08fa009c05b0302016c0f18771002631344db80568027016c3b881e30006027400b81fd008e1cdc350805d067602cc00982a480cb01bc030c827051222a2009c01315da187c03786791211017602d877103c6000c00b809d008e1cdc35081fd10362394475860f00ca0c4c4688887014601fc10f405b80a20034061863d00b600341568ae9024203aa02dc06101be065a029c60d062501460f18766808b0614006401d803a205a01fc4b7026d00ee06285a315ad00e6155800c805f07d40064027819e227200fc4b1117e025c45e4019803212c40b6816115022d3c3208045149900360c3800d003e238c03584bb004e23ac0b680a714321ccc55e805b005e22c4044889d050e05c4443402f803e01ac0b680a711c612ec01388eb14321ccc55e805b082600340148481001e230c05888e5012a04a41864027803e009c45880a7001a01ac08f803711a1009e00f806b001e230c053800d0076009c44e806911a1007e01c806b068e003c25d8003005e231c46484b1007e23342098a1905160714399889901a22af400f8a1b118100fe0178039001e0034035803b00a20cf444c402f807201ac007800d0976000c19d8051007e23f4480802f11aa0224074403f80d600340078039067601440018053121e104c258806b001a003c01c833b00a20d1c25d81c509ba0344399873f157a1a942708593027e0c1418782a9011230cc01f887e80a30d1c25d811f055201440688bdc8073003400180391172032c3dd81508073003c035805d00e200e4466828b113100e601c80da80e3017400780ab00d6003401384bb0676014c01788d480730cec01c405d801e00ec02e813d01c9017601d80f700a70cec01c806a80771eec006c00d11da01ac0018911001e233c19d8903007312c41a38090801b01ac1aa8093001a) (ReplayFast.packedGroup 5 0x446d40178002245200ac0011225004e000889080230004412400580020012007c00116dd0036000812c80171a445cf400987a22eea003c5cd002d000e1af8227161629a406682450a760134578805e8003004c00380f900060e4c000801d001e003437f877300121d440054009800e003c00e8001002603e40018393001a002420d870504a61bfc3b980110017157c00540118972071c4b48044801b0a2403b88988013000c0048b47001a004c05f86110b8204cc0df85970e0a094c26f847b00221d440db401196fe0e8409280c8801b004c00380030726000400781d50006004c003839300020074144821b12f900260008013000e03e4001839300c9000e000801d000e03e4001800b0692003c2e2805703e10006008800107ce1354008800104122f2400340018022007400380f90006002c00486930cce19a40c185910b0a1a4c0018001001a0064011400d8026008434980630006003c633800d0c221e342e082a704ce03445f88867050a2192006c61d0bfe189401e4009800e007447187a90e661c7c20a84b101f2000c005800d001e230c008801300120f242d3886f0036227400f8015011a004c07a80ac803f275404f4011803e0044475802511ba007425c80070c9a1dec12981991212009c07c8b99008d00960138013000e0e4c454801d0df20a1444940118026001c00f8393004a004400f8013000e107407c8393003a0a3401480471136086c04788a28023007c00881830026001c1c9801d00260a4c14688670df221fa014c2b510cd0046003801301f2007c00084d50d2e199c0c680110dca002a008c4d5000e03e40c6801308ba0f4432e87530f7e004200fc01d001e001c07c801300f6007c46188cd118e12c40c1886b05760a3444c400d800202d400688e2804b060c10f401f800e03e4001800b00f60074012801f11d60ad4013c18310f5009600380f90006002c03d801d001e000426a80b703060ad4011c87309022b0c436401f800e03e4001800b00f6007c0118183000e000c000828d004d008e00982cd0292060c01186c90cdd008e00084d5110e1204029823c803f001c07c8003001601ec00e801f056a2daa00fc01306be001c07c80030016007411382b510de21cc08484b118d2002200ec0130002007443e8025003e2e5c48b401f8046007a012c001003a21f456e8001120612c40038003007e105426e873f0d4a007443e800f119e004c1d688df0046245c01682891155008e14a8006803f000456f801d82da001c07c84d5031a001c0008013003a0e4c4558209051a245a00ec001000e03e4001800b120612c425d841509ba1ccc55e8a1b11be))) (q (ReplayFast.packedGroup 4 0xa006c021001a0054334801100461a2c012828700521be400940118cd21a2c015801d00460d64012833f00521ad400c400d831a0084334866b058a089c0158359005e00cc30186530e5228a40c74003830e00c4002892b0316004401a800d003a006c0c18025032600640188003000900c60c38030806f00e40114031831600dc018802280730a3401a403784120012001c0030502008201ac015006a23ac0028189136e018201ac18b002900c6008828d002900a601b88ed002e00a4455803901f20014018891704fe00d201cc03711da20a41998005005224ac4554035806a22fa014c03711da026401b88ed01fa00dc476802904e222fa014c0170052001201bc18b002d00d60028829018a00d408984c507a21d641e38b37081617640dd403581ce20a2016c02d00ca087c40d40338cc614da018c59b135500be1138359067100b603288ea80531314024400f800a003c0108b97003e001400780210726008c1458014801f004413e801e801300143a8839b030600b4004842b0052007c39e8c4d001d00a61e88029005e013c1fc402f8746161a016c18100210006000801080570004006c00d0021000600080ae805300042df4027800202a2012c00110f1008e00088a68043000445d401f800223a200ec0011195006e000890c8033) (q (ReplayFast.packedGroup 2 0x6003802d000a002c000400783120002001c18b0003000400180250012003a001c9f5000600140068007125600841398022801b003c0068026801f007c1b680f9001e1bba006c0f90d2a1a4c0c18011001a0054345802514a6005a008c0130d2a0042009c6950d2600da008c233000a168c01140098012) (ReplayFast.packedGroup 0 0xc00089b70009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22562 : (runProg 6 (evenMask 217) (s22562,get4 s22562 0) p22562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h94 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s22562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),(R Z6817 u64 64),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R (R Z1976 u104 104) u110 110),(R u113 Z2927 113)⟩,⟨⟨(R Z166 u12 12),(R (R Z4938 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1211 24),Z7612,(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u60 Z2248 60),(R Z3260 u125 125)⟩,⟨⟨(R u24 Z363 24),(R (R Z5025 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,Z1411,(R u113 Z2514 113),Z3615⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5488,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,Z1723,Z2750,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4744 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R Z7009 u104 104),Z1042,Z1042⟩,(R u45 Z2084 45),(R u60 Z3000 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z4957 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),(R Z7797 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2307 45),Z3333⟩,⟨⟨(R u65 Z441 65),Z5208,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1463 u76 76) u124 124),(R u113 Z2553 113),Z3719⟩,⟨⟨Z900,Z5568,Z900,Z900⟩,(R u99 Z1801 99),Z2779,(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4814,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,(R Z7277 u64 64),Z1131,Z1131⟩,Z2159,(R Z3048 u124 124)⟩,⟨⟨(R u78 Z287 78),(R (R Z4979 u12 12) u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1342,(R u45 Z2398 45),Z3422⟩,⟨⟨Z525,Z5279,Z525,Z525⟩,Z1553,(R u113 Z2612 113),Z3767⟩,⟨⟨Z957,Z5760,Z957,Z957⟩,Z1858,Z2817,(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R Z7541 u104 104),Z1193,Z1193⟩,Z2205,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z332,(R (R Z5002 u12 12) u76 76),Z332,Z332⟩,Z1382,(R (R Z2461 u16 16) u64 64),Z3506⟩,⟨⟨(R Z561 u76 76),Z5367,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u93 Z1591 93),(R Z2675 u124 124),Z3854⟩,⟨⟨Z989,(R Z6565 u64 64),Z989,Z989⟩,Z1936,(R u24 Z2844 24),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4607,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,(R Z6856 u104 104),Z1019,Z1019⟩,(R u103 (R u99 Z2022 99) 103),(R u113 Z2939 113)⟩,⟨⟨Z177,(R (R Z4942 u12 12) u76 76),Z177,Z177⟩,⟨(R u24 Z1215 24),(R Z7705 u104 104),(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2269,(R u126 Z3293 126)⟩,⟨⟨(R u24 Z372 24),(R (R Z5038 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,(R u60 Z1417 60),Z2522,Z3620⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z5502,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,Z1737,Z2764,Z3990⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4750 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z7087 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2116 109),(R u60 Z3009 60)⟩,⟨⟨Z247,(R (R Z4962 u12 12) u76 76),Z247,Z247⟩,⟨(R u93 Z1299 93),(R (R Z7802 u64 64) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2319 109),Z3351⟩,⟨⟨Z459,Z5218,Z459,Z459⟩,(R u29 Z1471 29),(R u113 Z2557 113),Z3735⟩,⟨⟨Z920,Z5580,Z920,Z920⟩,(R u99 (R Z1815 u97 97) 99),Z2789,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z7370 u104 104),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2172,(R u60 Z3055 60)⟩,⟨⟨(R u78 Z291 78),(R (R Z4985 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1349,(R u109 (R u103 Z2419 103) 109),Z3430⟩,⟨⟨(R Z536 u12 12),Z5303,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u29 Z1557 29),(R u113 Z2616 113),Z3794⟩,⟨⟨Z967,Z5803,Z967,Z967⟩,(R Z1870 u104 104),(R u103 Z2821 103),(R (R Z4103 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4923 u12 12) u76 76),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1198 u88 88),(R (R Z7545 u64 64) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u99 Z2217 99),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z340,(R (R Z5007 u12 12) u76 76),Z340,Z340⟩,Z1394,(R u49 Z2491 49),Z3550⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5378,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,(R u93 Z1595 93),(R Z2680 u124 124),Z3863⟩,⟨⟨Z993,(R Z6723 u104 104),Z993,Z993⟩,Z1945,Z2867,Z4297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4735 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1030,(R Z6868 u64 64),Z1030,Z1030⟩,Z2043,(R u126 Z2978 126)⟩,⟨⟨(R Z189 u76 76),(R (R Z4947 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1219 24),(R Z7722 u64 64),(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R Z2289 u124 124),(R u126 Z3304 126)⟩,⟨⟨(R u80 Z390 80),(R (R Z5046 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,(R u60 Z1426 60),(R u49 Z2527 49),Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5527,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1759 u97 97),(R u126 Z2771 126),Z4015⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4783,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R Z7145 u104 104),Z1091,Z1091⟩,(R Z2133 u97 97),Z3038⟩,⟨⟨Z276,(R (R Z4968 u12 12) u76 76),Z276,Z276⟩,⟨Z1323,(R Z7822 u64 64),Z1323,Z1323⟩,(R u45 Z2331 45),Z3359⟩,⟨⟨(R u78 Z492 78),Z5234,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u29 Z1483 29),(R u49 Z2579 49),Z3756⟩,⟨⟨Z924,Z5701,Z924,Z924⟩,Z1834,(R Z2808 u39 39),(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z7494,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2182,(R u60 Z3062 60)⟩,⟨⟨Z300,(R (R Z4991 u12 12) u76 76),Z300,Z300⟩,(R Z1356 u94 94),(R u109 (R u103 Z2423 103) 109),Z3465⟩,⟨⟨Z551,Z5321,Z551,Z551⟩,(R u29 Z1567 29),(R u60 Z2646 60),Z3820⟩,⟨⟨Z971,Z5856,Z971,Z971⟩,(R u109 (R u103 Z1899 103) 109),Z2828,(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4927 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),(R Z7580 u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u99 Z2229 99),(R Z3234 u64 64)⟩,⟨⟨(R u103 Z344 103),(R (R Z5014 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1401,(R u49 Z2501 49),Z3575⟩,⟨⟨(R Z747 u16 16),Z5408,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u80 Z1638 80),(R u113 Z2713 113),Z3875⟩,⟨⟨Z997,(R Z6747 u64 64),Z997,Z997⟩,Z1956,(R (R Z2889 u88 88) u104 104),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4739 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),(R Z6951 u104 104),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2047,(R u126 Z2990 126)⟩,⟨⟨Z194,(R (R Z4953 u12 12) u76 76),Z194,Z194⟩,⟨Z1254,(R Z7742 u104 104),Z1254,Z1254⟩,(R (R Z2294 u76 76) u124 124),Z3319⟩,⟨⟨(R u1 Z420 1),Z5193,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1441,(R u113 Z2549 113),Z3706⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5542,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1763 u97 97),(R u126 Z2775 126),(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4802,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1111 24),Z7154,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2154,Z3044⟩,⟨⟨Z283,(R (R Z4973 u12 12) u76 76),Z283,Z283⟩,Z1335,(R u45 Z2385 45),Z3385⟩,⟨⟨(R u78 Z504 78),Z5254,(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R u113 Z2602 113),Z3761⟩,⟨⟨Z933,Z5721,Z933,Z933⟩,(R u99 Z1848 99),(R Z2812 u39 39),(R (R Z4083 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4867,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,(R Z7521 u64 64),Z1186,Z1186⟩,(R Z2187 u110 110),(R u60 Z3072 60)⟩,⟨⟨(R Z323 u39 39),(R (R Z4996 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1368,(R Z2457 u16 16),Z3500⟩,⟨⟨Z557,Z5334,Z557,Z557⟩,(R u93 Z1581 93),Z2664,Z3825⟩,⟨⟨Z984,(R Z6371 u104 104),Z984,Z984⟩,(R u109 (R u103 Z1912 103) 109),(R u103 Z2832 103),Z4206⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4932 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1207 24),(R Z7587 u64 64),(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2238,Z3243⟩,⟨⟨Z353,(R (R Z5020 u12 12) u76 76),Z353,Z353⟩,Z1407,(R u113 Z2508 113),Z3595⟩,⟨⟨(R u80 Z757 80),Z5425,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2726 113),Z3883⟩,⟨⟨(R u24 Z1002 24),Z6807,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R (R Z1971 u104 104) u110 110),(R u49 Z2895 49),Z4435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1008 24),(R Z6831 u104 104),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u103 (R u99 Z2015 99) 103),(R u113 Z2928 113)⟩,⟨⟨(R Z167 u12 12),(R (R Z4939 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1212 24),Z7614,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2253,(R Z3261 u125 125)⟩,⟨⟨(R u24 Z365 24),(R (R Z5028 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,Z1412,(R u113 Z2515 113),Z3616⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5495,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,Z1731,Z2757,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4745 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z7015 u64 64) u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2107,(R u60 Z3004 60)⟩,⟨⟨(R u65 Z232 65),(R (R Z4959 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z7798 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2309 45),Z3335⟩,⟨⟨(R u65 Z446 65),Z5211,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1464 u76 76) u124 124),(R u113 Z2554 113),Z3722⟩,⟨⟨Z901,Z5572,Z901,Z901⟩,(R u103 (R u99 Z1808 99) 103),(R u126 Z2780 126),(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4815,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R Z7312 u104 104),Z1140,Z1140⟩,Z2165,(R Z3049 u124 124)⟩,⟨⟨(R u78 Z288 78),(R (R Z4980 u12 12) u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1343,(R u109 Z2409 109),Z3424⟩,⟨⟨Z531,Z5298,Z531,Z531⟩,(R u29 Z1554 29),(R u113 (R u99 Z2613 99) 113),Z3773⟩,⟨⟨Z959,Z5770,Z959,Z959⟩,Z1859,Z2818,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),(R Z7542 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2210 u35 35),(R u126 Z3195 126)⟩,⟨⟨(R u103 Z333 103),(R (R Z5003 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1383,(R u80 Z2480 80),Z3519⟩,⟨⟨(R Z562 u76 76),Z5368,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1592 93),(R Z2676 u124 124),Z3858⟩,⟨⟨(R u24 Z990 24),(R Z6567 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,Z1937,(R u24 Z2847 24),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4655,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,(R Z6857 u104 104),Z1023,Z1023⟩,(R (R u103 Z2027 103) u104 104),(R Z2942 u125 125)⟩,⟨⟨Z183,(R (R Z4943 u12 12) u76 76),Z183,Z183⟩,⟨(R u24 Z1216 24),(R (R Z7711 u64 64) u104 104),(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z2270,(R u126 Z3294 126)⟩,⟨⟨Z380,(R (R Z5041 u12 12) u76 76),Z380,Z380⟩,(R u60 Z1420 60),(R u49 Z2524 49),Z3632⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5505,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,Z1749,(R u126 Z2768 126),Z3999⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4770,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1077 93),Z7100,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2121 109),Z3011⟩,⟨⟨Z263,(R (R Z4965 u12 12) u76 76),Z263,Z263⟩,⟨Z1304,(R (R Z7807 u64 64) u104 104),Z1304,Z1304⟩,(R u109 Z2322 109),Z3352⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z5224,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u29 Z1472 29),(R u113 Z2558 113),Z3737⟩,⟨⟨Z921,Z5643,Z921,Z921⟩,Z1818,Z2792,(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z7382 u64 64),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2176,(R u60 Z3056 60)⟩,⟨⟨Z292,(R (R Z4986 u12 12) u76 76),Z292,Z292⟩,Z1353,(R u109 Z2420 109),Z3460⟩,⟨⟨(R Z537 u12 12),Z5306,(R Z537 u12 12),(R Z537 u12 12)⟩,(R u29 Z1564 29),(R u113 (R u99 Z2617 99) 113),Z3799⟩,⟨⟨Z968,Z5806,Z968,Z968⟩,Z1871,Z2822,(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4924 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z7546,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u99 Z2220 99),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u103 Z341 103),(R (R Z5008 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1395,(R u49 Z2494 49),Z3564⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z5383,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,Z1604,Z2681,Z3864⟩,⟨⟨(R u24 Z994 24),Z6724,(R u24 Z994 24),(R u24 Z994 24)⟩,Z1947,Z2868,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4736 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1035,(R Z6873 u64 64),Z1035,Z1035⟩,Z2044,(R u126 Z2979 126)⟩,⟨⟨(R Z191 u76 76),(R (R Z4948 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1220 24),(R Z7729 u64 64),(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R (R Z2291 u76 76) u124 124),(R u126 Z3305 126)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5047 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u60 Z1428 60),(R u49 Z2528 49),Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1760 u97 97),Z2772,Z4023⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4784,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z7146 u104 104),Z1095,Z1095⟩,Z2136,Z3041⟩,⟨⟨Z277,(R (R Z4969 u12 12) u76 76),Z277,Z277⟩,⟨Z1328,Z7823,Z1328,Z1328⟩,(R u45 Z2334 45),Z3375⟩,⟨⟨Z495,Z5238,Z495,Z495⟩,(R u93 Z1489 93),(R u49 Z2586 49),Z3758⟩,⟨⟨Z926,Z5708,Z926,Z926⟩,Z1838,Z2809,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z4859,Z87,Z87⟩,⟨(R u24 Z1157 24),(R Z7500 u64 64),(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R Z2183 u110 110),(R u60 Z3066 60)⟩,⟨⟨Z308,(R (R Z4992 u12 12) u76 76),Z308,Z308⟩,(R Z1358 u94 94),(R u109 Z2424 109),Z3467⟩,⟨⟨Z554,Z5322,Z554,Z554⟩,(R u29 Z1568 29),(R u60 Z2648 60),Z3821⟩,⟨⟨Z979,Z5859,Z979,Z979⟩,(R u109 Z1905 109),(R u103 Z2829 103),Z4195⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4928 u12 12) u76 76),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1204 24),Z7581,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u99 Z2230 99),(R Z3235 u64 64)⟩,⟨⟨(R u103 Z345 103),(R (R Z5015 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1403,(R u49 Z2505 49),Z3578⟩,⟨⟨(R Z748 u16 16),Z5414,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u80 Z1642 80),(R u113 Z2714 113),Z3880⟩,⟨⟨Z998,(R Z6798 u104 104),Z998,Z998⟩,Z1957,(R (R Z2890 u88 88) u104 104),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4740 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,(R Z6984 u104 104),Z1039,Z1039⟩,Z2048,(R u126 Z2991 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4954 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R (R Z7747 u64 64) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2297 45),Z3320⟩,⟨⟨(R u1 Z421 1),Z5194,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1444,(R u113 Z2550 113),Z3707⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 (R u99 Z1796 99) 103),Z2776,(R (R Z4058 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4806,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1120,(R Z7157 u64 64),Z1120,Z1120⟩,Z2156,Z3045⟩,⟨⟨(R u78 Z284 78),(R (R Z4974 u12 12) u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1336,(R u45 Z2386 45),Z3390⟩,⟨⟨Z505,Z5259,Z505,Z505⟩,(R u29 Z1501 29),(R u113 Z2603 113),Z3762⟩,⟨⟨Z934,Z5732,Z934,Z934⟩,(R u99 Z1852 99),(R Z2813 u39 39),(R (R Z4086 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4869,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R Z7523 u104 104),Z1187,Z1187⟩,(R Z2188 u110 110),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z325 u39 39),(R (R Z4997 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,Z1369,(R (R Z2458 u16 16) u64 64),Z3501⟩,⟨⟨Z558,Z5335,Z558,Z558⟩,(R u93 Z1582 93),Z2667,Z3829⟩,⟨⟨Z985,(R Z6537 u104 104),Z985,Z985⟩,(R u109 Z1917 109),(R u103 Z2833 103),Z4207⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4933 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1208 24),(R Z7605 u104 104),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2242,Z3246⟩,⟨⟨Z354,(R (R Z5022 u12 12) u76 76),Z354,Z354⟩,Z1408,(R u113 Z2510 113),Z3596⟩,⟨⟨(R u80 Z758 80),Z5448,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2731 u125 125),Z3885⟩,⟨⟨Z1003,(R Z6810 u104 104),Z1003,Z1003⟩,(R (R Z1972 u104 104) u110 110),(R u49 Z2907 49),Z4455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1017,Z6833,Z1017,Z1017⟩,(R u103 (R u99 Z2016 99) 103),(R u113 Z2933 113)⟩,⟨⟨Z173,(R (R Z4940 u12 12) u76 76),Z173,Z173⟩,⟨(R u24 Z1213 24),(R Z7617 u64 64),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u60 Z2254 60),(R Z3263 u125 125)⟩,⟨⟨Z366,(R (R Z5036 u12 12) u76 76),Z366,Z366⟩,Z1413,(R u113 Z2519 113),Z3618⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5498,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,Z1735,(R u126 Z2762 126),Z3983⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4746 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,Z7017,Z1065,Z1065⟩,(R u109 Z2110 109),(R u60 Z3005 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z4960 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z7799 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2312 45),Z3339⟩,⟨⟨(R u65 Z447 65),Z5216,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1465 u76 76) u124 124),(R u113 Z2555 113),Z3724⟩,⟨⟨Z903,Z5573,Z903,Z903⟩,(R u103 (R u99 Z1809 99) 103),Z2783,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z7346,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2170,(R Z3050 u124 124)⟩,⟨⟨Z289,(R (R Z4981 u12 12) u76 76),Z289,Z289⟩,Z1347,(R u109 (R u103 Z2410 103) 109),Z3425⟩,⟨⟨(R Z533 u12 12),Z5299,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u29 Z1555 29),(R u113 Z2614 113),Z3780⟩,⟨⟨Z960,Z5775,Z960,Z960⟩,Z1860,(R u103 Z2819 103),(R (R Z4099 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4921 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),(R Z7543 u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2211 u35 35),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u103 Z335 103),(R (R Z5005 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1388,(R (R Z2482 u104 104) u110 110),Z3528⟩,⟨⟨(R Z563 u76 76),Z5369,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1593 93),(R Z2678 u124 124),Z3860⟩,⟨⟨Z991,(R Z6601 u104 104),Z991,Z991⟩,Z1940,(R u24 Z2853 24),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4659,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1024,(R (R Z6862 u64 64) u104 104),Z1024,Z1024⟩,Z2041,Z2946⟩,⟨⟨Z186,(R (R Z4945 u12 12) u76 76),Z186,Z186⟩,⟨(R u24 Z1217 24),Z7716,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z2273,Z3298⟩,⟨⟨(R u80 Z381 80),(R (R Z5042 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,(R u60 Z1422 60),(R u49 Z2525 49),Z3633⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5515,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,Z1755,(R u126 Z2769 126),Z4006⟩⟩,⟨⟨⟨Z35,Z4774,Z35,Z35⟩,⟨(R u93 Z1082 93),(R Z7106 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2122 109),Z3018⟩,⟨⟨Z270,(R (R Z4966 u12 12) u76 76),Z270,Z270⟩,⟨Z1307,Z7818,Z1307,Z1307⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3355⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z5229,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u29 Z1475 29),(R u49 Z2576 49),Z3739⟩,⟨⟨Z922,Z5694,Z922,Z922⟩,Z1832,Z2796,(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R Z7397 u64 64),Z1148,Z1148⟩,Z2177,(R u60 Z3060 60)⟩,⟨⟨(R u78 Z293 78),(R (R Z4987 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1354 u94 94),(R u109 Z2421 109),Z3462⟩,⟨⟨Z538,Z5309,Z538,Z538⟩,(R u29 Z1565 29),Z2628,Z3800⟩,⟨⟨Z969,Z5849,Z969,Z969⟩,(R u45 Z1879 45),(R u103 Z2823 103),(R (R Z4107 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4925 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R Z7551 u64 64),Z1200,Z1200⟩,(R u99 Z2223 99),Z3211⟩,⟨⟨(R u103 Z342 103),(R (R Z5011 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1396,(R u49 Z2495 49),Z3572⟩,⟨⟨Z724,Z5386,Z724,Z724⟩,Z1606,(R u49 Z2682 49),Z3866⟩,⟨⟨(R u24 Z995 24),(R Z6730 u64 64),(R u24 Z995 24),(R u24 Z995 24)⟩,Z1948,Z2871,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4737 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u88 88),(R Z6893 u104 104),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2045,Z2982⟩,⟨⟨(R Z192 u76 76),(R (R Z4951 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1221 24),(R Z7732 u64 64),(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R (R Z2292 u76 76) u124 124),(R u126 Z3306 126)⟩,⟨⟨Z406,(R (R Z5050 u12 12) u76 76),Z406,Z406⟩,(R u60 Z1431 60),(R u49 Z2530 49),Z3672⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5537,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1761 u97 97),Z2773,Z4034⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4788,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1107 24),(R Z7148 u104 104),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2150,Z3042⟩,⟨⟨(R u78 Z281 78),(R (R Z4970 u12 12) u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1330,(R Z7829 u64 64),Z1330,Z1330⟩,Z2382,Z3382⟩,⟨⟨(R u78 Z502 78),Z5247,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u93 Z1490 93),(R u49 Z2588 49),Z3759⟩,⟨⟨Z927,Z5710,Z927,Z927⟩,(R u99 Z1846 99),(R Z2810 u39 39),(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4861,Z88,Z88⟩,⟨(R u24 Z1158 24),(R Z7514 u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R Z2184 u110 110),(R u60 Z3067 60)⟩,⟨⟨Z314,(R (R Z4993 u12 12) u76 76),Z314,Z314⟩,(R Z1359 u94 94),Z2435,Z3488⟩,⟨⟨Z555,Z5326,Z555,Z555⟩,(R u29 Z1569 29),Z2651,Z3823⟩,⟨⟨Z980,Z5865,Z980,Z980⟩,(R u109 Z1906 109),(R u103 Z2830 103),Z4199⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4930 u12 12) u76 76),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1205 24),Z7582,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u99 Z2232 99),Z3237⟩,⟨⟨(R u103 Z346 103),(R (R Z5016 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1404,(R u113 Z2506 113),Z3579⟩,⟨⟨(R u80 Z755 80),Z5419,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u80 Z1651 80),(R u113 Z2719 113),Z3881⟩,⟨⟨Z999,Z6799,Z999,Z999⟩,Z1960,(R (R Z2891 u88 88) u104 104),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4741 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u88 88),(R Z6991 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2050,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z207 1),(R (R Z4955 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1260 29),Z7749,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u45 Z2298 45),Z3321⟩,⟨⟨(R u65 Z434 65),Z5196,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1450,(R u113 Z2551 113),Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5552,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 (R u99 Z1797 99) 103),(R u126 Z2777 126),(R (R Z4059 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4809,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R Z7207 u104 104),Z1127,Z1127⟩,Z2157,(R Z3046 u124 124)⟩,⟨⟨Z285,(R (R Z4975 u12 12) u76 76),Z285,Z285⟩,Z1337,(R u45 Z2394 45),Z3413⟩,⟨⟨(R Z509 u76 76),Z5267,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u29 Z1502 29),(R u113 (R u99 Z2604 99) 113),Z3763⟩,⟨⟨Z936,Z5743,Z936,Z936⟩,(R u99 Z1853 99),Z2815,(R (R Z4087 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4872,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,(R Z7539 u104 104),Z1190,Z1190⟩,Z2189,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z329,(R (R Z4998 u12 12) u76 76),Z329,Z329⟩,Z1370,(R (R Z2459 u16 16) u64 64),Z3503⟩,⟨⟨(R Z559 u76 76),Z5336,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u93 Z1583 93),Z2670,Z3830⟩,⟨⟨Z986,Z6541,Z986,Z986⟩,Z1924,Z2835,Z4219⟩⟩,⟨⟨⟨Z164,(R (R Z4936 u12 12) u76 76),Z164,Z164⟩,⟨(R u24 Z1209 24),(R Z7608 u104 104),(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2243,(R Z3258 u125 125)⟩,⟨⟨(R u24 Z356 24),(R (R Z5023 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,Z1409,(R u113 Z2511 113),Z3613⟩,⟨⟨(R u80 Z759 80),Z5449,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u49 (R u1 Z1679 1) 49),Z2734,Z3886⟩,⟨⟨Z1005,Z6811,Z1005,Z1005⟩,(R (R Z1974 u104 104) u110 110),Z2916,Z4538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4603,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,(R Z6838 u64 64),Z1018,Z1018⟩,(R u103 (R u99 Z2021 99) 103),(R u113 Z2934 113)⟩,⟨⟨Z174,(R (R Z4941 u12 12) u76 76),Z174,Z174⟩,⟨(R u24 Z1214 24),(R Z7696 u64 64),(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R u60 Z2259 60),(R u126 Z3292 126)⟩,⟨⟨(R u24 Z369 24),(R (R Z5037 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,Z1414,(R u113 (R Z2521 u97 97) 113),Z3619⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z5499,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,Z1736,Z2763,Z3986⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4747 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z7021 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2115 109),(R u60 Z3006 60)⟩,⟨⟨(R Z244 u77 77),(R (R Z4961 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),(R Z7801 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2318 109),Z3341⟩,⟨⟨(R Z455 u77 77),Z5217,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1469 29),(R u113 Z2556 113),Z3733⟩,⟨⟨Z906,Z5577,Z906,Z906⟩,(R u103 (R u99 Z1810 99) 103),Z2787,(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4822,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z7352 u64 64),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2171,(R u60 Z3054 60)⟩,⟨⟨(R u78 Z290 78),(R (R Z4982 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1348,(R u109 Z2411 109),Z3427⟩,⟨⟨(R Z535 u12 12),Z5302,(R Z535 u12 12),(R Z535 u12 12)⟩,(R u29 Z1556 29),(R u113 (R u99 Z2615 99) 113),Z3793⟩,⟨⟨Z962,Z5802,Z962,Z962⟩,Z1864,Z2820,(R (R Z4102 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4922 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R Z7544 u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2212,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u103 Z336 103),(R (R Z5006 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1391,(R u49 Z2490 49),Z3545⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5372,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1594 93),(R Z2679 u124 124),Z3861⟩,⟨⟨Z992,Z6713,Z992,Z992⟩,Z1943,(R Z2861 u64 64),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4734 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z6863,Z1025,Z1025⟩,Z2042,(R u60 Z2962 60)⟩,⟨⟨(R Z188 u76 76),(R (R Z4946 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1218 24),(R Z7717 u64 64),(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z2279,Z3299⟩,⟨⟨(R u80 Z384 80),(R (R Z5043 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1424,(R u49 Z2526 49),Z3635⟩,⟨⟨Z830,Z5526,Z830,Z830⟩,Z1756,Z2770,Z4009⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R Z7120 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2128 109),Z3037⟩,⟨⟨(R u78 Z275 78),(R (R Z4967 u12 12) u76 76),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1311,Z7819,Z1311,Z1311⟩,(R u45 Z2330 45),Z3357⟩,⟨⟨(R u78 Z491 78),Z5230,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u29 Z1476 29),(R u49 Z2577 49),Z3741⟩,⟨⟨Z923,Z5698,Z923,Z923⟩,Z1833,Z2802,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),(R Z7493 u104 104),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2178,(R u60 Z3061 60)⟩,⟨⟨Z296,(R (R Z4990 u12 12) u76 76),Z296,Z296⟩,(R Z1355 u94 94),(R u109 (R u103 Z2422 103) 109),Z3463⟩,⟨⟨Z550,Z5316,Z550,Z550⟩,(R u29 Z1566 29),(R u60 Z2645 60),Z3816⟩,⟨⟨Z970,Z5853,Z970,Z970⟩,(R u45 Z1880 45),(R u103 Z2827 103),(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4926 u12 12) u76 76),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1202 24),(R Z7556 u64 64),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u99 Z2224 99),(R Z3232 u64 64)⟩,⟨⟨Z343,(R (R Z5012 u12 12) u76 76),Z343,Z343⟩,Z1400,(R u49 Z2497 49),Z3574⟩,⟨⟨(R Z746 u16 16),Z5404,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2708 113),Z3868⟩,⟨⟨(R u24 Z996 24),(R Z6740 u104 104),(R u24 Z996 24),(R u24 Z996 24)⟩,Z1950,Z2877,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4738 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1037 u88 88),(R Z6900 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2046,(R u126 Z2989 126)⟩,⟨⟨(R Z193 u76 76),(R (R Z4952 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1224 24),(R Z7741 u104 104),(R u24 Z1224 24),(R u24 Z1224 24)⟩,(R (R Z2293 u76 76) u124 124),(R Z3315 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5053 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1440,Z2548,Z3679⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5541,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1762 u97 97),(R u126 Z2774 126),(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1108 24),(R (R Z7151 u64 64) u104 104),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2151,Z3043⟩,⟨⟨(R u78 Z282 78),(R (R Z4972 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1333,(R Z7832 u64 64),Z1333,Z1333⟩,(R u45 Z2383 45),Z3384⟩,⟨⟨(R u78 Z503 78),Z5252,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u93 Z1493 93),(R u49 Z2590 49),Z3760⟩,⟨⟨Z932,Z5718,Z932,Z932⟩,(R u99 Z1847 99),(R Z2811 u39 39),(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z7520,Z1167,Z1167⟩,(R Z2185 u110 110),(R u60 Z3068 60)⟩,⟨⟨Z317,(R (R Z4995 u12 12) u76 76),Z317,Z317⟩,Z1360,(R Z2456 u64 64),Z3498⟩,⟨⟨Z556,Z5329,Z556,Z556⟩,(R u93 Z1580 93),Z2661,Z3824⟩,⟨⟨Z981,(R Z6369 u104 104),Z981,Z981⟩,(R u109 (R u103 Z1911 103) 109),Z2831,Z4203⟩⟩,⟨⟨⟨Z141,(R (R Z4931 u12 12) u76 76),Z141,Z141⟩,⟨(R u24 Z1206 24),Z7586,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u99 Z2235 99),Z3242⟩,⟨⟨Z347,(R (R Z5017 u12 12) u76 76),Z347,Z347⟩,Z1406,(R u113 Z2507 113),Z3591⟩,⟨⟨(R u80 Z756 80),Z5420,(R u80 Z756 80),(R u80 Z756 80)⟩,(R (R Z1654 u88 88) u94 94),(R u113 Z2720 113),Z3882⟩,⟨⟨(R u24 Z1001 24),(R Z6805 u64 64),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z1969,(R (R Z2892 u88 88) u104 104),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4742 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u88 88),Z6994,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2083,Z2999⟩,⟨⟨(R u65 Z221 65),(R (R Z4956 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R Z7753 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2299 45),Z3325⟩,⟨⟨(R u65 Z440 65),Z5197,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2552 113),Z3716⟩,⟨⟨Z883,Z5555,Z883,Z883⟩,(R u103 (R u99 Z1798 99) 103),(R u126 Z2778 126),(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4812,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z7271 u64 64) u104 104),Z1128,Z1128⟩,Z2158,(R Z3047 u124 124)⟩,⟨⟨Z286,(R (R Z4978 u12 12) u76 76),Z286,Z286⟩,Z1341,(R u45 Z2395 45),Z3417⟩,⟨⟨Z512,Z5278,Z512,Z512⟩,(R u29 Z1505 29),(R u113 Z2605 113),Z3764⟩,⟨⟨Z941,Z5757,Z941,Z941⟩,(R u99 Z1854 99),(R u103 Z2816 103),(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R Z7540 u104 104),Z1192,Z1192⟩,Z2199,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u103 Z330 103),(R (R Z5001 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1380,(R (R Z2460 u16 16) u64 64),Z3505⟩,⟨⟨(R Z560 u76 76),Z5359,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u93 Z1590 93),Z2673,Z3835⟩,⟨⟨Z988,Z6543,Z988,Z988⟩,Z1930,Z2840,Z4227⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4937 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1210 24),(R (R Z7611 u64 64) u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u60 Z2245 60),(R Z3259 u125 125)⟩,⟨⟨(R u24 Z359 24),(R (R Z5024 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,Z1410,(R u113 Z2512 113),Z3614⟩,⟨⟨(R Z776 u77 77),Z5464,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1712,Z2744,(R (R Z3899 u12 12) u76 76)⟩,⟨⟨(R u24 Z1006 24),Z6812,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R Z1975 u110 110),(R u113 Z2921 113),Z4562⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22562 ok22562)
