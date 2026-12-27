import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 11142328842320922066958) (lf 100067235512366) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134705007206597) (lf 96768163627016) (lf 134705007206597) (lf 134705007206597)) (lf 7986913395)) (node (node (lf 3020038157) (lf 756694358199435294) (lf 3020038157) (lf 3020038157)) (node (lf 16577388723) (lf 139654083887216) (lf 16577388723) (lf 16577388723)) (node (lf 193520556818512) (lf 127552744914956) (lf 193520556818512) (lf 193520556818512)) (lf 140204310323383)) (node (node (lf 30238650327059) (lf 954873085252239432) (lf 30238650327059) (lf 30238650327059)) (node (lf 565315) (lf 1130531059349127182) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 140749300858916) (lf 16040911015) (lf 16040911015)) (lf 9445881521099733975230)) (node (node (lf 8486285992611741450374) (lf 6715371534432717832222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315480589) (lf 16845946950) (lf 7315480589) (lf 7315480589)) (node (lf 1135039063399415980) (lf 8707800059272789360708) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 97318524526761) (lf 123157382692916) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 1062957271447273480) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68727329169461)) (node (node (lf 25839664226315) (lf 1080956280485314600) (lf 25839664226315) (lf 25839664226315)) (node (lf 516157) (lf 9150593984532266614870) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 1153011674090078222) (lf 1876131) (lf 1876131)) (lf 141303956300021)) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1044925281758674980) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 1044931881714122790) (lf 136905372803303) (lf 136905372803303)) (lf 1157564758855909600)) (node (node (lf 128104984289445) (lf 138549069316126) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040681615) (lf 16846225512) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735783) (lf 134154378182736) (lf 140203907735783) (lf 140203907735783)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 140753058463752) (lf 1827019) (lf 1827019)) (lf 9298276040563618513108)) (node (node (lf 11745222791) (lf 12214255651) (lf 11745222791) (lf 11745222791)) (node (lf 2056383) (lf 138001863180296) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 8707908115977032499214) (lf 7852630117) (lf 7852630117)) (lf 2072827)) (node (node (lf 1368227) (lf 9150359758868735950864) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 1130531060959739942) (lf 14430036103) (lf 14430036103)) (node (lf 8855486620552901755048) (lf 1153049059096592422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178761)) (node (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1130534363923857512) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946257) (lf 17181884534) (lf 62129856946257) (lf 62129856946257)) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170917) (lf 123159530176596) (lf 12148170917) (lf 12148170917)) (node (lf 6510338079) (lf 8560036924712169029644) (lf 6510338079) (lf 6510338079)) (lf 69826975260727)) (node (node (lf 14026940559) (lf 14362001475) (lf 14026940559) (lf 14026940559)) (node (lf 16980091053) (lf 138000521592844) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 114361021104150) (lf 1892455) (lf 1892455)) (lf 9445872513900345000124)) (node (node (lf 8412490009117514285188) (lf 131951059927056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 1130512371275055172) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533805) (lf 140751448440912) (lf 8389533805) (lf 8389533805)) (lf 3211543)) (node (node (lf 130304007577741) (lf 9298275998224501112872) (lf 130304007577741) (lf 130304007577741)) (node (lf 7718215763) (lf 738668406630367240) (lf 7718215763) (lf 7718215763)) (lf 141303419363505) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 131403519221927) (lf 123156980039726) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497220) (lf 1062940778772611080) (lf 134154714497220) (lf 134154714497220)) (lf 16577880275)) (node (node (lf 106501) (lf 900827138461597726) (lf 106501) (lf 106501)) (node (lf 1107989974220161190) (lf 8265096218100487585864) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305041) (lf 17181016076) (lf 15101305041) (lf 15101305041)) (lf 9372063017957968363702)) (node (node (lf 47832447049751) (lf 1117002666804314179) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 137999849668628) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1153030367264423972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304359002353)) (node (node (lf 22542605918217) (lf 9371702681051725103134) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315431437) (lf 1130538759688732742) (lf 7315431437) (lf 7315431437)) (node (lf 69826572574827) (lf 129755526299716) (lf 69826572574827) (lf 69826572574827)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 132503030849705) (lf 139650057355316) (lf 132503030849705) (lf 132503030849705)) (node (lf 135254830145734) (lf 13959299080) (lf 135254830145734) (lf 135254830145734)) (lf 136905641320661)) (node (node (lf 25840603750411) (lf 11543085091) (lf 25840603750411) (lf 25840603750411)) (node (lf 516147) (lf 9372063005305799114848) (lf 516147) (lf 516147)) (node (lf 1892515) (lf 936845489046421518) (lf 1892515) (lf 1892515)) (lf 17249018103)) (node (node (lf 12819095695) (lf 1144037463741677664) (lf 12819095695) (lf 12819095695)) (node (lf 8412670170696942895236) (lf 1130537657895387172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803301) (lf 140749300875302) (lf 136905372803301) (lf 136905372803301)) (lf 3195139)) (node (node (lf 1400875) (lf 7379472340983537303592) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 15973179502) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203907735727) (lf 1153049061915164752) (lf 140203907735727) (lf 140203907735727)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 8265105215404137693238) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 792711609138135052) (lf 2056403) (lf 2056403)) (lf 9298262528114529304756)) (node (node (lf 9346855575561) (lf 954863182198366262) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400987) (lf 1269768) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 96768163627028) (lf 7852564517) (lf 7852564517)) (lf 2072701)) (node (node (lf 29140078370853) (lf 8264925050528321617936) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1130537658029604902) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 13154779204) (lf 7449976939) (lf 7449976939)) (lf 3326217)) (node (node (lf 11068532857727317475340) (lf 136350717116456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192721) (lf 1130534364192292972) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171752) (lf 1153055660595642472) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342663))) (node (node (node (lf 9740205152082650513412) (lf 10939924496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443154597) (lf 139652204838996) (lf 16443154597) (lf 16443154597)) (node (lf 15101321431) (lf 11812306956) (lf 15101321431) (lf 15101321431)) (lf 113038991888536552793096246)) (node (node (lf 114910844559501) (lf 15033983072) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228309023) (lf 1130517865075179532) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 13959299094) (lf 7047274535) (lf 7047274535)) (lf 14093884496544902529118)) (node (node (lf 30239724199943) (lf 8855337954478412857360) (lf 30239724199943) (lf 30239724199943)) (node (lf 127556839325892) (lf 13154345028) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389500973) (lf 16376004724) (lf 8389500973) (lf 8389500973)) (lf 3440925)) (node (node (lf 8707709976289488486564) (lf 9371756731943835041836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309215443) (lf 1107963581577674760) (lf 16309215443) (lf 16309215443)) (lf 141303419347121) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 131404458746023) (lf 139649654702126) (lf 131404458746023) (lf 131404458746023)) (node (lf 47834326425623) (lf 108863462883336) (lf 47834326425623) (lf 47834326425623)) (lf 66528306159701)) (node (node (lf 774698310208405636) (lf 11275624488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499305) (lf 9298167929425630068808) (lf 1499305) (lf 1499305)) (node (lf 827459) (lf 9003083041655174840332) (lf 827459) (lf 827459)) (lf 9372058511608756486326)) (node (node (lf 10256777044239291965446) (lf 1008922877850550356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 17181925396) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 130852890460196) (lf 66528037642313) (lf 66528037642313)) (lf 141304358904033)) (node (node (lf 1333122667058085924) (lf 7896017198347805163550) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1495254455284170764) (lf 16846028880) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 69826572574767) (lf 114362497499206) (lf 69826572574767) (lf 69826572574767)) (lf 3506473))) (node (node (node (lf 1409392645) (lf 3211639) (lf 1409392645) (lf 1409392645)) (node (lf 132503030833297) (lf 8265096207105371308084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1007711) (lf 140751447654408) (lf 1007711) (lf 1007711)) (lf 139104933028069)) (node (node (lf 96216999387275) (lf 11677319203) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564861) (lf 137998238859272) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 107761669537806) (lf 1990851) (lf 1990851)) (lf 16712114409)) (node (node (lf 1843359) (lf 6346436645261274316816) (lf 1843359) (lf 1843359)) (node (lf 12027664485213765386246) (lf 1130511269750145062) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899561) (lf 8560226090190170095654) (lf 136904835899561) (lf 136904835899561)) (lf 3293443)) (node (node (lf 7181033515) (lf 98967321215016) (lf 7181033515) (lf 7181033515)) (node (lf 1071978771065127054) (lf 16375570548) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943791) (lf 134155988795496) (lf 16040943791) (lf 16040943791)) (lf 3473723))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 116561655005256) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956932425629850) (lf 140746883760140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528440377431)) (node (node (lf 1224988445433233416) (lf 13422362691) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094074925) (lf 138004279394312) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 17181310996) (lf 15638241445) (lf 15638241445)) (lf 141304224719085)) (node (node (lf 88255274414894044026257412) (lf 9297969740255699828752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 114361021718608) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1044943977013116998) (lf 15906726059) (lf 15906726059)) (lf 3293455)) (node (node (lf 97318390292645) (lf 8265042157312772997160) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079633) (lf 738667307118723080) (lf 16175079633) (lf 16175079633)) (lf 132507192107241) (lf 3391821))) (node (node (node (lf 2885804043) (lf 954870333050617872) (lf 2885804043) (lf 2885804043)) (node (lf 65424633159703) (lf 138552827412566) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 107761535320076) (lf 17114587351) (lf 17114587351)) (lf 140204444672215)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (node (lf 8523341855) (lf 1130531059214909452) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 8707610890496253411364) (lf 7986798631) (lf 7986798631)) (lf 115457101795695841518534718)) (node (node (lf 88859811120682653817520134) (lf 9150539902853831098384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 876619) (lf 1130534361507938372) (lf 876619) (lf 876619)) (node (lf 139104127639725) (lf 140753059053672) (lf 139104127639725) (lf 139104127639725)) (lf 3359007)) (node (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135158293) (lf 91262015422472) (lf 64327135158293) (lf 64327135158293)) (lf 132506789224625) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 8781442908838841073806) (lf 9297978767246163886132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12617996332616565440534) (lf 134152230699016) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 68727597867061)) (node (node (lf 94567463469188) (lf 900812289283219496) (lf 94567463469188) (lf 94567463469188)) (node (lf 16711590057) (lf 9150593983432754987092) (lf 16711590057) (lf 16711590057)) (node (lf 1892581) (lf 96766552883214) (lf 1892581) (lf 1892581)) (lf 1693419988264583272)) (node (node (lf 19059081228) (lf 1008923977362178134) (lf 19059081228) (lf 19059081228)) (node (lf 97926681115941660810297348) (lf 138000521789476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 1153049058962374692) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 141303956250849)) (node (node (lf 11879653543) (lf 117658348077086) (lf 11879653543) (lf 11879653543)) (node (lf 14027382927) (lf 1130533262801600592) (lf 14027382927) (lf 14027382927)) (node (lf 13503521126143666995246) (lf 17181491270) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 1080961229026328720) (lf 109963377180726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810635) (lf 16509747208) (lf 1810635) (lf 1810635)) (lf 139104664461525)) (node (node (lf 10671497359) (lf 12080021539) (lf 10671497359) (lf 10671497359)) (node (lf 2056381) (lf 137999715434504) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 127552879132686) (lf 7315726437) (lf 7315726437)) (lf 1024123)) (node (node (lf 319523) (lf 9150341744470226436112) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 11141341222) (lf 15503794375) (lf 15503794375)) (node (lf 132506789159081) (lf 135251071254566) (lf 132506789159081) (lf 132506789159081)) (lf 3449251)) (node (node (lf 15772000427) (lf 9150395800859894513704) (lf 15772000427) (lf 15772000427)) (node (lf 7583965257) (lf 2097275) (lf 7583965257) (lf 7583965257)) (node (lf 17114718383) (lf 135255768875116) (lf 17114718383) (lf 17114718383)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 136352864600136) (lf 64324987297813) (lf 64324987297813)) (node (lf 138553499295956) (lf 8707601870102859120652) (lf 138553499295956) (lf 138553499295956)) (lf 69827109511223)) (node (node (lf 1225023080250834952) (lf 14227767363) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8389107757) (lf 138005084798984) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 15838576660) (lf 16443547845) (lf 16443547845)) (lf 139104664527069)) (node (node (lf 99517413499013) (lf 109960827043856) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 138004279984232) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1062963873080770640) (lf 1941613) (lf 1941613)) (lf 3457297)) (node (node (lf 130303739125901) (lf 9150539916047970631720) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178546321) (lf 9395339272) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363561) (lf 3391829))) (node (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512780695877238806) (lf 138553498501216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587295) (lf 8707800028486463782924) (lf 17114587295) (lf 17114587295)) (lf 140204310421719)) (node (node (lf 3556941829) (lf 16913031292) (lf 3556941829) (lf 3556941829)) (node (lf 12819226783) (lf 140747891376140) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 1044931881579905060) (lf 15638257863) (lf 15638257863)) (lf 141304358887615)) (node (node (lf 100617059360903) (lf 9150666003643397701648) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 140754334285892) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 140753461706862) (lf 139104127590573) (lf 139104127590573)) (lf 3490079)) (node (node (lf 61026049810447) (lf 138550008840236) (lf 61026049810447) (lf 61026049810447)) (node (lf 1531287650685304852) (lf 11006148616) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8892402629997261095088) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3228003) (lf 548869) (lf 548869)) (node (lf 11142328850567594852366) (lf 109962840309806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269653364932) (lf 891803990382395400) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 111830139851395719213236274)) (node (node (lf 139277) (lf 10603487262) (lf 139277) (lf 139277)) (node (lf 12819292327) (lf 138555109113976) (lf 12819292327) (lf 12819292327)) (node (lf 23623114832) (lf 129751768203276) (lf 23623114832) (lf 23623114832)) (lf 140204310192311)) (node (node (lf 47830836371475) (lf 963880284506996808) (lf 47830836371475) (lf 47830836371475)) (node (lf 581699) (lf 1130533258372415502) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 107763145932836) (lf 16577781959) (lf 16577781959)) (lf 9445881521099197104318)) (node (node (lf 8486322021408760414342) (lf 92369580261406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315529797) (lf 1130531063107223622) (lf 7315529797) (lf 7315529797)) (node (lf 1135037413930598572) (lf 9076734940747651481668) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 97318524526737) (lf 131953475846196) (lf 97318524526737) (lf 97318524526737)) (node (lf 122060220809414) (lf 140750642249736) (lf 122060220809414) (lf 122060220809414)) (lf 112434676557187077582389332)) (node (node (lf 17043571204103) (lf 1080956277062393896) (lf 17043571204103) (lf 17043571204103)) (node (lf 499763) (lf 9371954913417183887446) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 792724803412082702) (lf 1925351) (lf 1925351)) (lf 136905775554793)) (node (node (lf 1288063580368977934) (lf 1080987066810892384) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1026937276696404162) (lf 1130531060825522212) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404873) (lf 1071953479478394918) (lf 132506789404873) (lf 132506789404873)) (lf 1157563659344281824)) (node (node (lf 15637749925) (lf 139648580960286) (lf 15637749925) (lf 15637749925)) (node (lf 14966907023) (lf 15838961772) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 135253889826896) (lf 16175194343) (lf 16175194343)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (node (lf 3557187603) (lf 136351656640566) (lf 3557187603) (lf 3557187603)) (node (lf 2056415) (lf 140753326931976) (lf 2056415) (lf 2056415)) (lf 9298276040563618513076)) (node (node (lf 11745353871) (lf 12215148598) (lf 11745353871) (lf 11745353871)) (node (lf 1466539) (lf 138001997414408) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 1153049057485979662) (lf 7315693637) (lf 7315693637)) (lf 2089211)) (node (node (lf 1400995) (lf 9297933711458680799248) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 1062940781927301158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 1153051258119880742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211529)) (node (node (lf 59926403915789) (lf 117659019165736) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 1130538761970434152) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8781713156148537688168) (lf 62129856913489) (lf 62129856913489)) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16443154611) (lf 131955623329876) (lf 16443154611) (lf 16443154611)) (node (lf 8523604055) (lf 8707610877302113878028) (lf 8523604055) (lf 8523604055)) (lf 65428660084791)) (node (node (lf 114910844559503) (lf 15033172003) (lf 114910844559503) (lf 114910844559503)) (node (lf 138551150149804) (lf 1130511268005314572) (lf 138551150149804) (lf 138551150149804)) (node (lf 7449944167) (lf 1441814) (lf 7449944167) (lf 7449944167)) (lf 9445872513899808129212)) (node (node (lf 8412526037914533249156) (lf 136349106503696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 936856485035114564) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 15570698344) (lf 68727060930605) (lf 68727060930605)) (lf 3277079)) (node (node (lf 130304812884133) (lf 9372080988917983051816) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 747675606019325960) (lf 14430150867) (lf 14430150867)) (lf 141303419347177) (lf 3539287)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364932) (lf 1098969576328445960) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577880243)) (node (node (lf 368653) (lf 1008913529518686238) (lf 368653) (lf 368653)) (node (lf 12282405033) (lf 9371900862525073948744) (lf 12282405033) (lf 12282405033)) (node (lf 17248821469) (lf 8707908114877520871436) (lf 17248821469) (lf 17248821469)) (lf 9372063017957968232630)) (node (node (lf 10256777031044682629126) (lf 1117002671837872200) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630403) (lf 138001997414420) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841)) (lf 141304359002337)) (node (node (lf 57727112241189) (lf 94568603549726) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254455284219972) (lf 140754334302278) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 62129856929839) (lf 17181474884) (lf 62129856929839) (lf 62129856929839)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849681) (lf 8265042163909842763828) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568553951430) (lf 1044949469739221000) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664576213)) (node (node (lf 25840603750407) (lf 11544059948) (lf 25840603750407) (lf 25840603750407)) (node (lf 516139) (lf 9298276037806919712880) (lf 516139) (lf 516139)) (node (lf 1990891) (lf 11812323342) (lf 1990891) (lf 1990891)) (lf 16712130793)) (node (node (lf 14966841503) (lf 1135043453861691459) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1130538757407031332) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388489) (lf 8560172046994641551398) (lf 132506789388489) (lf 132506789388489)) (lf 3219847)) (node (node (lf 3154485291) (lf 6715398561528040243240) (lf 3154485291) (lf 3154485291)) (node (lf 999913480043151502) (lf 15972917358) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194287) (lf 1153051260938453072) (lf 16175194287) (lf 16175194287)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 9298122883533751631926) (lf 16308936883) (lf 16308936883)) (node (lf 1728667) (lf 9076437672385918910476) (lf 1728667) (lf 1728667)) (lf 9298276040562678857908)) (node (node (lf 44531361898509) (lf 1008913531129298998) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056363) (lf 1007624) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 1044926379994693652) (lf 15906709733) (lf 15906709733)) (lf 14020088513050675347516)) (node (node (lf 24741763391493) (lf 98965710602256) (lf 24741763391493) (lf 24741763391493)) (node (lf 40136939708425) (lf 1130538757541249062) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 1044942877501489220) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162383)) (node (node (lf 11068532865973856059404) (lf 138549740404776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15101206729) (lf 1130537662727225452) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171728) (lf 1153052362329145452) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3424585))) (node (node (node (lf 9740205152083120300038) (lf 9664225296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1098981675319574692) (lf 123159664394326) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843423) (lf 1062946278478807052) (lf 1843423) (lf 1843423)) (lf 140204444672243)) (node (node (lf 14027202705) (lf 16107044899) (lf 14027202705) (lf 14027202705)) (node (lf 8523341879) (lf 10403020812) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 2097174) (lf 7986864231) (lf 7986864231)) (lf 14093884496544902529086)) (node (node (lf 56628540203047) (lf 9150485859658302554128) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557309112518) (lf 16845930564) (lf 127557309112518) (lf 127557309112518)) (node (lf 110016824881924623630630956) (lf 2097328) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473693)) (node (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 140747017928712) (lf 14430134419) (lf 14430134419)) (lf 132507057660081) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 8855446057362144362542) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 114361021104136) (lf 65426781003799) (lf 65426781003799)) (lf 66528306159669)) (node (node (lf 79174300680324) (lf 11274838056) (lf 79174300680324) (lf 79174300680324)) (node (lf 16711606441) (lf 9372026963314640552008) (lf 16711606441) (lf 16711606441)) (node (lf 843843) (lf 1153055654421626892) (lf 843843) (lf 843843)) (lf 2039929)) (node (node (lf 1302683) (lf 1080980471888609364) (lf 1302683) (lf 1302683)) (node (lf 5704851525) (lf 137999849668630) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642281) (lf 17181212708) (lf 66528037642281) (lf 66528037642281)) (lf 141304224751857)) (node (node (lf 1333122667058085896) (lf 100066161770526) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14027415751) (lf 1044949473161969744) (lf 14027415751) (lf 14027415751)) (node (lf 69826438324271) (lf 8707800060372300988486) (lf 69826438324271) (lf 69826438324271)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 132503030800529) (lf 9150593965840568942644) (lf 132503030800529) (lf 132503030800529)) (node (lf 1558312547588390986) (lf 15570108424) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 139104933028053)) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 1548467) (lf 16844488712) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 114358739402766) (lf 1990819) (lf 1990819)) (lf 17249018089)) (node (node (lf 1843345) (lf 92368640737296) (lf 1843345) (lf 1843345)) (node (lf 12027736542807803314182) (lf 1130512369261789222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474212521) (lf 1153035864956862502) (lf 128108474212521) (lf 128108474212521)) (lf 3326211)) (node (node (lf 90068884478223274941366282) (lf 7379508369780556333096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770662473870) (lf 16846323828) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 17181769832) (lf 17114718439) (lf 17114718439)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 117661166649416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101305045) (lf 6125057699778824273932) (lf 15101305045) (lf 15101305045)) (lf 66528440377399)) (node (node (lf 10035389073414974177288) (lf 13423370312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 499765) (lf 129752774836232) (lf 499765) (lf 499765)) (node (lf 16443613413) (lf 140750776483860) (lf 16443613413) (lf 16443613413)) (lf 141304224719069)) (node (node (lf 99517413531813) (lf 9371756716550672252944) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 138002669371472) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 140750777352262) (lf 16040943819) (lf 16040943819)) (lf 3375377)) (node (node (lf 97318390292621) (lf 8855337967672552390696) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 747674506507681800) (lf 15101206673) (lf 15101206673)) (lf 141303419363565) (lf 3457357))) (node (node (node (lf 9597722763) (lf 963849490866397200) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579116744491030) (lf 139652339056726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038111) (lf 8707745985290935238668) (lf 14967038111) (lf 14967038111)) (lf 140204444672183)) (node (node (lf 115460667555987) (lf 16643981379) (lf 115460667555987) (lf 115460667555987)) (node (lf 12819292335) (lf 1062934733606715404) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 9002758795676143108132) (lf 6912794663) (lf 6912794663)) (lf 141304358953199)) (node (node (lf 88859811120685952352403462) (lf 9298113855443775946768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614411) (lf 1130537660042870852) (lf 614411) (lf 614411)) (node (lf 139104396091621) (lf 1071986465498316908) (lf 139104396091621) (lf 139104396091621)) (lf 3408159)) (node (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 11811340296) (lf 64327135043605) (lf 64327135043605)) (lf 141303419117745) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651726) (lf 109963242962996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104422856248672278) (lf 135251742343176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528306044981)) (node (node (lf 94567664820356) (lf 900827139132686376) (lf 94567664820356) (lf 94567664820356)) (node (lf 2039989) (lf 9298167936022699835476) (lf 2039989) (lf 2039989)) (node (lf 1925349) (lf 1107963581577740302) (lf 1925349) (lf 1925349)) (lf 206716307161204)) (node (node (lf 19059408916) (lf 1080981571400237142) (lf 19059408916) (lf 19059408916)) (node (lf 125908377215173) (lf 1130512369127571492) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487820840) (lf 1153051257985663012) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 1157564759124410608)) (node (node (lf 128104984289447) (lf 123155906297886) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040730767) (lf 1130534362313244752) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735787) (lf 127557308317776) (lf 140203907735787) (lf 140203907735787)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 1080961229026295952) (lf 116560447045686) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2056413) (lf 2097160) (lf 2056413) (lf 2056413)) (lf 139104664461493)) (node (node (lf 11745239183) (lf 12080930868) (lf 11745239183) (lf 11745239183)) (node (lf 1564851) (lf 91269867290632) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 129751902421006) (lf 7852597349) (lf 7852597349)) (lf 1040507)) (node (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 11141079078) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 17181229094) (lf 136904835670185) (lf 136904835670185)) (lf 3482023)) (node (node (lf 15772016811) (lf 9297969753449839362088) (lf 15772016811) (lf 15772016811)) (node (lf 5436416017) (lf 2097403) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017710) (lf 17181802604) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178821))) (node (node (node (lf 108862792384647) (lf 3408255) (lf 108862792384647) (lf 108862792384647)) (node (lf 11363464594523139899412) (lf 138551887888456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1826911) (lf 1153011673955860492) (lf 1826911) (lf 1826911)) (lf 66528440279127)) (node (node (lf 9731956877) (lf 14228676692) (lf 9731956877) (lf 9731956877)) (node (lf 1024061) (lf 138005219033096) (lf 1024061) (lf 1024061)) (node (lf 16443547813) (lf 1062977062656868372) (lf 16443547813) (lf 16443547813)) (lf 139104664527037)) (node (node (lf 125906229502117) (lf 116557896908816) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077023300) (lf 129754184507500) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584194667) (lf 1071971072335528016) (lf 7584194667) (lf 7584194667)) (lf 3522833)) (node (node (lf 97318390243469) (lf 9298113868637915480104) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898621072) (lf 1044912086343319560) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507192074449) (lf 3424597))) (node (node (node (lf 1155085) (lf 1080971122617221136) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 139653010145376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 9002947933666353479692) (lf 1843297) (lf 1843297)) (lf 140204310421687)) (node (node (lf 5704425477) (lf 17046683683) (lf 5704425477) (lf 5704425477)) (node (lf 17114325167) (lf 1130494775464869902) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 1062946280089419812) (lf 15638257831) (lf 15638257831)) (lf 140204310388927)) (node (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 936857584546742342) (lf 5436432453) (lf 5436432453)) (node (lf 1135039063399416036) (lf 140753998577782) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522847)) (node (node (lf 61026049777679) (lf 139649520484396) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308434414017740820) (lf 1062939679260966920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445818464107209818288) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 116559910174766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960574963908) (lf 936839987327189000) (lf 120960574963908) (lf 120960574963908)) (lf 16577896691)) (node (node (lf 3020038157) (lf 10940039198) (lf 3020038157) (lf 3020038157)) (node (lf 16577454263) (lf 139654620758136) (lf 16577454263) (lf 16577454263)) (node (lf 15101321425) (lf 134149814779916) (lf 15101321425) (lf 15101321425)) (lf 135805189939383)) (node (node (lf 47832446984211) (lf 1008916280780783688) (lf 47832446984211) (lf 47832446984211)) (node (lf 614467) (lf 1130537656418992142) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1153029267752779812) (lf 16577781927) (lf 16577781927)) (lf 9408965512754617893054)) (node (node (lf 8486322024707295297670) (lf 7379454321087469649950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 1130534361642156102) (lf 5436383245) (lf 5436383245)) (node (lf 1135039063399366828) (lf 1153035866970128452) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 136351522422836) (lf 132503030849709) (lf 132503030849709)) (node (lf 135254830145746) (lf 13288128520) (lf 135254830145746) (lf 135254830145746)) (lf 112434676557187077582389300)) (node (node (lf 25839664226311) (lf 1116985074618228776) (lf 25839664226311) (lf 25839664226311)) (node (lf 499755) (lf 9150666047623862812768) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 8560036925811680657422) (lf 1990887) (lf 1990887)) (lf 16712130805)) (node (node (lf 1288081174635470870) (lf 1080987068958376032) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 954873085387358340) (lf 1130533259848810532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789404841) (lf 1098975077242667046) (lf 132506789404841) (lf 132506789404841)) (lf 3162371)) (node (node (lf 15637815465) (lf 9371909846634584522782) (lf 15637815465) (lf 15637815465)) (node (lf 16040648847) (lf 15838699628) (lf 16040648847) (lf 16040648847)) (node (lf 132507192058031) (lf 17181573200) (lf 132507192058031) (lf 132507192058031)) (lf 3506485))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 138550679928886) (lf 7717969971) (lf 7717969971)) (node (lf 1826971) (lf 140753461166088) (lf 1826971) (lf 1826971)) (lf 9298276040563618382004)) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466523) (lf 114359611817992) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 1153055654555844622) (lf 7315693605) (lf 7315693605)) (lf 2056435)) (node (node (lf 1466531) (lf 9371720687753653223440) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1130533259983028262) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 1153056755678101542) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260681)) (node (node (lf 11068316684945203691532) (lf 123156577386536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750363153) (lf 140753058881640) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 9003074085033454960744) (lf 62129722695761) (lf 62129722695761)) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 734173610343907344) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12685058213) (lf 136353669906516) (lf 12685058213) (lf 12685058213)) (node (lf 6376054815) (lf 9002758782482003574796) (lf 6376054815) (lf 6376054815)) (lf 69826975031351)) (node (node (lf 11879456909) (lf 15033720928) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 1130512367516958732) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 130853695766550) (lf 7986815079) (lf 7986815079)) (lf 9335178535360133824700)) (node (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 1130517868833275972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584194605) (lf 15839133804) (lf 7584194605) (lf 7584194605)) (lf 3375389)) (node (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 96766552817672) (lf 16309199059) (lf 16309199059)) (lf 132507057856689) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 136351119769646) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184283844) (lf 140748628738056) (lf 134155184283844) (lf 134155184283844)) (lf 9224480056519836713138)) (node (node (lf 95117487743115) (lf 1080971123556745246) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499317) (lf 8855446071655795523656) (lf 1499317) (lf 1499317)) (node (lf 17248821457) (lf 1153049057351761932) (lf 17248821457) (lf 17248821457)) (lf 9150697582724241866934)) (node (node (lf 10256777044239291965458) (lf 1144024264971190339) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1663171) (lf 1269780) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 127554355527716) (lf 66528037642343) (lf 66528037642343)) (lf 141304358969585)) (node (node (lf 57727112241161) (lf 95668115193886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495239061718728716) (lf 13959913552) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 69826572574823) (lf 1153049061109858372) (lf 69826572574823) (lf 69826572574823)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 97318390276241) (lf 9298059832039456702516) (lf 97318390276241) (lf 97318390276241)) (node (lf 778323) (lf 1062963868517138440) (lf 778323) (lf 778323)) (lf 139104664576181)) (node (node (lf 9961376916589078724614) (lf 1008900885470511148) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 417835) (lf 9372081032898448162936) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 1107982274886811662) (lf 1925315) (lf 1925315)) (lf 141303956283625)) (node (node (lf 999903581552459918) (lf 86871082516496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 140748495478820) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1153029267886997542) (lf 132506789388457) (lf 132506789388457)) (lf 3227907)) (node (node (lf 3020251147) (lf 95668786282536) (lf 3020251147) (lf 3020251147)) (node (lf 1071971074081079438) (lf 16846274670) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718443) (lf 1153052360450097232) (lf 17114718443) (lf 17114718443)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 2056395) (lf 1152999579327774732) (lf 2056395) (lf 2056395)) (lf 2023543)) (node (node (lf 44531361898505) (lf 13422362659) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150015983770) (lf 2056200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 1441812) (lf 16443580645) (lf 16443580645)) (lf 1711436586065756220)) (node (node (lf 88255274378863047984037892) (lf 7822230214356251344912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 140748629696550) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 140750643134532) (lf 16040960235) (lf 16040960235)) (lf 3211535)) (node (node (lf 90673421238057828838834188) (lf 139649252048936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948553) (lf 1130538762775740532) (lf 16174948553) (lf 16174948553)) (lf 1657386792662138960) (lf 3457353))) (node (node (node (lf 9740205152083120300036) (lf 13087408144) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 1098975075497836556) (lf 17114603743) (lf 17114603743)) (lf 136905775538391)) (node (node (lf 936845489248256140) (lf 16107462768) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4228243487) (lf 16845471756) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 792724804888477732) (lf 7449927751) (lf 7449927751)) (lf 14093884496544902398014)) (node (node (lf 88859811120685952419553314) (lf 9298059812248247402512) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127557309112516) (lf 1130531062973005892) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104396091627) (lf 1062977067220303976) (lf 139104396091627) (lf 139104396091627)) (lf 3490077)) (node (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8929188018558074372242) (lf 91262015406088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303419314385) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 7010555477762724118670) (lf 9298167915131978907694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 1441800) (lf 65426780905495) (lf 65426780905495)) (lf 68727329415221)) (node (node (lf 774698310208405636) (lf 13087604776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039991) (lf 9372062992111659581512) (lf 2039991) (lf 2039991)) (node (lf 942147) (lf 1153056753933271052) (lf 942147) (lf 942147)) (lf 66528440393833)) (node (node (lf 1269907) (lf 1117009263874179139) (lf 1269907) (lf 1269907)) (node (lf 6778691653) (lf 747687708499165220) (lf 6778691653) (lf 6778691653)) (node (lf 62129453998121) (lf 8707908128071660404772) (lf 62129453998121) (lf 62129453998121)) (lf 141304224751841)) (node (node (lf 1333122667058069512) (lf 109961766567966) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14027415695) (lf 1130531063778312272) (lf 14027415695) (lf 14027415695)) (node (lf 69826438291503) (lf 127556637229126) (lf 69826438291503) (lf 69826438291503)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 797232803100295312) (lf 9298167918430513791028) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1827037) (lf 15838576648) (lf 1827037) (lf 1827037)) (lf 139104933028021)) (node (node (lf 96216999387271) (lf 11677491246) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548459) (lf 16844505096) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 9076734911060837531662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1153058410315284712)) (node (node (lf 15033680016) (lf 7379454313390888255504) (lf 15033680016) (lf 15033680016)) (node (lf 98531217821732469624815622) (lf 936839992360697894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 127554489745446) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 11745468587) (lf 7822230227550390878248) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 16846340214) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 130857722298476) (lf 140203773452463) (lf 140203773452463)) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 16980386013) (lf 792723703766220812) (lf 16980386013) (lf 16980386013)) (lf 69827109511271)) (node (node (lf 1225023080250851340) (lf 14227767331) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8389107765) (lf 138004547862536) (lf 8389107765) (lf 8389107765)) (node (lf 15906676933) (lf 13959299092) (lf 15906676933) (lf 15906676933)) (lf 141304224653533)) (node (node (lf 95119098552453) (lf 100065222246416) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 1441947) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 13960085584) (lf 16040943787) (lf 16040943787)) (lf 3408145)) (node (node (lf 95119232770189) (lf 9150485872852442087464) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 96766418583560) (lf 16174948497) (lf 16174948497)) (lf 132507192107217) (lf 3490125))) (node (node (node (lf 11476770955) (lf 963877532305375248) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578662) (lf 131956428636256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2089183) (lf 108861046964236) (lf 2089183) (lf 2089183)) (lf 136905775440087)) (node (node (lf 3556941843) (lf 16912769148) (lf 3556941843) (lf 3556941843)) (node (lf 12819292319) (lf 1130533258238197772) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 1153012775078117412) (lf 16040927463) (lf 16040927463)) (lf 141304358953183)) (node (node (lf 100617059377319) (lf 9371900831738748370960) (lf 100617059377319) (lf 100617059377319)) (node (lf 1925323) (lf 1130538759554515012) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 140753327489132) (lf 132507057823917) (lf 132507057823917)) (lf 3440927)) (node (node (lf 25841409253391) (lf 131952938975276) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287650685304900) (lf 108856348950536) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 9445818464107210014928) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715618958) (lf 116560312827956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116164807) (lf 17181310984) (lf 135804116164807) (lf 135804116164807)) (lf 66528305913909)) (node (node (lf 1171471) (lf 963862690173468712) (lf 1171471) (lf 1171471)) (node (lf 2039977) (lf 9150666041026793046100) (lf 2039977) (lf 2039977)) (node (lf 1990885) (lf 6125057700878335901710) (lf 1990885) (lf 1990885)) (lf 206716307161192)) (node (node (lf 19059408908) (lf 1117010363385823299) (lf 19059408908) (lf 19059408908)) (node (lf 117111478853765) (lf 11007123492) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 936845490657034278) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1157564759124410592)) (node (node (lf 15637749927) (lf 131951999451166) (lf 15637749927) (lf 15637749927)) (node (lf 16040681671) (lf 15570526312) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 129756331606096) (lf 16175194347) (lf 16175194347)) (lf 3408175))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 1080961228892078224) (lf 117659958689846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1810587) (lf 1062977062656868360) (lf 1810587) (lf 1810587)) (lf 139104664330421)) (node (node (lf 10671480971) (lf 12080144436) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 137999849668616) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 134149948997646) (lf 7047258181) (lf 7047258181)) (lf 1007731)) (node (node (lf 417827) (lf 7379472327789397770256) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 16845684774) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 8707908129171172032550) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795)) (node (node (lf 15771984011) (lf 100066832859176) (lf 15771984011) (lf 15771984011)) (node (lf 7584096337) (lf 1062977065811017832) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 17181818990) (lf 1974385) (lf 1974385)) (lf 3195205))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 40133315338247) (lf 40133315338247)) (node (lf 11363716799950764785684) (lf 139651399532616) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510338135) (lf 792724803277864972) (lf 6510338135) (lf 6510338135)) (lf 66528440279095)) (node (node (lf 97316511015053) (lf 14362001443) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 96768029392918) (lf 15369543845) (lf 15369543845)) (lf 9445872513900345131228)) (node (node (lf 125905692565637) (lf 117657408552976) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077006856) (lf 138004548419692) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8389501035) (lf 1098992670099800144) (lf 8389501035) (lf 8389501035)) (lf 3195157)) (node (node (lf 130304007577765) (lf 8855446054063609479208) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1107962482066030600) (lf 1728595) (lf 1728595)) (lf 132507192074417) (lf 3539285))) (node (node (node (lf 1140957195) (lf 1116971880478695440) (lf 1140957195) (lf 1140957195)) (node (lf 93696104730988573316399126) (lf 136355548954736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556818512) (lf 9076734909961325903884) (lf 193520556818512) (lf 193520556818512)) (lf 135805995245751)) (node (node (lf 5704687637) (lf 17046986878) (lf 5704687637) (lf 5704687637)) (node (lf 17114325151) (lf 1130511268139532302) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 1098975077108449316) (lf 16577847527) (lf 16577847527)) (lf 9445881521099734106334)) (node (node (lf 6715398561535624495238) (lf 9298275985030361579536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529803) (lf 13288824902) (lf 7315529803) (lf 7315529803)) (node (lf 9298240007368016167084) (lf 108864805060676) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178789)) (node (node (lf 11142112669538808283150) (lf 9372062976718496792620) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1531287650685190164) (lf 1098968476816801800) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 9445818464106941382832) (lf 3539297))))) (node (node (node (node (node (lf 548871) (lf 3342691) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (node (lf 134155184283858) (lf 11140382728) (lf 134155184283858) (lf 134155184283858)) (lf 16443662547)) (node (node (lf 3020005381) (lf 10603749406) (lf 3020005381) (lf 3020005381)) (node (lf 16577388711) (lf 139654889193596) (lf 16577388711) (lf 16577388711)) (node (lf 17248821471) (lf 135249326424076) (lf 17248821471) (lf 17248821471)) (lf 9372063017957968363734)) (node (node (lf 30238650327047) (lf 1080973874818842696) (lf 30238650327047) (lf 30238650327047)) (node (lf 680003) (lf 1130538755930636302) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959)) (lf 141304359002361)) (node (node (lf 1384489) (lf 9150341752166807830558) (lf 1384489) (lf 1384489)) (node (lf 7315529741) (lf 1130537660177088582) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 97318524493969) (lf 138550545711156) (lf 97318524493969) (lf 97318524493969)) (node (lf 135254360342726) (lf 140750776483848) (lf 135254360342726) (lf 135254360342726)) (lf 139104933028083)) (node (node (lf 25840603766799) (lf 783720904101576748) (lf 25840603766799) (lf 25840603766799)) (node (lf 1007677) (lf 9298276029010826690656) (lf 1007677) (lf 1007677)) (node (lf 1892547) (lf 1153012773601722382) (lf 1892547) (lf 1892547)) (lf 141303956300009)) (node (node (lf 1288081174635470862) (lf 1117015865977405536) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1026930679425286276) (lf 1130534359360454692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 1107982276497424422) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)) (node (node (lf 1044931881915957412) (lf 94569274638376) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040845455) (lf 16846258284) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 8707908152260916215888) (lf 17114734831) (lf 17114734831)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 139650191573046) (lf 12282405043) (lf 12282405043)) (node (lf 1728715) (lf 140753863868424) (lf 1728715) (lf 1728715)) (lf 9150688575524852891828)) (node (node (lf 1187857) (lf 900827140072210486) (lf 1187857) (lf 1187857)) (node (lf 2056371) (lf 138002668584968) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 11811340308) (lf 7852564549) (lf 7852564549)) (lf 2056427)) (node (node (lf 1351717) (lf 95667175669776) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1130534359494672422) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052578913616040) (lf 891820490170613828) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293449)) (node (node (lf 11068532865973856059428) (lf 131952670539816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843385361) (lf 140754334580840) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 1153052362060709992) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3293511))) (node (node (node (lf 79791760605864921497911300) (lf 9663963152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16443220149) (lf 138552693194836) (lf 16443220149) (lf 16443220149)) (node (lf 8523603999) (lf 936845488912203788) (lf 8523603999) (lf 8523603999)) (lf 113039213253971786519593014)) (node (node (lf 14026940557) (lf 15033172035) (lf 14026940557) (lf 14026940557)) (node (lf 4228309039) (lf 936833944040112140) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 17181310998) (lf 7047274567) (lf 7047274567)) (lf 2089087)) (node (node (lf 30239724216359) (lf 139647641436176) (lf 30239724216359) (lf 30239724216359)) (node (lf 114362699792580) (lf 13154607172) (lf 114362699792580) (lf 114362699792580)) (node (lf 8389501029) (lf 15973351534) (lf 8389501029) (lf 8389501029)) (lf 3391773)) (node (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1044913185854963720) (lf 14295916691) (lf 14295916691)) (lf 141303419347153) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 138550143057966) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 107763951239176) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 95117487743109) (lf 819747502097350696) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711606453) (lf 9150593976835685220424) (lf 16711606453) (lf 16711606453)) (node (lf 1153045214564942032) (lf 1153051256375050252) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9372063017957162926262)) (node (node (lf 10256777044238822162438) (lf 1144024269602144328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1728707) (lf 138004547862548) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 129753378816036) (lf 66528037642341) (lf 66528037642341)) (lf 141304358969569)) (node (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455284219916) (lf 13959651408) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 62129856897071) (lf 1153051260133146692) (lf 62129856897071) (lf 62129856897071)) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 132503030833321) (lf 9371846808334429126708) (lf 132503030833321) (lf 132503030833321)) (node (lf 778315) (lf 1107999865461932040) (lf 778315) (lf 778315)) (lf 134706483601589)) (node (node (lf 9961448974183116652550) (lf 1008913530458210348) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11585104751533025017898) (lf 85221546491912) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925283) (lf 140749300678670) (lf 1925283) (lf 1925283)) (lf 17249018101)) (node (node (lf 1302673) (lf 9150296708473952649232) (lf 1302673) (lf 1302673)) (node (lf 56630687899719) (lf 138000521805862) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 114360350015526) (lf 136904835899593) (lf 136904835899593)) (lf 3260675)) (node (node (lf 3154468875) (lf 7379481348182792060968) (lf 3154468875) (lf 3154468875)) (node (lf 1071978771065159822) (lf 16375832692) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773485231) (lf 129757942218856) (lf 140203773485231) (lf 140203773485231)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 9371954895824997842998) (lf 16308953267) (lf 16308953267)) (node (lf 1663131) (lf 936825693675880460) (lf 1663131) (lf 1663131)) (lf 69827109511283)) (node (node (lf 44531361882121) (lf 13423108168) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 127553751547912) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 135251742343188) (lf 15638241477) (lf 15638241477)) (lf 1711436586065690684)) (node (node (lf 88255274414891845003001860) (lf 9150395787665754980368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 138001864065092) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 13288996934) (lf 15906726091) (lf 15906726091)) (lf 3244303)) (node (node (lf 11068532865973856010252) (lf 7822320299542938452008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399313) (lf 140754334679156) (lf 14027399313) (lf 14027399313)) (lf 1657386792527921232) (lf 3375437))) (node (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 136353804124246) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 140749300662284) (lf 1827031) (lf 1827031)) (lf 140204444672231)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 1044920335097200652) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 91270471270436) (lf 7449927719) (lf 7449927719)) (lf 14093884496544365527102)) (node (node (lf 88859811084653856798556166) (lf 9371846788543219826704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1130533261996294212) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1071984266475061352) (lf 132507057873069) (lf 132507057873069)) (lf 3522845)) (node (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 17180033032) (lf 1744981) (lf 1744981)) (lf 141303419314353) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672326) (lf 127555160834056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 68727597867093)) (node (node (lf 94567664820362) (lf 900812295390167080) (lf 94567664820362) (lf 94567664820362)) (node (lf 1482921) (lf 9372081006510169096264) (lf 1482921) (lf 1482921)) (node (lf 106994141370981130044981282) (lf 9529622542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1693419988264583272)) (node (node (lf 1269899) (lf 1144030862041055299) (lf 1269899) (lf 1269899)) (node (lf 5704818693) (lf 1130494776941264932) (lf 5704818693) (lf 5704818693)) (node (lf 66527500509225) (lf 9003056033251550101540) (lf 66527500509225) (lf 66527500509225)) (lf 141304224686305)) (node (node (lf 128104447402149) (lf 116558836432926) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730823) (lf 1062963871671484496) (lf 16040730823) (lf 16040730823)) (node (lf 13503584177088541573222) (lf 129755660517446) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3342711) (lf 4630683653) (lf 4630683653)) (node (lf 1080961229026328744) (lf 9372080995515052818484) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1810643) (lf 16375513096) (lf 1810643) (lf 1810643)) (lf 136905641205973)) (node (node (lf 9731956871) (lf 1008913530592428078) (lf 9731956871) (lf 9731956871)) (node (lf 1548443) (lf 90170355646472) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 1153035863346249742) (lf 1876069) (lf 1876069)) (lf 2056315)) (node (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 14430052551) (lf 1130517866820010022) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803241) (lf 129753513033766) (lf 136905372803241) (lf 136905372803241)) (lf 3416479)) (node (node (lf 11611234443) (lf 8264952085320225423400) (lf 11611234443) (lf 11611234443)) (node (lf 6510223433) (lf 2097307) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 134156257230956) (lf 16040911023) (lf 16040911023)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 131954818023496) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353237) (lf 90169349013516) (lf 16980353237) (lf 16980353237)) (lf 69827109511255)) (node (node (lf 1225023080250851336) (lf 14228414548) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499757) (lf 138004682096648) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 15570108436) (lf 15906676901) (lf 15906676901)) (lf 141304224653501)) (node (node (lf 125905692598437) (lf 7379517363785671557136) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 2056368) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1044949474571255888) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440913)) (node (node (lf 130303739125925) (lf 9298059825442386935848) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353737) (lf 936825693675814920) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107185) (lf 3539277))) (node (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826975) (lf 114358605185036) (lf 1826975) (lf 1826975)) (lf 136905775308983)) (node (node (lf 5704425491) (lf 16912449603) (lf 5704425491) (lf 5704425491)) (node (lf 17114325175) (lf 1071941932861472780) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 11812503588) (lf 16577798375) (lf 16577798375)) (lf 141304358953151)) (node (node (lf 127005338443943) (lf 9371954874934276915216) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 140750642962500) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 1108016362028974190) (lf 139104396091565) (lf 139104396091565)) (lf 3473695)) (node (node (lf 61026049810471) (lf 136350985551916) (lf 61026049810471) (lf 61026049810471)) (node (lf 1531270608053633044) (lf 96768029392904) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 9445818464107210014896) (lf 3473761)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 117659824472116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 13153894408) (lf 135804653068487) (lf 135804653068487)) (lf 68727329300533)) (node (node (lf 17043571204107) (lf 1008898686447255592) (lf 17043571204107) (lf 17043571204107)) (node (lf 136351657132200) (lf 9298239993616737894484) (lf 136351657132200) (lf 136351657132200)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163)) (lf 206716307144808)) (node (node (lf 156134677839884) (lf 1144031961552699459) (lf 156134677839884) (lf 156134677839884)) (node (lf 125907571875973) (lf 1044925283906158628) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751456828358694338600) (lf 11812519974) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 1157564759124345056)) (node (node (lf 11879653541) (lf 136350046027806) (lf 11879653541) (lf 11879653541)) (node (lf 13624729743) (lf 15570264168) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 130855843250256) (lf 132507192090799) (lf 132507192090799)) (lf 3457327))) (node (node (node (lf 107763146522757) (lf 3449251) (lf 107763146522757) (lf 107763146522757)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1099005860212703240) (lf 1827027) (lf 1827027)) (lf 134705544077493)) (node (node (lf 10671480967) (lf 1008913530995081268) (lf 10671480967) (lf 10671480967)) (node (lf 1564827) (lf 16845766664) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 17181032462) (lf 7047258149) (lf 7047258149)) (lf 1007723)) (node (node (lf 1351843) (lf 8855211853688846254096) (lf 1351843) (lf 1351843)) (node (lf 15503909063) (lf 1044926383417786406) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 9003056034351061729318) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3383707)) (node (node (lf 8633859947400709554314) (lf 109962437656616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223377) (lf 1130533264412213352) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946281) (lf 17181868148) (lf 62129856946281) (lf 62129856946281)) (lf 3342661))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (node (lf 11363716799950764670996) (lf 117661971955796) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8523620447) (lf 7674593209172499939340) (lf 8523620447) (lf 8523620447)) (lf 66528440148023)) (node (node (lf 11879456911) (lf 14362632278) (lf 11879456911) (lf 11879456911)) (node (lf 16980091061) (lf 96767426265100) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041038983332) (lf 891803990382395414) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9445872513900345131196)) (node (node (lf 8412526040113757855906) (lf 123154966773776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614661) (lf 17181925552) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194661) (lf 1107999869354557520) (lf 7584194661) (lf 7584194661)) (lf 3277077)) (node (node (lf 103915728511117) (lf 9150593959243499175976) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 140746883694600) (lf 5839167571) (lf 5839167571)) (lf 141303419363537) (lf 3359063))) (node (node (node (lf 106507) (lf 1134986279256612880) (lf 106507) (lf 106507)) (node (lf 12282388647) (lf 138554572243056) (lf 12282388647) (lf 12282388647)) (node (lf 23623114846) (lf 1153035863212032012) (lf 23623114846) (lf 23623114846)) (lf 140204310323415)) (node (node (lf 10182981059645083369476) (lf 17046683715) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1144019320927797406) (lf 10403037198) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16040911047) (lf 1107982276363206692) (lf 16040911047) (lf 16040911047)) (lf 9445881521099734106302)) (node (node (lf 8486322024707362447522) (lf 9372080975723843518480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480645) (lf 13288562758) (lf 7315480645) (lf 7315480645)) (node (lf 1080994218402152620) (lf 114362363281476) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195173)) (node (node (lf 11142328850567594852390) (lf 98967723868206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470319301) (lf 140748494503944) (lf 134704470319301) (lf 134704470319301)) (lf 9445818463007429755056) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p29818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c662a6857a9e2f13547784f158476378c11e4de585e6379213fc27f05993c0627e8f009e273a1428e4f118a9a3732787ce850a3d3b2e765851c9e1b0504143850502fd3b560a08ed49e170fd43f987d9909a1f62784c05701be0312783c12102693c1609c81fb02dd0c6618083189e0704e40b84f018de61a1a769c4d31da53b8e27383329dab141476a4e658a9e1142407c749101e1472423c5b91cc1107e20f8ee28f1b1e3424b87b7100d20661d184509027117c73243b1908e204a1d6c3ad08820ec23a5c8450e951eb641988188ec721643d682ae8e8b1d8c40d87449daf13e476b4eff81ca07ba77ec2dd04d53bee235848e9c3b18143434837899615342e8857e8cd3050470e440d8cd220dc3c64409881210dc2064ef98cee109a194c30906513bde27b853e9deb111c22084209de7111c2104ef1861200ec1934eef83e61662776c60b0d113bae267853e9dcb0c2c2678ee49dd30f9c2284e53840e394a772c03b1dc93b9e02180689dcb0d841934ed7899e3b5a771c41d08a13b86237845088531d8c40d84289dbf19ac25a4ed98da21c6a0cdc19b0bca14fa3a3c7471db2165a41bc7b7106d3b7606f823a9003211c4008496830705040c14edb89f20d8426785428f7b1ef40324ed98fde2072036c5490b2d01ae2a6857e800301ac000806c9daf0d8429e4ed5850e060a769c6050da21902743c7670ee51ef674387bc9da304e4278827102e1077e09c84f302e1074e0ef81d305993b3e27e86f31d323b3625585ba9d973a04404433186060cc2214c3030f8a0cc2213c427087e10a2764c3e308493b1e30284d909693af61388ebc9d8b20340348ec38fde1d1a760c4cd0d62150a75fc6410496161275ec1391d791d3e419874e9d7b13a402781709d771814352868c9d73206c3b14eb79bb2049275ac46f066e108270ec0591c393ace23984249c5311d42d386fc8c970bec7144645887610d417b87008b0b192c24e86448b03161424d85809d631ae40428e710ad23abe0e58ead90a21e6641387989d57186430e8a669d5306ac1014ea78c0a190a142c60509b2190a140c28505020b320c2c2f505f20612752c499093616ea751cd9f1b3616fc6ce480f8f6e203a0a6c1370066070c0a64ea180e603126acc07301291a3e36186c10e391a2e34584a50d1d355e6ac8d5b0b7e355a74fc1410a0a0612195c30908a60caa74ec8630f6b0abc3dc87b49d3709dc42e87a9907e1ea274cc4fd0de61a2274bc1e903e206dc0494e9580e6024a749c3e50c1920be423882e9abb35746ab4e91828606dc01246f98df21c82747c01909693a36279833386060cca19ac30300a60cd2745c24705993a260a08501096925ce3c2874092a311ac1d5494d92e6254430b894c92e7186430e89728eff1dfc743c8470e853a163c288088f831f0442287408fb720fc3ed4d5d9aba1a546af4e83896a1b143048450909713d429f473790961cdc3f9847e907b213c34d87398e7220f2740c8450f8139fe09b814c8d971ae43654e7d8d8a181c2284e7b836a01dc0624e798c7a1b8273bc4730259026e23c82fd0e05025e04b800f013539d636184710d061c02739c6390c5612d2738c2d90ad21b3a737c6c108ae18cc3724e6d883639ae3f087749cd30dd436384750b5a1c0c15e85568dc71b0437086e30c0a134c25a472b8e861ca6005872b0e51399e361866b0e0210fc3064e6589021bbc731cdd70fe1398617d87049cbf12fc0a64e5d85ee1bfa72dc5f30475396634187209caf0ffc20084509cab11ec09a4e53828213ec0cd81809ca3093c1664e4f86160d8c27c83428e0b1b0c3824e4d86120caa725c309027e00f40124e49894e12641954e47899e0c8a722c4d50645390e26a832a8ebb211c3ae4817908a205a720c4dd007a0c9a3c1c8470efd1cd639a878280f3045c03c4e15818e04d23b8ce150ee138fe27f8507042d38f60ac80249c6f0e6471b4e2f9c5e1dc271dc58704351cfe3b8873f1c731fc42404e37872e086a71ac6c3030a140428287049c6706d4110821a9c63030c10d4e2f90b21fc2716c1b5043538ae70b84809c531b0c23a85b90e05389e0a08507030938963848a788ebf206c3af481590662052711c6050c81388636086e29c3f211c3de4e1d8a0e060a70dc7f10fbf21643ef4e198ece1fca3cbc84d0f2d385e6ee87f29c2b216442447e18e721f8229dc53b06d9384e3d1883f0ed11bfe36186fe9c230bbc5014e0f904a172a706c7a3107e213a705c1b5042d382627b853c9c0f133432184a50a79151e24c86888a8b151424c85469c0b1cf44294e0380f615646fc485789fa1a22412c85710b2208239dc73b1049379e16b8de69c03375c4244dff9bba37ce1698df29bfb0a24161821e9bf7050c0a282cc9bf306d40f64df7856a087a6fac5130b991b3635c86cc9be71ae430c86cc9be31cec3ac80d48ecf21343b34def82a60b740f34ded861a0c3c2284deb87be0fe26efcddf0b9d37a630784069bcf158c3674de5848e378e0da82dd05991ffe3be8785908a1e12393c7270ffe125a3cfc8270f3d1e6e42c879a9bc30f8c2034ddf90463776426884a9bb721643b84dd990c21de63fd87789baf216442b476d85ba07a239ec73d0ed93756040811d1ba703546e8c767109a1d524a0c08b010625026e7c557059211426e6c3750751) (ReplayFast.packedGroup 6 0x10927f5c05502f93fa633483ac9fa73f4c4274fe78b223f9617884670ddd3f8e168814904bd3f861de8e0e9fbf135c0b04f699c42134c7b4857e9d9b12947664e9d8d7619641208e9d0dd938ee41e8f1e8f2b027471d41c78ec61e540e34fdd89ae057a3d0c7790f413de622f8f789fb706ac0e54e0d8c4238327ecc3d50b5602ec1d74fd78e2a18d43704fd58b0e1bba7e9c7db07f13f461bb80b300f13f3e39887e89f9b19ec3408fcb8aea15bc25a4fa988c63ea27e4c2d50c421b327cace0f0b9610bc7ca88229f8f11f43ea88409f631154170846d0e160bdc71087010e0615c47d84f7388ca0bc432b8f731f053eae1708faa9f83023c7e04fc5836a088c05d85b905f6086a7e1c5910ddd3f0604680249f7b18cc7de437b86f60fd27dfc4671ef53ef617087150f6f1154370438b8f6e0e2a7ddc5130d39383616a8e0d0d993ee63d487749f5711547d54fb782fe389c2d983ac9f6b14040bf4fb38e1638827d8c4fd0dc53ebe1f380f29f5b062469047dd8ede1f727d5c7171f313ea632b86ec9f4f144c2e74fa587c6108a7d1c33f09693e860b382749f3f144c34c4f9d80aa00927cdc5911c1d3e662bb8e209f2f1f5423e4e0f9c1e1bba7cac7d1071d3ab675681c69f270bc43768dd9024d3e4627e86869c1b383412e4f8f9bfe216a7c6c42d07e93e2e13582c303d13e261f184029f0f185c3664f85885e0e3a7c1c6171e3d3e0670086cc9eff1ec44304f7d8cca1bb27bdc2eb1ef31964376425784ae07327b8cf7107193dde168808b1eeb03f408f4f739c021bb27b8c7d30ed51ede3db88529edf136c0af4cdf83ce06e42bd4c0382ea08525fac7590eed2fc666f8bf500a601445f84bf599be300c0278bf499bf010c022804719bd3db614e853c8f3f13cc0b7479389d201144228f0304820b9c101879f0f253dae2368700898f0fcc263421380aa084a7b4c4ab0c8d3d9e3b1879503953d6626e8f589ecb06046f281829ec700ec1924f6189ba3d7e01e8e4c8aab15540df4f5d805a01a27adc35f1c813d6601e8328901f00a427180cf0b86203c0334f5783f62112765c4e31d953d261c787e58fa61f920cbc1971e913d3e2678f4e90330e7c40c46ad899a1ab429e4f5189de00a40648f509eab00ec7124ec189f20d847604f5389de01140668f5183f6019c4b9c97302dd3d3e1b083268a0f141c0c047c183a20b32276c4ed008e00a406783330f8201920b1c4db02c53d3621a84249e970b746fc4ee187c63b823dfc7bf0e6a053a3a7c4f50e9d3d2627d84d1030606040b18de502c13d1e26e81629e8b13740b04f4383b60582422c4e9031a05ba109c213108915463f8847e80eb154403a4f4188fe1ebc3f94f3f8a0a060279ec24f1d253cee0dd84b49e7310fc22383ae830b06147984f3781e6009279ac445089e0eaa799c4a30af53cc623b812c9e5f155403ac075037d3cb627a84cb0ba214fa795c4cb0a7d3ca617b82cc9e4f178411d4f2588aa1b720b9c78b02e53c8e25c85c50a313c863048f009da7114c2024ecb8666170c7654ec78c0a1a847804eb190123a047464e798b5617ea263c4c7063139c623b82f50259397e15882888e5b1cb40574e5b89ee1aac2a14e1d849203ca3a7c5d90a791a8e27b86a31c391cb63a7872c9c6b01bc3944e25899e0c9a6fec4790259379e1798dfc9bab1cc43c54dcf89aa0c9a42cc43f088e0eaa426c209108b14040c04833886a20ca3afc75f001520fe2838342906b13e41a1483388720eaa416c2d71ba9209e16c8eb09037050471a48118d8e373a0cdc4cb0335201e1848ec6900b04dc72f48038d7239c23fdc6c11cf11fe60758e5a8fdf1c447124151826e05420a7c137029d05ce09c817282df04e40b7416d827205b2375c6bb0dd51bc635d86f08ddb1aec37646e98d761ba23f6c6b91bcd1b3e35c86ce8ddf1aec37747b98d423b4a3bdc7b90ef51dbe3dc876e8eb71ee43ad47b18ff61ec23eac7fb0ff11ede3fd87d48e671edc39947498f6e1d22398c7ef0e611f1e3f787c68ea31fbc3a847d3904e1f4a3e6c8270f991e3e413878e8eb3209c3ac47cb907e1f2a3d1c83f0f45180e42686028f5f21343d7472f909a1cba3e8c84d0fa1152e42c854a8f6721643d947a790b21e9a3f5c81b106906ce41981b28e4b21143924603905a180a2a5c8110a95125e40384968fd3201424b47e79006125a219c7ed08651f963f484328f671f9421947b18fd610ca3d7c7e708650abe3d982ae8f271ec4157472f8f5e0aba0d9c7930365002e397800a8e5b1cb400547258e4a002a398c73100151cce399800a83bf014c0ef418582820612749c6c51d250536262814c9c531b0c7144e8d80a63a3273bc1131ced39161848e449c870c247214e478612391a079c11501e51836362860c837f050c0df46fd8d861bf2380c6c30e011c0e3618702830305040c0417f828205fa0b1c13f02c5057e09f815e82c304fc0b0417d828205f2192c3090649155e36385568dc31b0437046df8d821b7a36ec6c10db90d0e185834284a7051412943ed861e0fb2096c11302591b9636086e49e3f0b6c366432786120c9a191c3090645211e23a88469ca701547294e7585ee39d204dc6c30135389e02c8e269c830c2472041f187c610820b8c4e902723c3c0b841eb83d60ad40f84f1d88720eba78dc5ab0bf1)) (q (ReplayFast.packedGroup 6 0x13b61a784ec8d7b01147ab454b8d7e152a301c6bd0c0506ce09d81b29def0b5c81d4edf88ce3bda5a6c2eb1dbd18d616f863495df0b6c08e479f88ea2d32074c0e915dd131e029879e806f00dc263419b89f6066a758c4771d612b761858adc9e8b00f47a2483f80b220fa796cdd708ce3bdc32684249e270ef42404f0f9c823c5c0f34f09891a0f6a77bc2f10dd93b7e2318f7c9d9711b417b87009d630be4061812c9d3f140c20e83429d1f3a3c25a86c50496378a747c1770b4a382a73fc0b9161939b6391864a95db117423f4aeb95da2bac2284dfd9cda0492601c3d1075e10e4247475f80de00c43af4bbd88fe2ebe73186ec97530bcc6014b9388f20bf438046358c6a1b7a5a8c5a7013501ce10b821b00e63e725a6c5b30cde1bf259ccb4d167229545a887110e16296c52b8959091a0f042b08d9c96a32e4c5a68b3914aa11b417d82fd132a0b941588e2116a2296a5cbc3c101a92d465018959014e123c1da83d114ae15845a84b939672295423682fb14060bf44ca8959014e0b9421b845308aa294452d808305b604743b2876f1bb62154093846514a610943388f8714b12d3659c8a5512b215645a6845514b62df60418b7b85b604743b788550d9d2d6e1e8848e969b2d342ac82fb14060bf44ca8959014e0b945a8c08301aa1d4c3aa8ddb0fa23e140934b4d967229542368959076a0f0452b8711091d2cfe02a8e9e963f2c7c1d74b3985fa395259ac5ad09691cfe39f8126965b020c08e4b1f9d42015c1d44b1d8cde3b7a58ac2fd08f2026c38085a11dbd2c3617e8dfc84f7280c0b38a3884f309ec1548278908b01144224aff89ca1a5428f4af784b2053a579c0531d9505be789816e95a73c3c0b74abb8c661b823dfc1a515cd1ef65be8b67068e2e322f8c4c704b21efa00dc01b1d1d0b1671586ce81c7038c5aa4161807205820afc4cb0d664152071cba30be22b24071815f1576111457984f90f7a161c22783a90bca1acc15f8445058a1ef42c3870515a52bce56480e302be179426581870a7e1acc55d415f8bca132c0c382b7087a07740af8af30a7e1acc370858095e717942658ace95a71234390415f899607742f2815f159f128c2bf415f899607740af85e50a7e18d42c047bd8bca132c0c382b7087a2ea42a68f2d0d621acc370857a858b061c26585e515cd038e07181871752213400d82c481c711142c3818715e6038c22787bd06c60eba3dec18701c6113c2228587076517c62f88ac9173a063459c45f197462b3c26b818703ba40f42f8803d004e00e40718ac915fe01045ce8b6715d62ebc83080c90f7a2c32567cacf1591038e569805501c52b3e5678b9c95df078404b4acf831e2c72071c0e315dd2aee596818916992ade55d8ab7159d2aee55d8b3f03122c7a55dc18d031e2c5255bcabb03162ada579c5e509f6416a577c1170226081c062416189ae07940b04ae78d563bda2f8c1dd1fbd068626885f10342150256fc7ff1cfd2b7608a8117028201640124ad3840e01544269068958b06240334aaf89420c9a498d05f12622b7c5a84931971a24c42f7906692632b14103822b044a082c0f9905f0bea24c482f8aaf070e2b4a498d05f15ba033c4984add8b7a2bcc57b8add15ce2bbc2778045108a3a148354931a0be24c41c38b349687119c0934b35968606345de4ac59e120e94109905f0b7a2d6c5cb8ac516f62cd42ee8b50966b2cd42798b9306a23ac48354b5b9e12417c56f85e120cd2b7e56f838716b53c265aa811702263c24827506b8972063428e5069889e111428383a8a0bf2d542f585e920be419e222843d0226037c2478134a0cb0b6c367505fa0be044c83283d1026941961ea905ea0c30d5c5b3450780b2141a407c359097e063c407505fa0c2417a831c113026941862eb8b54a0bf113c22283aea0bb02dc076475f8ebe03fa162c5010589416e2658540a0b319c4210505786160ea282ac5e30a7d24f6045893c9263022c49850538c4e1832162c141033a0b127c9c4671f250b1626582c50896153479684b50d621aac3064b0d898e2c32035c4d500d541462558582a09f113c22283a8a09b1534744504b82b2079a824c633080d411e0218062a08b05bc3ff814c903b1f1c40e504388c20a92820c30b076540fe1b081a695cf17cc2f78ae706b22bba3fdc45705be1fea81ec26902bd40ee045811ca0730c3c1858422a06f13542698402a06b11cc33b8424a0671b1c2a9c55308a140c61f18404a05f15cc2b684b4a05b18b431d84b4a057117c814cf791cc611fa813c6530c221a6a812c45d08be29ca811c4a50932191a7bcc2eb1ef14086806901f9c3211fa80ed00d2037386424047fd890603543ad87fca033111c2208424854b049c0e7ce2f08fd07260e782a50391405e6eb8ddb05e23f940938587013a0eca80ac46f1de60eca809c3e3202311bc807c3370845403616b80810239402e22f84611345175617e872080d71754035500986aa0d4c62050079b0a308c1ac8d8ca00b02dc1a083aca00712642518cf18b0617e25fdcbfb1a2a0634678500188de0d041d94fff8b72086210ec67108e21c0210cc21d057a08627fec46f08493fee05d85ab0456086a7fcc70d0ce238a27fbc671108d3fd638885a98b520bec3814ff38cb228e27f8c50502fd209e0d588269fdf0fac0794fed886e) (ReplayFast.packedGroup 6 0x195c7c9515985b6046a8aac2970182031c8ac82f5147e04a48aa8a09047627140b389c505361c746068ca700c2033452a83cd1a65456614682fea2af0ce41d651558182385417a8a3f052e28244e2816705361c7469450b39f9642cc25a40c1818e030409a51538d1219646bd51258b72087a75bc09b20fe1aa439140c19d620302624c2f108ce3adc7f24a4d818e01846244a49949a195c5244dd985e237627a5c3a5084d351616d8f4a8183030414b9124818328246a29153018234a40b3828d147d03066a28a0922a60a6c063871d0e46030452a8061051a454451f5153852e27128a8c1671801453e8638aee8bb7176c1b3514d90aa1b2a8a5c1d7059945268808c1ca11b375c5a64c49a11a295237ac68d0dea3e925f2cbe51892033c6545147886a10e41d9514597ca2f540658c12a28713dc38248298e7a20a28a0c6591f2544fe19b913d88de0ea289cc2c303cd35166a28199224b0a3464dca091e1a3fac51f829b14ee4454535865f224a266c0538109193535161468d4497ff2ffc6064d4594f209540638297138a282411d8a3f02ce0a6c53b9139181a018452a908d0dce19646a2868b079a0cdc1b585dd227711bc8535139818e1c740608a55226f018460351358996133440a513387da114259ac4750f3e2cd4381513188ca0bc45a681091d6d44be176911ea25b0bbc7d4512ba16a092416651298f4e1d92893c1b9216504b623b90b5025944967f58f30a24719343784dd9836a0854705809d0b0e37645a1427d9f7209f2890cc69182a0324655511f8b2242746eccdd91fc92c5617d8b149c6308940da82f91c61447623782f70d06442288dc2f721e1444e7da9112a2330e1c367511790b2108a88acff11c4e109a889ce271fd60eb25ffcbff03163102888c2fd0e1a43c240dc47905fa206a887d0bd221b0b0c135510b8d061c12884c5a70e09441e0da82df0aee0894372826903d138c62d58e30a20b193476f46358aee1c4c31a51038ece046a880cc6f019232ba375d0d30dd542be29a836a962b16d42d790ae903f026c2cd8b148e6b1cd440f50ff87be04246fe41bb837642ca87ec4470845429e8538422a1f70dd42d68556a1f30cdc1b350f78da637b481650f59bda1b8a7e6cfcd0a0a085a879c2bd03dd43c62d390d4a1df142c34c50ed84d643ae7208408963f11d42d38b1ea1d300ec20250e78a2e1a72872c3370759438e3348426a1c30c4c1c850df84923eba86ec14521611e567f287951685436e06390ba9e9737743b38aef0d9e01ec2ac8f4aa1b3214c39e8b2ca1af1b1c0dc82cc8247376c3cd81230ec54276233909ca08319cc82050d588ea1c0a6f8cdf10eed42d605f90b4a1a70ab40fb8274a1a30bb409350cf822a09246f150cd85b6431c08d50cb874a0e6c1b250c9814e0bb483b4fb79fd63eda863ce051e3d43163cc876aa187027458650c19f420ab40fe50bf82b23a5285ccfcb217212d285ec1ef0bd2079a85dceb1026942e629585f8a16f3d1420450b5817a009240dc81b00aa2c32820c4750e011f0616182b505921f02492c30d208122be125860c915b22b445784b49247248c49284b4a1670dd42ab50b184920092857c2dd1bc637ec12584b4a11b288453d908d018242b2137c8271411048e0fe826f024542b64f990ab85b215a436788530e7a40ea83ec68120f942a6304868ca14f111c1d450a5818604d27e6c2170bae086a79dc297046938f6281868c9a4f00ec1b647c19bf63cec16645d780aa060a060c2dd11ca1f042b780c10bae07742f585e90bca11d4714870305760dac1b6826b0672201a060c5750ade23944748b55079a169c8518e3d0bc603047478297147e282453b89c502ce42941b583370a0e29ac32f8d269d1f169c23a82f71f9a1c12060c5a708ea0bec8508e611d1e0302852ca3f14122714786909582ce347a71ec5a7079a11d432587030bfa282417b85390a4628fc0bf908b13891f0671e81350b4e0f3423a82dd0d86044c17e8b510f821c1438690949c7b239447483cd0b4e17e42958523026a11d416e86c302260bf48418705058606dc0dc84b50c0a182479880bf04d603cc71e4ed59c9a0db2060ce0b01823b52851c5350e1a17f2850c2fb1c59427e12582cca13b029c093509b8212048a84cc31b0c7e137a84bc49d09321a32498c22f03b624c43e050958bde0a341b5833706721a3475d905f849609aa40ad05f04d51e0640a8780a1270b346fd81b90969415e1869056a1070b7484147c185ba09843e0509180763932847c4750df9423614d87230c960a5c50489c5047604d41468b93147e3c34845c1671a51422615681fea10f01dc0df508582b207aa841c1e921030984166507f88f20bf4382507d8cf612d283dc3e5080541562b49054a0f33c7c3078408a0ef1194093507585ea0b32839c1b90aad3d0e01c8f42a0e31d9c596506f82121194092506d8ac20f046ef906b8ac21b3a834c7672019419e7a2836ca0c3161c0ff505f858607ba82dc1eb03de06d411d5055810a072a827c59d0b4612d2823c3cd0bf940f623783ae9ffb06d40f44fdf866e109a2cfc59f0b4a12d27cdc2ef1f35204e35d8812980711ac6014af3869a2bca2f8c4c90be13f0e2f48ed89f3b13a48354f5180963d427bec2ef1f852bfe25d8afe95ef132457b4f5787d63ff235fc02b208d))) (q (q (ReplayFast.packedGroup 6 0x468e3269190821b271414e8291021a29ea088c241234504360608a09144228fc53b82d30482468c3b28b2c800b0444002810ca35f0cdc1b551ad8d82115c1f188190845436686c8df2a3571d9c8c551a9a31638147e451a785ea03045108a7505a6020c59683c10ed61d6406a809d1e6146961cd8f309577115c55d425d81fa09728d1c6bb0cb21baa029c30300a546863b58759233f430c06a4dd5818e04d47588dd4a33b15648c2c60f0dc9460e30286889bab375470a510b85ee442a838c6130c36125a834c4f90969072e2b281ca9bab27cc5048dd5018228827edc6330db937567ed90711baa40ee3848b509fb73f6c586809d20d21d548c18a749fb703045108a091bab40346ea81ab05a21d944e28a7b0d761d8c1208291147d37561778a7a898f3f6c862903a80a7014c6ea84c6a0830bdc820507194f24614577876f10aa200c4f9420f85b641c203bc20f00ed466e17586651d362d32850c0f501f21cca374c5870c9a1ba2155c24d0599093e12786291d2508162dc90a0840308141558200a33337cc7008fa8a32f19dc76451958b821b3a8c9c76f10aa37ca8c8c46f1d91463e26784088baf13ec2eb518d88ee3b228c5c2d301fa046a706c0fd1c19380e16d87671bba380a3cac2f10f2946268b18e0520d541be174906ea30f21246f94e0395de380c3674017802e0034049514d9e5a1d927c7cf8f1f7d3d1e01e8f469f731da43d1825a84ef042423282771f72049212ece1304b918de31b84b495530b6c8a68aee954707b40f481638072058a550c01f0026024a527c30f0612100a524caa11492293a550caa11552197c5514aa18cb219945505185810227ca659ccb318ee0324614517588ce0bc4092515f85be18f422b86e496870bc45a151459bae3efa5fbcbf7043d445e10184b4a1b70cf41b5509f8c9a3f7a845c3371fd311bc88b40c1a1b60302633c587013a08625f2cfe90431128e25584a30d1929360a18141042d1e761ba8ee08afb135c2be46f182ee08622aac6650de109162d885b70969080e362909e80ef01dc2aa41fda28a2f9406480cd18cd030606080c7026a0a5c1468a0913e628fc4e281ab05ce059c1018b0d013a07f43ce87672115080e52680c1018e04d4504829b14ee0a3451f8297138a09140b389f301020b5c11a8a7b0e4219648af806114aa0f34101908b8182411e77b89f28407030412a80c70406033404b8c66848b059c17380c113e606ac04082d705be031c8ba879b201a07fc0fe876b0b0e02743cc809b1fb629ec23b8f310ab2196415e86df1c42025c1224c9b8a72411a526c0c7026a422c17e86e70182095414b828d1936282453c8a3f046a27145269150a2bf30047868c1aa11703040638297051a0a6c5048a3f046a271438e915f2115418632c8a3e82cb05948305183810a2e5a7d1c3af075a0dd47d1518187da20628bfc64d085541d61239074a2fb15843654bf58ef20aba068cbf501a13f3e6eb8ede83970b5c04081ab201a05ae86281ca82d305ac0b48fce8dd70b9c6eb87a70dd61d8a643c1ab03891e4639e8790848b239447484390766155c64385032059080e17786bb03561d943b5879b0ec61d643cc820303fa04f406881cb038a16542c9804503121314016814f0efa1e14781824511ce1c9a8bdc56518f145e628885cea2ef140c34451758eca403220dc65f07be042420d51738a0a1a22395c72b00d1431e863900ca29b1dbc8a65169a10e0b328a1c3cd215d440626984cd0be93eb6224843b08093e563b5879903913c9e3b282ef1bb64272750c4f52285030614b80c09bfb197c1ef8dd188ca37f269cc1b5044207a267cc3c105de16447ca4c5f8b5a45a2629cdd101b130e6750800d1d292fde33483b2926324c467c8fad182d24c65fb818d031e33b20bec5230bf1030686d80c08257062462f40c18182031c0be828d026a24c4041812a926327145048a3f02ce031c11d863514ee15dc36082dd0dbe1b9479387f90bde1c2421a843914f619641d78c3902523fac4988cef031e34d2095c113138a282451f8167018e08ec31a88e511d21b0416e862d0c7609a4131812b03a6326c86b8bd318a640b4030818f14aa148c630412b938a282451f816714ee031c11d857711ca23a415e82fd025204ac53d86592202388479387f921660eb471385031a7144065048a3f138a059c53d8a770cb210e461c806114aa0f341d583af1c4e215c69c4c3998723c34603417d81820a348ba817d0ae22714504829b14ea28fc0b382dd018e04d4041917722e60b7415d85d5025209ac0f2910117bd45de4e2855901c6282451f816711ca1b4436c916f14f616446bc8fb51a5145d6060857702fb2714504828d147e059c063917522e60b7415d82bd04d607b40ac8093002e05f468f5175938a28241468a3f02ce0b7413481e9057a45ce64d8d1ea2e311dc6f6516f8d822e4c04d847909fa43d2841c6c105ba420c0f4843d04d21b92680cc1d1a520624680514b85ba09848a54bf797ee062c600516d9c9a3d8401d81e68a0314042dd516b88ea1c0c38085ad20f945a62d9902ca2cf0b7431d85790dbd459627d853ea2ab020c08c40c18182455417c8e14a2c70b6c59651618b0e3f928aac0c122aa0bf470a515581824554141829722bf28fc7868a7b053629dc38e86591b8145761bf83f4a2b7) (ReplayFast.packedGroup 6 0x2dc2918181068a178c2d380c70e6b1b9c2de85968c131c342d384750c1242e22cbcd671aca347c6a48c150a9213bc01780450e8e0192036c06d19dd131666b866880db01b41cc85ed0bce17cc2d385bd0dce131474a803b10391316373825519c600ce6348d671aca33dc6b1803309c6152426281c30b2e1cd40a84ce39ec220766b38d4919c635946b18d4f09c615240288349066620742cb4d078212301a681ce2f024901b60368cef88f62c3409a4cd7a23a20fa603c461039e0492036c47b00da04d2132c26521011ee636182471e5101b63dc85ef0bd21c24386914b052e487c2d3847501860bf482b86c3046a07440368325064613648fe406d8d8611d42d382fd018641fc37385bd051a3edc03644bda41224d2036d057018608d40e8811305ba37ec1d484471b9a108c84b806d1c3a42d2036c23505ba37ec12a8027007e074c1258ebf096a13845fc8c07097a12fc0a7877d0f06205c405851d076e367c0368d9c897b342c6888d0319de341c25e8af2980f366c6868c3319ae361c8fc8db097f344ac5fc818b031e301a5fccbf9031a33ba895cd0d1866062469a41d182260b746fd81d102b244aa90fc0c3052e169c23a83a9088e41fc11a8365051a487c30284d90c81487e7b091fd1c9a108c84b51fd85ba00ec40a514b8b4e41fc384870d08ea1b0c281839f017e044c23d8459103243f4304834321730a348fe50a78b4e11d488e82f706861a043824e8385860ad41354e5b85ba396a666d2070be3347c6b48c151a92333467b81890be11ee672a847b0e12116423a85a720ae1b0c08982fd20fe429c16e8dfb0f7219fc33c90fd1f9637342fc84b51cb713442668f8a8f73429c741828d0b4e0bf4361811320fe1c24386909705ba193414b8e5b0bf21ee48a5826b058642e44ad896512c6487630b8e3aa173079c03d809d2411429e7418475051a169c83f811308f61c2422c870d0d8642e485390fd883a206285cc2fd20fe128c84b85830bf23a8414b85429d07169c83f82fd02260a3423a90570d8611ec87e82dd1bf63a0c19b867f0cf2373485c4e8385fa1b0c08982dd1bf6169c83f870908b211d482b870d0946425c74182dd0e1a169c83f82fd08ea48743468ea124014876125860506ce3d841354e83873e3a0a87ec5a708ea487419b90fd227d487614685a720fe044c23d870908b21c3436184a3212e160c2fc85230d1a182440c809709db353c6b38d5518d213b460a521b89a2396a90cd06f12a9485e1f18ee10726108a90ace4104d2102271ec705040638f2909cdfb216342c416652119956481c6668d67182a347c6aa802b1ea5483e0fd8d66a41b10e41d4520ba0860bb41748a00a4130efc3fe52079aaa30541aa8d48a40b359463481c319ed480e6b18c1506a2353a8fdc95523f627aa900d1fd073e0daa8ffc827131547f61e6913f1c7a0ea28fdc3bf010a1ff27d0c2e71f4147e61aa85f0854b26f44e1898308ca0ba415251f7888e0eca8a8c06122a147d686f90b4a3e71f5424151f194e2200c4f851ef88ba105a3cacdd71bb606d411182f30f2947b621b860ca3d7462c31bce8720dd18a63148636a2f30ee48bc4fdb88ae11d473486dd1c4239cc15885b30e053f5622b8fda9f2b022c2b28f951ded131e0458565098d158e7ea8be4838f158c0e351e9867e10aa8f3c4571ce61b828f2c17b0b6e08628e0c2db0ece377457786cf00f647028f1c61d239538067be8e0120d547860ba80bb0429477e70086ce9537136c3214a35864e1022518ca31153628d2518c6191461006e00c801b096947761cd8d6084a71274129401b8036008406251db8af218c436f460b8c16094a13bc2e904ed3dd61698f74a30f05244e2508982ce42247d041118222461a8cdc1092335007606381351d62031c00e823b1ad547660c68d28a3af020c6298b2ca3ab0cfc2134c2b831630aa2aac2eb0aa94276177909c9463185c518401d830e00728e9c1fb1a511e362378f2c82db04e43c6816c8dd71aec375405b8682016a088c2d5022147461f48450a39f19b41f48420a38f19b433a8fcaa3430fac07982c708a13a0e2818e829bab193434d4cd185c2189c370410d85c20b3200ec10d0c9627148d0810d1baa00741708cd114f1469e0ab81eaa343471c6b5516f89b2191a00ec0c7026a030451082d3165a020c8e3810d1baa007466887ef234229d2668c0c114420b4c596876f10aa46246f98a750e1a29da00ec0c11442469c1698b2d0eca031c00e916f08ae298407e8cd0803b2e4c04d8a09147e0b9c510824105fa044c3618a790d721d8c0d482cd0c16094c00e8011012643c40f681e70a9a473626b857aa34f030451082d3165a1dbc42a91a716a21c3453b8df30fdd472e16991caa38f031c8e38134a39709748c5458f9d0e432200cc01f00320312286c58f0a1a17328e3c0c1238e28828e4c5710af241f28b7c2fd0d86044c6fd916f1c41471e1698b2d1baa04341178a75010646861e091a0a38b19c476451c39d72043a8b7c57122dd2a6e30e8a9aa38315640f551bf88ea12d483e85b30e0946f63418ec8a3130b6c8c4410d821a38526ecc22102ea0bcc6ec4f1d886a3c728ddc22102ea0bcc70551b9983a31bc0678d60821b3ac408651b78d8a094416651b5803a004404951b39bb6375c3ca51b185a62cb22aac4630aa9)) (q (ReplayFast.packedGroup 6 0x13142fc84051e2e03b2262c4f9098a150a133c70d0e1201b401982a50b4e11d41ea83af06ee0dd421c8447075a415c8ab833b09da17e481b858304ce1b0c2d3847507aa0ebc22783ad0676455c2238439025e0cdc27685f906ea40dc2c18f6520ae17c416e80ed080e07643178e3d216622061728bf911022274683888e89db3b6c20244018fe61d9c77b898a854b00cc06f87090b4e00cc1ea847513aa0ea40368401088e10e42278dcd09da02ec02a80b920ae17e481b85830be2261404e8fa517f20a924eac03301be00cc1ea85a7080213b405b90a70176015405c809d0301165e1db8a5a89db10042d3803307aa02cc23a806d0e1a17bc2f185970752111c21c84c5130a150c75082b1057a07a427690e90131165e27c8edb0a8618fc204440180660f54200836b0b4e00cc1ea84010bde338a133c13f04ce18bc7e54401867200cc05980b708ea169c1ea905700da1b0c2cb836d06360c744ea85e916aa100438480db155e160c2578ccda1be0092557c2dd221e099e2f48b550d8604fc8488fcb05761bdc749426184ce392c1308fae93ab169c1ea80df0bf1100620083ff1031165e01985e30e1a17bc2d383d50176015406385bd1db60d143738596806711ec0198134930b3904202496d965a251a40ec62f1d25190615d8e9280ab015479f46099e8a1012262c439088e18fc2678402897b003c00680c4806700cc586427b81061ff2131c4bd010624d2019c2630be617b42f3806d0e1a169c83f8399079a11d437385bd04f6390412a8fa5051a425c778803284f7169c37385bd1039098e58685a708ea1c34384806d04f6098c6e68641017e030c79f905720fe193417e81130d86437c3048e41098a0b746fd812d007642f4161826b0c1e2fe44b683b71f1525b64eb8e3b13a9203e1df896c898b08d426284d50bf118261d48439088e1012262c23519e1098e2d38641017e030c79f847520ae41fc17e81130d86140c30483430cf248541318401098a2abc8fa44c580260c8401d84b5098a15bc8fe44c5846a099e6b18c69182a33dc68f8d551ace01144074263a1be044c204863f04c6099c2628dfb012e00fc096464188ea0bf475085430c7e463a13dc27b00d917c616e8f28898b0b74849427b88ea169c82b907f0e1a0a3413d836d24020c7425991f484f71c342d384750a4609ec1d486f5088e10e4317840684f70cdc76d8ebb081106069058d631a3e355460a8359130901b614b85a708ea01b41ea8181075e0dd41bb8641045608c40df85ef0bd217c41d684c5089e111c1b787090e1a16f41468e7f065a11d406380e504f51d1e77b89f684f71b9c13d873597f21d1c1db89be84f71b0c3738f6104ca0b9437b84251f6e1d1c85890a9221a3434230847f0fe2376c4d686951a6a361c619835504f519060c085f10b4e01b41ea83ad098a11d41d783770e1a03b432085f91c8a05845fc92108c83178c72384f90a8613442668e5b0132009c66645f18b4e01b41ea81810be208cc29c873501d917c62d3806d07aa06041d6833706760cb423a87090e1a17c4730870520fe3cfc17b86410bde08c485c4fb7854e34342308c0708fe1fc46ed87df0f663edc4f882d914e13ede2098fb6a21b3434230847f0fe21fcc6ed8ddd0d9a43fe522906f14e142e61b68f6117f242c685489c91386197c4de464180da0f540c080ed0b4e190439ac5f91b620db2320c06d07aa06042d384750be20eb419d8e611e7e0d14063870d0bc63b6c39a45f180da169c1ea8181075a1c2438685f10bde08ac32050a99a1a118423f87f10fe6376c3ef8ddd23e23ede20b906f07be28ea4d6ca4320de29ba320c33b1e7e193419b836d1ec20a340978bf91a1a26b44e189c1137a118417690fe8be31bdc03683d503021c3407685a7075a0cdc19d9157068a11d41d78377089e415c1468be51f6e1a3412586050c8209ac16e8099004e00ec2f84181852e0602840c7671ded1d1e63b8d9d1b3e34bc6cd8c290a9213bc0c6804500521d1c0314f8b9b22366c1a88c289e7f11d47db8f3f05ee1c120c0c06d01be0602304c6c3214e1822779c2dd1f1538be77983a89a1b26644c9899f0cbe267c4d0921d132d190625980390132009416e81d5236d182640c850321fa42a20c0c06d07aa169c0c085f90c1239145aa80b3016e02ec05c847520ae1c2406d8e2f075237342238d0d0b060b747948fb70c81343625084d71a1919062d3806d07aa11d43868709017202ec05b80b30302182406d8e2f0752111c6e685f916aa415c361858305ba420425284a90a12190437b9091221a079a848c2dd03ae0564858508185ba2d54384870d21020af437b81e7027e3f2c13488aea1030b7436187051bf6388c7e5824b0406075c1354f298d860bdc6fd8e8e9c5f169c2fc8e45013a13148538e2e9d7f35546a4838518d138be9058d631a3e30549038985831a2612304c06d030211ec3044db189aa4242304c3d50e1211641b585a70bf22d5438484750d860e7c19b88190c121c1415882bd06da1354726916d002233be2c184ab07d9060603685a707aa1c24386818119dd344615d82b104d533be72380b3016e11ec22c847520ae1b0c06d8b5519de13b2686c03f1c3a0092677c4f9106a20642a183eb0942134401f8024830301b42d383d50302338e06d84ec83031c3476d806d0176) (ReplayFast.packedGroup 6 0xcc23d868f0e3a01dc87b88331de609840a981be8253098c2f080230ba6168c2ef85d900da00cc23d836d0e3a099c0944c119a960d2c6a842638536098a44ec89d064925be25a81b92165098e011803308f625bc13149ab92d624d2131c02308f600cc38e857700da11dc16e826307660eb421c85f3130e09a40f482bd1e6124d660f8e1d1865098e011847b00661c742bb8c1100da098c2f985ed1d62098416e82971e620af40f48f610179098e011811308ee11ec34780330e3a01b41d783750aee10e44c38c17045e17bc608910704c209a41bb86c905ba07042de828d1e620af485e80931102140c5fc8263126a34bc6d18d9f19d207ec13889aa982f15dc16e85f9111e13e487b4c1180da11dc011803308f60f348ab83af087211341ba837705ba11dc089871d0aee01dc44080931c79303e60b8c0f06923042011c29b0045343624c8342804701b423b80231a1a457c31e85e70ba60ebc492c4470872101a133c3cd08ee1c748af863d08ae174c1d78447080d008e03680230ba6099c2f383ad0bd2178c7588261052e06fa133c5d308ee179c1d78375124a178c8ab836d09aa160c36882669acf0db4133c2df04ce3d84009905f205d2ebe16b811a935f117c376498785be1b924abcf9710c10fb65d7848084c339c4713407785be0982011ceb11e760a6c14b847b00da00cc38e80770b3a168c2ef85d91d62008c0df828d1f69008e23d868f05be11dc0898f3106d60db415d839d066e3d1413586d30c5a43dc228802307d901de14d829700ed098687b86e480ef3ac4036803304c20f342f6847b0e3a0b7c347809708ee044c4c381410a0e0ecc21c837506ee1b9487b80772242480c4ab4987930e18ec19180bc930f0b7c79882bb04d63d1405e426188f600cc38e82df0d1e01b423b8113075e0eb42fc843906ea13e437290f704d205042f88890837f355460a8d631a3e063449a40bd8432359c60a8d491ac632ac68f835703f606344d74077a3ca06fc05e406d88f600cc03685d304c201da447c13f1c75182616e81e9217e07b2094c30905ba3d840f48e97057a182203bc47b026a0a6c094811300ee0b7403683a70bc216742d185df0ba600cc23d871d0d1e420c6fd90f71de63d8477981d51d7d01de23d8135053604a4089806d00ee168c1d2809d006611ec38e868f05be02f41018689084e223a4c0c987130240ac4c44e7f888611341d44e6185b627e271ec13f028642f2036c47b00da04d240ec24b10390a961ab8d7e817b044c83a406d80da00cc23d82a5017a0a6c4b7c71d0f0315dc8af42a58bce09868af829b0e3902f605f80bd018601b4019847b05360a5c146871d046a3fac8af863d0bc6102404b826080db0a6c03641d1861e12c42538e3c80db11ec09a847b054a00cc38e857712de11dc09485f320ae1a3c0e88225045e17bc36481c100da02742de828d1fd6098e5fc8263076e366c6858d9f1852367425c802d100a15243c0856a92df11ec4b781349c7b1a24215496f92de11ec15280c300661c742bb806d052e0a347f58e3d0bf20e64730496b92d6361c1a58d949cc3305468f92031ac606344df4e3d8bda35524b7c47b054a00cc38e857700da0ed42fc8e5b076a0b7404e8297051a150c27c84ed0dca09a40f5807b12dd38ee0a181e89c3b0d24612496b86a20d5c6be495792ae25aa152c29b054934d61f58e1c8e8b1d1408542a5852e0a92407c3b7101d0a9603682a5073217b42f983b5013a09ec9018958854b11ec1528d0d05be1b04036847b1a6a17e42b68e4516aa025c09a8477018602f405f812920ae421c132803f242534d672380971d7d343623d80330e3924d61db83bf126933c672285f892df482467783b712af255c815896e99df0edc4b54ce3899e0ca25dec6590cca29ba557c08312cd275670b86cc911f223c22f847f0fe61d9c8fd902b0e8d223e4b39025204227ea036c29700da450c447489d807a47f2447c3cd00da0dac44783cd00da14ac7268366911f01b41e6836b08f600cc03683cd09da178c291889d0376223a44ec4ed097a11dc6e6888f8e3a220600980150e6b0b7c81686e489db10d4906406d853601b2152d0a5046901b603685ef0bd20ce402b830b079a00cc23d82a48747117c5de42a5826a1c7434781130252030c05e82df1bf608d40e882a5242643740dc902d04d50a9616f8dfb06da0b7c01d91fd03de06e4816406d87460e7c1e6847b00da14d41b685f909aa2d541528e4c80db01b41e6803308f61c7427685f90ae63b52276c3cd0bc63a5427645f199ee347c0c48c1480db0cdc1d1839f079a00cc23d871d05be17c42fc85770daa1b445aa806d20ce09aa2f8c47b00661c7419c83cd0bc60c2c23d8135025217c4304c01302b2420c0dc902d1de517c604b84ed9aaa31a4163c3871ac901b6124806c854b0cdc1e682a48573127482842a5802214d4389836d09aa116415282b905ba33bc22842a580221c4c22c806d007a1abc13542678ae63932036c2c7049644ca019c29700da00cc15282670bd217bc2d383d508ea08ac11884ed075e10e42238609075a141c06386e70b7a039439a44ed88ea0ebc21c844706ea0eb42839157066e04bc304909908ea415c203862f096a0a3475d88810e09131683788de84cf169c23a803307aa0a941d78439088e0eb4036870d04ce)))) (q (q (q (ReplayFast.packedGroup 6 0x17ac26d8b03139e01320efcf29065a11342218663177e2bd406e81de83b73ca40ed87c683bf3ca40edc32d089a110c1d5819f04262cbc44d81de81bb00e40ed80dd0755226e0c68abe8cc71b1c36091cc89cf3ca419686c70d82139c5b684d10cc63eb45b747c7865a3ca473f46639e522d94331838715c5198e0cf84e716da13447db44e79e522d940ef8ebf09ce198c57e804d0f8e20345a781dd16de3c8c3498f3f16ea2c44560818d1661077636386c109ae0772331c1df1e520cb40cf8ac1031a2cc41098e7e809b013477141df9e522bac36386c103be2dbc26b857b1eca174c5bc41df9e522bac5b28ebf033e1b1c36286c10d8604fc2ac8fc316da139c25c85c50a3a2024331889b13ae274c2b4838713522b8c0ed85f913663a347448b7503be2cc24d9cebf033e10ec360844909b6056c20589b316e5198e7e18f9683bf3a043c283030272077c19a86630cca1c9c2ae89e29f87067c7948aeb09a22d941c38ae31f6f3d0c5a74aeb95d60e0c7948b9095d73ca45c8819f089a110c21d8449070a2e9c0b08aea9f5b15ec2e88e7e9f2f3ca419683649ecb0cb473f4f3189b61b1436082691f5a1922746ce810d8e1b1444d84b50a0a3a345984b118d8a1b0c28282870d11273e3e18e1f162126ce4eb89cf0c4226ca794cf2916ae17cc5dd4f2997762f3e36086c31767123438f45018d261a545d942098d8e1b0c104850096232f3c5bc8f2916213afe1a28f311c823afa029c13900a53cee5b58b81068e2e42798cf31068a3cea5d9ca9b17653cfe349869515362dca79dce4116d53cc67988ba11e6f04fc2688d589e630d5c5664b0587322c12797c6c50d8645da794c349006d2a6e36286c115353bce5c386951711067e0cf8b56953709a454d41dd83ba160a76ac48d1721356636386c5061641a22f5c03903b6037606e8d588afb17ac36386c103ba15f275fcacd17020d2c5b542c5877a1584162497b8aca15a44bd4ebb89d2147a0b7c4e902dd3a762c888129d2f0f24053873e962b1b0c58a473f88c21cfa74ac6ab0a89399616f84551fad0c6601784c30631058e13481629cc710d47d24e619cc23662562cac51b31398661d834b1b152b166c583471b4913ce0168ac4866b13cc19a440388a6100a725c4610902398c76f4e3d88d23e9271dc43f091d25a61df83b712d10fb622f83ec9c5f0c4c6c54e1d88a637826a3d0370af61b1c7324d1fa2b23a1c0924ccd8a261a7a608c73b0fed149629285f895ef1c4c7ea4a4f8b6611d41d44a4d85e23ea24d6cfc90c423f4a4d2c2d30235262617783a2930330441ab83511a8d106e232841a912b1abc7e1488185c2476a3c9c2e9213516c601a8af6837716c40dd46d5831a1e4a039ca4d00e50e9e233901686a70bac74e4265863a3332124c3b7090507561758a0083a311bc7174181983e0d4c61940b3995601de9078d1e80eb0b5c08e402380460f54019847b00ea174c2ec85ab0b4616742f08297051a0a6c38e868f1f6a0b7c8af8181111e099405c80b701660e941d382ff06d6420c16490f700ee227421b81d503a2481c36a41d5858609240ea8ef28493092479b426588f60a6c38e82df111e0a3414b80ed025e0bfc84181d51de640b45fc8894830301d42d58297051a3ed42f085d900460f54132809d01720e941b5828d052e0602132c0750ba600cc2d585e10b3a168c2ec802307aa03b4097847b05361c74797828d05fe220414b8fb50d1e161c04c811704ca24c44c489811399262622f8461131126064c0847f1cc63f92440c2df002a004c01d8881007240b421e84df222d243e16b8e60918f264c5a689a280eb0a6c03a46d59206231c4879131111109260ac803e837b24941d4407580460f5401980750bd208ac118828d08f61c7434782df01be04bc1d68f1d05fe0c2c4c3863b0c5a06f4237903d1f46113c6fd41bd934a11fc3f987670fe2376c20089ad1dee04a64fd902b13d502f677b89ea80eb0a34011812f006611ec38e8e1d05fe0b7c34783d5052e02f423790051a6a44ec82b833f066e01d405980db073e2d546fd8025025217e476d854309a200fa094c6d523a240ba03ad13b067e11bc82b900505be3c7479c80ed207a109422783750d1237ec03b82031f8201d205ec297004604bc019847b0e3a293c70e82ff05be1a3c1ea868b017a027406d8b551bf604a42f181bd1cb607ac1348987086e10d427688af20ae13e44b741bd934a11fc905840082533fac04e803305fe11ec38e82df0d1e008c1ea85f90daa15b42bb908704060b340c0824923020daa05ec297004611ec019871d1c3a0f541d68f1d1c4e02f42f18edb130e09a409440bd804611ec019871d149e38741ea83ad1c4e0c2c07682970bf21b446d881bd017938761ea80bb052e2f92527c023025e11ec019871d05be0f548af863d08ae10242f18a4f080e249421f83e71e723f6404e80b70166392c1358297051a43747f5831d0301304e60981891a39269622f846108ba26926b3c09703f9354641f83ac9a97029c8684d03888611341d74cf788de108a60bc43f23ed099e681848084c727ac89889f084c3101c202863f1de106fe0c781891a6106f68ab8d668047008c72a4129982a347c67b8189242101b60de855680470a6c09482630bc2008c16e85d3111e16742d185ab0bbe176423b811300da) (ReplayFast.packedGroup 6 0xe2c4894477876a120a201c3b5114a120a1f8c13b027a1cba0eec3b50806077424187f30ece37748ac8f1f07e211dc1ea83b5025e3774832876715de1ae41c5888d070211843d744ad85da3a5a23bc40307de1b241848459026a044c23b8b6b1bd9077620191a9017212b4253849f09621ba445f80e701d607741ea892283bb1b2425684a7093e12c418485bd0ac215ec0ee8c7310de022c45641dd893e129c1a2830b061215040ee4403862602e620188750172138448891a911121ba2270c81709c212242458da489c3205c14184e108d637b2270cb8d09bb12345db42839daa2eea05cc4e110ea02e4201830b06121eec43c853506d102e643a8519125202e420184ad094e0c2c1868309113610d421d843d0506249c1e783ab07520d9405d85350b750a0e141887b10b621d420184ad094e127c2588f7b1196137445b89011092214c097873d11163bdc3ca88ac89bb44b448c83cf09b9240625684a7093e12c44018df3115a379445f4519913610d428c489b86120c3c202486f845a054c0f5451990ea100c28c8889080502e643a840308b6138444d8901017224a4437830b061e416205cc4670172222a480c4e108b621d4480903912312406270845b10ea100c23189290a3314643dd489b90ea100c270889a90df24641e7886e91130c2c184888890eb0a0c43a88a58fe621ee3b38ddd15de0e248324875902e100c18583090902116c22e845f10f6146444488748a330c2c18683cd0a3121ee81c892090eb0c2c18784231236462443a40b9879e02e2141c81708060a0c48083cd079e1eec1c5887b22c6020c452490381063dc2480c817061235fa452c76b0ece1f4c3f98481085e0e321c5c2db058a41ac2b0842f0715228e0758d4c8507228c24684890505228e1848d8516ca2d8c2f5489b86160c2443c8889879e0d9a43cc6c9093e12c418488790dd203048d486430812244205cc30b061a11dc05c486f86160c3422d8465111602e605c83aa902f100c1da87c786160c241b347bb895a129c24f84b110f2462449146e990f2030445f45eb890e122c6f645019bba41e226ec30d061e3ad4374913e8807100c482850110de0efc201890509ba120a280c403120a17ac26e848108c204bc44444dd88060c243f887f30ece37748ac8aef1e3e41943078409120214041f88b6b09b917ae2f586c585b61d9c6ee8663a2322bba2f5c403120a0c2c18787f315da33dc48145db870a0e0c5bd457d9c0a419228cc5a7075114063b38ddd22b20fcc78f44038266100a270c309061e3b4a201c86f05b60054010918901062cb404989070ede215478f860f080624047c3890b0e323222201c309061e100a26ec3ef0d921ae41848b6708b237b422d83810f650a0e1848b7716f212146f6427f850609fa261c499159d018e064806280cf0104066835900cd09a625f851c83bf150c2ed884a83bb260460741db83b6277c5528515151d076e0ed89dd0a2227420edc5130a2e2a320cfc503100d037633a8420806f067c06e803704d23d1a06ec03709ba10ec22484071ebd0136211868a806f067c02683b503b600dc283805903be03720b7c383169d00de01b80dd83ba2d3a01bc03703b63cdc02680dd07062db206ec03701ba013475f819f0d8e1b0c2e284b903ba2cc47ce816f101207cc3c2838715c63d0c2f5849915fa1af45b885bb0bc22de20eec04d070600de0ed8f37061603740268ebf0d8e1b1409f81dd16de2efc017838515ea130c5e484ff096a136c5e584e1168a06340228b5d0bd62c0c06680670e86387c01b8b0e89c307740ed84c31792067c02c884d16b9130e0ee8b5d03ba01340ed84c3168a067c2838587076a058a261c1dd009a2dbc1c28af503b63cdc5df80dd005e3afc0c68f53160617ac5ae41dd809a067c0b081dd09860e1457040dd81ba2b540ee8abe898707745a741df909a058e1038d0281bb01341c18ac0809b058c5c880dd009a3afc0cf81df16c22e0c18084c309a23cc45858b87006e1eec2708b8b0bda139e359853e89c3138427a84f709f62e145c48b330a92180409c872683bf077c5c88f3702c62f1c18cc5f3179d077e79b8b5902c7058c0edc04d1701058e0b18b91072e2eb20b7c18d008a05ba0b1cb9102c6138c06e85bf0a923afc0ef880b1012387c3c2881716ae3cc418c81db15822b6401b8ab28633067c777850683b73cc470f8ebf03b61af45988b49006e2c220edc0dd1e62138c2a4819f160a076c09c818d008a3c0c136831909c616fc2a484e71e5e1aa45dd44e78c1e12e428584e70c02200445288a30be61ad2273c399160d0c6670f80dd09723afc349850115363cbc5ba8bcd06020c64308880083bf037425c8ebf0a321a4c06e8ebf0a022ed45888b3d1f3a2b320b1c4e301ba16fc25c804d1d7e2d8456181631c3e202c7ce851916661a4c5888a9b1de5058e75f819f07122b940b18b87006e2c2a0edc39915f5037606e857d174d03765ae86630bce2d7a026cf29009a076c5748b53065a113422180dc83b73ca4273804d03b60e245cc41db83ba2d4a026c4e71e520cb4363844d08861b0c3e3804d09a213d40ed81df0b760eac105838316b9077e2ee85d916bd076e36386c10ba215ea026c4e7033e0e0c1c2804d177e0584578404d83b61f1c2738383070a077c75f819f03ba17845df8af51e86)) (q (ReplayFast.packedGroup 6 0x41f22c9c0151d1d01ce00a80728a3f005458e451d802a4132279c0151f95138e00a859e897f005481744b9802a40b225ac0151f81110e00a8fb0875700547484335802a39ca18cc0150dc509a600a84b4804b0054012420b8346486a0b1c04301e21d140b1420988e219c437e4199845608620b8c45f074611fc15089d482df0f7c4d64163805a3b9a026c4430d861124797804c829f1a842c28285080904de54b8a2f23522a2a033c5f31765011e02284f2800f2d5c5dd8319177600dc361820b000e12fc25c83ab16322254592400792d62eec0b1816f04120664105898102e2001c022826d006e011c0338809101a3a0476181371eba2caa09bc045006e1b0c35489690d16103c19a8f5d1635019e27486c10d86019a023c20b1776058c0b78209033225ac4c08171000e13a436086c3008e202c033c51d12e63aea023c13700ce082c5dd816302de08240cc896b130205c400384e902721e0c0238800826f058c0cc820b12d626040b886c31132243432c829d1211019e0b18199041625ac4c081710d86198452e40479776058c0b782090332082c4b5898102e2001c3618a5d09d200dc35b86590a3e202440687851d8621142c981b117362c9c016814f100a019c16886d4800f09b44c080370d822c5c59b8b47165e04dc25f802d0b8626cc2718269000e011c4058b330f0625a44028b4b038226a4400854912ae2d124d4c6c30c02194c3308b490d5e2a524c0c037031a063c58b417192d6082c0cc8bbb02de058c10480370d821b0c4c08b27168e12fc274804502e23c0c34987850e3620242de8268930325ac1058199177600dc36086c309c6273c02289a91e0626043c28b191a162cac40485c30d523e7438d85e91649273e105896b0332058c59b89b300862c4a4d9c037162e00b427185c31d8a09a24d4c4e3006e1b0c0228f030f0a202457f89811632342c59485c3112a3e74592498189c63c0c3c288090d821b0c25f826902e225ce2de86930e3525ae1058199177605bc0b18209006e2b1c55e8ad71572170c25f818b15e62b0c4b5804f156925ae01b8ab9031613a413488090f0a3c0c136896915b63af455a49698d523cba4abc5e90b01082e0b78ad102de2eec0b1803716462d040c481990d821b0c105871b089b0a744df420b82de2d645ca8bbb02c608245e0803716462d040c48199005a3d4c58080df0bd22efc4df822f012e0e1c578419982de0662104cb570d821b0c2f0871b0d261abc354820904160a7476e43ab806e12fc25d8b288413113422183ab006e1b1c36184ff0b7607cc0cc820912ae2b6c55c8ab1157a139425f804b03162b4a4abc957097e00b40c7896b101225a43c28845166d25ae75d851f09ca2d2a4b4c809101a1e14761884500ce2bea4abc037162e2ca4595818d108a3a1457f4209806e2c8c5ca8b4117862c04278804b15a20624066896a83332e8456683591721058e5dd816316ae1784104416396ae39fc0cc81630a0d24d6357864282df2eec4ab893509f21acc4b48edb0a8a057c2f78b5302de2d724b5c97309e525a60d28b5692af2eec35986c10d86255c2ec871a92af2eec221844d075224d62f68bce925313dc34349278292072226ec01509ae413205cc0b909ba31dc1c18c7089bb0e1c1c48d7e8173367464183851b1100861e7836c802b008405c86c109ba04d4089801522e1248e3fd87810e4124860da82230435246e23686fc9233117c7be4913879224461778e9c921732bc8e98d78920f117c133490592ae3de2481cbff0312063c6a04901a36638e247cc0bb043123a629a85fc8ffb02743fe427f98620624699420d841a09fa46dcc131a15234e07e8c4e9197477c7f248bf813a01ec07648b7a012401a456d01b1ded131e16b84c6914b144c646489ba036462a446c7072081222e1de896891131f4c3fb487b806643c243cd0810fe521d61708e2090e3062c661486d8c3a37aa40bc2e10aee1b7a3e3c2e11f310fe68c587dd07f11ef62bb8ffc8f7741ac2b088510fa60e42374c60f1ba917ae390801c84ef090432f82768afb11cc211451988ae1012280c5350bfd0c262588ef684cf0efc2404015802a0086133888911a5005626e88e904ce21d447c845711b60054184802110da024c1df80830906322463887f30da61d9c64283f322a9137626e83cb0f8d138622a846d0e16123a26ec26711a5129e0758b54893f0904706430f88d2108a05cc0b911f10c36359854286171154141c469091d099e133830906160a0c4b5830d061d12168f98852861f127c184830b050625ac25383450a7a1acc730430d8bda3982141c26705060c3c2f6830c861f0c241858e60861b0c2c184893485070d14133828307b603ac60a426786160c241338c1f184a0d1c614426786160c24270830b061235fc1a58d9083bb11841748266817302e40ee828386160c24141830d09ba1ef2141c30b06123cec1da8282861b0c2c1868309061e17ac5628489090a11420eec501017207741a38355061630920eec50103ba02e41858d91069630a2280c30903ba35fc18583091afa02e41a78309183d13861aa834f1af9100e2be915883bb0774474438b852e190a0eec38b03ba100c4389163076a12c63b384b088070ed420184b18fe6120a23bc90322c5100e1848500871707741da830907aa100c23b87f30a02) (ReplayFast.packedGroup 6 0x1bfa474c71911d1243638c890c91bf0ba446f486d81fa21b2584c09d03f92bd61798af4832f00dc0cb428388a60a0a583c4531351110638484409537115c54d49e388e6278a582c4531f110b2e15e82ca80c71c3c0314169827205a2091c2e702452c0e36090f496030b9c8444aff88de46b2400c46f10012276722889c91331f0444c4afd8996396a57ac22723c1203617b880c95e30b6482a474585ce434a35bc2f70e890b2e16586b68cc31c343304ad388e2277c3804ad18e0e2aea4b7c70b12dd0abe17082ae821b1b040864ac198223c4a14cc29901252a9689f84471d691ef6120919a899313c413884c90089139e25484a109cd0abe2bb888e81230b843de40198032031c360809105c20abc8318dfa85f3020c57842af855e02441708143027e2b0417c8aa515a20efc56981ef0ab223f445988ed08be3e6a568c09105c2031c0a1813f15a12b4e0638aa095a315dc55081ee855f02441708ad3158102460638013003e024415747bf80460302157cac1055e0bf43df870921e11efe56080c70f7e3ac411c4ac180323852157cac1154a1efc14b82af045222ac47e88ed201a117c3b387f31e250abe45582d7077e22ac47e88bb1166403441686bb05de06ac39e809d055e090473888c295831efc00c80c7026a031c75882348257050409f8bd70256342a552c01911c925a61f1900e8f7f2b440418ac51121131619b89688033131404180c7154231bc57a88ed018e131455084550032388417088ab01021594647401995ea1efc17080188f7f12bc250857e80332a9457a80c7098a2a842ac80c7095e12842bf8221010622cc5608ad3110a00643df4aa5954a23c457a88ed018e131455084a9094214fc44885130106323257ac4c5119f115455c47bf814e3132262c131091a1c2c38b8aa5018e12a425988ed11e223f444282f115ea2bf476f8f9310c202743bc87bf0d1213147f48337119e0f1c6d147bf8d8212840a08143028a04fc1798289042a1efc148823d11220b8455b82cc95fb05040a2864d0cb2230c17982889583020c56088ec95f71abc3724af5916621a44768885223e23f2579caf3077e21a2579c8b310d22bc64eb8aeb814e37c2571c2b1028604fc77f812f044608b457182f715d604cc3904aeb845a088c097829515c712bc25082ff0af61b443838ae3053d2ba617e86711cee2b9e7a5907e95cb3fb42474ae3828a04fc77e4ae19f9e1d9256fc71116a12b5e2368ff4880b385c576438b87160a74478438b95be12842598693080a0e2a569c11315ad237e0848dfc8deb2d0c6338fe4880b2b8c3498ae115be12840a08013096604fc4428291052e04cc46188bb0c8e069c13b845711be0f8c20286f515a611c47a78fa495a7230c34984a90966454c47e46f591ca230c34984a909421bd429e870915a51bd62548141096604fc29c903f0e421bd42134ae3825e2b86568886895bf0a7456888f110d204bc56dc8850282004c09f8291052e230c0d388bb048209dc8f188df11ae0f8c20484071e9e398a56cc1fb1a392b4614e829715a12b5e36182fd1bf52b4e81588fc95a30a440638b5511e222ac45d88c30482478c46b8abd026a239480687650ece1dbc6eb87f310aa3de46f988fd11ea11e458691ad15da237a55ec8c3117623c425484a1096604c4229888504ee237c23483e31c3a3e9476484050c861a2455e84e0951f23944768a8f11092b3e6518cad04e23262566c47f1c322bba563cc6d038633f2562c141027e31745ea818918a92b0e67e8d2503123062560ccf911f9024e099809310d12afe2348abe956b11ac55a4abf88a60f8c6f086a50849024e55288f5026622ec14e82951186090470688d708a6024c38c918911d923a61eb88e8957b1284009835f064d2ae62358b5a956b1c645ad4ab3872e109a558c141027e24c2552c13308aa1c5414e8093912221a425484a10026007c23589a9091e024c46783d10106018447685410a2a2f6a262c4c511852a6e3198de0952f11c48e247bd844a1ef2337c66f0cd612fc57b44418ada2a5c38184350882388415a8556952f0ac415e8e210872155a54ac59f1cb925ee33f89ce928718f46f0493f92f624fc2b08942951f1184162451d8436147410a4a8d84d2010427a836495171ae43d743fd86260ff2517c3cf21f1278e1f5842493bf19fc33c826893bb11ac2138425072e10dc24749d788c2352a4eac45f0e6e3f224e9c6710c4e25ac4e744dd836a248411182151bf213740f349cf88e21bf24d9c45513530f2c77d49818c663872366cddd1bd21b324b9c70b05be1b824b7c46d08aa1c0418c870287f303f41fc496b8b6616b41344045805a06240228adf1e0525a642c8eb492af2b9c35590968ce70b8466888811c4215c4134431989fa38842a6831880c719cc76540418a9a13fc1344029808200a4031490d8a6a1ad237fcabb15ee0acc1588e670dfe168425f475fa2b21d7c57747b988ea0dd42d683ae8d0f1a343dc8686921300ec6d88e4d04cb13643724015802a099244cc01512dd1cd600a8734912b00548f34845802a3f6a314c0150c51207e00a91c8901b00548df480b802a471a122c0150489202600a8c5e900300547d147c1802a413a3c2c015166904b600a812c8e8b00548b546e3802a42d236ac01516291ade00a87c08cc3005440f459f802a))) (q (q (ReplayFast.packedGroup 6 0x10cc3b7813322c621f220cc3070606042420c87e30ef641ba434c30710d221c632f82e902123742434c8c508ca0c1c18288f70d721ec44298df3051a22f2432c2f70a3d21162398fa4808b09c4022482588ea442240fc287203120360418aeb1a95202e48388099c3246c2403c5cd104a3f9202bc0571069200622a86e48f8328c45198a990c422a9a3c2c22117511dfe2d383d5046215dc2fd476d9a7609c4675474b8ff23b741d647438e1e246a39ac3bd1bbd1be61e4901c8dc7134c2a7801a80030004589466f800219ba155c00105551ade0008ad28ce7000454a404180020102330c00112d518a600089de8b3f0004546431980020c622c9c0010ce5160e00089d28a3f00044b7419f8002067a279c0011ab10056000801489cf000444c44e380021cd225fc001112912e60008844896b000431444b38002207a257c001101912a6000880a848b000412244a180022022222c0011001110e00087c0871700043c2412d800204b219ac0010d6d0abe00086e285330004330427f8002167a134c001160505360008592828b000428f4143800213ca0a0c00109c504fe00084be8257000425c4099800212d201ac001088500960008806803f000419a401b800209a200cc0010049004e0278ed08003004c09f801b028612a400081870032007c0af876d166204cc4728013003200040c3801f0046139a009c019094212cc00989350002006c0a0813f11ea007c359812b1585007e000801b1561004e00c8001030e006c0a0813f0026139c4984013803604fc000801911760abc45581490282061c2548013003e24c40af85ed19f6236c1c38099158900060008019803635aa000c01b11220e2c09f800105c2051400c8723006a178c0f58aa1003622441c5800105c2006425084b305ba190c0978adb11e100d6448801b028204fc0d34019853a2242000c145003622445aa80011bf60a743474001803604fc0a188910716079c03d888f028a12a42508141053a0a440d385e30baa14f439086f90e460d1417d86f700321b440a680e701b6230c00d8141027e2b3c13f8001053235dc6af8cff006a306a000c01b028204fc6768c011a4a00041c2c77f0b610a6600d813f04e2338466e8bf319ca00d601a8f5284ff006c0a08cc9199e09c4663414d828a21dc5798864828b006c09f814311220e2c0a282e103ce04cc550414591220514148829711ea2af445d91a911ad051614c8890825723c430c88ba821b00cc5a840ad97f602b469e8189187902b60c7818b1811025616f8646808f0afc22287028037025400d8047045a089c2574047803603ac095810d012a12a42508013008e0c9c2a08897200e22dc6d483571861011e086812b003603ac07280951142051406f80c702820d14481889f077a34cc63f8cb71862011c025806f1ea21d0c3a087830e96053405685cb08c22b020a2c4a1002604fc6858c5b07720e141de88971a0a227c5838e4c8257043400d812b028a043400d889111fa089c4534145803609fc2c18095021a05142574583817621c2257c4af11d909fe086801b04fe089c448427f812a04340a2890304fd12be45584c7116509fe390829d046d05160a2801b028604fc1708efe828b006c25784a10afe04ae1168890821b006c0758095003609fc086813311da239447e83bd0255043659a801b012a160c0a1814515c60434481871f0d8637ec09782cf10d1240e099801a90d32a3c47a4583830e050409f84e7156d09fe072801a812b007c00d8231002602644348b271206006c1ea8141002604fc04a80930bba0eb47a7827f0b0523f604588aa914f22cc45588f503560b642b48eaf100521a62f7813f164e05045fc4583827e160a13fc01b028202540728231045609fc59b88fd10d2229a59bc1891a860e0c6964b35828204fc599cd3b1a26062461d4b27803608cc448490381be006a442c2d9100615a4756486997be070c62145839a16316c1c38d1a812b050409f85e90bca024e4818bff19ea063468c401b8036024c11288ab045222444348b33164e12bc2508141002604fc00f8583012a15a40428c59191e318c2f7818b191521c60a0814305f6449200dc01b012721a447691891665006e5988093003608bc4488141027e2d442f78bf880372cc41178891116621a404984af09521284259813f003622140538b3502ce230c17b813508d61c443818ca10bba21c259ac141194e1c4409a48fd828204fc5ff8c0d17d617740fd8c44812723f45988b2711ea0b6c4348143027e2a8459680830ece1dbc5bd87f310aa156448381ef11ca0b7404988bb1be623c2331c66309010f5e22983d7091d2cc65988b33964e23d2598d0ab11552cbe7158fc896573e045264b2987960eba593c01910d12c960ab8d38963b2c941158b1c964b0a742d5846f164a02ec58e4b2584322c8e8cb86691f4903761f1846f067e037258eceb1026a2c6e2298ab496333ed47f886fc86bb1454030835c962f03c402487248e5b0124037872c962b09347f7419780b2065a589c4570c661c4c57b85730ada1b8435a82b30a423a4c1344b11844a37e241ec619107a37ca26ec51700c230ca155c2f3036a08540bc86c105c2137425a81150555137617086c105e606d45aa8e5109b92c3e23886710e0e0bec3804b0b88e246f237fc677232119be383866f0c66) (ReplayFast.packedGroup 6 0x1cdc3b589f10f32231239bc7110e6d23de0b4827491e71cc43f442f992ba0be453587ad11e642ac4f848f3877e38c44cc8461041d23be17d887a841f083c24048e7841e241a470d18914d90be617c87ac8f7f3c9c8b1420f841e1fca17cc95d14d6281c1df87bf05f226623dfc95d14d6238453791630ece1dbc3f98855120e37cc5398a1f0f7e2d42470c95d22c61d9c3f98907222229ca3d6ca6d231225722ccc4eb0c0216643d687e691b70bcc8d9400380062c5a396c0030e591d7e001875e82db000c0b6472b80061caa46cc00320e1235e00190a082d3000c0b4400b8006002a399c0030e651c9600187248fcf000c3f347e980061fa224bc003092d1c9e00187268e63000c398472980061ca2468c08310d52326288869c918b06ac57848bd9ba62bba45acdf11685224e17b888d8e2243c2443c48d1b1521ae05380d50ea61d546ed87d11f0a352a418ca73140e244c536420384061a1a417c2d505891f8e8948fa0887f1c3421f475d9bae441239bc3d1087d19ae170851e871711d41c546638e0e22041c5c7010cd60e2a312d06b0c470ef424245538e6e3e1a248c8170aee459c316844309ce148c2fa44778f3e164a21fce290b4e19ac3cf814309ce14a42fa44199bba21da1afcf6f216d0c1e43c8f12860b000c30c80491be6433442980f101f21cf40878aef1c6a1d82180c7090f8d000e24888f300062a3417e849111ce0d7c23b88e50c9a23dc180887b107a22f2180c8e7060a1174470847709220d7c39188ef060210fc468430588ee239c183830508323d0224ac3b723e511de0018a8d207623bc00188e7077a120c3f987d108ee04bc4354491946223fc0018ae911ce124432688b511c1124600188e7060e0c145c9870711ee1ae47a0849111cd124e3b287f11092198a248c45d11c1000e001888686070bdc34188e48603239c18083030a220f0c46b835a887f0c0c3f140038006239c46d84198d7223da1b0c4cf0cc1000e51888ff06c2000c47388db15360f8c22b8301060611c45dc870916fe2da42038ec91dae1b443798b9f174a2eac2df88ee856f11c415882b70e0640cc35b43f788e20f8c22b86c10dba388431c82b1056e1adc2a9870286c30d84546870711e623641b088e7151a1c2438388db06020c0c1fb88ef117a0a5c5bf8b6911263b5c2898b9e86c3239c5dc88da854f136419140ff8e1212e2004c63308ae1c1c5688fd50562102420384d5087e1c04381854d0289000e1b088e71462236c462800307de239c46d846108fe1fc43ef83610d9228c424a830709261244181841923de199c418882f0c4623cc3198bb08007239c46d82a708c211fc3f9876702361f643f887df06c21b245188495060e124c181891d083247bc33388310eba20bc001918b122e245444688c880071254180800900060c1c24880ff0c4a0fd248eca31118b247c48e870717710d8647088e708c2106446288e711b62bb45468303060e1fc43ef91ef0fee1f34146864d11ce0c04181829111262a3c1b088d10a2e0edc1ad436186020c0c59d8b7f16d22b2c0c4818d06c23d1c5904a8f86062dfc4238506951b28c447f49df9fca2d0c76f858713bd28c6473845f060e0c1435d8f4093bf027432688f493a7115c00f86dc92df160c8f6866087ef462c07e87690fb60fda2b6c0010ae615b44b5c6750cda006a3c6c3e30f19239e1af88e692d30bdc33d870484d30fa445740478d861c0c02382b104d211442a78e20926b09048f1481585c219fc314812b0af2166e0ad88148883166c220492b86ea15c440848e588ea2392481cae7161923f61db848091eb406481e487f866e1bbc37685870c9a21fa478c34119ed0fde180830707ed23b62d0897a91cb1c0438285a70e45236e183830508c23d0246bc4830f961fd2461c2fd1ced10162028df291773ba415748b78e3e007245ac307060647bc70d8aec84f3059c13c48b38e16192a3f2c5110d2d11de180830501060e321afc13306be1f9447f8301060a21ac098808308ee221c1c688f70fae1c2c270875b0c960f4445a88ef10fb029c5cb435f86be23441dd887c8fcb1aec1af88d1026604c443588870776119c1808307060a020c3f2447786020c1423b48ab8e2e1fea453c4691d91228622a8ab4913f1c4448d91011c4522661928323001a343244bc3231c8a136436e42bf857e0adc28f489585f6147a448c33710890fe630e83f890e70cdc67b913b1fd20fa41f585d92196110c18f82ae86bf0d7c098888686bf0f2c1af887309c223fa155c223055521f6099886a90e70d7c22a89a910e60f2c448487386be1c5444a84670d760c1c18287af10b604cc43e8a4d10e522561af845513521c5c35d846706020c1c18280830f661f3c1c683c111dd1f963f2838c9123119c178888fa11602740938f930ef21934430916107962a9243fcef5227d21a63388eb488b71a0c213435f91ee116c1af88e1066e0f2c1818d9911e61c3c47f8307060a119c7f48a8b013a1dcc5a1445b86be21a422d86b9060e0c14099886b08661dbc8b1445b88b625a4470486990d2236243bc56120c921a618083070c2e0fd43ed884f1e3d1f8e19b8d9886bf1f8c232813310d21d9c180830706060c143d786b9054e2dfc5b4887f023a0d7c5c780cf159521a63b9906f052a23123f1c465060e0c14434892b0d72)) (q (ReplayFast.packedGroup 6 0x3acc1f484e68057001438981b31ff204dc1df802b084e1a9c7c5402b99d238c47fc82950d52389c5238da304e234ba002c47b000a0f8c015844907620cdc2be81348a930c741b444c181360e94461444988f61c84391868f02c604d21d0c45706ea0cc600f840680a30b8422b83e308de19e433f86f3118a24ac028416385c2115c1f1846f0226230c2288375074241fc33c867f118a014600f86e48057001423d802b0762224409a402b88f6001472a8a970e3e0b8444f400588f60144198802b026a0014013402b88f601441988721066e00ac1da84270de644ea015c02b02c6120a214c94d12e2253c8d4897c876311ec54743318056058c445848282c71fcc3b3807d92b6462c4a5405188f6014409a406992a646a44bf4051956e0cdc77c8ab108f63ac4034402b88f600ac03e8163026a001619b826d068a103c0908eb1052208ec6cc8ce7000a0144214416380fa00ac23d8163026a009e80883e90896112421b8337084e0d14090833122e6215c3448c1709ee009c2974331a0220fa4223809b05fa46941b0416388f604d4758807d005611ec034c8b500d23f7c3388337076101a609090110896112421b8fdf066e0d1460b8b3f0a5e1aac013cbf1004e103c4eb8f61012633ac0b183310f8a1f2475c8749021601a40788bee82c7334c6848163184d0ec675285bb03720a7411d86ab06d60da48d282b122d901f6015833708f601f477c8e59084d01f6015833708f601f4390872305c24044213843708960fa41f5867f0dee182c37990d7118a18a437284cd004a275a03ec02b08f63f7c55386710e3d00ae23d83db1116369455b847b0e4200ac3418903026900ae23d8ab70e461b2439083db1116001c0e0840f026a418c0908eb11186240c40d809d0de619fc33c913b118a0e7c20f86d3090633a46cf8d9d1a5e36843fb84c10272013c3ac854919aa30a4078802b02161d841d887290ad601f45cb4ab7911611ec1ed8da5156311ec09a847b15d21c7c35482e1084e2454759833f07d2231457d4aa785c20cdc23791cf2022109c21b86a10cea23143724aa588be12043f88dd703aa1bb2550c36b06ce133c7264361866e44fc87c836106d52a66462912709c52a5623d8723151f0f6c4458da4951b21642154a3198fa30bc0648cb493af44ec1b483da935b0cdc89d491f845e169c714897b0cf2050c273852d0bed247648e8a2515061884532491d9d56289c30b8a1c922f0bf42b785750c521adc2e9907e922b10dc7a6417192ce25944b181711295241e123828891b706d411081e6919f28048158a0c80cf019c2f381ec83ab0bbc0ea452f855e0fac40c8cf68a4f149c297801a916b0cfc33a8426914b0fa4212489fa31a227c73741718c3205c244fc5790ae225aa444cc1719ed21ce2bc8646906315dc58843e1941e27fc1f08a048fcf28948158a168b9740ac522458d836a08940f343e19f92385c483421b885a26b20f0c8170f8e1a947f641b3879a21ca050c1bb003d017e09180a100be1c5c467419b8c3a1a7a02fc831133222244ae8a6d07820284091805f13e202142b2819b14de3bdc416876b013a1f4c39d838f06de11ac2e591790b0e227a0cdca6d12ba048c05088891062266402f89f11cca287c7ca8149053a270a02fca6d05c22254539846705e206d41e0845511b629bc02f8e210ab2383c2c38083116a02740d982f31bb2087c10d89c30336078445241b394e628f43458bbd07c2325202fc2e1112a29cc1e088db14de0bc435d81c103e6237404188b50146027c48a8dd91386144c403858d0b120a3450f82d323621d943b58dd70eb21cec76f80d9117a193c02f87e90fce1cc40d982430ec52456170889514e629bc22a8a3d0d162ef476f848d10ba217c6af87390e76088405289c291b70b8444a8a7308d6115438a8e650b262aec7108a1f0b6e297c2ac8083236222d43b5809d0fa60e441c7831306de227e5948a529113257453683c10246028422a8a071062266440684c708ce23444f88a730ab20b847d94831826202860508a6a8d330dd400f465391020512256c88907210286050812312ba0efc2568a73204a241c405901d0fe2287c4f88dd70c6a29bc301cf79051a28f2256c123014240ec09a40a194d602844ae90bb10610f860f08d7a814342ec4ae83bf014102962898fa7233a1a62050ca6d140e028426389f08143281c536895d095a048c48a8a6f0906257404188dd02461fcc3fb87670fa21d6439d91b122aa2cb406a80d90a1a227c45e8a1f00560a8c04e80a5014239c451e80f714be457c46d855906220e4207bc0f70e66125c30883e10ca6180a48ac2fd08f2198a47fc10f1d72002a470c70708ed236e31e8408918b15e42b8801a895b29b450384ad133122f6287855f0b9d227e2c5855b0b951eb65398bbd14791cde169811c85f3275c6ed87f108c2099a091ca7105f2048c39b8a730f5a29bc4ae81311332458c2338765215646246eb89f114da3dec0da822511b628f23d6c2f902462574041918921562dec53689f10ab20f442d58719044a17ea39bc95d15ae2382091c12314e6281c17c895d02621efc4cc412385b6257417c87ad140e1cdc53787110d72458c041876507a2223456f85a71c520bdc4cc8a3d014e048c45e83bb14a62c1c6018a5f113e30e459f8617192207dc6324737a2c6) (q (ReplayFast.packedGroup 6 0x2a566eb846f074e3b7c223917e951f118418348af825622ba546c083011625122f9c2e10be500ae1f1802a93bf04548d04491879a12421aec3c706b901067668040830b1c240c246538e0e194a331c4750cc51dfe384877e90630b844184989800a017a3c2c1b50f09065e56e819683bf13d40ef459f8a9a167a2c1c7070b0519d604e8f391e5913f617085770dc913163158639131107462d18675067e0742260d0e5098213f426249d78e12110416f89af025610dc36f8573027e18a445749d590b61dcc4ef442b85e210aa4e7c46f151910ae19b846f1bb6375c093809d21ca21642c39123085526be16f812b0dc10d961f1846f066e0f3429a8eb5239e0d9418d896b08863732318cef713f5160e3188582862f3c7c3008aef20ca022403f855d0ace23ca18ac317062a23ca4c4c443088925fe04e83ad1c4e2b646ad497b81e21cb24bac3cf21c9009e383802692df059c28a8d2a929b022c49d494385be18ec36f456d8ada2bda482c3cf227d0de622f890480db0de403640419d4a010248bc90f02390cc61f184570661240e7138cf691cf13e421048cf85b60b1244fc4711cea2c6244ec5071e1a109a3cec46f16451b1e363879c91233c7420544c1866e3cd426048739c823c3c0f444c1866e11bc87286af10b213023feccab019a30523f3c3e9202117de0bf8fb509f617da37bc6f7084d09ae269826a8fc7245437246f388e21bcc21547c98d82115c77047c78a0e116c88a451987c6146219ec33d09ee109a079c2c301e60eaa3e2c47122151d261b58367099e212a2a3c33708de0dac87c8ea11dd501561098054893b12742a346f787d21a22375c46f22161a0c7a546d388de442c3418ab28d5f0cdc41946a1829e101a347c42707d23a622f9c66d0cea1a942f9462d867e13d489e45f3918a1b7a2ddc4991e65149e66f81ea89bf1aac2ff44c1a06616ea242c341075511de293836a876307b426b81e6830b1104314801b0b42273a013c21d05760824338802682c716cc4bd4027910225bc23b400588f604d40b18005004e06145a884df09090616260802788f604d40c284df12c6009c0b18005051a2d444aa902b12cd061623d90bb08f604d4013816316a20014146846f09be061440b87c70be618b421b8689067e33da0c2c3bf16a20ec446789890c9a47540c243b194d22a141f98a86804f11ec09a84df02c6001401383b082c7058c31fc47b2175058e002802302c516a622b89428b2b28ec1898a3882c716542d48961077a058a2cac5a912c2251c23d859512ce17561de89108b53137c1df816388f6001439081630baa0a5c11d8d548ad711c42d444c1800a11ec14d856b08f604d4002810d02c704d423983e308460a6c36184c102c61c8a2f9d167102e1f1c316843723d2139a2f6c50309ee0daa2efc32309b222722eac13507b6009c19b90110e461c842ea8427086e0fa48d2867f1531165657481348afb0b742d3803310f625ec4e782bb0cf2139c0ad863f04d5121614683e305ba121475988450a061a248c1824b21d915ae39087fb07c6404454a442d885a11fa297c4f9084d137e14d8004890b0f3419b857d2276109c1f4828d10ad009e146802687e712147c143e1932e462c4c7417194d2462c51440699eb207aa022ca512316286a015c2e1086e0fa437088731c41001623d8135008a224423d8135000e0114015800507c201a42bb845705c20fcc26f406987c611bc23d871d1d663e943268171077e120c6d287f10fe60e646eb87671cee01a417289ae87e7044c23783f289bf1b9431c862b09ce110c19f83ad0963044c57f43f388ae485a1f0c0050b4e41fc33f867909ce230c022911d122e00ac1f0839910890f8614f822f0a5a17e2022c47b026a011400283e107e60cdc2be81b3086e1f1a1f9c95b129625641db84b123150f860028045207600ac1df84830fe61d9c03491b1077e1f9c73881e181061ff2034d1b114510116022802b0b0a24746df404588f604d4002847b00561c742d3868f08b2044c461907f21fa01141e6913f088e15f2022c47b08b200ac34781130e3a230c00285a720fe43f433f867909ce245c2c281130a5e44ec0ae85f30bda01a2015c0050056011409bc57715ed01160158005163a0f8c7fc8e55112240d4759864d053a04dc4b3895912ca252c4a3895508be0edc16d82410dd638e2015c47b026a00ac002804508de0782022c0051c6200ac7fc804508920f8445a818585de0efc40983a31b4a19342138341073232fc0c281fb1a7501160028ff9008900ae72a802b07c61aa47594137877e2a945148a47142227348d882410fc500ae23d802b0269035e4a5895b23522592033d1a914b500ae00281370366001c45a8e310e263fe423d8459008a00ac2f985e70bbe035c1a083991ce239dc0c2829d0d5e0ac415e844900ce3d8c1f084df0ad635a403b8c9707e632c22b5c9c122a228ea26fc8e714b511265348a2923522a1a06bc8b50366044c23791cf084e33dc27386a1182e14bc0ae806983d63d8c26f4045808a252c4ad89d512c90116034897480570014389847b08b204dc0d98007116a38c408981c10056117c1df83e109020bbc3f887f71026375c3ac85870b2a1bb489d864d1d6623d41f4809d0a5e050c273815d0bf212dc685822f01ae141c67480451a5d04de45a86a70a52) (ReplayFast.packedGroup 6 0x3dd43ee886c84e7115c3728b21037306e487d4269866e43e41b58749099e18320cdc3b921c103de1b58ef5099e18a202ac3e315bd009e013805501ee29ea0a9c2db0c42462c702917c81ef066c097899b04d228fc53c8a7501ee29e416d8a7520d6214439d856116f601ec424819b025e266c7e28a0904d228fc1398a6b02c611d435c8a77094228840a9889f138a144c0b38d411e56350a250c7a705da090449a876314c2404c7648a550c9a1d142e3427394f21dc453a41b185b61ae412080f50c2a187c3978273036205a2134cfc514120bb453c82db14ea158482082f71cea29dc86a8a6b20d62dec2c3884910a201ec6ed873b20ee171c04e8a55079e03b4116855b1389066e53c8a75025e266c3918295147e03de07b815f8536288207bc2db20d621246ed906f14d646a454b8a6080ab42b453c402780aa11bc0cd8a7514f628fc250802714ee03dc0b1820114c224d41348a2081ef29d4250802714ee28fc3318a61126a288414b8a750942009c53b8a3f0cc6298449a8a211f8a282417088e3025e266c23789c5222a03dc24c85b30cfe0cfc28487050e96151415e86be81ef34d47e2911500b6059c289802701ee057a02dc0db00b602620afcc5d18c203ac76e85450a7e1abc43740f782ce144c7e29115126a009c174807b011201fc2cd85831042208c2d6815f0f361e9c07b415f9992332c0af80eb1dba151435784e2894327cc77b84c70aca1dac504873b1fee16e44ba8a7722f22952134d16704d21bf433c8629118a39a2134c5ad09421984314826884030b841fb8571097d07fe1e789ac81ef059c2c38ecf09422c040ff820104d2197415681b10156198425b80f68b3701ec0138fc505c2160c2c38ecf0db2128413488c50b36198236cca330ab626da2c1c1b7004e0a7c36c8582836f06dc7e846d98cf2205446291268d7f45b4517458388de1c1415e8d3505c2109c212834107d2006454c81590b05198e237845707c6014428c840703e21364368862b067e198400d865386ea20422c1cfc505c203ac76e80e50f723ce40f788af1189082610e86710412160c15886b5106e1b7a306d13f1b9a18a477a419b94ea29ec73a870716160a3453b8a611442462c3b4873905222714289819a8ab7144c59a4055825e01542ad899b14ea29ac53d8a3f0c96282426389f30b1629dc46f827714c21fec510458b91020b843cf866311c20aec2c58e69154a1b7a2c5c4370ae2231436c86530c19156e14a805514ee29d45358a7b0c960cd450484990936131c4f982e122ce12fc5108b5b14c10a2626a840880ab01543838a7a80ab04bc390805505123f144cd8a7714d628fc50481090cbe41bc13b877514421ea414b82791389041e08380b50d7d152e1b8858b0ab606c42a54289825e266c4f98a6b147e18dc77b413d84fe3cf202acb57052201541468a2080ab29dc4e287211f8a29ac17b847504aa2d6c530845705122d741e7813d00aa2d7c4988f4706d92d7e750886f0a7d2d7653a8a77138a144c2a28d62851303ac76e828896b70f7c1fc413d879e0a2209dc13b027a1d8a5abc72116a62d5c0ba89f316b329d477b876b0f320b5c3608565138a038c493816b144206a416f872496af27cc50484c714e90a263dc8b2108ae0bdc203840907ca3ce442c86611e020c6c26a883f0dca0acc1444b53811627ca595c61905aa2caa5a7c86d0fba3dda1bdc46507be0dea2e3c3b90a22171a5a5c2df0a3d2d2602b83ae968f3a1c6a54b4585e63fea56dc4670d762b6c7964b4188a6101a589cb1320dd1b3616d86cc91ff44b447f4b3f88ce10aa59ec6bb07be3dfc7d44b3b87aa10fa59bc2d306a523fe8ba8b431dbe03c4055865911fd2cd62e483871be92cc61c9841e8d331b0434c8e56965309148ab4b2585c21b948af8aa293bb3d840f7486f85c215e426686e48ebf0b842bc8b2484d70e6410c415385ba08b40a98def10de149c161826a8e8703c43af470f8e1e19c44ee86710e852c9e1e5887e8ee341bc3b8887696471c2422089af0ce71264339416585ee1c140b28288964318ac31c84ae928719ec13f813f128519ce2d086729633117c3b287670ede375c3f988551fca46542404b179dee27b2589c77910c2155257ac3bd15ea0c1a588c32d082d1ec61508b2c86f70dec3d84b03a0de27aa57dc9f9058a27d20bac0bb044e05d47ff4af58aca3e12259c5790da215c42598f3d095d2bce0da8af484b70ab412d4af19dee24ea575c38717b12b9e5de865714852b8e2fe85f90aee1c720cccddb0925065e11580bb0b560eb478d819703310c166f988491bb645d41828b4295bf115c81b83f695bb159453f4adb87ba1eca25ac33f0765037606e84b495b30fa482946f18e6e269407c80f50e59169611485a50de12b4e6eb8ddb21c61bd2392c2f31d1502d63928740816302c405a801895a30ac4701456b8e1215aa567cb1500312b2e39d8fa692eb02ec4ba4ac583523fea561c481076a2b0605d85ab17c9273e05d82aa89270b6c2494319866e0bb4093809d075a1abc18c89ce957b0f5422185fa82d73bdc045816a84af0b642b486b91dee022c3b2876b15521d8c3cc8256956f0cdc54a4ab3879e422a558cd5b154f2b6465440b381c202ca096cb1502592a96313801a9533026446281ed03d606e41d5815d00352a4e1db83bd1525)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72a1e2cae70f590a2e48c8b4d1481072e14d85830396259c4b182ef0b16259c4b082ef051624ea0e5c47b0b060f140e5800513120a3454287210d16291c32f8dc083972a040e589fa878b0bbc4898a7d0a4a26241e2458b800a166a2c1c5830b16259a2cdc52500bd162e4b1902b051a25522c1c583150a162c4c48aed0fe21fcc3b38297139a166c1468a468b37197c3d38fa105462abc08e458b8b0627ec80687670fe62bb402f8297051a291c11a89cd222a059c0118d288b070bbc2c180051312162c1468ae68b170efc1f6458385de0a341df845f203a0fb44fb865913d50f16177845f122627d4806901d051a1d941da83c51482375c52b8b4d10fe017a2b9c5ed0d210a2e22f85910aca3f82109c2fd1ce21f1434189070516084a292c6570745147633283ec89430f641b643ab87b20daa0c6c18d193908ce49390c5023905de1d58bfd1a2e06346794027804e08ac1198231000228844e289f3029205dc4f9441b8566397a1d5c3ab0316063c60543ab9a7e062461f41458e1a1ee40a28e28830306046144293986a36bc0c68d3684bf3ce44484177941229e40d58884828f023c842405b8d82088c5aa8de480a705dc05d8245043100e672289dc800300040138577007200040138053052e1e0431a8a7714c2051c51f825f147e04bc02d899b11be29aa12fc001004e18d453b878114c208c42bb82e103d607b409781591336237c5358d3504970eac0cbc3d520b9061641983ad09fa16742d1812a816f0f542bb8d35013202dc1a09005106616742d184e2828f0a34029c001004e08c42bb824b00a500e6048883100720f540cb405380a6051c00080270aee08c422b84fd0c72183c1a9818514ee0f542c58583088621742fc873921dd051e097899b14ee2884530861d01fa051c03d84a11eea29ac3b287690fb60ff452a802707b22cfc0c241478002288453080fd14ee18741698027046215dc0f5814704be1e9439e8292858715dc22b835309fa18e4161435388ae18ac27e42c389ce110c292429394c2462c510405b9a6a445402d41cd88ae2c920c2c02714f61dfc000c9f300020a6c0978185147e29dc4cd81cd14f619645708ef6839b0004013870902be1fec5358a6105860274023c5a7008d061e1ef8416830b0a3400040ff845616ac47c400193e6288409780ff030a009c0008af70ab219bc53d871315760ad415882950ada266c5358a3f0482061c504822b053a14742c38fcc830f090417886bb05a206ac20d418585a203fc0c28a61147e090414e818713890616168802701fe1c4c5308b531eee1dac3cc8293138a05246438a0904560bcc0e68559030907361688ac503990a4e14980ff93e62884097859b133615cc07f829f147e29dc01383d5004e09dc53583e30b5602ec81e85a5074103fe2b9859b133628240d58a3f05a2009c2d7855901fe0d4c53d45af804e06ac12082e914ee0b4413b8a6b02d629ec35d841a8b3704bc53b859b133615cc77b87651bae160a2cdc0270ae604f453d424d849a3eba2c5c64d0cae46445354583949a3b7c8d18a6a84bb090412e41878292061a2b9ca210ae629dc5308a3f04822d4c12e4573944229dc530861d1eee03f43b487a31fc60a444e2435388ce0d4c53b413d8e121104339813c8aab130c795451d85e204243328e9b0aa9106e4f98b531ecd09f6084827d20dd0dee30e80fd2316384c7f143358f423aa218cc6e11c42134c19a42c3883639ac3c9424b8e26220440b81ad8c4e2af20d4c2bb0586092c28e41879eee03f47dc418587aa39e20b5c4410e1205aa023c70907aa11d47148f391e3a0eb4281804682d701540c286b70c5218ac320413d88821c244e9801f0ae604f409f415f8e1223b44eb414b88821c2459186450d02250a013c02700a704bc4cd4027804e014c53c8a7505b641ac4248dd70ac2119c4658e010b0e282405d814b0446248410c82f3147e2d347df8a6b14ee0a74038414b94ea014c53c82db20d6214c39e9046820f02dc00c40718cd22222029c027018e04bc53a899b0632014c4e28071020e088c4e78a3f226229ac284876502be462c54d8a60820f07cc23382f111c61b044f98b530aca01d416b80e30eca05ac7ca8ddb035206b40a4814b22ea049c510804905be1c940578a3f0e9a04043944071825e266c02989c514ea29dc2898071139e28fc32c8edf10ba1ce434e407194ee266c4f98b5300ea2d643b29145147d014e1bd829d15e628fc1708227030e07cc23382f111c61b9c063872114ee19648988f931dbe29ac04e885b10ba218414b87670f521de45109175166e090449a89a501ea1cdc038827514c200c403d80530a32041c46d80ed1eb6309a1bdc9f316a601d43b28dd7053a29dc14890611dbd0c66013858314ea28244e2812f1336164423382f10dce1aec7f3885b10be21843b387d90e761de4093809d06320a5451f913114d62acc52a83b90a2a201a18cc77914ea131c4f982e10e4229dc2898df50ab617241da83b90e6e156452a8a210dbe457c18c860f14c20dec5354583853a04bc4cd846705e2282453a8fe710c21de4093885d0f5229dc1488a3f1412160c14b8a208b07196459b824103ea09d2284c75d15a501ce17081b503d237e417d86c3219e056c03985b50b5e1b5421e84e2896f1c1c2c5425d85a63dd430e825c8943) (ReplayFast.packedGroup 6 0x180c4c5860d0c060b6c23089ef0aa60a6c4fb4615960627c2306c9f90c0742ac2f68eb1134117b623081628bcf118423f87f30d720b6c2a983f1028d176e8ba872d1685173639690428b930ba468345c7a0de260a27dc669030613ec1b543f391de0fca2dacaed07be3c2a2d9c6e10bce1b922cdca470b3629122d7d1030fe5137e35484de8b470d3c6ca457d8ffa35522a0cc1d23b235c228bcce9082a3642248c6f70845121611181b505ba412a1f9c47b1cd90a8e289845d0cbe1a7441c883b10821e6c3d38ddd0faa2c047d0847d0b820a8c36743a38b42150a1b0ca5b078629fa17cc8b50a81092e6ee89d4816f0a6c05b851d020204344cc824b14e20bb423088dd14de0b6c2a9814684970bb42308a6f00be11fc3f88ddb1bae049c04e80470c0629ca05bc29b016d07b623781cf13aa1d9c6ee890f1dee04744fc906509260e0456d41cf950e42ac4fd418588c215f20b1d01f1ded057e0028965215624ea0a3c2db0a2d02de28e836105da1184080847b016e1b2405e82f9039e42ac4b1812713ee027411883d51566058c0a38a58817b1ae417684612086301c23f87f30ece0b6c1f983a2816f34d405b8a8305be057c17c8a8512c60f544ea876704961d1a05bc2ed08f602f44c48231016e410c04e83d51566058c52d81478e3a0edc6b040238046124205bc2ed208602741188577028e0b7469a83d5016e061424281ec817b118405e857d88fe21e44fc40bd82be118423f87f30ece18c4815828d0179058e01985a71c52058c2fd86790285092e2bb8231016e051c12581ec86c30434080851d06c226842d185af134211ec855898b0afa0f54809871d132a0edc6d245af933e265c1f9cf83109e1f6c30b82db07e6154c2ed8f8c8b4700148ff892c86c3267c0af89a320560a344c94101853604020a8c869079e111c1b04101851e14740a8810108c229b42d188cf14e1168e5368a6f05da1184821847f013a1fdc39d85a322be15641de8fa7052e270a2d1c47f0fee1cec53685d514e629bc52f83bd060e27c414b89c30a263e9c6fa85590b0e168c2a28a530bbe0c4c6c345a3879e1ee40c9d1571e3a138a080c151051e040428e8461032629fc53e82db0aa60b6c47582ed0a2f1184603904308fe168c3f9419b919e2a0a0c9c47b0e460ef40c8cda501d635aa08cc5451b1904060a8851d051e04041768461208611fc04e87f30ece16a45598ef714c6295c4fa83130bbe295c53e828d052e290488a8545138e059c28b8d2a82030544147851d0b520bb4230904308fe02743f9876715660404532874714b20a3414b85df0626290c88a854512de272207dc08901f60462080c5a905da410c04e8c0715660ef4230847f0fea1ce43fb873b0f9a1fcc3f880a90092175423d810114a20a3428885cd052e07ec88a85451a4234c43fc8d4082032acc3b385a902021c843188a5d0bbe0c4c4518d8482030a3455985a90a1a064414b85df222a15142a5819b119a26fc51c851302ce040481383151a5506462378767162e14442e785cd0ab2161c189835b065a451c60b9015130e194c31d862882a304344cc810d02a2268416d862513390546086851d0b52267c441899d132e0a344c985af03820ef424187f10fee1fd42a5878f0e761ce414b89830a26059c8138191032622f42868727005a1df40a845af933a131c4c5455f8722157c3f445a38ece09ea28ec9ff0536027a1d5c535075507260e48a0a813f027c50643a387e209ea04fc8b1021a027c4c6846108fe1fcc3b38ddd05b63e0c1468a0105d2301c821827b80921d0c08d421388c2233a04fc09f021a084c4c68a0f141a281c13d87f115d909ee6ed8dd720de2934500814b1421084e04f8a0f141a057c13d409f821a027c4c68a0715da1fc46ed906f04250a3e0868e5483c30ef40f0409f821a26345078a0d013e09ee508902b04270a3450041c9860e279204fca0b141a16a4146809f08c211fc3fb873b0f9a281450082e9077a0c1c82189e5013a2acc501819b8a220c4c1ad832d0a2245e42e685590b0e06e48a390150cfe138a04fc46108fe001450082e92086301c0248101141628343fb873b0eb21fcc3e88797116228144a389e5077e021404f85650336072406c8fa7005a1caa0f0c10903b90436097810d13fe251c1df81e1142209ec1098005051e017c50081d50a3909ee0f08a1108be251c1df8a0d0426001402f847d0fe21fcc6eb87670f623ea2109c1e11422117c4a383bf203a27920f0c27b128d0436097810d12960784086821313120e8c22e8a23079212043fb87590106467a1d1c10d03c2084c4c48aed0fe61d9c81d9163144d084e0f08005021a28a450f82ef03960bbc1d18665052a285a0f0c10d129604340f0821313ce288c1e4882d203a027422e88c3143d084e0f0810d13ce40ec4138a2683c3043451489e708be40820e5c5251449043609781cb021a084c2d1828d03c1168e576805e83c30784109805f04f6255432f8b0d013a0a5c2d1893284f72c3404e83bf04f5078614d896303c229f22d2c7f315d9168e0b382e70fe21e6c3d390c08b3b29147c18a3a83c30f240f08b0c821b04340e5459b8e121fea109c005021a08e4109881b1186027414b859b0b3a131c84a89ea8b3b24cc2c189a68b37290484a89c68b17258c4fb8a7d0b070f2441641cb825e)) (q (ReplayFast.packedGroup 6 0x21c42381750c9a3eec4d3408788c211fc3fa8739010e0782078cb0f052a0782043c3e308e2101c374842480eb026c230847f0fe61d9c3f88ddb03e6031c094863122ea2d0c03a88a90de2279a03ac7f11bb645d43f9876705ae2ebc03a808701e20b1e6ed86bb05e204ec2ed409b8022026a144c457080d099e0cf840681df286c50f842b1451030e0618209017f118423f87f30ece03bc06180bf04130044094898f132e0f848d483f90ece26844cf87f30e262bb44cc847f0412402a0e7c98b133a131c4c6415f931626740458af48187004404d846108fe1fcc3b380c301df3bdc4f740c38022026c05fc46108fe1fcc3b381291dee02fa05ac0b500c902fe8c589e6813718344c5406b8baa176a027c07b0e6d00460e782fd00d6209432685a72076444409782670252025c1718b0d0186043402783b5002226b4407883d077e33ba008d11105fa209481d801106d20abc7d7824d04a2425c3468ea7067224945274011a2220bf441280c3017e40ec23c86c3022600441268289055d004684b84171d4e004451a404f84ce04bc0e78b0d0186043409082c70136017c58583e31206057c15780ef009d042e041893c809f025c63b8cd519d234bc018804f0272042c3b0807f0e51057e0948267025e073c0358b0d22220bf4412903b05c6030c2d382c7021a026c02f89ad1616025c36181130022182c166908709363a9c8758d0b02be020c627825918f50b1e133812f039e2c34061810d0732211404d805e8513169c41286c30022105c85386810cf613b41d48dcd0036111c190840b09b600fa04dc45d08fa1fcc3b391b10aad01ae097847b1d6208e404b809b00d616043918d7518de020c49f406b8512099c035812f012e222c1da81291d6208e422b8c691ad60da415783e7080e1b441634369863a0da401f81a306d90a2658681ce813704bc04b826700d6222c23d8129039e0ed417e8b0d01360a241578faf04a23adc2d683a508ed0a2618e853b06d1026e383863309720a241c5406b825e11ec0948267039e3ac411c806b07360e5439191dd01350e5604b84790d86044c23d84571aaa0e5445d83db07320c742a4803f03460da21cdc12f012e073c75882391186017c22e9121094501ae0978eb104723554097847b04ce073c758823900d62c341cd8eb686d30c742048f6f007d01ae383809b172612e46b086ab00d60f6c1cb83688aaf1174251c4810b161fca20bc4a30c1645a20e7c1cf082e04bc133811300be11cc1f184231d92140c75883a1021a155c1df864d08be12041f687f305de07543b38ddd141e19dc6f987468b171d9c578455784ce105c097805f02260f8c23984231d92140c1d0815e839f044c1338417025e017c1f1847308463b2428181cf07430f8c1d087c8882f155c20b83bf025e24ea2c1cdd7169a0a544aa45578aae117409781290b06279c405893a8b0704a44a2842d13d1155e22e88ac894b15844fc4431879210b640484808597197c4644267825e099c1658eb1021a10b44ad8431118627bc532809d201a160c3b78a6310aa40ec6f98a66886304bc165895b00be27bc22e9020885b099c097842d08ba2ba402f442d859627bc09782670596256c37c911114c50b2e133812f0596230c04e843123520fe45748a832076162a1fcd18b0ece1fcc21683f8859704bc02f845d15da1fcc3b3918b0595099e13384a5025229a44058a1c894b099c097895a84cf04bc133845f0862407c8c544319d620432165c129129640844f3426782520b2c3b587591d62099c738896713f6027404083bf01a9099e09482cb0ece1fcc51482d30eca28444b389fb148e06ac12082e70ec610c413342cba316254c80689e884bb022c12e42278596155a029c2270a7a129402945b390ee158439a414b950e44c4522412984aa052c09480b708ba043424bc40108fd052e0a58255025202dc20bc87915d9052e146814a86671f7c22e83df082e0ef407d854b0e521ccc3e188bd0a1a125c199861105b30c4c2da414b84aa04a405b840f0c0504a6094814a828f42ac4d0412985360a3414b863f05b204a40a386030bda08ac22b82df0c7a16cc5604147852e18fc16c8255025216a40a3822b08c221e4561414787de27ac45489f905d2051a2f6d0ab07e729c42e48a4485b30a3416c860307e617b4855863487e711ec09487fb0e42457c31e82df08ae0b6414b8409080e3d1422583e509863a0c343884685b30a3409485a908c20fbc320864505b2200c42488530e7a09542308ddb07e6194c09243f385e20ba41f98a468ca7376c35c8127027609ea322c30714fd190623089f905b62bea31acaed14e117b63f887f30bda376c6ee86150fda1896520906f14d9185653881091489180e4f585c913e117b623087f10fe6376c6ee812505d2290452287ed13d5172e2e48a4683c327d44f581e113e115ae2e58a82825304a40a5ceb10bda262a094c29b0c4a17b4301846108fe1fc46ed81290ad6052c30a462793ee27ec4f882f10a49189614d862484c7098c4fd46258bda1894094c9f7051a04a2312c5ed13de27dc31289f111be0a344f5462588f63ac42f689f51c2a0a344f582e908c211fc3f88ddb024e1fcc3b387f50e72211c326809d15e2232455989ec8bdb17b475888ef0c3f402c0b145ed8bda3ac4306c99d06130ef418446039d62) (ReplayFast.packedGroup 6 0x8c42bb84410e12205c14b812b063217dc2d080b280ef02f402980030462046412580770a3a285c51382e70bcd01de230847f0fe637741fc8df3148a0fcc5338a0f05d20f8c2d39043120601da125c053025e04644d0898f1be6125442941198efe000a05ec05305ee21ec029812f00061dfc08c800300a61dfc230847f0fe61d9c125851d017a289a125c05305ee000c118847b0e6e01ec1ea85a7029a06e447285f903d6134413f41199342263c0c2840516162662029c05314ba014c52c82c300a604640978a57132a092c51c8659077a392a125c003025e26540da822305e60ef416c411980a6297402982c314ae1754501405380a62a14161847b0e42014c001824b15020f0c288836909061fcc3fa87670e721a7c307811904262a1a08cc1b504460b8443986e108ae05c45348297062604621b4c12f13450b6622f890082a3117c0a8405388be000c12582c300a629f41e184810fe21fcc3b381631c961e545218dd70006088c6ed86f50f2a2ef454a878d0cd2299414b82c9a31628920b1c12f133d014e22f8003049604bc11182c305920f0c288837908fa1fc43f98dd71bba014c1b482d905e21e5452685e702c6292c14b850885b30e240014053858611ec39080031b6615143af80528593117c001812f08fe1fc4815899d0f2a2902125c24b05920b0c0978a81150e084c4d142c984962a14161800308f61c841258a9305c2120c3f987f70ece1cec54091790ab2388436f84570c1e05c453481c905b20402125c2c3018e0b2409783b7049614744888a7c8497117c24087f30ece1fc4169899f0e6e269401880f5049629f2164c45f0586031c097847f0fe21fcc6eb87670592051c6039043149a06dc1c5851d07371754511438b9bae376c35d82d30e6e269409d806f006203d41c542c9933a17544c642c387360b0c52e8a59000606d45a2845f205228e2161c39b14ba0e6c09782c314b2384429281b7132a286c2928a5b119a096a161c39b14ba0e6c001823107aa29647088525036e286c0018e110a4a0fe40038a5314a2115c16183e309fa073467b84c5059220621cdc00307aa08c41cac3b71aa90e2e47f872c871326846a2898e86d337cc5438003025e15ac3ca89a085cb027417283ad19ae2ac2197c2e10aee110438483010dbe17ec2ff8435099a168429c812b00362a8c30282bd0e010c6617085770e121b7c2ff85fb099a0e8a115c3d5046216ac05d892105e608ac29c829d15c50c1e179829d045507362bb81cc860b08c40d6c2e10aee1c4c44081ad0dbd041e046810684e70fac80841a9860a2a62058c2e108ae0c6425982e104e501ce361822305f60c1c8678073016215e40d48b551bc50c8637383c480733d8c01c42c3845e0b0a115c22b15810c5e2078ae685eb0f04406412d85ea04b2184c6a90be50c1e0478484816f103c05b409f84aa027a182c66d15b106de12a80b6811b02340db430385ce23da172c1f312fd083e1df820e858f040c3b38ddd062d098e081831684b73e3c182424b92220b1a10dc3c308ba3f1c165406b88c211fc3f88ddb00d508261df901a83db086c597416b81fa05aa0e2caed23561fca0b5c4610b5e11fa0b1ca37205628620a8d1b30aa1051629a84a0827b11742308998825315a456e411b877a12b478940bf8b9629ca04dc471066e473c0a8407584b60712032c303053d004611a90a28013294452d8a1b04963f22001c09b0006027409480bb0022118405f8009028a046c4f2877321a1002605f807500060274004801108c21c3487882e5024e1cfc3b9908100c902fe03a8009002202fc230816b027a058c30140658d8a27e2008c0090022262c1048065215610044d08aed02d626620f0ca1f0b92285a0e7ca6707f22a0a0e4ca6907f22a12078ca2905e2410a004c003013a004400480bb039e11840e482ed024e1dcc3b380f10006004400480bb039e118404e81c905da0ef439f4185931e265c8d489a082bf118439f848105da1fcc3b380c2828f0bc41768a10818714748c58a048137004472a4047877e10b2004c1290012262c49d89e713ea1184218400980121184810830712c100260af892d0fae1dbc8064003802211ec09a81290186000c03a809b08c20f540238009028a279c4fb89f9080a37cc4f8885320261f5447e89ec828b42ac0c2411b8ece3774840874713ce37cc4fc410f84822fd4837409b80ea000c008898b008e051a03ac0030186004480583d500ca01d40b1862707c6404c67b81ed13da0cfc1d083b7171901d60618003002201941ea900b013601d414a82628137004430f4087852a291a03ac56d03d90196008900b092d00262d38f1d1e721c340a28529206e17d2001c09b08c2000c0b189f4800701d404d8461018604a40f08a8f1152279c4f283bd1e260b4c176873f0fe21fcc05580a91bb61d9c092811d0236022407a88d700061d0445482ed077a1cfc05480ab00163ae42308f130fe61d9c09489e7105e27e400487470fe2376c09284570fea1ce43fb873b0f9a152c063808704da043c1668b1700ca0f3c61442cda2f214441c4835b082a0cbc46c869683c32a3c4f285d513f5010679c804110b105d642386a90c9501d604d846108fe1fcc3b3807501e33bdc4fa407580ea026c230847f0fea1ce43f98767018604a418489e7105e27e422b80f10e8e))) (q (q (ReplayFast.packedGroup 6 0x14740288003020208c41168169143e151c17b829e82d30bb400185c915da179c8218c07142e1fc43f987f7144e02ac05481031172288c05887670e7628741de854b066603ec28688bd0ca223ca080c16900160f3c0808a2282d3002c1e7846100061dfc08c81e1144e404c16d8553143900ce028847500160f3c0328003025e00cc118822d02d206dc134899082d304bc57687f5131e26744c187390a260a344c9865f0d3900ce00583cf025e00cc4ce8101877a3552019c00b079e000c032812f00a21dfc4c789a1036e00cc57687f30d8a358204fc3d9065d019604f800b00a2040417683f904aa000c23d8169046208b40be81cb14ce10140328a5e8397002c1e783f908c20b4c80981cb03220b1453841cb88f61c8c2028da503730ef453f417d8006014404f800b02020bb40b4822d04620fe4230817d138223545318513077a3c4c39f87f10fe61fdc3fa80ab0152152c3b3873b0e72269428688d711b21a7a0bec00300a2027c005810105da05a4116825501620a7a0b4c00b079e0fe4230800301ee37cc0b4817d0322013e23083bd1e26013c39f417d95da410c027c7f3013a1d9c02780ec82d30f3c3bf811907e6404c53341198b4e11d40a68969037217e429584ae82030fe40018a052026281c2e48405140202c450740f79092214c6ed873d024e22fc39b409f825e0fe44cb800b025e027c05ad0131331027e1fc8051025e02d4001809f15da1fc43f987f50f4e1d9c39c8737134a03e407a898d133a265c058807f0a96264c120865f05ce1a7434d82750a1e184c0b440b580a2002c1ec80b508ea169c0978999066e43e44828dcd01ed02d6001823100a2002c1ec832f013f04bc20289a080a3027c005847b0e420144080851d016a06dc1cd8a28816b14740a38345018e14945769043180e1fcc05580a902061d9c08c88fb14522a043fd83cf14d20ef407d80b518610406005810102fa07248098a7282fb027c08083f9001605f42ea819194c6404c536417d940e404c502410180a2051c04f847b0e42002c2928a81079e0ef46d2409f80a2118400583d9068a051c04f8101023206dc0778493144d046629285e7150d040604f8051028e002c1ec800304620fe40598a69150e404c2028a728167000c29280b3202643e44ea81cf1ec24702059ca7111ba096a04fc051028e118400583d900060d1404f8023145211fc0e580ef0fe1027e028814700160f64001823107f2014c0e4852514be0cdc87c8cf706d6133c1f4852309cd014e2bb845706a613f431c84e7088605f2028c051025e14744d1898f05de14940db405180160fe409789a3131a265c17790130a4a2662005c00300a63f140058a590166027c005805114ae084c52d40518166027c0058051143604042e4828d1471014604f800b00a6000c1fc8a5108ea02c451c85c900a2294a059c0b300162962059c09f001602cc08c851d05da179c52d411980a6002c04f800301660464118846105a60fe450182ed0322077435c8df314722944424885504820f8c6ed85a712061ed409381f503f2348a0eec00b14b5064652d840514a5046617b81190a3a0bb42f3887b145904661fc8a5b14a210145858a5281670464029409f801604bc4ca400b80a6000c7e2800b016606440ee82550202027c1768c07021204aa0eec19108c202cc0058053000629f451283c31136120423a8a650fe21fcc6ed8419150602c4521906f14de0146764867f00a208020c8c00b02c504ae1468a428167014c005800304622834097899f05da0f542d383b705ca1cfa03bc60f21d5002e03b800b04aa040404f80b30256172417685e7051a2912095c12f1342267414b828d13060a8c4c940b395da1fdc39d87cd0166172405e83c30a220a3446091790ab2457c51d859504960d6a05ec28d148102ce57687f50e7204bc4ce828d0596264a005c07708f604bc0058723016602f45118213144d02f6230847f0fe637746f98361032102ce059848307862672059c7f31bba263c6f989a0801701dc029800305c202cc095846108fe1fdc3fa87cd0e761ce4005851d1446078417683c30a221a7c821860f013a45e42ac86e50dbe10dc22b8a1d06260d6c19686f3228d002e03b80b30256118423f87f50e721fdc39d87cd0fe61d9c3f8800305c2014c06383f90e6e269401880f504360f0c28881dd05da410c603806f0156002c34f869d0c1e184c30d865d017a23542a588f2817b115c372855922f1002e03780f50062230446b800b0a9602f20eec8b114020ba42e681dc84370fe4230847f0fea1ce45208a630b9229b423a83e31d921ba4144412b816601dc09782490fe61fd43b38739133a0f844c9851104361a7c4cc860f07c60a22059c00305c201dc02980b308c211fc3f987f70fb21f3439d812b0a3a288c45c83c30a2202c450e9179062615641ad832d0496287c3e28e750de60f7421b918507e9092e1769043015202ac603846108fe1fdc39d87f30ece1fc40818415066504ae230847f0fea1ce43fb873b0f9a1fcc3b387f104da000c1fc8737134a00c407a80b114c6281446a83c305da01fc2a5815f180e02ac46b800b017b0b348e140b38006014c097898f07f202c44cb407780a6000c09780bd00ee09540db80b7013e02cc09582ed180e179c30a412b95da1fd439c82971326260c32f90e68167) (ReplayFast.packedGroup 6 0x375c3b39175018601ac0488071851629b2028c02308c2002c063807300a20ef424087f31bba01c404f8877152e2a1a04fc0c70046002c02883bd08c212043f88ddb00e6084c538809120de2912048c295001501c623084810fe2376c3c6806b22e90146063800b004601cc230809100a22a0403b8ddb152e29b4837807080a3008c230800b000608c459d8a8714ba0edc24080510fe50246063800b004601cc23082f10122282c53f88eb14ae01dc1db8ddb0f1a120439f83ed1026049453687f3015613ac1634091818e002c011807308c20f5414a80910f1a01de3f8807709010246230847f010f0bc43f887f31bb6375c09381251fca027430a85871e3a3ce436640778926165a039c461000612dc54d8137028e01cc1de84810fe2376c092806b14e641bc043406b88c212043f987670fe2375c7f3851d1162281c4d28737020603e40354073950229b48988071852a2902011c00b0006008c1188223025e267403884b7134201cc4cb8077081e026c0db8995131e0f0c07e81ec80ef04bc001800b00e212dc4d080230462267409e88ce80e704bc001800b00e212dc4d082db004608b44c18231133a16cc28a8995202604f41624071825e402c001802304622674111898d13463df443087d51e2501061708e6f0c66115c2048407063a0f9c08380408047000c09780231f8a402c4d1800b00ca267405d8071079e03b403d8f130fe21fcc6eb876715de1cdc08e89a1131e0a844e782970ac501c6001812f00463f1480589a3001601944ce80bb132a01cc47e87f10fe6375c3b38ddd10ee26844e78993118e0bac4cc86ef0b0e08641f0829700e101ce001812f0016008c032899d1f8a402c14d898f00a620bc4d04053836a014a032c1b507aa0c1c7fd4023825e2634032899d00462684311887680cb000c097898d0046268400583d51676268c80582ef00ca265c039829b131d01ce07e8fc902de212442989991bae1f5443f88fd13290196001812f131a002c59d89a305de402c01189a10926375c376864d00ca2cec0a283ab06ca0c6c19c899909ce093c4634065825e0f541ca89948047000c097800b096e268c0d6802280a3377402891c080a70b8431988730811014603b8f1e806729fc5978a62804717544ce402183aa28441738a468017019423080330042002c0cd8a7c8017008c005800308f63f1411540218006008c7e2805300a2000c01181b504460b840198065001611ec39083cf017601cc0489167052e45b4010409181522892039c2e108ae388437085790ae218ac594801e80a7000c4e7802280a3000c0118223001611ec04f822a8067000c0118fc500a60194230803300a2016e54388cf1501014600180230446016c14b805100160f3c05d8be50b0e0b7402980650122312442d8e031566185202dc05300a2019423080030046088c00583cf00e6016c17880b281230bc42928f7908c2291451e85090925016e5438a471be60ba407b405180a601940018023036a088c179828d00b6093404883b500a10246230848105b21fcc5148dff150d016e0a8844880a7000c0118fc50006008c0da822305c2002c23d809100a600cc390805b00e6459c8b68297079e02ec010cbe510960082039c0650046002c1e780bb2116078202dc09100ca000c011805b0556027407840538122000c17080650046002c23d845700a6248c3908e210ae212fc039901303c1024600180230446019400583f901220724178803314c60f3c02740918016000c01182e108f6115c02987211c421b842bc85710c5612fc1e780bb165101ce0da822305e62bcc155817b1c7e03843a4821680cb058c00180231f8a000c011812f00e62684032898f05ba088c4d1828d13263de4701885a80e7000c011812f00ca263c039805b2016268c814899280cb04bc0328255030a04bc03289a10016101405a40658006008c7e2812f00ca0fe44cb40658006008c09789a3201606d411182e105a60954005847b08ae014c390899d1c4215e42b884bf1e261fc43f98dd70ece3de408e899300f60bcc579817b03ce38fc4c182170a823d1c0ef4053836a088c1ec809106a607340ab853902822b8a028c0bb01da08540bc80988067000c011800b08f608aa011c02300a211840198a7d033600cc0298a85004629f4028806505da002c23080031e260ef43f887f30e7e376c3b3809d156629bc8378a4301620a341648a6480a7008c0198a7d0baa0192011c0030462002c1e7805108c200cc0298a25036e008c54180fb150a046405e8a4281f744c40954053800608c400583cf00a2118401980530efe04645418a43235229948098a6f017b06648374053800608c400583cf00a200cc23d80a900a61c746b540a985a605ac532406580662832028c1630067019428e803305da01440058003020206dc05b85c915da179c8218c070fee027439d80a9046208b40b083cf0f7202f414689bd077a37d47d385870ab2064a054c033020206dc57687f31bba019428e82ed180e040c82180a9015602742f385c9016e000c00583cf00a203b40b480fb02c30a3430a40fb836e2bb43f9876700f61fdc39d87d10fe2147400180bd02c20a344608a3b077a152c19980fb0ca2196c39883150abd0586058915f052e444c4de81610be105a61e786e70efe04642cd859c8203002c1e7803300ca)) (q (ReplayFast.packedGroup 6 0x29da060c00323522a2205fcd8b1c8a36ea05ec0030266000205bc6c701b902d600189f304de29e2059c5d1135902ae0018a7712be295426e89c4815306040548d9b06aa361a054c3590549027e0018a7714421874530409b800627cc8c38a20812302444ed86191369024630b861d1375022e001895e811341cc00d40878006288453c8a77133628fc7c78a7a80ff29fc2b289f880b71c8c02d407d800628fc53b8277133501de38a859280e3000c060406b8006292202dc003003a257a004c955226224b2001c0090c7e000a002d13112a9000e00280030012251a001c003000b01dc086880b0009000e02d800505de002400189890a4a117c4b185830925016e02d8009000626240028077021a0bbc292806b12ca04dc4b1406b8012000c4c481c512b5016e004805a800b001400480031312117403b810d12ce00140048aaf04121cda02dc00512ce25842ea894680a748644964005800a3ac403b4047836a0b7410f8e330a0a2fdc2278202800b00241478077000a444400480031312014c22e882f008d014e0018005096e00244c4845d14fe10c44b24047841e2582002c00900a6001402f845d008e258a029c00900a6016c22b806b0602000a035c00500be01ac002805f00b601dc029896115da000c3f887f30fea1d9c39c80b112aa197c34d861b0e6e01fc4d280f501f20b4c002805f00e23ac44b640718f4e152c03882410cbe0c0c309869a80b7002403b8053010e016c12a8aed0fe61d9c03e83c920760fe4531408784aa120c3f98767236201f203bc0091ca90016002800280e302c44aa4053801201c4001800500be1014029896280e301c4001407388221eba038c009000a017c004896500d72024576405b9312000a029c45d041d013e0fb804e80a3374c39b404f84820ba413e4041844a382a019c2d3011615941194023862e2a1432f8a46801716ac07f80bb1aa10026001800b0012088c03280bb1f8a00cc011846108f6013c38f805b00820f3c076807b00a22b340dc40518016008c0048003044600cc032804f08f63f1438f846100b6010405d83cf01da01ec1a281b505b20bcc0294041800606d404f82d900820ac45338a5b007238ba027c0030016002411180bb1f8a008c23089cf009e0d141e780ed00f6014423f4053804600240018fc508c2002c2408051853611843f887f30ece1cdc50b85c901dd013e027829b0015013e01184610006002c004822300ca027c24087f30ece1fc44e782e11f8a00cc0da81f3018e05c417883ed05b2193415d804f1136285c2e48a1f116a3d5c54a83410351013e3f987670fe2376c46a8a1d0e6e269407a80890bb501060da846109020b6456887f28067000c00482230046118400583ef1f8a02ec0328033079e03b403d80410d920b6c577805b0eca2c646ed879500d5010600180090066088c1e7800b00ca3f1401184610082016c53f829b05e2013c5134041800600240198223079e002c0328fc50046273c14d8041150228a452382e9009d01060018009139e00cc005806507de008c23080411e26290489881908083008c01983ef000600244e780bb04460f3c076800b05c239bc2ac863300f601940da84610fe2376c6eb91b30dea01ac108811b0622097a019c0030016002411180651f8a06d40118461013e014c240805b0fe21fcc16c87951bb61e341588e0321fd002601184610016000c004803300e2014403b8b3b013601cc789804080e7000c00580090066008c038805100ee0a5404d8b3b0fe21fcc0398ddb0ece462c87f82130536288a03bc29b0891014601980090046118402880710066002401184610016000c118814507563d8419b809108fe1fc43f98ddb238243fa038c0330006002c0118461096e0c140388a811e261fcc3b3829b02e101c6001800b060a00cc004802308c20146048847f0fe21fcc6eb8ab70ece3f94061859100e101065768a6c8067002c004802308c2000c1f7901300820144019829500e612040dc82db00ee1b143b9407788c20b1403540738fe21fcc6ed8ddd21fe21dc035c19120de2902019c4b7006501468098003011a008c230800b167604dc0a283ab14e62a1c18e833b092600646ed824d20de291a020c0090046118400580030dce00cc23f9013079e0a540434033879e04dc020400980461184005800300a200240358073081e06dc2248b3b013e12043f98ddd006621dc533889b144d01ce03580090016000c039809f167602a4543407380461184028806b00ee376c004800b000612043f9876701860bb40928091017e185459d82130c4901ae0048051004611840058003096e0c145348a93113628a405b828d017d0026028802300e601ac20781b701560ed41db80088157103c0db846f05e21184240815f10261fc43f9809d0b0e3cb43b38f3901860f5448880338066288a035c07300461184005806b00ee376c8ba82950c2a02a61db86c50b4a294a035c07300460bc402884610006031c240815f07da204c3f887f3013a13ac6ed87671bba45d4061804900d602a453f88eb04c629b2054c58704620f546a88aa680e7008c178805108c2002c00182e1060a027c240815f07da204c03987f1013a19342c3846f152a3cb47ab88b506820fa479c80eb1531027e1de83b714ad01ce001800b060a01440118461018e12043f887f31bb6) (ReplayFast.packedGroup 6 0x740a3406581060f04028404f85a643640be4037a1560532018c2db10ee100c5bd88490062376c09d812512f6049a005c00b025e00dc027829705360a3403e813702d205c40b581570212197c13c87ab0ef241ba00ac13702ce05c2005c01507aa08c401b8001036a3f142d580bb01fe01947fd800b0e3a0eb41798c9b067613ea00ac037025e00540358295009e3f140b4817102d605443de811a80d700dc0978015009e00047e2816902d603ec0a881571656046a01fc5610279005600a803700020a5c14d828d0e4601f403d854112ae34046bd815b007e01aa03dc28d05360a5c00a803700f62bf48b2407b80021c8c03d8fc500d61a2c6bd407b80021c8c8898d71079e060201fc84b211d005606f80eb00060a34111822d2226000414d8723011a00fc00a808702b6039403d40878a7e212c8ab407b85ba44d200ac03f06d60db419d80151ec2066201bc001006e000c116823101be0a6c5598723007f15140c08db2806f11bc06083d5007e00dc03d833f06820cdc04385a7074a03b404c83eb1fde2c54212825109be1a22043c5f90bf6068c268830c80f70f542378fe9084644ec1f583e9020e05742214037806e0f5423785750ade07940f181d716aa03b403d8423084e44ec1f4896b0c520a0442b407b8ade15d4237833f066e0e9403d814307d21094105862915c500fe06083d5025e0004073803f011e15d42e885e3227626b419f8543052e247c1488086811f07ac06d808f1fd20d040d6809881cf0f5423788b500f6137c0f58f57084e0d0404c407b895222940a1403f87aa46bc000803f0bf217fc2d3871c807f0f540008559007e01ec78b80a916f604aa01fc56f0aea0f54237808d01da06a40cb8fef003200fc7228ec91f4a18a41d28ae2818311bc0468001018203cc0b0810f02b2039c0f581a90b763fbc0cd81b70a4e15ec78c82b109560dd480081b102aa3b220dbc08d09a6135420489ab068206c20cdc4cb1eda06da0acc46f011a03b47f4808f067e0d0400c83eb035a109478b80a909961aac29e410f80020304079846f01b607ac0d485bb1fde041c01f84d51c8a149c2bd8f191d923e9415884ab021e05560aa872321aa1a24143829103350556338829d0f3a066a087c6ab1dad03ce19b83cf211607fc1b580db020207aa060c0c101e609cc1e78107211503ce060803708de02340008e4102c205544d580a906820e4c07384a70032277c69a83eb1fde245407982b30762043a0aac1a309a206da060c03702b205740aa803d018243e40db80a902c106de17c854481832d542378001079e03041c9810f1d92058c0b7815f02a60542087c41f08b2102430286a50c85030623784271f4a3a544d5812b0182043a0d8c099003207ac722803e835f0e4c22841ad87d63fbc07982b303d106a615991388337000438f8199812601f202ac83f163a141a013c3e308aa1b0423482bf07ee0154228854f056e18a425f891b09fe07c2001c003004d000600180008327000c45b419180061f020c2c0030bd5060600181da803b000c00e417d80061fba0bdc003129105e60018a1482e3000c51f416f800629820b5c00314d505a6001899a82c7000c53c4161800629520afc00314e9055e0018a7682a3000c510414d800627ca0a3c003126d051600189d0827b000c509413780062822095c0031521046e0018a7a8233000c4bb410f800628aa05bc0b71bc1043631e840681ef119c44740f1929e25c44bc815312f903662ba91a680ff000c4d080fb12ca29e41da810d14e2043c52d83d114fe046408d8a87029604ac04e808300fe1e144e5806101b21d4c3ab875b01e21f2c07b412b9f26195c14a8a828233268423280fb12ca0bd4507410f80060f2c53c410d800629e408683cb14b5043600189a1021e04ac0da810d068a29e423480fb12ca020c08d8a870232122409b8a6707c61e343b28b2d23620b3c513898504c207bc57c8d46826f03ec4b28083021e0d141f781371eb23d8c19184d90bbe316c6498c5104b2289a09bc313021e03ec4b28c2300c2272c1108d4c825726840868a7f076a283c00180fb12ca29e404182f510fa10bc3aa87d1071a0c441898a6708a640c208dc64b0233000c2468a78821f27e407d89650102043403fc00301f629e404b858100fe1234647410d80060f4453c410189963c6207dc003026629e207bc003068a299c1898a7906ba29fc0418a5b0776299c18983d101eb35fc7b18c7681e3000c53c81311342376c5a1809d22ea11ac6eb846705e21aec3c686ef0dda29c42c3864d0826379c219836f075e0ecc1e5883e81df115438a848e81c318dc8b140dd88ca0bd203bc45500ed01f600189c4809f000c504812f009e01f44f981ab01ba266a03ec0031412266c5108a6b01c201f400182ed14d6000c17b8a21000229e453b861908ca009c472864d1be6213c39c80ef14ea03c43f28a5481e30f3c07b40ef8006000417b88e50c9a009c0a685a707aa43bc2fc40e180062824535899b14420a5451f800302122cec53a82ed08ca000453c86b905a641bc061c10f1a3e1dcc3ba81af01f237743d481b122f9013e0018a21000229ac097899b141229ec53c86b905a6030c51f866505da043c0278b128187000c510899b0006000450482ed052a030a06eca2100020bb412b8a788187000c53d8a792332)))) (q (q (q (ReplayFast.packedGroup 6 0x296c05180ab83022652051c16100662604051409f836646244ac406783662564041914e80670584019804982622652022c13102c100ce52881b312b20584233806714a611a40198a59008a296c30b80071f0646a48638849143627b46ed8dd71e5a42747bd844b035a280a022c16108aa01142de8717034501160198a5914ae1b9c0338a5305e2119c5288049008a0a3405586ed10ba1ce47dd8297137d0126373816108d223343b287691bae1f6c76f80490352027a019c06714a605840708a5b1cca064450d8a57116a01dc4f68033089903860d9895901c205848c48ab514ad03860b084690366256421b914d22c5019e52880e11472103c0b081b9037e29641468a1b0146019a0dfc85b149906e652880e114721d9c146804481c306cc4ac812102c247ac46f8a1b14b239940708a5a836f066c0b041b3826605820d8c3e31a8d06b66f28a3881fb36fc6d986951b8101266ed8b4322ea01246eb80fd0c3a119c1788f2d15b61bb41ee837306e2195432783fb062a090c8e541ab826606060b086e7030228e4898805f08d20f8c45384230a06460c70e4181830206a61468a1a830325640b08a590302042e23382f11bae2934376864d0215068e55c8a568217229c02f40a3826226547328a1b14a6028c8f582951471028e1698715010e11540c8846514ba1aec5288fd51f7a41242ac813307ba066408583b514ae23344f6819b1e9200cc77b882d011a0dcc3b280a31f2a00b46ed872b020645d20cdc13312b103860708994833310dc71d419788d22b920c8c6c90b7a0a54450815a810f021c0c6c64b1405021e099813108da2ce44ca89590e0619ac10e858713da021c02f4189967222320bcc95512b6259424f894a82930b5435c81ab0292071a01fc03f02f106063b291b082f71c5c18541559446055455586211539059e386815e806f00dc0b1407580ea05320adc15b1c2a059a0adc167018e057c0b1803d00be40ec0b8811b02b642343b2416782c60576000808a82b701c48d8815082b30894716413d807a04d2093c071024d041e16d8071165a464c0a840f79f1603dc0838c248123024409e89e082ab186430e8a9e828f35b42e08d6e828b1154000413d8d9202444ec86211371047e01e805e810b08a478d407582a20704042809b00ea03f40b7835f018e070404b809b010a315a03ac2d100ea047a09dc3d3000104b627c90028257391c67841198e32300a089c4ef1e0904468c48a5a81cb0c8c7228264816b114c77040ab94b2027e7f98a5c80d7123489d404f826e0bbc08d403d826200f4738806b0156013c7588473022604dc08d815102ae04640b88fa5067e0e840888162807b04bc03580ab009e00f4239808b02a2055c0c280b5023205bc148918b00fa1dbc1bd8855029a37cc04f8162816b3b247d2851908123a9c1cc83a50e3a4402055c12f00f301c4045403d807a04c4027403d826204bc04584731d6204bc035807901ca00f473880ab067e39dc158803b02260614038829f02560e8438e9149045e02d2095c12b0e3a06442c28cc5188e0324649412b9c8a0c8c26c849d0fc50396808831f07d2022c0c283cd088626b201ec4731d6204bc035803d01560e941cc807900760394258808b0e3a061405a8071237208bc14f40e588e63ac4097806b01560cfc191849b09aa127448a80e50e3a138c08cc15102e205bc49a815681cb135426785f5030a3b5c0bd89610232164407240ab9f4a109c24e8322807b01e401e806b025e3ac42398291051a22740558cf71f4a10dc722832309b204ac37282e1046a391c4989203028904ae38e81911b7d02ae03582911db604bc055407980d601e415783eb04e633dc19f812d13c63bb409d407980d611cc7388e7705760af47f7814702560d0400c837700f204f47b1412b9f4a04ac2134147866e404c7248490827b3b2424e83268277278c7d7812b893a0ca2093c15102de46a40b1406b82620a7403e806b02623f7c2398ec9053a3ac444e829b052a04bc09b808b02a205c40b0816f02ce018407e8bec80d70a74758889d052a04bc3558131011601f403591af026e05c40b08167226d01ae758812f053a04c404586ab0d5219b4239811300d6107409383931cee0b04228843719ee0a7433686a90d56049c80886a5113a04ac1848459081239040cc412b846a025c8a44127916a0e641d2808b003a17d42fe8143046901ae3548cf7086e04c442286a50d5619b414e8eb1113a0a6c14a88b5025e049c18486dd046a04fc7ee893100d5049e0b1815102e2127c0b7409f824e01c40a88e7102262bfc0b791b101fa1da43ed8295013e0ff40b09011036600aa027c04f024f04bc045404f80e20544758813708e6230c5748157009e007439184b102de24d48c591e302e21d94156823f05521a0c3cd8164809f013c5a840eb9d62131c09b403185b603ac23386bb0061043e0878be7194a062464f410f821e2f8c0c58be0821f063c0c64107869a30ca07fcd0b037e30ac60240f786b2168a079c2b121e503ae2338e0081cf04dc176816881cb372c6e385c51b59037e099800a81b704cc4b040c188aa25ca05dc3991619008e190802314e501a67228068806315840184099879603da047c717136501d63b587690f321e8c03a408d8782475a043c2ed014e0cd4864407b939626c48d489c080d7) (ReplayFast.packedGroup 6 0x11bc245800700d20c3c212868300d601e4054881908a23d6401d82a71c8a0c8c1ce828d0522207c03680f1027605840fe80f681e31c5c48e406d82ee24cc61b8cb3019a32f2035c02502ca06042f7812b026d01a60c18133007a111c1f4806902ca06042f785e300d640f4036833f0036133c09b406987d2111c0c1848b003200340078025026600f402480a9051a0cfc7ac803b052245bc07887c5207a0314034871b0366039436b823d01ee068c6aa406981521c5c08a822500d104560548f590896001c171820d123a05dc03d40f187d202a48b7803b1eb201241d280f10e2e17842e981fd03d610a449d8ac71b6d03c602483a507d202a48b7803b083a0034078841b109a07f40d68d6281e30e9401d841d01ca1c6c423816103fa03c44b080a31ab9006614a80190306066401281150302338c0a74115804a0c94054401991e2073c0ce8117022a00620e7c18308de0094099848f064a071e09e80a8833b060c2378425061e23c42458007083e0ddc567414f8bde04da012c183004a0a0c14691910d0a114c71e83e308de3874769814f0d320a447608078804b4644342818307c61bfc2298e3d026611bc1e883970726001c20f828d1c3a3b4c0128285052224ac11e8b54826704cc0c1c03d038a04d2019c091006605520c0c2910a8904be61d8887035236ca093c5450002382203cc1f9159100c6178803080b707ac49d404f80b60a54097807902a20b4c0458b2d0eca375c758804f007a071a075c0eb0299047e03c8135024e05440ed811e824f022c0c8812682cb0594000874e81c3135c070413b8e36127440082f31bed036e0c18d98817713c40e7403f9afe30a40c18d908003069406d8d55034a133c2998001073206046a74001834a067426784cb0a5a14cc2988209007e1c8c00080ba807f00740f3808b072e04ec01f420987a602ee0d284cf0a5a14cc2988137182a35240c18d4f041202ea0c2c71b1ad502ee0458185017604d2104c48d1ad5036e104852d0a66068c06d420b833630d2104c5330145027e31e809e8407044c0f682019c8e36ba0ffc1a50aa907e65c68113173907de40189f683eb30d40c48d96838b04cc0e241f194fa15944fb41ef9b1206a46d741ed833636220f4cc2915d630d20becdb30226369209ec13d1c8e05aa09ec453027905ae6c58da5033630ea0b2c5d90a8904de6a48d550336305202dc295038a01e40a8815700b605ac3418471161605bc8c591e30eca0ab411f82a90f360594058d0bb026d016e14a81c502fa016c0af807902a2076c058814d01d604d20bed11b038a022c14a8157020e05f20f3cd4d1aa6060c60e41e58092123461d8d99031a36ca0f1c60522dd07865a3900c830330540c18d488287358c6a481811a9d02260a1808883bf11a46ed86751685077628b8da283b7055c5ad816e83af046c3328170807f08646ba890b007d07560cc830e839f004c138840c82230cdc08841cd834624ba0e5caad0ad227f20e4c565014604342e741c782ae05ac7d4811a838b000401b41bf8cd2024a0dcc0a3021a366a09fc46b0115025604a805f027e0b7c170894b169e24ea09fc08b012a017c1ef851f10ca0bf44aa887112590256045870b03721154236809512363dac1588e2109a613841cb84210c0e198204ac08b0e1639d44aa81b908aa0fbc3498605027e0254710863b05c2252c12e893a827f181433f808b0db6231409f88951276258426389468373022c3858455013e1b844a582e1127606e402f8e7504ba25520dcc08b08aa1c2c37082e11276027c5a7894a836f183c30e86171296027c06041ad835a25820d9c2e1118a416a0d6c033021a24e20d5c6ab122900ce28a803283530d5c019406180c200ca02ec05d0065068e1dd803283430f1c019419b86aa00ca0c6c351006506261a7803283070d2c0194181869200ca0b3c3470065044e1ac8032821b144401940699ec601a2013c70b004d040622b810c8157115c055406789f2019a025c04b022503ee2e8810081b308bc06c4087810e26ba060c0fb12c9027e060809e8293399404f40e785b609ea06fc4631679002e5318a23235229fa001c70f007a04d47fb800b053a04bc14a80e70f8e000414d800302c605c403e8137029a054400a82411a5205240b3403781be00da0b0c23701be08ea04ace21012a1b720a3c295053a060a036c46f1b9a0d040dd806d0189051633688a482230f2c41989a881ef17e407b896081b7036c0af40f79aae051c6ab85c30b8a35ca070c1e50afd02ae315907a815302a41b6803281470ee4019409f800201e2043c14508aa01e2033c363034101261b580f7006501161898033836e0114019811114ad00ce063803314ba06240b0404582c200cc52e870b008a1fec50d82d3033604c40138b2d132a294c3b284651bb6352c0c6404594a205840198a5d0e16021c2708a59008a286c5a5813b167101160198a5d126a2d6c51c8e7514a500ce0198045014605840d58048808b011403386e714b6038438d404580ce295c0228a1b00661fec04f8a5a80cf058401984531572058438c8a590066011450d88ab14b6019c30781b312b2458c0c090ab0eca26544f68e311bae280c8968e1d14a5011602281a314b6028c01981b30155068e033861914b203860b0803308a62ad404f8a5680cf011401981b300ce)) (q (ReplayFast.packedGroup 6 0x2c5a44167813602e401b8e41038a026c0f4816718ee342c6ce81c302f207ac2f781a50a8905e6041893a82cf07d40c4838718e900fe01f8179183e059c612417b813637020bcc03f0312066c6be41418d1e33da00dc01b0282089a045c08b1661054e1d281fc8287177409b412b823e0a340958499099e0d9c0cb8491020e0002095c12b084e13dc14b853e825704ac083819682570a3408f812b09ee1242095c11f08423bd40c185d922790136026813307c633dc0a880e5020e05ec08f8ec90a06460c146828481cb0f8c80883e3032a04cc08b80e519ee01e4363819f2321043e0728001088e18b2072c11f0002049c47340b39bae3f942c38192809b0f8c0ca400b8016013405991af009901ee07f810f019603345ed8bd103162f4a026c00b003201ec054804d02863912026c079009202a40bd811f01ca045c8c883e30266054402686a10a0618bc3718e5681cb3914054407b8016178c2f285d102a204ac0b5400b81a207142ac811f01ca03bc0018143052a0a6c14e8179001601ec0a9844916fa0bc451382d3013201840464153932e263c0a989a083631aac3548933037e0122072c11f036201f405286d10dae04cc07281d5039e1f9c46241cf838a03440d881cf03ae047c03e80a50dae1b4409980e503fe46ba0ebc11f00fa029436b86d10266039426a81d70afe15344d641d789aa3934006811f00fa029436b813522da06d473d84c083ab0cf486d41cf8362047c03e80a50dae1b4409990f901cb01f407281c7815206ce00081270a5d06c608f85bb0366000403c80a91c8a045c0d841b3a35e03ec4d641ad838a08f2019c04514c500560198014833b3c9400a41999c7a00520cbc1d50029065676980148223044400a419383be0052047c08f0029042e0858014830b2d0400a4183833200520bdc17b002906064a88014816b02d400a417f832e005208cc1190029026604c8014804f009c00a40ef81de00520bbc893002905c655c801482df22cc00a4169911a00520b1c8010029057e1eb801482bb2c6c00a415b91d200520abcad7002905461418014829b2c1c00a4149956a00520a1cabf002904f6486801480c7018c00a413b960a005209ac4e1002904ce70e80148263300c00a4035806a0052097c32b0029047e2348014823711ac00a411788a6005208ac7170029041e388801481ef11b400a40f18e160052075c719002903460988014817b0f4400a40b18e2a0052052c48f0029026e24680148127122c00a408b89120052043c487002901f622a801480ef35240d48c1480eb02f42dd4005800a259a038c3cb002901562b0899c80a30e5c135404f9352005201bc1e5002900062a280010a7900ae2dd8f2a802b0054045815d006d008641a800d1c4900761e68500802b031c09a801502ae00742de804f020e056a00ac075003a06440b18015076a020c015401580ea007414e805102d2013c010850b0a42015400a817f0bae08942be401580fa30542f78225002a303202ac075053a01c403e814d013640343c881948043008400e80c7023e01c414e807d009202a402a8f47034603fa010c05102d2013c0b8807102a2090414e801d0322058c16d807d018e008408f407580a205a4027817100e20544120829d003a06440b182db00fa031c08f806100430f3429a836d06d60c6c03a833705322cb471881230eca005401081d70f4e09d2028c0c71e0d007606380b1018e04d40af80510782057c075819305c20074390811b009e05c403b80c7007a017c5a6846310b63e6c3b385591cde05bc0418f7480a3057c03b80830782430c028407780e20542034c069132e05bc7d58a63017a256c170845500ee29a438588951c4228141e0855911a101de4cb816f017a256c2338fab14c60b8422a846b0126388404185590ae20f0417a8a0500ee1d943e791b1071e28741b78149051a021c5328a3b0b6e4504898809d096a297a049c2f108ce05bc38a8a6501261de443080d11dbd024e0b78fab017a256c531912f140a01dc41c88210eca1c5453282f105c211548ba8093051a28ec084865914be02640d08297014a2702049c0bd12b646c450e407782de02f44ad82e1112a29a417884671bb6375c8ba8b43012602747f28edf0b0e020c03b871514ca0346526865914be28ec593801880ef05bc05e895b143a0b4c596876b0fa6298c1e0846b05c2115471086e10ab215e41c7836f075e0f2c03b8a650c8e408c0868e7d0a7a2f1203bc16f00ee0a5445a8a3b0212297a049c149051a29947df8a3a812303445a1406d90520722034c13102dd00ae6298aee804b265c2c78aee8033060c099802500320f443698295030200ac034818505220582034c3d109123c2444b812e80670b843db8e21118a1814452402b830600641e88133005600cc148823c806700640c1802b091200941e881331e1200cc44b82f3052a06040a18e37056a0a347b487b6805700cc0c1801907a20a5424481331e1201a4237828d05c200ac71084250cfa2312019c18300320a541e881331e12009414682910b0a01b40198dbe80db00640c1802507a204cc7848295030216146e48091085201846204019852a0062035c0a303462582034c68523a900660128183026611bc00c848f032e1154146813d038e0a147ac8291050e36fc04980908033006401281830266) (ReplayFast.packedGroup 6 0x13c0ae819101a2016c00480c702b617d478e84d51c8612f400d822505710046047802500b600240638029079a055c2d3843f0021006e012829b052a00a40c883cd003619242b9813c811f0a74012403b804a064402d800900761dcc3b38085a3620a6c513403b804a064401d801b052a43fa01dc025032203444d0402581a200a41e6803b026a00944d0805b004a00a401d80f7020e057c1e681351506299c46f81771489009601d815700b6002404780250106283457782ed0109009602d8465005203dc083815f02ae0344004808301720094502408f80b6034401d80f70052041c0af899707be0f34052843902ae00240638083133e2bbc30b876915521f6c1fa8b1f070631da01dc02901a2024401d808f1342016c004808315de1d943b78dd710aa231c6f9828d131d024601d805b0012024402d80b50cae002404180cb013a029c02d8029011e283c2d58edf0296216c179876702b2245a065d15b00b502d6014808f150d02460638091155e2bbc3b2876f1bb6215483780b5148d02e657787690fb61d9435c83df0c2e1ecc8ae8aa8816b37cc049c28d1451024616d86b908ca195c1788b2b1ee629347c9885b10c21d9c1f8877901ce049201dc0d100b600244cf8a8505e200ec5419163010b00ec54180d1133e016c00487650ede376c42a90c920ee41bc506809d148616ac179815903ed016e00d8057838a017a004c1c50076030401483cd027e00244b3810701a2057c496895b08ca0f7c02b87730ece016c57881b7087e258a02bc17700a5002602b80d1052a002202dc2db0ece3774545811d07021b2a02bc96300ae0344496405782422cac526894b10c21de414680528077023c014c0bd0052006c01d8057007e0574723405781d6015c02d8143023100ee01480eb0036012402d80a88053006c042803b012602a4014805b82e2045c44c40298036021401d8093107e003c02d80cf001e00a40548e41022a0714048822f038a2fe4499405b815239040e280cb00b5024e04985e3004202e2049c02102d500ee01d8049007e03b4723403b8092006c04281070bc617bc024803f038a017c7208e470126068c01d4093838a016e902805a8077077401d8928810b0214044c03f1eaa0122042c01b007b071400b8343106a126477880a88037024c04480b5054e00f4723801b020e03440e2832502ae12f407e81690df604c200dc089012602d41918f630036006404285df01b20a7a042c093011202d41538e47007a0064191801b093a03f408a8e4500523d8c0e280850122033e0d180c5810631da048c93b0ad20302042c09b01f900f600d81c512c6024c0448e41003600640e280c5022a041c00780b51c8e3d8c19283230052127405e803d0092032c2f088f5013a12f41038085044a27244a081cb00c203fc04881cc8197054c2fc40c581da024c0448e41003607141538f631c8a067406280cb128232140b48d111239032e7228f631c8203cc0b440c58112006404983230036127405e817e812702f4044816b012602f40448171029e02a205ac01b017a013200dc15d0112071400d80b5054e3904723801901d60a7435a80bd036102d605e80eb023e02940d580a8815b0a9c054401b811202f4005815d01d6006c02480a90bea3d8c1d281a31965006e0a48089017a074421c800b02ba047c0e285291c8e04dc0a2801a81130f3480889ad235e17640c1404b9462032c0678be880770f9430281848027139428d8e85002500a6014803b009606246ce4029805200ec0fa8d92809700a401d81f5185900ee04d8dba8037177429b801b011208d2014cdbb01360314014803b177e2dbc26784f2807700a401d8133016a2e8c0898e4107320e5c41f8021015a012a05acba3072602d410041338076026c6c7403b827600ec0f68d80807704ec0148ba3007604cc05a8e470406369a01dc029007604ce0108dae809734546608dc31a7a371466d804b0ffe16c201dc375073a0e7c21c8029067e2e8c6d7811b014a071472084cf1c4a391c222803b066204cc05b8605103a381c2f781eb03fa481449d413b80522e8c6108c3d15aa133c1918327022e003441a811f1dc202dc1c98ed7014a17bc6b24029805230d2089c2a702360e4c72b40298276044c28581c51b3a059441f82931a6e0e641cb8cbb1c8236d468786bd0f0e1e2c3c1802d1d86201401481c1012e320a0b2c1131b3a2e9c5d1811f1c82343c0c78165022e0f8c0d741659c82343c7b18c83073232ec1538cd900520e146db413b8a1607ba096c17b1b4503ee6d28c3b03123662076c11702e1036e08b8f62818b082c6ce408782a21ab409d407989ea000203bcc3b1b6606a46c540759b16036c61d40418236029201bc0771ac5003e04d800f010e00dc0208165007e39142f180010b761b440de4041801e026c01b84cb0bc6021c0588f110af5003e020883f001e1b4407d80870126026c0038079015239047228f1707fe351c40c85e901da07f40d389311265010604d800a801f071403a85e90ba6045407d8093013602a47208e451b9e3c5c2038133001e003479c883f068604b402080d1018901062c682b1008101d607d8093013602a47208e451b9e101c099800d1d3e20fc1a18075098601ac0e08d0b1b4636846748d2f099230a207dc087013613e426585e3000202c42bd80fb0a9e))) (q (q (ReplayFast.packedGroup 6 0x7147844077814e0012039c083000901be1e0800480d700245404063838a025a02fc0d30009017606a800480a700242c040398012290201bc00914c500d6004899c80630024505402b8012288a010c00913e9006e0048a7e8027002438d4003838a0024002801314fa267400d8a810006018c0ba805f1482282c232906f03c21dcc4fa8767096e008200dc6e7006e006a013c5650949004e0028027005600c401a8083000a0f0400980f10c9601e4506855910d5004e00281c502362a1435d8467225e283401c8a2523621d946ed8dd7168645d476f8fe5013a19342c3801300be008c2098de70f660dbc1d3801d075d004e00680128073071400481b505c20a34521913100be00342d480390132026c0e340358062071400289f7010200d40388097078231da01ac009000a06844fb808105ae07c43a3808d0ed61f4c39d83910352173a018c037004d00ae0138037133d009e002802723122682013c005004a2a0c03f8027150e00ac0598765010900ae0e2802700be0a540a54027838a0014001817500be03745074025a312001200dc009000a29fc540899d0f7e0046002800923122df48b188eb150226742ae85670eca1dbc23382f11bae215437786ed0b323c7a002c1c5001200444b080250136009c4ae80d1125a00c406080b112c6195c002806b0372006c6d1400580120714008802712ba118c012809b0d762584002832d01a224b401880c10162258c8ad8a4d013a216c43081810ef20dbc0399174800b00240e2802b0022009c4ae8463004a219c373896101a224b403780050062030405889630cae456c7d4885b10ba217c43087670fc21cec3bc818722ea256c08181011296269439b80f90e5a16442ad8291126500ae00481c50022009c4ae8463004a026c37386bb12c20f74068892d00de001401880c10162258c32b915b1f52027442d885d0ece1ebc3f08af110b20ce479c832d1e42061c4ad83e5051a23144a58db907021cda013c1c50012009404d801112c203444968031018202c44b1800d021e06e2012c009038a00444b080d1125a00c404c80c0802307140128967001207144b18961002202540b7895b128e027c4a580d1004e24b44ae84c704ee24ec01a89548023071400480c112c2258c2b0802b021a014c04d8009002236ca029c1c5001201ac02e800f1b3900ae00481c5018225844b18877109e1ce4038802b12961864666893300a6017c07280d680a700240e280c112c221dc4248ddb01a20a44029402b8012071403880c112c221dc4278739052e00240e28961018215844b186c31266144c07180a512aa0bdc12380771ac600ac6b240a5838a00244b189611f76333432f81b700be03944ad4025838a259c01284b7014900960e28175128e0304001895d00c6009414d894a804b00240e2895505ce0b6c35c896101a224b4012805308ca030a052c009038a258449d856500ce025c052858118d605d411c40a5801207144b084c702de251a04cc07d009e001a021c117008500ae004802a812301c44d6408f80fa2422045c0090359021e038908a80f701c48ab407980fa21d203bc1c500123c52037c1c500de0bc44b3406f838a24b2033c1c501062532030c09b18f101663b7877b236243fc1468a268087099c0ca4013802602ca01bc037023603ba01bc071002500be6cd809b1b6500b603891ae8043016c596401782c200da009c09b000d00361788098800f001c07d816b001a05f461d400d80420544723400799d6003403b8c3b1b66005c6e08db3031a36645db8311017a001c0898e4102360e5c1cc86b501fa36fc6898dbd197e12ec300818f002600747648915139202fc44b829700f1004e2728ceb1a761db400986bd03f61e240b687eb0b12199a00bcc3b031a36645db81c5000e0e64281808b197e390441f8343072e344c69d8dbd005a13a40fd8016801b00341968075017a0714017805f00c237043558126805f0664723400d805e003405e8ceb1b32000402c8e4e805f07146758c3b1b320e6465f8e251b1600bc033883f106a34ec1cb8dbd03f613bc00bc1390086017c00b8c89019201bc057872d0ea204140b9406799d602f400080598d62103c05e800100b21aac6e040599b7e02f4000869309f2180402c8d3b01762ccc0338d6a80b301640a340798b7e0552030c41519d50176008806b1b3500ce03c805d038a01ac5c68033009202a4188808318ee03d401e80db016e0132019c1c500d603140e2806b011200f477284f91afe021c019405d838a01ac6cf85591d46369402e807b011101760e2806b1852018402e8c771966394c69780d109de023c7128e41097a342c0f99044811f00fc03dc6b3000101e60e2806b0ab2258475181c500d636942ac807901620004044816680f307144b085610181016e16d8a7e809728c40258c4b019a2f7201fc367007d00ee03880a8805303c4008402592aa0424496401d80e220fa00dc6a7024d00460938079211d000627c8000801300a41e6805b0012031c068802501d614d401d808f009e004414a829b215e02a43348f47003616ac1d282ff01220074052807b22c61d946ed85c71379029621e843b236a349c0e98253025d007601483cd004a42bc00d83a50a6a02a40ae80eb00b6002400e8db103f9024606382351acd006e01480250a6a0f34054801101d6) (ReplayFast.packedGroup 5 0x2cc2328065016a00b45134005801200540018025000201c4002800d066e0044543845b148a00b449a8a26800b02e4001802500de01cc00080b5000a218c4158843149a2a1c42385b90c9a007c14691bb003a24747cf89ca803f000c05c82fb0b72211c00080b521fe29143bb82770eb2289c02c8046803b000c2dc8847004a01bc14691bb144e272c7d380650ab202740dd83ad1e72010a00ac00300020024038801b00b602543b2876f1bb621546f98f87005600dc06680b5051a41bc01c4011817204840128a6700fe0132004c0b90186000409080730012006c04a87650ed61dbc6ed87590fa62154008803100ee02bc046805f085e02d41c680c70352018404b8cb88023000c00d81f3002202ec6f9864b0b7215640158015010200ca00ac1b501490026001807301860004090810d004a00bc03f80b9019600f2000c01f05c200fc039809b00f215c402480e9018a3c5c03a80b90002005400e8051034e0022024c09b191100fe05c807d008201cc0078163007a032c06680ac807b030c63b803d0111007e00182e100e204d4039803f00ae11940498069009201ac0598a11011e02c413b876b148e1f4c39d80a102c606ec31c862b003e091403d809d00c90286001806b00de15642bc83911f4e0c444e680ab0b3e46ea047c00300d601bc0478a2920de457c14b87770ab22b2c4e64049800601f40278071026a015c049806908ca01cc35d80bf0cae456c5268765013a01dc42d873701420ce403d84f50091028605c82e101420f741f28f390f5e3e444628db902c60df41bf83ff1b05028605c8101030a27fc06480a08127000c23288df07be2d6c04782f10cae456c52680df013a21741b787e116220602047c093148d00fe0398071026a003419b80cd005a29a4035803f145201bc04788d2814b029410240cd81720132053c14d0c9601c40888337014e2a82016c0b9066e04ac01640b98d26000a00ac33f002901860d48c80802b01f400a4027804e0082001c0d10005005e0298027002d01764fc801b0aca005e0378016804302e40104059813a017200bc061191d001602c80048013002400b4029801200a2019c0090065016e004805a8003002400040cb8012043a064c0091db1031e00481b2802b046c00a405580120152062c00901c1030e0d180048183071454640bf838a042a05ec009024d02ee5be800480cb019400240478236011a05cc009025102de3df80048097012c00240b5838a048a059c2f5000902c68d88004815f352c00240a7838a12f2052c1c50c11027e5848004812f071461c4095a2c60012046d0c9000902165968004810741b400240818012)) (q (ReplayFast.packedGroup 4 0x195c02b80191325002e00089a2801300140048057213e0042004c00300020054002c005000200d401289a101360262002c001006a01bc05c80010012002c6d18005001a004c4d080551b550016005800100e600d44c580630009003605c8011001601341708163005a02e4302864703c613340544009800200d401289a100fa01bc00b80410d8201cc0068b8d1b4631dc00482e1001e0764140401780e2000c05c810d005e02f409640158cae268a008c011019a01cc01e40118002030c068899700e6011407a400f82c61a8c7638ea2801b018c0338c76801302e434580231b45001e00180a3021a00ba000c0010012003403380c300c6001c078800f0102009c63c400d800e02e4009800d00ce004400a885b0ece04741678081007d00560018a4d1dbe015c32c801913d5004600182d7010a1d943b58dd70e76293476f81c900ae196400c8038801b000c03589fb00da18c2004c00100e2002409a80630022002c00680c100d600144fd4011800200240318071026a0044060806300d601bc63b4011800602e402b865722b6027404f804b01160a44345400980c6014c033801700ba008405d400580de45ea000c0b90012000409080050022006c0188095016e1d940358ddb011a02d419b80a70122021c3758140802301c40128a0f00ee) (q (ReplayFast.packedGroup 1 0xc000803500e601bc00289a105b6020c3dd850b021a0c4401d4005800202e401a800500fa03c40278029000d00160008003000a0024038800b0cb2) (ReplayFast.packedGroup 0 0x1a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29818 : (runProg 6 (evenMask 217) (s29818,get4 s29818 0) p29818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h38 h44 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1171 u24 24),(R (R Z5521 u32 32) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2179,(R (R Z6806 u24 24) u68 68),Z2179,Z2179⟩,(R u49 Z2895 49)⟩,⟨⟨(R u14 Z261 14),Z4190,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u92 Z1390 92),(R (R Z5749 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7016 u44 44) u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3043⟩,⟨⟨Z524,Z4564,Z524,Z524⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3260⟩,⟨⟨Z985,Z5196,Z985,Z985⟩,⟨(R u38 Z1934 38),(R (R Z6576 u44 44) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2784 u102 102),Z7743,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1228,(R (R Z5603 u32 32) u96 96),Z1228,Z1228⟩,⟨(R Z2236 u108 108),(R Z6843 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2965⟩,⟨⟨Z303,Z4298,Z303,Z303⟩,⟨(R u29 Z1468 29),Z5854,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),(R Z7094 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3079⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1758,Z6379,Z1758,Z1758⟩,⟨Z2659,(R Z7572 u24 24),Z2659,Z2659⟩,(R Z3315 u96 96)⟩,⟨⟨Z1028,(R (R Z5266 u32 32) u96 96),Z1028,Z1028⟩,⟨(R u103 Z2019 103),(R (R Z6632 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2818,(R (R Z7800 u44 44) u108 108),Z2818,Z2818⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R (R Z5659 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),(R (R Z6873 u64 64) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2993⟩,⟨⟨(R u103 Z345 103),(R (R Z4469 u32 32) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1492 93),(R Z5992 u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),Z7158,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4810,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1809 103),Z6428,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2677,(R Z7622 u64 64),Z2677,Z2677⟩,Z3351⟩,⟨⟨Z1095,(R (R Z5366 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u38 Z2046 38),Z6660,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2843,(R (R (R Z7832 u44 44) u64 64) u108 108),Z2843,Z2843⟩,Z3642⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨(R u92 Z1335 92),(R (R Z5733 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2386 45),Z6965,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3012⟩,⟨⟨(R u80 Z388 80),(R (R Z4531 u32 32) u96 96),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1535 93),(R Z6056 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R (R Z7335 u24 24) u75 75),Z2575,Z2575⟩,Z3207⟩,⟨⟨Z932,(R (R Z4855 u32 32) u96 96),Z932,Z932⟩,⟨Z1847,Z6536,Z1847,Z1847⟩,⟨(R u38 Z2748 38),(R (R Z7666 u24 24) u64 64),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3424⟩,⟨⟨Z1137,Z5415,Z1137,Z1137⟩,⟨(R u45 Z2089 45),(R Z6734 u68 68),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2875,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R (R Z5537 u32 32) u96 96),Z1181,Z1181⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6813 u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4216,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R Z1412 u75 75),Z5769,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u80 Z2476 80),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3047⟩,⟨⟨Z531,Z4579,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6184 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,(R Z7538 u64 64),Z2626,Z2626⟩,Z3292⟩,⟨⟨Z992,Z5207,Z992,Z992⟩,⟨(R u38 Z1943 38),Z6596,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2789,(R (R Z7749 u44 44) u108 108),Z2789,Z2789⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1234,(R (R Z5607 u32 32) u96 96),Z1234,Z1234⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R (R Z6856 u44 44) u68 68) u108 108),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z2975⟩,⟨⟨Z314,(R (R Z4325 u32 32) u96 96),Z314,Z314⟩,⟨(R u29 Z1473 29),Z5867,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2514 113),(R Z7110 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u92 Z3085 92)⟩,⟨⟨(R u80 Z758 80),Z4708,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1762,Z6392,Z1762,Z1762⟩,⟨Z2665,(R (R Z7577 u24 24) u64 64),Z2665,Z2665⟩,Z3319⟩,⟨⟨Z1042,Z5317,Z1042,Z1042⟩,⟨(R u103 Z2024 103),(R (R Z6638 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2822,(R Z7807 u64 64),Z2822,Z2822⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z5693,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),(R Z6889 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2997⟩,⟨⟨Z354,Z4487,Z354,Z354⟩,⟨(R u93 Z1496 93),(R (R (R Z6002 u44 44) u68 68) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R (R Z7215 u24 24) u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3158⟩,⟨⟨Z894,Z4821,Z894,Z894⟩,⟨Z1821,Z6440,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3359⟩,⟨⟨(R Z1118 u24 24),(R (R Z5370 u32 32) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2050,Z6676,Z2050,Z2050⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7841 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4006 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u92 Z1348 92),(R (R Z5737 u32 32) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2409 109),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3023⟩,⟨⟨Z395,(R (R Z4536 u32 32) u96 96),Z395,Z395⟩,⟨(R u29 Z1565 29),Z6072,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z7370 u44 44) u75 75) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z953,Z4864,Z953,Z953⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6543 u44 44) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u38 Z2754 38),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3454⟩,⟨⟨Z1143,Z5442,Z1143,Z1143⟩,⟨(R u109 Z2121 109),(R Z6746 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2881,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1192,(R (R Z5541 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2204,(R (R Z6820 u24 24) u68 68),Z2204,Z2204⟩,Z2949⟩,⟨⟨(R Z294 u78 78),(R (R Z4270 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5781,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u49 Z2493 49),Z7031,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3051⟩,⟨⟨(R Z537 u12 12),Z4656,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1712,(R (R Z6232 u64 64) u74 74),Z1712,Z1712⟩,⟨Z2645,(R (R Z7548 u44 44) u108 108),Z2645,Z2645⟩,Z3298⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z5241,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z6604 u44 44) u108 108),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2796,(R (R Z7769 u44 44) u108 108),Z2796,Z2796⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1243,Z5633,Z1243,Z1243⟩,⟨(R u45 Z2304 45),(R (R Z6862 u64 64) u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2983⟩,⟨⟨Z329,(R (R Z4377 u32 32) u96 96),Z329,Z329⟩,⟨(R u93 Z1484 93),(R Z5960 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4784,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1787 u39 39),Z6412,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2669,Z7606,Z2669,Z2669⟩,Z3325⟩,⟨⟨(R u29 Z1057 29),(R (R Z5341 u32 32) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2028 103),(R (R Z6643 u44 44) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2829 103),(R (R Z7820 u44 44) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R (R Z5710 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2328 109),(R (R Z6916 u64 64) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3002⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4515 u32 32) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),(R Z6008 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3195⟩,⟨⟨Z908,Z4836,Z908,Z908⟩,⟨Z1828,(R Z6462 u24 24),Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z7654 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3388⟩,⟨⟨Z1122,Z5377,Z1122,Z1122⟩,⟨(R u103 Z2064 103),(R Z6717 u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2867,Z3672⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1380,(R (R Z5741 u32 32) u96 96),Z1380,Z1380⟩,⟨(R u109 Z2420 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3031⟩,⟨⟨(R u1 Z408 1),(R (R Z4542 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1569 29),Z6080,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),Z7496,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3237⟩,⟨⟨Z960,Z4886,Z960,Z960⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6556,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2769,(R (R Z7677 u24 24) u64 64),Z2769,Z2769⟩,Z3460⟩,⟨⟨Z1147,(R (R Z5458 u32 32) u96 96),Z1147,Z1147⟩,⟨Z2146,(R (R Z6766 u68 68) u75 75),Z2146,Z2146⟩,Z2885,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1197,Z5596,Z1197,Z1197⟩,⟨(R Z2211 u44 44),(R (R Z6826 u24 24) u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2959⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4275,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u92 Z1454 92),Z5844,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u113 Z2506 113),(R (R Z7056 u24 24) u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4676,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1736,(R Z6356 u24 24),Z1736,Z1736⟩,⟨Z2649,(R Z7556 u64 64),Z2649,Z2649⟩,Z3307⟩,⟨⟨(R u92 Z1020 92),(R (R Z5262 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u103 Z2010 103),Z6612,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2810 u39 39),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1251 u96 96),(R (R Z5653 u32 32) u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u109 Z2315 109),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2989⟩,⟨⟨(R u103 Z335 103),(R (R Z4425 u32 32) u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1488 93),(R Z5976 u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4796,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1797 103),(R (R Z6422 u44 44) u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2673,(R (R Z7616 u44 44) u108 108),Z2673,Z2673⟩,Z3333⟩,⟨⟨(R u93 Z1077 93),Z5349,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2042 38),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u103 Z2833 103),(R (R Z7825 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R (R Z5714 u32 32) u96 96),Z1327,Z1327⟩,⟨(R (R Z2381 u78 78) u102 102),Z6954,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3006⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4527 u32 32) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),(R Z6020 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z7273 u44 44) u74 74) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3201⟩,⟨⟨Z926,(R (R Z4849 u32 32) u96 96),Z926,Z926⟩,⟨Z1837,(R Z6472 u24 24),Z1837,Z1837⟩,⟨Z2734,(R Z7662 u24 24),Z2734,Z2734⟩,Z3395⟩,⟨⟨Z1131,Z5400,Z1131,Z1131⟩,⟨Z2075,(R (R (R Z6724 u44 44) u68 68) u108 108),Z2075,Z2075⟩,Z2871,Z3708⟩⟩,⟨⟨⟨Z244,Z4032,Z244,Z244⟩,⟨(R Z1384 u28 28),(R (R Z5745 u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2424 109),Z7011,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3037⟩,⟨⟨(R u14 Z476 14),(R (R Z4548 u32 32) u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1593 93),(R Z6098 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R Z7506 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3246⟩,⟨⟨Z979,Z4898,Z979,Z979⟩,⟨(R u109 Z1917 109),(R Z6568 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,(R (R Z7684 u24 24) u64 64),Z2778,Z2778⟩,Z3465⟩,⟨⟨Z1164,(R (R Z5462 u32 32) u96 96),Z1164,Z1164⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z6799 u44 44) u68 68) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z2889,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3769,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1172 u24 24),(R (R Z5532 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2183 u108 108),(R Z6809 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2916⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R (R Z4209 u32 32) u96 96),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u92 Z1391 92),(R (R Z5750 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z7017 u44 44) u108 108),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3044⟩,⟨⟨Z525,Z4568,Z525,Z525⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6152,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3261⟩,⟨⟨Z986,(R (R Z5197 u32 32) u96 96),Z986,Z986⟩,⟨(R u38 Z1936 38),Z6580,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2785 u102 102),Z7746,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1230,(R (R Z5604 u32 32) u96 96),Z1230,Z1230⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z6847 u64 64) u68 68),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z2967⟩,⟨⟨Z305,Z4299,Z305,Z305⟩,⟨(R u29 Z1469 29),Z5856,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),(R Z7095 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3080⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4694,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1759 u102 102),Z6380,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2660,(R Z7574 u24 24),Z2660,Z2660⟩,(R Z3316 u96 96)⟩,⟨⟨(R u92 Z1030 92),(R (R Z5267 u32 32) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u103 Z2021 103),(R (R Z6634 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),(R (R Z7801 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R (R Z5660 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2320 109),(R (R Z6877 u64 64) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2994⟩,⟨⟨(R u103 Z346 103),(R (R Z4470 u32 32) u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1493 93),(R Z5996 u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R Z7162 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4811,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,⟨Z2678,(R Z7626 u64 64),Z2678,Z2678⟩,Z3352⟩,⟨⟨Z1114,(R (R Z5367 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2047,Z6668,Z2047,Z2047⟩,⟨Z2846,Z7833,Z2846,Z2846⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u92 Z1337 92),(R (R Z5734 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2394 45),Z6966,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3015⟩,⟨⟨Z389,(R (R Z4533 u32 32) u96 96),Z389,Z389⟩,⟨(R (R Z1552 u78 78) u96 96),Z6064,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7336 u24 24) u44 44) u75 75) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3208⟩,⟨⟨Z933,(R (R Z4856 u32 32) u96 96),Z933,Z933⟩,⟨Z1850,Z6538,Z1850,Z1850⟩,⟨Z2749,(R (R (R Z7667 u24 24) u44 44) u108 108),Z2749,Z2749⟩,Z3427⟩,⟨⟨Z1139,Z5417,Z1139,Z1139⟩,⟨(R u109 Z2110 109),(R Z6735 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2877,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1184,(R (R Z5538 u32 32) u96 96),Z1184,Z1184⟩,⟨(R Z2187 u74 74),(R Z6815 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4236,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u92 Z1441 92),Z5773,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u80 Z2477 80),Z7022,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3048⟩,⟨⟨(R Z534 u12 12),Z4580,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6200 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z7539 u44 44) u108 108),Z2628,Z2628⟩,Z3293⟩,⟨⟨Z993,(R (R Z5211 u32 32) u96 96),Z993,Z993⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6600 u64 64),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2791,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2791,Z2791⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1237,Z5612,Z1237,Z1237⟩,⟨(R Z2241 u75 75),(R Z6857 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2978⟩,⟨⟨Z317,(R (R Z4326 u32 32) u96 96),Z317,Z317⟩,⟨(R u29 Z1474 29),Z5869,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u80 Z760 80),Z4723,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1763 u102 102),Z6396,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,Z7591,Z2666,Z2666⟩,Z3320⟩,⟨⟨(R u29 Z1044 29),Z5328,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2025 103),(R (R Z6639 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2823 103),(R Z7811 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z5696,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2324 109),Z6899,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z2998⟩,⟨⟨Z357,Z4496,Z357,Z357⟩,⟨(R u93 Z1497 93),(R (R (R Z6003 u44 44) u68 68) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R Z7221 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z895,(R (R Z4827 u32 32) u96 96),Z895,Z895⟩,⟨Z1822,Z6444,Z1822,Z1822⟩,⟨Z2705,(R Z7646 u24 24),Z2705,Z2705⟩,Z3382⟩,⟨⟨(R Z1119 u24 24),(R (R Z5371 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2061 103),Z6680,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7845 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4007 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1358 u74 74),(R (R Z5738 u32 32) u96 96),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6977 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3026⟩,⟨⟨(R u80 Z399 80),(R (R Z4537 u32 32) u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u29 Z1566 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),(R (R (R (R Z7382 u44 44) u64 64) u75 75) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3233 u64 64)⟩,⟨⟨Z954,Z4865,Z954,Z954⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z6544 u44 44) u108 108),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2756,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z2756,Z2756⟩,Z3455⟩,⟨⟨Z1144,(R (R Z5443 u32 32) u96 96),Z1144,Z1144⟩,⟨(R u109 Z2122 109),(R (R Z6747 u64 64) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2882,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z5577,Z1193,Z1193⟩,⟨Z2205,(R (R Z6821 u24 24) u68 68),Z2205,Z2205⟩,Z2950⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4271 u32 32) u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u92 Z1448 92),Z5785,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u49 Z2497 49),(R Z7035 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3052⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4660,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u38 Z1723 38),(R Z6244 u75 75),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2646,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2646,Z2646⟩,Z3301⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5247 u32 32) u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u103 Z2004 103),Z6606,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2802,Z7771,Z2802,Z2802⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1246,Z5644,Z1246,Z1246⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R (R Z6863 u44 44) u68 68) u108 108),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z2984⟩,⟨⟨(R u103 Z330 103),(R (R Z4378 u32 32) u96 96),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1485 93),(R (R Z5964 u68 68) u74 74),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u92 Z3096 92)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4788 u32 32) u96 96),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1788 u39 39),Z6416,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2670,(R Z7611 u64 64),Z2670,Z2670⟩,Z3327⟩,⟨⟨Z1065,Z5342,Z1065,Z1065⟩,⟨(R u103 Z2029 103),(R (R Z6644 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R (R Z5711 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u109 Z2356 109),Z6946,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3003⟩,⟨⟨(R Z375 u16 16),(R (R Z4516 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6010 u68 68),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2553 113),(R (R Z7264 u64 64) u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3196⟩,⟨⟨Z920,Z4837,Z920,Z920⟩,⟨Z1830,(R Z6464 u24 24),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3392⟩,⟨⟨Z1124,Z5378,Z1124,Z1124⟩,⟨(R u103 Z2065 103),(R Z6718 u68 68),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2868,Z3675⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1381 u28 28),(R (R Z5742 u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2421 109),Z6996,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3032⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4543 u32 32) u96 96),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1590 93),Z6082,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z7498,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3242⟩,⟨⟨Z962,Z4887,Z962,Z962⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6560,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2771,(R Z7678 u24 24),Z2771,Z2771⟩,Z3462⟩,⟨⟨Z1148,(R (R Z5459 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2156,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2156,Z2156⟩,Z2886,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1198,(R (R Z5598 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2212 u44 44),(R (R Z6827 u24 24) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2961⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4276,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5845,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u113 Z2507 113),(R Z7066 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4680,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1752,Z6368,Z1752,Z1752⟩,⟨Z2650,(R Z7560 u64 64),Z2650,Z2650⟩,(R Z3312 u96 96)⟩,⟨⟨Z1022,(R (R Z5263 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u103 Z2013 103),Z6616,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2815,(R (R Z7797 u44 44) u108 108),Z2815,Z2815⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1252 u96 96),(R (R Z5656 u32 32) u96 96),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R u109 Z2316 109),(R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2990⟩,⟨⟨(R u103 Z336 103),(R (R Z4426 u32 32) u96 96),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1489 93),(R Z5978 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4802 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1798 103),(R (R Z6423 u44 44) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2674,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2674,Z2674⟩,Z3335⟩,⟨⟨(R u93 Z1083 93),Z5350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z2043 38),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2835,(R (R (R Z7826 u44 44) u64 64) u108 108),Z2835,Z2835⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3882,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1328 u28 28),(R (R Z5715 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2382,(R Z6958 u64 64),Z2382,Z2382⟩,Z3007⟩,⟨⟨(R u80 Z381 80),(R (R Z4528 u32 32) u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6024 u68 68),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2557 113),(R Z7278 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3202⟩,⟨⟨Z927,(R (R Z4852 u32 32) u96 96),Z927,Z927⟩,⟨(R Z1839 u44 44),(R Z6474 u24 24),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u38 Z2737 38),(R Z7663 u24 24),(R u38 Z2737 38),(R u38 Z2737 38)⟩,Z3399⟩,⟨⟨Z1133,Z5401,Z1133,Z1133⟩,⟨(R Z2082 u102 102),(R Z6725 u68 68),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z2872,Z3710⟩⟩,⟨⟨⟨Z247,Z4036,Z247,Z247⟩,⟨(R Z1385 u28 28),(R (R Z5746 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2435,Z7013,Z2435,Z2435⟩,Z3038⟩,⟨⟨(R u14 Z477 14),(R (R Z4549 u32 32) u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1594 93),Z6120,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),(R Z7507 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3255⟩,⟨⟨Z980,Z4899,Z980,Z980⟩,⟨(R u38 Z1925 38),Z6570,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2781 u102 102),(R (R Z7687 u24 24) u64 64),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3467⟩,⟨⟨Z1167,(R (R Z5463 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2161 u46 46),(R Z6801 u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z2890,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1173 u24 24),(R (R Z5535 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6810 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u38 Z263 38),(R (R Z4210 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u92 Z1393 92),(R (R Z5751 u32 32) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u80 Z2470 80),(R (R Z7019 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3045⟩,⟨⟨Z528,Z4572,Z528,Z528⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7530 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3263⟩,⟨⟨Z988,Z5198,Z988,Z988⟩,⟨(R u38 Z1937 38),Z6588,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2786 u102 102),(R Z7747 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1231,(R (R Z5605 u32 32) u96 96),Z1231,Z1231⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R (R Z6849 u44 44) u68 68) u108 108),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z2968⟩,⟨⟨Z306,Z4303,Z306,Z306⟩,⟨(R u29 Z1470 29),Z5863,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),Z7101,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u92 Z3082 92)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4696,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1760 u102 102),Z6384,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2661,(R Z7575 u24 24),Z2661,Z2661⟩,Z3317⟩,⟨⟨(R u92 Z1033 92),Z5302,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u103 Z2022 103),(R (R Z6635 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2820,(R (R (R Z7802 u44 44) u64 64) u108 108),Z2820,Z2820⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1267 29),(R (R Z5661 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2321 109),(R (R Z6880 u64 64) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2995⟩,⟨⟨Z347,(R (R Z4471 u32 32) u96 96),Z347,Z347⟩,⟨(R u93 Z1494 93),(R Z5998 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R Z7171 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4812,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,Z6432,Z1818,Z1818⟩,⟨Z2679,(R Z7632 u64 64),Z2679,Z2679⟩,Z3355⟩,⟨⟨(R Z1116 u24 24),(R (R Z5368 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2048,(R Z6670 u64 64),Z2048,Z2048⟩,⟨Z2852,Z7834,Z2852,Z2852⟩,Z3647⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3982,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u92 Z1344 92),(R (R Z5735 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2395 45),Z6968,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3018⟩,⟨⟨(R u80 Z393 80),(R (R Z4534 u32 32) u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u49 Z2577 49),(R (R Z7339 u24 24) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3209⟩,⟨⟨Z936,(R (R Z4857 u32 32) u96 96),Z936,Z936⟩,⟨(R Z1865 u108 108),Z6540,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u38 Z2750 38),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3451⟩,⟨⟨Z1140,(R (R Z5420 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R (R Z6736 u24 24) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2879,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1186,(R (R Z5539 u32 32) u96 96),Z1186,Z1186⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6817 u64 64) u68 68),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z2942⟩,⟨⟨Z276,Z4240,Z276,Z276⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5779,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u80 Z2481 80),(R Z7026 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3049⟩,⟨⟨(R Z535 u12 12),Z4587,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6206 u44 44) u74 74) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2633,(R (R Z7546 u44 44) u108 108),Z2633,Z2633⟩,Z3295⟩,⟨⟨Z999,(R (R Z5224 u32 32) u96 96),Z999,Z999⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6602 u44 44) u108 108),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2792,(R Z7758 u64 64),Z2792,Z2792⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1239,Z5615,Z1239,Z1239⟩,⟨(R u45 Z2302 45),(R Z6858 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2979⟩,⟨⟨(R Z322 u39 39),Z4350,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1477 29),Z5872,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),(R Z7116 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3089⟩,⟨⟨(R Z776 u75 75),(R (R Z4773 u32 32) u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1765,(R Z6398 u64 64),Z1765,Z1765⟩,⟨Z2667,(R Z7596 u64 64),Z2667,Z2667⟩,Z3321⟩,⟨⟨(R u29 Z1050 29),(R (R Z5329 u32 32) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2026 103),(R (R Z6640 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2827 103),(R Z7814 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z5699,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2325 109),(R Z6900 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z2999⟩,⟨⟨Z360,(R (R Z4513 u32 32) u96 96),Z360,Z360⟩,⟨(R u93 Z1499 93),(R (R (R Z6004 u44 44) u68 68) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7231 u24 24) u44 44) u74 74) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z906,Z4831,Z906,Z906⟩,⟨Z1824,(R Z6446 u64 64),Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3384⟩,⟨⟨Z1120,(R (R Z5372 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u103 Z2062 103),Z6704,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R Z2865 u24 24) u64 64),Z3656⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4008 u32 32) u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1360,(R (R Z5739 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u109 Z2411 109),(R Z6979 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3028⟩,⟨⟨(R Z402 u68 68),(R (R Z4538 u32 32) u96 96),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u29 Z1567 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R Z7489 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z958,Z4866,Z958,Z958⟩,⟨(R (R Z1870 u68 68) u108 108),Z6548,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2762,(R Z7673 u24 24),Z2762,Z2762⟩,Z3456⟩,⟨⟨Z1145,(R (R Z5454 u32 32) u96 96),Z1145,Z1145⟩,⟨Z2133,(R (R Z6751 u68 68) u74 74),Z2133,Z2133⟩,Z2883,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,Z5579,Z1195,Z1195⟩,⟨Z2209,(R (R (R (R Z6822 u24 24) u44 44) u68 68) u108 108),Z2209,Z2209⟩,Z2953⟩,⟨⟨(R Z296 u102 102),(R (R Z4272 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5787,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u49 Z2502 49),(R Z7036 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3054⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4663,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u38 Z1729 38),Z6350,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2647,Z7552,Z2647,Z2647⟩,Z3302⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z5258 u32 32) u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u103 Z2007 103),Z6608,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2805,(R (R Z7776 u44 44) u108 108),Z2805,Z2805⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1248 u96 96),Z5645,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u109 Z2313 109),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2985⟩,⟨⟨Z332,(R (R Z4379 u32 32) u96 96),Z332,Z332⟩,⟨(R u93 Z1486 93),(R (R Z5968 u68 68) u75 75),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),Z7150,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4789,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1789,Z6418,Z1789,Z1789⟩,⟨Z2671,(R (R Z7612 u44 44) u108 108),Z2671,Z2671⟩,Z3328⟩,⟨⟨(R u93 Z1070 93),Z5345,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,(R (R Z6648 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2831,(R (R Z7823 u44 44) u108 108),Z2831,Z2831⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R (R Z5712 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u109 Z2358 109),(R Z6947 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3004⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4525 u32 32) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),(R Z6012 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7265 u44 44) u74 74) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3198⟩,⟨⟨Z921,(R (R Z4838 u32 32) u96 96),Z921,Z921⟩,⟨Z1831,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3393⟩,⟨⟨Z1127,Z5379,Z1127,Z1127⟩,⟨(R u103 Z2066 103),(R (R Z6719 u24 24) u68 68),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2869,Z3677⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4028,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1382 u28 28),(R (R Z5743 u32 32) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7002 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3033⟩,⟨⟨(R u14 Z465 14),(R (R Z4546 u32 32) u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1591 93),Z6084,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R Z7500 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3243⟩,⟨⟨Z967,Z4888,Z967,Z967⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6564,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,(R (R Z7681 u24 24) u64 64),Z2773,Z2773⟩,Z3463⟩,⟨⟨Z1160,(R (R Z5460 u32 32) u96 96),Z1160,Z1160⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6770 u68 68) u75 75),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z2887,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1199,(R (R Z5601 u32 32) u96 96),Z1199,Z1199⟩,⟨Z2229,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2229,Z2229⟩,Z2962⟩,⟨⟨Z300,Z4290,Z300,Z300⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5847,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u113 Z2508 113),Z7082,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4683,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1753,(R (R Z6374 u44 44) u108 108),Z1753,Z1753⟩,⟨Z2651,(R Z7570 u24 24),Z2651,Z2651⟩,(R Z3313 u96 96)⟩,⟨⟨(R u92 Z1024 92),(R (R Z5264 u32 32) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u103 Z2015 103),(R (R Z6630 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),(R (R Z7798 u44 44) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1253 u96 96),(R (R Z5657 u32 32) u96 96),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u109 Z2317 109),(R Z6869 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2991⟩,⟨⟨(R u103 Z341 103),(R (R Z4427 u32 32) u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1490 93),(R Z5980 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R (R Z7155 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4803,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,(R (R Z6424 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2675,Z7618,Z2675,Z2675⟩,Z3337⟩,⟨⟨(R u93 Z1088 93),(R (R Z5352 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z2044 38),Z6654,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2840,(R (R (R Z7829 u44 44) u64 64) u108 108),Z2840,Z2840⟩,Z3633⟩⟩,⟨⟨⟨Z148,Z3883,Z148,Z148⟩,⟨(R Z1330 u28 28),(R (R Z5716 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2383 45),(R Z6959 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3008⟩,⟨⟨Z382,(R (R Z4529 u32 32) u96 96),Z382,Z382⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R (R Z7308 u24 24) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3205⟩,⟨⟨Z928,(R (R Z4853 u32 32) u96 96),Z928,Z928⟩,⟨(R Z1844 u44 44),(R Z6476 u24 24),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u38 Z2742 38),(R Z7664 u24 24),(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3413⟩,⟨⟨Z1134,Z5408,Z1134,Z1134⟩,⟨Z2083,(R Z6729 u68 68),Z2083,Z2083⟩,Z2873,Z3715⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4039,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1386,(R (R Z5747 u32 32) u96 96),Z1386,Z1386⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z7014,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3041⟩,⟨⟨(R u14 Z478 14),(R (R Z4550 u32 32) u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1595 93),Z6132,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),(R Z7509 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3258⟩,⟨⟨Z983,Z4901,Z983,Z983⟩,⟨(R u38 Z1927 38),(R (R Z6574 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2782,(R (R Z7734 u44 44) u108 108),Z2782,Z2782⟩,Z3488⟩,⟨⟨(R Z1169 u24 24),Z5507,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6803 u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z2891,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3774,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,(R (R Z5536 u32 32) u96 96),Z1180,Z1180⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R Z6811 u44 44) u68 68) u108 108),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u14 Z264 14),(R (R Z4211 u32 32) u96 96),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u92 Z1395 92),(R (R Z5752 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u80 Z2471 80),(R (R Z7020 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3046⟩,⟨⟨Z529,Z4576,Z529,Z529⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3291⟩,⟨⟨Z989,Z5205,Z989,Z989⟩,⟨(R u38 Z1940 38),Z6592,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2787,(R (R Z7748 u44 44) u108 108),Z2787,Z2787⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1233,(R (R Z5606 u32 32) u96 96),Z1233,Z1233⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6855 u64 64) u68 68),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z2973⟩,⟨⟨Z308,Z4314,Z308,Z308⟩,⟨(R u29 Z1472 29),Z5866,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2513 113),(R Z7106 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3083⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4700,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1761 u102 102),Z6388,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2662,(R Z7576 u24 24),Z2662,Z2662⟩,Z3318⟩,⟨⟨(R Z1038 u68 68),(R (R Z5316 u32 32) u96 96),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 Z2023 103),(R (R Z6636 u44 44) u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2821 103),Z7803,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R (R Z5662 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2322 109),(R (R Z6882 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2996⟩,⟨⟨Z353,Z4476,Z353,Z353⟩,⟨(R u93 Z1495 93),(R Z6000 u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7176 u24 24) u74 74) u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z883,(R (R Z4815 u32 32) u96 96),Z883,Z883⟩,⟨Z1819,Z6436,Z1819,Z1819⟩,⟨Z2680,(R Z7643 u24 24),Z2680,Z2680⟩,Z3357⟩,⟨⟨(R Z1117 u24 24),(R (R Z5369 u32 32) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2049,(R Z6672 u64 64),Z2049,Z2049⟩,⟨(R Z2861 u64 64),(R Z7839 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3649⟩⟩,⟨⟨⟨Z164,(R (R Z4005 u32 32) u96 96),Z164,Z164⟩,⟨(R u92 Z1346 92),(R (R Z5736 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2398 45),(R Z6974 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3021⟩,⟨⟨(R u80 Z394 80),(R (R Z4535 u32 32) u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1564 29),Z6070,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3211⟩,⟨⟨Z941,(R (R Z4858 u32 32) u96 96),Z941,Z941⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6542 u44 44) u108 108),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u38 Z2751 38),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3452⟩,⟨⟨Z1142,(R (R Z5432 u32 32) u96 96),Z1142,Z1142⟩,⟨(R u109 Z2116 109),(R Z6742 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2880,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1190,(R (R Z5540 u32 32) u96 96),Z1190,Z1190⟩,⟨Z2189,(R (R Z6819 u24 24) u68 68),Z2189,Z2189⟩,Z2946⟩,⟨⟨Z285,Z4266,Z285,Z285⟩,⟨(R u92 Z1443 92),Z5780,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2482 u108 108),(R Z7030 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3050⟩,⟨⟨(R Z536 u12 12),Z4588,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6216 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2639,(R (R Z7547 u44 44) u108 108),Z2639,Z2639⟩,Z3296⟩,⟨⟨Z1005,(R (R Z5236 u32 32) u96 96),Z1005,Z1005⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z6603 u44 44) u108 108),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2794,(R Z7762 u64 64),Z2794,Z2794⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1240,Z5616,Z1240,Z1240⟩,⟨(R u45 Z2303 45),(R Z6861 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2982⟩,⟨⟨(R Z323 u39 39),Z4352,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5954 u68 68),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2517 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u92 Z3091 92)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4781,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1773,(R Z6404 u24 24),Z1773,Z1773⟩,⟨Z2668,(R (R Z7605 u44 44) u108 108),Z2668,Z2668⟩,Z3323⟩,⟨⟨(R u29 Z1056 29),Z5330,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2027 103),(R (R Z6642 u44 44) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2828,(R (R Z7818 u44 44) u108 108),Z2828,Z2828⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z5701,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2326 109),(R Z6909 u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3000⟩,⟨⟨Z366,(R (R Z4514 u32 32) u96 96),Z366,Z366⟩,⟨Z1500,(R Z6006 u68 68),Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R (R Z7236 u24 24) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z907,Z4835,Z907,Z907⟩,⟨Z1825,(R Z6456 u24 24),Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3385⟩,⟨⟨(R Z1121 u24 24),Z5375,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2063 103),(R Z6708 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R Z2866 u24 24) u64 64),Z3671⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R (R Z5740 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6981 u24 24) u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3030⟩,⟨⟨Z406,(R (R Z4539 u32 32) u96 96),Z406,Z406⟩,⟨(R u29 Z1568 29),Z6078,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z959,Z4867,Z959,Z959⟩,⟨Z1871,Z6552,Z1871,Z1871⟩,⟨Z2764,(R Z7674 u24 24),Z2764,Z2764⟩,Z3458⟩,⟨⟨Z1146,(R (R Z5457 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2136,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2136,Z2136⟩,Z2884,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1196,(R (R Z5587 u32 32) u96 96),Z1196,Z1196⟩,⟨(R Z2210 u44 44),(R (R Z6823 u24 24) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2958⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4274,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5788,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u49 Z2505 49),(R (R (R Z7046 u44 44) u74 74) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4671,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u38 Z1730 38),Z6352,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2648,Z7554,Z2648,Z2648⟩,Z3304⟩,⟨⟨Z1019,(R (R Z5261 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u103 Z2009 103),Z6610,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2808 u39 39),(R (R Z7777 u44 44) u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3857,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1249 u96 96),Z5652,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u109 Z2314 109),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2986⟩,⟨⟨(R u103 Z333 103),Z4404,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1487 93),(R Z5974 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R Z7151 u64 64),Z2522,Z2522⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1796 103),Z6420,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2672,(R (R Z7613 u44 44) u108 108),Z2672,Z2672⟩,Z3331⟩,⟨⟨(R u93 Z1076 93),Z5347,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2041 38),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u103 Z2832 103),(R (R Z7824 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,(R (R Z5713 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u109 Z2361 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3005⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4526 u32 32) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6016 u68 68),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z7272 u44 44) u74 74) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3199⟩,⟨⟨Z922,Z4839,Z922,Z922⟩,⟨Z1834,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1834,Z1834⟩,⟨Z2731,(R Z7661 u24 24),Z2731,Z2731⟩,Z3394⟩,⟨⟨Z1128,Z5380,Z1128,Z1128⟩,⟨Z2073,(R Z6723 u68 68),Z2073,Z2073⟩,Z2870,Z3679⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1383 u28 28),(R (R Z5744 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7009 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3035⟩,⟨⟨(R u14 Z466 14),(R (R Z4547 u32 32) u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1592 93),Z6086,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3244⟩,⟨⟨Z969,Z4897,Z969,Z969⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6566 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,(R Z7683 u24 24),Z2775,Z2775⟩,Z3464⟩,⟨⟨Z1161,(R (R Z5461 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6794 u24 24) u68 68),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z2888,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,(R (R Z5602 u32 32) u96 96),Z1200,Z1200⟩,⟨Z2232,(R (R (R Z6841 u44 44) u68 68) u108 108),Z2232,Z2232⟩,Z2964⟩,⟨⟨Z302,Z4294,Z302,Z302⟩,⟨(R (R u92 Z1461 92) u96 96),Z5848,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u113 Z2509 113),Z7089,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4691,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1754,Z6378,Z1754,Z1754⟩,⟨Z2652,(R (R (R Z7571 u24 24) u44 44) u108 108),Z2652,Z2652⟩,(R Z3314 u96 96)⟩,⟨⟨(R u92 Z1026 92),(R (R Z5265 u32 32) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u103 Z2016 103),(R (R Z6631 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,(R (R Z7799 u44 44) u108 108),Z2817,Z2817⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3861,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1254,(R (R Z5658 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u109 Z2318 109),(R Z6871 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2992⟩,⟨⟨(R u103 Z344 103),Z4452,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1491 93),(R (R Z5984 u24 24) u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4809,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1808 103),Z6426,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2676,Z7620,Z2676,Z2676⟩,Z3341⟩,⟨⟨Z1091,(R (R Z5363 u32 32) u96 96),Z1091,Z1091⟩,⟨(R u38 Z2045 38),Z6656,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2841,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2841,Z2841⟩,Z3641⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,⟨(R Z1333 u28 28),(R (R Z5732 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2385 45),Z6963,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3009⟩,⟨⟨(R u80 Z387 80),(R (R Z4530 u32 32) u96 96),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1533 93),(R Z6054 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2574,(R Z7323 u75 75),Z2574,Z2574⟩,Z3206⟩,⟨⟨Z931,(R (R Z4854 u32 32) u96 96),Z931,Z931⟩,⟨Z1845,(R (R Z6492 u24 24) u64 64),Z1845,Z1845⟩,⟨(R u38 Z2746 38),(R Z7665 u24 24),(R u38 Z2746 38),(R u38 Z2746 38)⟩,Z3417⟩,⟨⟨Z1135,Z5409,Z1135,Z1135⟩,⟨(R u45 Z2084 45),(R (R Z6730 u64 64) u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2874,Z3716⟩⟩,⟨⟨⟨(R u38 (R u14 Z256 14) 38),Z4043,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R u92 Z1388 92),(R (R Z5748 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z7015 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3042⟩,⟨⟨(R Z483 u12 12),(R (R Z4551 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1604 u96 96),(R (R Z6142 u44 44) u108 108),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2613 113),(R Z7510 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3259⟩,⟨⟨Z984,Z4903,Z984,Z984⟩,⟨(R u38 Z1930 38),(R (R Z6575 u44 44) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2783 u102 102),(R (R Z7741 u44 44) u108 108),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3489⟩,⟨⟨(R Z1170 u24 24),(R (R Z5510 u32 32) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2170,(R (R Z6805 u64 64) u68 68),Z2170,Z2170⟩,Z2892,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29818 ok29818)
