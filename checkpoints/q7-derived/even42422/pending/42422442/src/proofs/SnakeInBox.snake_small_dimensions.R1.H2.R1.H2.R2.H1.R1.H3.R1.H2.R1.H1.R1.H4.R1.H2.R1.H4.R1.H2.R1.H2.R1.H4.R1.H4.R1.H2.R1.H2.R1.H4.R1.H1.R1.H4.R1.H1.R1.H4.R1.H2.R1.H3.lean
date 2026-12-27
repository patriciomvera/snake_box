import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s34646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1135006070465789968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 1144026468960944204) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413))) (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 963875883843059740) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 1098963530625744908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943791) (lf 8560027918612425900046) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973581) (lf 109962841055278) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 7084333443002902364200) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 882795697320525860) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 7305793448880598712356) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 138553498501187) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 918844286823923758) (lf 3825655849) (lf 3825655849)) (node (lf 15101305037) (lf 140754334285892) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 9076870070726705397868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 14362935312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 85221278965768) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1153049057083326472) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 810737553727979550) (lf 11476770955) (lf 11476770955)) (node (lf 3154468879) (lf 963862689837547550) (lf 3154468879) (lf 3154468879)) (node (lf 15772246155) (lf 1130512367651176462) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 1153003977911222292) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 123158390014004) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 1135017068535447592) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482309) (lf 882796796832153638) (lf 16443482309) (lf 16443482309)) (node (lf 2089087) (lf 8707908128071660404772) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 117658213384208) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717040857256) (lf 900819993112264756) (lf 101717040857256) (lf 101717040857256)) (node (lf 17114587351) (lf 1130531063778312272) (lf 17114587351) (lf 17114587351)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 100066497314832) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 6641539521041959993372) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 1044920334828765192) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 7231862344203410636812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 878296496611885096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 963869286907412510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 747682760227078164) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 9003074038853966594068) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 117660629622848) (lf 3691241495) (lf 3691241495)) (node (lf 65424633159703) (lf 963870387358580780) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 882806692436803640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224555201) (lf 8707755016679445807160) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15033958556) (lf 774711497837576208) (lf 15033958556) (lf 15033958556)) (node (lf 1466523) (lf 1135030263480287284) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1071986464089030764) (lf 843811) (lf 843811)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 15032934416) (lf 1543626759) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 900814493943431196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229558381068294) (lf 1130493675819008012) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104127639725) (lf 8707745985290935238668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204103) (lf 810742501865848876) (lf 17043571204103) (lf 17043571204103)) (node (lf 368657) (lf 1144024267119116318) (lf 368657) (lf 368657)) (node (lf 14027382927) (lf 1130493676490096662) (lf 14027382927) (lf 14027382927)) (node (lf 9372058511608756486326) (lf 8560172038198548529174) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825393685) (lf 138551888470140) (lf 3825393685) (lf 3825393685)) (node (lf 135802505322663) (lf 123159665016876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 140749837656120) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 1153035866970128452) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 123156845395984) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107741) (lf 918844288031883328) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 6789032397843495747592) (lf 1597603) (lf 1597603)) (lf 3211591)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 918834384642424848) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341871) (lf 138553499123836) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 6789149491433807593480) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 918820090991370268) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 123158725361692) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 140747891376140) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114718383) (lf 9076536752677232869390) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 123156979630115) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 900818892795314216) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 1130517866685792292) (lf 15101206729) (lf 15101206729)) (node (lf 14020088513050675347516) (lf 7674737337554715590692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164998020038606868) (lf 139653010710654) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825639465) (lf 1144024268192858158) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 1130531063107223622) (lf 2072797) (lf 2072797)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 85766403489808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 117661435002896) (lf 2751782921) (lf 2751782921)) (node (lf 12953559225) (lf 698139315229851656) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 6051171644292049518604) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 864777994370547742) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 900814494077648926) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 1130531059349127182) (lf 59928820162573) (lf 59928820162573)) (node (lf 16309182643) (lf 7305649324896429572116) (lf 16309182643) (lf 16309182643))) (node (node (lf 3556941843) (lf 864791194952532022) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025301) (lf 1135024765116842024) (lf 134702591025301) (lf 134702591025301)) (node (lf 134155184259268) (lf 936839992360697894) (lf 134155184259268) (lf 134155184259268)) (node (lf 115457101795695841518534718) (lf 1153049058962374692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819095695) (lf 756691601501437968) (lf 12819095695) (lf 12819095695)) (node (lf 417835) (lf 1008911881727377460) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 1130537660848177232) (lf 17114587295) (lf 17114587295)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 107215269134352) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 7526983236581629083676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259480481796) (lf 1130534357481406472) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 810740302842593320) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485265) (lf 7527091324072197799966) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 891797948303196180) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310421719) (lf 6125057705276382412822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145171) (lf 1135012667535679552) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 963875884916801580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 936849887965347896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1157564759124213952) (lf 8707908139066776682552) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 417827) (lf 918826688060915728) (lf 417827) (lf 417827)) (node (lf 2056347) (lf 963875885587890230) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885)) (lf 3375425))) (node (node (node (lf 4764917767) (lf 139648916504592) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 9371720694350722990108) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 1130504670935449612) (lf 13490512007) (lf 13490512007)) (node (lf 130307497500845) (lf 6051198666989325418510) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448974183116652550) (lf 918841537910636588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 532497) (lf 123159664902174) (lf 532497) (lf 532497)) (node (lf 16040681615) (lf 891797948437413910) (lf 16040681615) (lf 16040681615)) (node (lf 974953) (lf 6789149506826970382372) (lf 974953) (lf 974953))) (node (node (lf 466967) (lf 117661435002947) (lf 466967) (lf 466967)) (node (lf 9076653869361651925142) (lf 9372080991117006307372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 936856485035114564) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 8707908152260916215888) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 109962840096784) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123837) (lf 1144024269400817728) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 6789041405042750504968) (lf 7047258181) (lf 7047258181)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 1144014369366392848) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575583) (lf 1144031966787518540) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 7674674271766769500168) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 1144003926019784732) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 846771849111306380) (lf 123159664885788) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249747592) (lf 738675560569667598) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909421) (lf 7305739393590442262542) (lf 909421) (lf 909421))) (node (node (lf 5435957257) (lf 1135002774548742190) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 963870387090145320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 1130533259848810532) (lf 1990867) (lf 1990867)) (node (lf 141304224719085) (lf 9076689887159191650340) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345237) (lf 711654505045000208) (lf 14832345237) (lf 14832345237)) (node (lf 532537) (lf 9371864819434403758126) (lf 532537) (lf 532537)) (node (lf 16980353181) (lf 1130534361642156102) (lf 16980353181) (lf 16980353181)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 94568939094032) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 15034138640) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 747682759421771784) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 123156242350110) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971407) (lf 9297933719155262193694) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 1098963530759962638) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980549875) (lf 7674674278363839266836) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147925139) (lf 123158390030390) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 7084333445201925619756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269451923604) (lf 1062940781927301158) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9445881521099734106334) (lf 9076626837863919976486) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15100797085) (lf 819741997224149008) (lf 15100797085) (lf 15100797085)) (node (lf 1548459) (lf 123158725558324) (lf 1548459) (lf 1548459)) (node (lf 17248821469) (lf 1071984265065775208) (lf 17248821469) (lf 17248821469)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 13423370256) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 900812294920142876) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369576645) (lf 1130538755527983112) (lf 15369576645) (lf 15369576645)) (node (lf 16040943819) (lf 1153011673955860492) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 918841537642201128) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 385065) (lf 7527136360068471586846) (lf 385065) (lf 385065)) (node (lf 8707854109071898132620) (lf 1130531059751780372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140204310323383) (lf 7674584207470803320854) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 112163609403468) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 117661167353900) (lf 135802505339063) (lf 135802505339063)) (node (lf 778315) (lf 1062950677531951160) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 1153049060304551992) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 1144006672784883728) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 123158725574710) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 878288799225069596) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 9371729701549977747484) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 1130512367516958732) (lf 14430036103) (lf 14430036103)) (node (lf 1067481769849749676) (lf 6051207674188580175886) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480971) (lf 123158389948460) (lf 10671480971) (lf 10671480971)) (node (lf 7717969971) (lf 6420241649148895789096) (lf 7717969971) (lf 7717969971)) (node (lf 16040845455) (lf 1062934734277804054) (lf 16040845455) (lf 16040845455)) (node (lf 7852597305) (lf 8560036937906308562980) (lf 7852597305) (lf 7852597305))) (node (node (lf 466953) (lf 1144026463994478659) (lf 466953) (lf 466953)) (node (lf 1515577) (lf 900819992709611566) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1062957274601717828) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 9076861048134287851600) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 1135002771930857488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12684992669) (lf 123159665180736) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 6051198663690790535176) (lf 7315693605) (lf 7315693605)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 123158187737104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 138553499238524) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 1153022668803866632) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 774708756708950046) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 6346436652957855711262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 828747553117241358) (lf 15772262603) (lf 15772262603)) (node (lf 7315726417) (lf 8707800029585975410702) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 1008911880922071080) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 1107975678689460260) (lf 16309182611) (lf 16309182611)) (node (lf 9445872513900345131228) (lf 8781587017975575740452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 819740897712504848) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 1135030263077634094) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 1130538759688732742) (lf 1843423) (lf 1843423)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 95662008287248) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 139653010145296) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 882790748243132424) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 6051207673089068548108) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42333143932933) (lf 1134993975838007326) (lf 42333143932933) (lf 42333143932933)) (node (lf 855780147877691534) (lf 1008901984646184990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 698140415546802196) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664461493) (lf 9076626827968315326484) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925125) (lf 1144014369366499382) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 1008905284120641580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 1098969578946330662) (lf 122609976533143) (lf 122609976533143)) (node (lf 9408965512754617893054) (lf 1153052357631524902) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15033680028) (lf 117658347618320) (lf 15033680028) (lf 15033680028)) (node (lf 1564843) (lf 9298077846437966217268) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 1108013062084804712) (lf 942181) (lf 942181)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 14362632208) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 9371702679952213475356) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 698139315498287116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501005) (lf 8560117989505461846028) (lf 8389501005) (lf 8389501005))) (node (node (lf 7527046286980775231620) (lf 1134999476013858856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020234769) (lf 918844285750181918) (lf 3020234769) (lf 3020234769)) (node (lf 16040730827) (lf 1130537656821645332) (lf 16040730827) (lf 16040730827)) (node (lf 1144050111280365750) (lf 9076545764274534137878) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870385950048390) (lf 15034024099) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 963882481986666540) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1098979474550980664) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 9076897063737167347768) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 864785690750451728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 123159665098806) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 140754334679156) (lf 1925315) (lf 1925315)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 783715955829489692) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 963870386284838940) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1062934733606715404) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 6789140487533087719438) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 810743601377476654) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 963864889531924520) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 747687708499165220) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1024123) (lf 7305739405685070168100) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 138552827412547) (lf 253979) (lf 253979)) (node (lf 3825655861) (lf 7527136368864564609070) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 1130537660042870852) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 9076861061328427384936) (lf 3244303) (lf 3244303))) (node (node (lf 88858040197222780681601030) (lf 109963242799120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 1144037463540351040) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 1153002877594271752) (lf 15906709733) (lf 15906709733)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3309943) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 1144013269854748688) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 15034138824) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933))) (node (node (lf 1122313) (lf 864776894858919964) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1008911880116764700) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 1130537656284774412) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 8707601871202370748430) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 109964250431534) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 900815594260381736) (lf 64324987412501) (lf 64324987412501)) (node (lf 184723389906960) (lf 891802896575283236) (lf 184723389906960) (lf 184723389906960)) (node (lf 2056427) (lf 7674728330355460833316) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 138553499082876) (lf 1286173) (lf 1286173)) (node (lf 466999) (lf 117661167370286) (lf 466999) (lf 466999)) (node (lf 16980386013) (lf 936857584546742342) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 1153052362329145452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 15034023952) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 698134917183275016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 9076861008551869251592) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 810734798842003486) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 1008898686111252510) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 936833944174329870) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 6125057704176870785044) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 1135006073083625524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 1144024267790204968) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832672917) (lf 1130511269750145062) (lf 14832672917) (lf 14832672917)) (node (lf 14093884496544902529086) (lf 8781695104366632828964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546511) (lf 123155771523088) (lf 10671546511) (lf 10671546511)) (node (lf 105565532897448) (lf 963870387895451700) (lf 105565532897448) (lf 105565532897448)) (node (lf 14967038111) (lf 1062963871671484496) (lf 14967038111) (lf 14967038111)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 100060054863888) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 6715326497336932417564) (lf 7046766601) (lf 7046766601)) (node (lf 1459221259950268482) (lf 1130531058946473992) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1049465172316979368) (lf 7305649320498383061004) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049483) (lf 783718697226534947) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 1008905283181117470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 828747553519894548) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 9076861015148939018260) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650327059) (lf 123158188548160) (lf 30238650327059) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 1008906383632285740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 1130511270958104632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304291885280) (lf 8707800052675719594040) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 303139) (lf 783718697226534928) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 1144037462735044660) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440955))) (node (node (node (lf 2617368583) (lf 15033982992) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 7527046286976412385308) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1468229558381068294) (lf 747682759690207244) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 130307900154029) (lf 8707800028486463782924) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 819749701120606252) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362412049) (lf 963882481047142430) (lf 4362412049) (lf 4362412049)) (node (lf 16040730767) (lf 747682760361295894) (lf 16040730767) (lf 16040730767)) (node (lf 7986913385) (lf 9076861016248450646038) (lf 7986913385) (lf 7986913385))) (node (node (lf 188437) (lf 139651399532611) (lf 188437) (lf 188437)) (node (lf 135801968320663) (lf 1144031964640034860) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 140754334187576) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 9076861041537218084932) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 1135001672419213328) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559221) (lf 117661167517760) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 7674476113383164837896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 117659958427664) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341855) (lf 139653010751614) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111941) (lf 117658213703708) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125901) (lf 1135017067730141212) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 698139315632504846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 1153011674090078222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140957193) (lf 123156980588590) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 7527082322370501181480) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1044925283906158628) (lf 123709085556937) (lf 123709085556937)) (node (lf 14020088513050675216444) (lf 8560181053094384680996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164998020038606860) (lf 1144052854756982908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825639465) (lf 963882482120884270) (lf 3825639465) (lf 3825639465)) (node (lf 1810589) (lf 1062958374113345606) (lf 1810589) (lf 1810589)) (lf 3522845))) (node (node (node (lf 1089541) (lf 89620801110032) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 123158993141776) (lf 7046766631) (lf 7046766631)) (node (lf 17248559293) (lf 1130484879457419272) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 6789041407241773760524) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 109961766527006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 7527046288075924013086) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1062934733740933134) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7674584206371291693076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557007381) (lf 117659959320630) (lf 3557007381) (lf 3557007381)) (node (lf 134702859460757) (lf 1144031964371599400) (lf 134702859460757) (lf 134702859460757)) (node (lf 120960373522580) (lf 1130517866820010022) (lf 120960373522580) (lf 120960373522580)) (node (lf 141304358953199) (lf 9076861023945032040484) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966579343) (lf 774706000279355408) (lf 14966579343) (lf 14966579343)) (node (lf 94905178124558540946620442) (lf 9371810779537410097204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321425) (lf 1130538760359821392) (lf 15101321425) (lf 15101321425)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 13422059536) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 963857192145109020) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758963909) (lf 1098963530357309448) (lf 13758963909) (lf 13758963909)) (node (lf 16040960235) (lf 8781388846397831544844) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 819747502097350696) (lf 112710479093893) (lf 112710479093893)) (node (lf 385069) (lf 1008906382692761630) (lf 385069) (lf 385069)) (node (lf 130306960629901) (lf 1130512368053829652) (lf 130306960629901) (lf 130306960629901)) (node (lf 140204310421687) (lf 6789140491931134230550) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488007) (lf 1144019869408149568) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 1008911881190506540) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1130517868027969592) (lf 778333) (lf 778333)) (node (lf 141304291655872) (lf 8781695115361749106744) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1351843) (lf 117659018788880) (lf 1351843) (lf 1351843)) (node (lf 9224227824150015983770) (lf 1008911881861595190) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1130538762238869612) (lf 1876163) (lf 1876163)) (lf 3408193))) (node (node (node (lf 4765048839) (lf 139646432993296) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 900815593455075356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023060679) (lf 882790748511567884) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 6789068429939049660430) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879765196810) (lf 117659288231980) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11215908652483279650832) (lf 1135024764445753374) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16040845511) (lf 936833944711200790) (lf 16040845511) (lf 16040845511)) (node (lf 7986815033) (lf 7231871364596804927524) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825377289) (lf 123158993141827) (lf 3825377289) (lf 3825377289)) (node (lf 9076626847213796245654) (lf 900818893197967406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 1130517868833275972) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 8781695128555888640080) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 918829986595848208) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 963882483328843840) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 109964048203792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114341567) (lf 1135030265090900044) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 8560117987306438590472) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812293645844612) (lf 1144000075715338268) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877763674276) (lf 1144031963566293020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249731208) (lf 1130493675953225742) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449944145) (lf 7674674275065304383502) (lf 7449944145) (lf 7449944145))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1008906383363850280) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728659) (lf 1071946881670430756) (lf 1728659) (lf 1728659)) (node (lf 141304224719069) (lf 1153030367264423972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345229) (lf 756690501989793808) (lf 14832345229) (lf 14832345229)) (node (lf 466985) (lf 123159665033262) (lf 466985) (lf 466985)) (node (lf 1826911) (lf 1098987171132375110) (lf 1826911) (lf 1826911)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 94562496643088) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 138552827412496) (lf 3825541157) (lf 3825541157)) (node (lf 581699) (lf 1130494775062216712) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 6789068428839538032652) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 123155906060318) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 7084333437505344225310) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1130537656418992142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664576181) (lf 8560117993903508357140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 1135007172595253302) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 1008901985585709100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134155184144532) (lf 1130533259983028262) (lf 134155184144532) (lf 134155184144532)) (node (lf 9445881521099734106302) (lf 1153022670817132582) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15101075615) (lf 864777994168942608) (lf 15101075615) (lf 15101075615)) (node (lf 1548443) (lf 1135017069340753972) (lf 1548443) (lf 1548443)) (node (lf 17248821457) (lf 1130534363923857512) (lf 17248821457) (lf 17248821457)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 112155286593552) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 7527028272577902870556) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495621) (lf 140747891343368) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 6789149493632830849036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 123156577935400) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362461201) (lf 963875883977277470) (lf 4362461201) (lf 4362461201)) (node (lf 8707854107422429315212) (lf 1062934734143586324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204310192311) (lf 8560027923010472411158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 14362935331) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 123158725492780) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 1130533261190987832) (lf 778267) (lf 778267)) (node (lf 3195139) (lf 9076861034940148318264) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 783720896249823248) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 1135017069474971702) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 1108016360619688046) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 756694358065217564) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 900818891990007836) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 936833944040112140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930401964) (lf 6789077437138304417806) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745222795) (lf 1135001675037114412) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 7084324435803647606824) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 1071941933532561430) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958521) (lf 9002758795676143108132) (lf 958521) (lf 958521))) (node (node (lf 1261038683465875464) (lf 15034138691) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 35737953558581) (lf 963870387492798510) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1071964473856475204) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 1153051260938453072) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113556504708) (lf 1144009971319816208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 1135024766727454784) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 6124985639985762959368) (lf 7852564549) (lf 7852564549)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1135012667535654928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 139653010866302) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 1153030365385375752) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 774706001822973982) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 6715371534432717832222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1130504671069667342) (lf 13758980235) (lf 13758980235)) (node (lf 893033) (lf 9076861011850404134926) (lf 893033) (lf 893033))) (node (node (lf 14161191059) (lf 117659825102900) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 9298023796645367906344) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443400389) (lf 140754334023716) (lf 16443400389) (lf 16443400389)) (node (lf 9445872513900345000124) (lf 9002947946860493013028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551816850382935736334) (lf 864776894657298448) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288703145) (lf 1144037462332391470) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114603743) (lf 140750777180230) (lf 17114603743) (lf 17114603743)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 107214061027344) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 1144052852273938448) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 891797947497889800) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 6789077436038792790028) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217805837) (lf 1135014319085289502) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 7084360459103108497438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323595) (lf 1130485979774369812) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549813) (lf 1153022669609173012) (lf 16980549813) (lf 16980549813))) (node (node (lf 810733704834072708) (lf 109964048228416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 9297969755648862617644) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 1130537658029604902) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304359002337) (lf 7674728341350577111096) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123158188507292) (lf 123155905757200) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564827) (lf 9371864822732938641460) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 1130538761970434152) (lf 827459) (lf 827459)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 14361845776) (lf 1543577607) (lf 1543577607)) (node (lf 828755251310133384) (lf 6420241642551826022428) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 1130484879725854732) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 8707691942095406694412) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828892453707908) (lf 1144006675268616232) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 368681) (lf 117661167239198) (lf 368681) (lf 368681)) (node (lf 14027415695) (lf 140747891441684) (lf 14027415695) (lf 14027415695)) (node (lf 1144050111280234678) (lf 1153012774138593302) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870386419851398) (lf 15034024003) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135801968418983) (lf 1008918478260371500) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1130537659237564472) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 1153055657374416952) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 109962705862672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 1135024766056366134) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 140754334695542) (lf 1925283) (lf 1925283)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 11208417415) (lf 11208417415)) (node (lf 3020251173) (lf 1008906382558543900) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035271) (lf 1130533258238197772) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735087) (lf 7231862345302922264590) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745353871) (lf 819750800632234030) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 1008900885805629480) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 1130494776941264932) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1040507) (lf 7674674287159932289060) (lf 1040507) (lf 1040507))) (node (node (lf 1286299) (lf 139652339359870) (lf 1286299) (lf 1286299)) (node (lf 4362543159) (lf 963875885051019310) (lf 4362543159) (lf 4362543159)) (node (lf 6241755165) (lf 1107993270875504708) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 1153051262549065832) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120685952419553314) (lf 918833285130780688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 117661436018764) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 6789077433839769534472) (lf 16443580645) (lf 16443580645)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 96218610196615) (lf 864791188308672528) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341879) (lf 138552828035196) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901))) (node (node (lf 2751602697) (lf 109961632309276) (lf 2751602697) (lf 2751602697)) (node (lf 90673421238057828838834188) (lf 918844285615964188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 1107970729880502284) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 8781388847497343172622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973577) (lf 918829992434565166) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 1008901985317273640) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 1130512369127571492) (lf 14027432137) (lf 14027432137)) (node (lf 2072701) (lf 8560172045895129923620) (lf 2072701) (lf 2072701))) (node (node (lf 10478020865789331144716) (lf 139653010448510) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 123158725509166) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1130517868967493702) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 9076897092324469669996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 138551887888400) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 1130480481410842632) (lf 12953575609) (lf 12953575609)) (node (lf 16577847527) (lf 1153052355618258952) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 7449468967) (lf 6420241643651337650206) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 1130517865209397262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 6789140490831622602772) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1144013272338382900) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1008918477991936040) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482261) (lf 891803996086911014) (lf 16443482261) (lf 16443482261)) (node (lf 14093884496544902398014) (lf 9003056033251550101540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095703) (lf 1134992876326060048) (lf 12819095703) (lf 12819095703)) (node (lf 105565532881064) (lf 1008906384169156660) (lf 105565532881064) (lf 105565532881064)) (node (lf 2089183) (lf 1071971070926241872) (lf 2089183) (lf 2089183)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 105564055535632) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 7084261378811794538524) (lf 57728185999369) (lf 57728185999369)) (node (lf 1459208065340948484) (lf 1062934733338279944) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 128108541313192) (lf 7674584201973245181964) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112710479093899) (lf 783718705078321192) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485289) (lf 9297969747952281223198) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323533) (lf 1130504671472320532) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 1153052356423565332) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 123158390112320) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 900825490133614636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 891813891691561016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304291885248) (lf 8781587028970692018232) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 319523) (lf 864783491727163408) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 900825490804703286) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1099008061853302892) (lf 1892581) (lf 1892581)) (lf 3522875))) (node (node (node (lf 4764852231) (lf 138549404860432) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962452104) (lf 963864888726618140) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430052551) (lf 1130494775330652172) (lf 14430052551) (lf 14430052551)) (node (lf 139104127590605) (lf 9076861010750892507148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81604190059559036492267526) (lf 864785697394393132) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532521) (lf 1008918477320847390) (lf 532521) (lf 532521)) (node (lf 16040681671) (lf 1130504671606538262) (lf 16040681671) (lf 16040681671)) (node (lf 974965) (lf 1153052356557783062) (lf 974965) (lf 974965))) (node (node (lf 3825393673) (lf 139651400097918) (lf 3825393673) (lf 3825393673)) (node (lf 7010591510958326464662) (lf 1135030262943416364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 891820488761327684) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 8707800060372300988486) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 1144008871808172048) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559213) (lf 123158725656640) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1152998479547695112) (lf 1876069) (lf 1876069)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 123157516566544) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 1144052857240010876) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 123155771842588) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812884133) (lf 1144024266984898588) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1130484879860072462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976937) (lf 1153012773601722382) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361882121) (lf 123156979802158) (lf 44531361882121) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 1008905283852206120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 1130531060825522212) (lf 123159329734856) (lf 123159329734856)) (node (lf 14020088513050138345532) (lf 8707755005684329529380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663780156267462668) (lf 1144052852273938499) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 466997) (lf 1008918478394589230) (lf 466997) (lf 466997)) (node (lf 16980353229) (lf 1130533262130511942) (lf 16980353229) (lf 16980353229)) (lf 3359007))) (node (node (node (lf 872488965) (lf 86865915133968) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 1135019264605519888) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559289) (lf 698140414741495816) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 7674485122781442850828) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 109964250300446) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 963864888860835870) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 1071941932995690510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 123157517459510) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 1135030262674980904) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184259220) (lf 1044926383417786406) (lf 134155184259220) (lf 134155184259220)) (node (lf 141304358953183) (lf 1153055656032239652) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8191210140077751713934) (lf 783713199668314128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 918844287226576948) (lf 1564861) (lf 1564861)) (node (lf 17248821471) (lf 1062977065811017832) (lf 17248821471) (lf 17248821471)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 13423108112) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 1008893188418813980) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840344261) (lf 1130537656016338952) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 9002749775282748817420) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 109962438402088) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362461225) (lf 9297978755151535980574) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 936833944576983060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805995245751) (lf 7231862349700968775702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 1144019866924638272) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 9298023798844391161900) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1044936279022436408) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 9003056044246666379320) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368227) (lf 123156576927760) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 918844287360794678) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 140754334613612) (lf 1876131) (lf 1876131)) (lf 3440961))) (node (node (node (lf 9597689991) (lf 734173611149213724) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 963865988238262300) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 1130511268005314572) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135037413930598604) (lf 7674512145478718750734) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961448981879765196806) (lf 117660831809580) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1466419) (lf 1135030262003892254) (lf 1466419) (lf 1466419)) (node (lf 14966907023) (lf 1044920335768289302) (lf 14966907023) (lf 14966907023)) (node (lf 974905) (lf 7305658340891777351716) (lf 974905) (lf 974905))) (node (node (lf 172041) (lf 123158994116684) (lf 172041) (lf 172041)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1044942876092203076) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1153049061915164752) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 117659421491216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058205) (lf 1008918479602548800) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 1152999579059339272) (lf 7852630117) (lf 7852630117)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 918839882200645648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292335) (lf 1144037464345657420) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 8707691939896383438856) (lf 7449927719) (lf 7449927719))) (node (node (lf 109962438189190) (lf 1144021518205829148) (lf 109962438189190) (lf 109962438189190)) (node (lf 1062944631225090188) (lf 1135030261869674524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 909417) (lf 1153022669206519822) (lf 909417) (lf 909417))) (node (node (lf 1543675923) (lf 819754099167117364) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 7527136365566029725736) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1098968479434702884) (lf 16309215443) (lf 16309215443)) (node (lf 141304224653533) (lf 8560226089090658467876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 774704900767711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 1135024765519495214) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523603999) (lf 1130537660177088582) (lf 8523603999) (lf 8523603999)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 107213926793232) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 139652339056656) (lf 2751766537) (lf 2751766537)) (node (lf 614467) (lf 828747552714588168) (lf 614467) (lf 614467)) (node (lf 860263) (lf 7674512144379207122956) (lf 860263) (lf 860263))) (node (node (lf 42333143965709) (lf 123158389833758) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746023) (lf 900815593589293086) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 1107970730014720014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662517) (lf 8707691946493453205524) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537312389) (lf 1135014320695902262) (lf 10537312389) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 900818893063749676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1071947981182058534) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 1153049059096592422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15101075613) (lf 109961766223888) (lf 15101075613) (lf 15101075613)) (node (lf 2056381) (lf 1144024268595511348) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 1099005862830047336) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 112155286855696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 963862689703329820) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369609413) (lf 140754333794312) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 7305739392490930634764) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 123156577148968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532527) (lf 1008911880250982430) (lf 532527) (lf 532527)) (node (lf 8707854109071898083468) (lf 1130533258775068692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805189939383) (lf 9076536757075279380502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191810515078) (lf 14362935459) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669479) (lf 1135017068803883052) (lf 135802102669479) (lf 135802102669479)) (node (lf 614427) (lf 1071957876786708536) (lf 614427) (lf 614427)) (node (lf 3219847) (lf 9076870042139403075640) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 810742494416699408) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 1144024268729729078) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 774708756574732316) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 1008905283046899740) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1044920335097200652) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298226494919463764140) (lf 1153003977508569102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 900814494748737576) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 140747891458070) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 860217) (lf 9076545771971115532324) (lf 860217) (lf 860217))) (node (node (lf 1269787) (lf 15034138819) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 1008906383766503470) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 1130534361507938372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 1153052360450097232) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 819754091852234768) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 1144031965982212160) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 6789068426640514777096) (lf 7852564517) (lf 7852564517)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1144019866924613648) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 1144052858179534972) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 783715955963707422) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 7084306415907579953182) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 882790748645785614) (lf 1925323) (lf 1925323)) (node (lf 893009) (lf 1153052356020912142) (lf 893009) (lf 893009))) (node (node (lf 12013723795) (lf 123157383241780) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 117661167321128) (lf 134702322573477) (lf 134702322573477)) (node (lf 14161584277) (lf 828753601303609382) (lf 14161584277) (lf 14161584277)) (node (lf 9445872513899808129212) (lf 9076734923155465437220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 109961631989776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992488) (lf 9372080992216517935150) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321375) (lf 140754334302278) (lf 15101321375) (lf 15101321375)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 98966985670672) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 6198817663272125448220) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 1130512367248523272) (lf 1663171) (lf 1663171)) (node (lf 128108541542600) (lf 6125057699778824273932) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 80999653353768227677749252) (lf 1144003926154002462) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 900818892124225566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 738675560972320788) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547829) (lf 1153030366190682132) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 109964250579008) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 900819992575393836) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304359002305) (lf 8707746009480191049784) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123158188507292) (lf 1134993975837704208) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056383) (lf 123159665082420) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 140753058881640) (lf 827427) (lf 827427)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 14362894352) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 6641602571436743295004) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 179227241013314) (lf 698140415009931276) (lf 179227241013314) (lf 179227241013314)) (node (lf 7315497005) (lf 8781478918390379118604) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 4362444817) (lf 123158725378078) (lf 4362444817) (lf 4362444817)) (node (lf 14966988999) (lf 140754333892628) (lf 14966988999) (lf 14966988999)) (node (lf 1112522164304265398) (lf 7674674279463350894614) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 138551888207996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 9298077842039919706156) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 1130538758749208632) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 1153056756886061112) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 918828887084204048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 1135030263614505014) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 5239505895649074839560) (lf 1990851) (lf 1990851)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 900825489059872796) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 1071941932861472780) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 7305649321597894688782) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 864786796906020910) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 6641611585233067819048) (lf 16308920467) (lf 16308920467)) (node (lf 1071978770662473870) (lf 828752501791981604) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2072827) (lf 8560118002699601379364) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 139652339056707) (lf 1302683) (lf 1302683)) (node (lf 4362543159) (lf 1008911881324724270) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 1130538759554515012) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 1153052362060709992) (lf 3375385) (lf 3375385))) (node (node (lf 88859811084653856798556166) (lf 117659824193552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 123158994157644) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 7674521149379438624776) (lf 15638241477) (lf 15638241477)) (lf 3162467))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 109963377033232) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228243487) (lf 139652339662974) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061023700435124228) (lf 109964250284060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 117661167222812) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 1130538755796418572) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911023) (lf 9002749776382260445198) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 918841538044854318) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 7084360464600666636328) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 936838892849070116) (lf 15101206733) (lf 15101206733)) (node (lf 14020088513050675347548) (lf 9076680879959936892964) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164980977407000588) (lf 139653010145347) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543157) (lf 1135017068938100782) (lf 4362543157) (lf 4362543157)) (node (lf 1810637) (lf 1044943975603830854) (lf 1810637) (lf 1810637)) (node (lf 3473693) (lf 1153056760375722092) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 89620666875920) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 139651399532560) (lf 3825541159) (lf 3825541159)) (node (lf 17248559295) (lf 698136016694919176) (lf 17248559295) (lf 17248559295)) (node (lf 16040911047) (lf 1153056753664835592) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 864780749256523806) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 7084324430306089467934) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 1044920335231418382) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329107) (lf 1144013269854871604) (lf 1946329107) (lf 1946329107)) (node (lf 134702591025317) (lf 123159664984104) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443285653) (lf 1130512369261789222) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544365527102) (lf 9076843009546522525732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579351) (lf 1144000075715018768) (lf 14966579351) (lf 14966579351)) (node (lf 499763) (lf 900825490670485556) (lf 499763) (lf 499763)) (node (lf 1826975) (lf 1130534362313244752) (lf 1826975) (lf 1826975)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 105557613084688) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 900806797361922076) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 1071941932593037320) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108407095464) (lf 8560027917512914272268) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112711552835723) (lf 878297596123529256) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362461229) (lf 900819991635869726) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 882790749048438804) (lf 121509793800333) (lf 121509793800333)) (node (lf 13798732086116386390070) (lf 1153055654958497812) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171532435) (lf 1135012670153392192) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 7527136367765052981292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 1130512370469748792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1157564759124213952) (lf 9076734934150581715000) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 352291) (lf 109962437394448) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 7527136373262611120182) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 138546787147792) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 1008900885000323100) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 828747552983023628) (lf 15503794375) (lf 15503794375)) (node (lf 139104127590573) (lf 1153051256375050252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961376916589078724614) (lf 918828892922937388) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 335889) (lf 9298077834343338311710) (lf 335889) (lf 335889)) (node (lf 13624729743) (lf 882790749182656534) (lf 13624729743) (lf 13624729743)) (node (lf 7986913337) (lf 1153056754604359702) (lf 7986913337) (lf 7986913337))) (node (node (lf 188425) (lf 117661435715660) (lf 188425) (lf 188425)) (node (lf 9076653869361651925158) (lf 1144037462198173740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 9076861042636729712710) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 864786790262095888) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559197) (lf 1135017070146060352) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 5460875831733246869512) (lf 7852597349) (lf 7852597349)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1135007169977434128) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 123159665279052) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 7305739390291907379208) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 123158389817372) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739076749) (lf 1008918477186629660) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 698140415144149006) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976913) (lf 7231952417295469838350) (lf 7449976913) (lf 7449976913))) (node (node (lf 5435957261) (lf 123158389964846) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 7084369471799921393704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 1062939682415673380) (lf 1761491) (lf 1761491)) (node (lf 114852565098911132447113276) (lf 9002902910864219226148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312397) (lf 1144052856904466556) (lf 10537312397) (lf 10537312397)) (node (lf 4362543145) (lf 9298077843139431333934) (lf 4362543145) (lf 4362543145)) (node (lf 14832738461) (lf 1071965573368102982) (lf 14832738461) (lf 14832738461)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 107213658325008) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 1144026463994478608) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 738675560167014408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 1152999579327774732) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 918821190502998046) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971431) (lf 1008900885134540830) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 1130534357884059662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389566517) (lf 1153012774004375572) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312403) (lf 123157516673078) (lf 10537312403) (lf 10537312403)) (node (lf 6936804533563976614036) (lf 1144037461929738280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154513055892) (lf 1130531060959739942) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304358953151) (lf 8560118003799113007142) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12953313437) (lf 810734797835190288) (lf 12953313437) (lf 12953313437)) (node (lf 1548467) (lf 117661167419444) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 1130533264412213352) (lf 15101305041) (lf 15101305041)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 13422321680) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 7084306414808068325404) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713432342661) (lf 1107970729612066824) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726059) (lf 9076536751577721241612) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 109964250382376) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154452497) (lf 900825489194090526) (lf 3154452497) (lf 3154452497)) (node (lf 8117504253868195217548) (lf 1044920335634071572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140204310323415) (lf 7305649325995941199894) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 112163608428611) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 918844286689706028) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007709) (lf 1130531062167699512) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 9076843020541638803512) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 1134999473395925008) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 117661167435830) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1099009161364930670) (lf 1925351) (lf 1925351)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 711654507528044572) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 1008901984511967260) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 891797947766325260) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 1153002877996924942) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911371) (lf 123156846370860) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 1144037461258649630) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 1130531059885998102) (lf 16040648847) (lf 16040648847)) (node (lf 958569) (lf 7674593222366639472676) (lf 958569) (lf 958569))) (node (node (lf 466965) (lf 1135019267223158860) (lf 466965) (lf 466965)) (node (lf 9076653868811560468630) (lf 1008905284254859310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1130531062973005892) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 8781713142954398154832) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 123156979630096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091061) (lf 9298077853035035983936) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 5534689829625983565832) (lf 7315693637) (lf 7315693637)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 117660629598224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292319) (lf 9372081008709192351820) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 8781478916191355863048) (lf 7986798663) (lf 7986798663))) (node (node (lf 109962438189188) (lf 756694358199435294) (lf 109962438189188) (lf 109962438189188)) (node (lf 1062952877763674252) (lf 1144037461124431900) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679563) (lf 828740400520060942) (lf 1679563) (lf 1679563)) (node (lf 909393) (lf 9076680867865308987406) (lf 909393) (lf 909393))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 963875884648366120) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1130537657895387172) (lf 14430134419) (lf 14430134419)) (node (lf 141304224653501) (lf 8707800041680603316260) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 783712100156669968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974313) (lf 1144031964774252590) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 1107994370387132486) (lf 15101321431) (lf 15101321431)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 95668450738192) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 138553498501136) (lf 7046766629) (lf 7046766629)) (node (lf 680003) (lf 1130504670667014152) (lf 680003) (lf 680003)) (node (lf 860201) (lf 8707529812508821061644) (lf 860201) (lf 860201))) (node (node (lf 42334217707533) (lf 1134996726899245086) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 963865988372480030) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 140754333843470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549861) (lf 8781478922788425629716) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990677) (lf 1144014371850010678) (lf 12147990677) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1130534359494672422) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099197104318) (lf 9076861025044543668262) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12886196380) (lf 918821190502694928) (lf 12886196380) (lf 12886196380)) (node (lf 1564851) (lf 1008918478797242420) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (lf 3506485))) (node (node (node (lf 1105927) (lf 112163272884240) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 1008898685977034780) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758931077) (lf 698136016963354636) (lf 13758931077) (lf 13758931077)) (node (lf 8389501035) (lf 7674674273965792755724) (lf 8389501035) (lf 8389501035))) (node (node (lf 918828892453707914) (lf 123158389915688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 385041) (lf 9298023791147809767454) (lf 385041) (lf 385041)) (node (lf 14027415751) (lf 1071941933398343700) (lf 14027415751) (lf 14027415751)) (node (lf 1144050111280365782) (lf 1153011674626949142) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963870386419851410) (lf 15034023971) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802102669463) (lf 1144024268058640428) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1130534360702631992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227907) (lf 1153052358839484472) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608610) (lf 819749693805658128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 1008918478931460150) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 140754334629998) (lf 1990891) (lf 1990891)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 878296495806578716) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 900819991501651996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1130531059214909452) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413527748780) (lf 6125057700878335901710) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671480967) (lf 1144008874291871788) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 7527046293573482151976) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 140754333909014) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1693418338862825528) (lf 1153012775078117412) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 237595) (lf 138552827732092) (lf 237595) (lf 237595)) (node (lf 3825655861) (lf 900825490267832366) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1098986071620747332) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 8781713156148537688168) (lf 3211535) (lf 3211535))) (node (node (lf 30239724216359) (lf 864790088797028368) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 1135030264285593664) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 7674512142180183867400) (lf 6778560549) (lf 6778560549)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 112163608428560) (lf 2751782949) (lf 2751782949)) (node (lf 17114325151) (lf 1144052858850623612) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 9002947931467330224136) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 783713201077731358) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 900812295054360606) (lf 3154468903) (lf 3154468903)) (node (lf 1663115) (lf 891797947900542990) (lf 1663115) (lf 1663115)) (node (lf 860241) (lf 6789077440436839301140) (lf 860241) (lf 860241))) (node (node (lf 14161207443) (lf 123157382455348) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 123158725460008) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443400341) (lf 1130504672680280102) (lf 16443400341) (lf 16443400341)) (node (lf 9335178535360133824700) (lf 1153035864822644772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 918820090991050768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565532897460) (lf 7084369478396991160372) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 1044949473161969744) (lf 1827031) (lf 1827031)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 98960543219728) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 6346391615862070296604) (lf 3825541129) (lf 3825541129)) (node (lf 1728707) (lf 936833943771676680) (lf 1728707) (lf 1728707)) (node (lf 128108541542568) (lf 6789140486433576091660) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000833945388945089052676) (lf 774711505823563816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 7527082316872943042590) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 1130493676355878932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135041812513980596) (lf 9002947938064399990804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080563219) (lf 918839882200670272) (lf 2080563219) (lf 2080563219)) (node (lf 65424767508519) (lf 7527091331768779194412) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 140754334040102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358772929) (lf 7674737348549831868472) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15033958558) (lf 1144001175226662928) (lf 15033958558) (lf 15033958558)) (node (lf 1466539) (lf 1144031965176905780) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 140754334580840) (lf 843843) (lf 843843)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 15033720848) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 179225160597510) (lf 738675560435449868) (lf 179225160597510) (lf 179225160597510)) (node (lf 68726792233005) (lf 9076626823570268815372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204107) (lf 878297596391964716) (lf 17043571204107) (lf 17043571204107)) (node (lf 532525) (lf 1135017067864358942) (lf 532525) (lf 532525)) (node (lf 16040730823) (lf 738675561106538518) (lf 16040730823) (lf 16040730823)) (node (lf 1144050110474928310) (lf 1153022669743390742) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1543675913) (lf 138551887888451) (lf 1543675913) (lf 1543675913)) (node (lf 105015642742935) (lf 9371864818334892130348) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 140749836845083) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 9076734940747651481668) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 117659287257104) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107757) (lf 1144037462869262390) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 7527136358968959959068) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 1130534357749841932) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 7674584203072756809742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9346855575561) (lf 864786790463569966) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 6715398561528040243240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1130504672546062372) (lf 1712209) (lf 1712209)) (node (lf 2089211) (lf 9076626836764408348708) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 138553498820732) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 9298023799943902789678) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 140750642962500) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 9076897090125446414440) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120682653817520134) (lf 123157382332432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523358271) (lf 1135019269706186828) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 1153003977105915912) (lf 15638241445) (lf 15638241445)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p34646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c87850f99e1243d487781711df60d5c30d81c500be10cc0b68eab08c640043f281a30ff239fc3d290f7854607f287acf090c36071402f8f1d21d61f943ef87f910121e943b281ff010e0cec1a0816d00663b447558f03022e40040ac81a70a3a14fa879c7e521be07f2878d03121df059c76850ed82e23bea875c433218943a62878548a1cf05b475550e5831e0702871cfe70fc1438636d86dd0c4a12da86fc7f90f49437614187d4800f07140ff90c903fa0cec78e829d0c4a1cac84380058bae1a2a000c07b1dde01f4784861b00ea39fc0008005000e0a8c0fe90db8f4e430e3e387e708c514ee0178eab00663c0c863802b1a12341c0c7851d0a46112c06980a30aea14ec86150d9854a07f286bc4310be6112286ac76b21a71f1c3f3846088bf10cc22f45478db219fc2f145458a8a158c2a350d18a1e150a867c6a10c0e178a866c431101600cc3eb8448a19701240c79082a1930d0485850c7806200b472250c58c2e118a861c1a7213143063fc876886db01bc049436b86d60edc1b650bf8bf6190a85ec0610136002a858c1c5216142ee0e282a303fa039485cc7a3216f20043bc50b5802200340a950b3801a0552858c61100ce07fa19cc1e502720cd619c83af066942be2cf84650a7d3f9603f8fe49fe710747f950ad8902056e2fe863c82af056c00c81568cef125c27a4673822e04ea2e3c6770b8e19ca855c50b0b021352854c8150f5b1ffc3d650a78c1607ca852c51d0ae9428e04f80d0a1431a8435f509f8d42181c35f509d882a0d9284dc5df0051426608b8154a12f17142e3868aa0af02dc54742839012415a0ecc1c3006e0a0c0ec50958d42421a849c1370665424604f80fc8e8f027c06a46df8dfe1bf43a346db8db6174436f508f839a086e316821aa11b103c7fb47c5904a0eac3e987c4a1170d1c844c8210f7b201c3de50878c4a1cac36c45198a32162c097852ca10b1b6436b83630a81420e04f80d2a10306040bd80d2a0ff073c1378028a0fb1cac345507b80be418a83cc33f03fd41de00d85e2a0eb186c230c43308c141ce37786f51eb141c617983caa0df0ecc1e28290a0db073431485e2a0d71f443b250698b3213d2833c24d0c5201c410b4797810e1e5c832c80b0ecd1ebe40087aea0c710cc2309061810e1f7c82fc8090ec941763718daaa0b709b415c4cd99ab60c1466c50598bc61c043528574a0af10cc3ef8462a0ab187431f505387060e445e2505183863f8c0ee480587a6108a3afc75f1009111e218844688bb10cc22e504f90121f7a826c5610ae6133a825c1c303b11c2637c8708a09301bc04747078df21c1a823c6f907b61c22822c4310bd2111a052c26d014a03f2821c6bb0e35036e2d4841f0e6d035e06b800f01b541062c3844b099d40fe37f85a10da61cd281ec179080605040ce471d8d6e1ac42f1465f87be197c386454d8dfe104c2cd873f0e6a18941f485830e3a192c81b44b78b3640f2258c4b10a9a12da81ec6ff0e7e40ee2098736a073163438e50378dfa1c6c38e86a10c02178a04bc1cb008a1824193825303e1025604b800d01291d5603780948ea7002c3aa87528eff201c3bf5035883a1ce2819c5ff04961902818c1cd06a6093c10c502f8bd60762290c51b0a4215d2156c0a5055a03f2816c5fb0c7d40ae0df8585036d40a617d83caa04f068c07e801f02a9409608b81588e731bfc39c50238872072c0298028a043143c2ba501f8b0e15d226ec26d0521135e26b84dd0a6a15d2657ccaf195a15d280ec60b00a611623edc7f90fb5406e0d18153003e03f280cc80b0f2d405e35086dc8f3b04641e5475d8eba1e72055c18101554056313862f0575404e2c084970a0e133a808c1e10051402e270900aa01f15f45b2500d8cf20afa805c4df057d402637f821b0c5218b439c50078c5a0862802c1cd0435400e08e8152a003045c0a94fff84da3ff634480fb057d3fee09a812f00513fe607d8ff784da0afa7fac5870a553fce37f85a50d121cda7f8c1cd0c5e086a7f7c5810a16133a7f6c7d90ee320043b84feb8b060fbc7f4c6fd0e393f9e40587d69fcb18bc10c4fe38fb61fe43cd4fe18b1a134a7efc3e51f7d3f763da88070f091cce37f87329fb70ba416a89e89fb31abc1ed870a9faf192c3374fd58f6a201c409481b903620743d84fd384da0aea7e8c26d0cd2078c14946478b8a1b6228fc51f0ae9191632285c50c8d3f3e3b088169f9b02b432a8fbe9f97189436c4fc98272115c2994fab87ba3eaa7e3cf8f10193eee1ec8fba9f8b0dbc7e1c3bf05853f060e781d107953efe13682969f7b1bf41f9866b0e3d3e7637c8f9c9f771be42be86af0e153ee67cf84229f6f1f2c3c1c8110f051ea61f5826d03be3ed426282928ea31d443d4826a9f6b077c7d9c3eb05211ece40887b29f6310f421f8574909b214442680289f5f0c547d24fad824a1ab42964fab8afa196c3864fa985e63e927d3c3d507a62a2a7d2c26d07d60f2a7d1c1770afa06227d0c2df05d2276a7cfc80f0f953e762be870a8ffb1e543e8c8090f3d1d8e3b187d08b871d443fe85c29f37107420787449f33045c0144f978a1e14b27cac1e504c1203e408880e9f271f243c6c81d0f193e4641187938ff61e4a7c7c81d10353e3605682968f130fac14947618ec21e227c5c653078a15d27c4c49d09e5) (ReplayFast.packedGroup 6 0x54a7d4c21d01190ad620a8fa88433093403881cd20ce18a415782b5043145b6038824d2211001e000860f04561a5478c916d000d1e9e3e387a6a2ef1cac36d5175883606fa10cc21922e70d2c1e551598002421c8ac5171892e1342812c625204945be3258f88a2db00048b5c60f21a5401e0e68363200d45a624b84f2a21307348844449886217a42245105893a19b2852c523214943ee21885e9220907fe0e281fea1e7071487682ab21e5439e30790d4a04b1cac36b4e4581fe021a10dc07b039a0d8c10d4e038c1e11823efc003010d118e701902508c63c2400081671da214f48b344638002090c219860f00be118c3ef880902e2059c0b687651df63b4475581170dde3c6c19490fb0216391402490db831e04ea812c0011c06439c86d81671da201f40b68eab204a0d5c8b3c6e91e393f960e68fe4a2cb03cc01450e78002380c319849121b6439c12f800104862c728b1c57f0b69439e87381671da201ec1a99024a1b3071486c51619e3a00043718f1b1e3e0ca421683a49fcb0d4c7f2515f8c2243da8aec00109de45628adc10b010d44263169108a0bf19342ba4775a0be1dd28acc6951e31455e344903489db13b42ba51558c4218f28a7c43b00fa14f423951178b0e14b2885c18321df10840db44fb892e15d227bc4f70aca13ea86fc19902a93c5640487749e07010c04947d7813203a23dfc1a302a91de615181fd0f4620043bc87d701d2026c3df47d782021efe8978e448f3f16947d844d5903a1efc1d5415b8b0e1352000c15b000201cc701807d21dd110e310910a8003056c78a8f0921be00040388eef00da39fc151805700de3b4430d81c504b210cc006801708c61f843f2880b0ff21f5c3d2820106760d041d08f1d0c3e445c78181631d560ca478d90d70be600e42218e4509464482000c15b1e12453c777861b1c06455403a8e7f00ae08a408290f70f3e20243b28001010d43de0e2822921ed45568778e02a2a716642da51518d421b5a8a7ce0300f643ba86fd0df21b5453610e8094a1bf3bec03781691da1436e77d81711c053c5e2fc910c8b7316dc230415b9e2a056c7018f170b72056c7018f151e12436c12c808d229a40c486f8eeea29b056c7018f1521b609648a5c08d00863aac0b18ed0a1bf186c03581c5001e00440208e45020239fc0d180fd02a641d414e833b21be1f922dcc15b1c063c5478b85b8a28f07347f251258086023a78bc62108fe3c5c77d8259217e446404980430a5d3c5e310843b08fe11cc78b853d0dda3c7278bc47f229a14ce76881691df514be297855b0a65200e04d91468d8f01ac89245b99e1210cc0ad8e031e2a436c12c914b1da240c4777806b0c3645342428f03011a00ac0208e4508c61f843f287e310161fe440087d710061de486b84491e3616e42f78f170d8e42d40cc81a31cfe026c15180e48d8f0cec1ab8f1d0d8e1c8478f842d0bd9452e12c81632295430e86187e2a29b096404a50c390021de407250bd8c3601ac0e28433217a430c3ad50db9e123bec86d816f22973aac8a4c0430119451e8a190eaa1b73bec10e82511dde186c03584330706436c87e514588c2450e0749141a16e1f8a86fd0df040144fe2fd913d8c3e18fa89dc56b0aca14fa89cd09d082a0efc15c51138fae202c0359112a26f010404651358c3601ac869512f8082023a88bc485222d056e897815aa26715ac29f5131a1a643f2897c105021639fc722817102da059c77d8eab1da201240c781a30ce640041ca81b6a25b10a419083a4a2570e6c0db512986ae0e8a893c321062e0f2a892d0eb222241e2891c49709f141e60e29078a243063c0695115831e06da862c4330682431487e9111a1be1f92887c43b0bf2013423b84c908b1131e26384bf0ae9442e2fe910aa1f3167c2ba50f588621122876c61308c10d860c7804901a5056e78a815b06c243b488a50d3a1a61e9a876c361043a17942dec6230c7d14ee02f84608a73017c87543618b7a16dc29d83610a7214ec31090f8a18f1a8c1e547698b4a1ce22f6c7110e890d86777805d22210d6e1ad8361079514ee89085390a7643d487c8eee8b7716dc83d453b9e1214e42f68f030872017c2f285bb010e059c01590c71da2132429d84588bdb017c01985bb010d14e62de85b71e2e17bc78185ed223214e402e90ed1ddd14e629c87690ff21e94876910f1ddd43b612790ec8bdb17b478451218c46187c87a8eee8bdb017c78b85ed1e3616ec87dc08702e2059c0b6802b218e3bec7688eab031e0ca433945bb8b7616dc861876a82b73c5487d815aa23f17e488ec21d0c7d446e0e68218a233188423b91178bfa190a87dc23f1df643ec88ac2291ddd444e3f09074a22314e43b487f90f4a443e0fe82a505463c642778e7ea0f3186483c510d8c9619c2885c4770c7944261aa8218a20f17e431e50f98bf205c46848efaa1e3186c83d4d09849e18fa0adcf1521f243c4777805d0a721d9c40587d702b611dc6838f0282b71884683815b1e05341e21891048a73188421d8d091a0e021c0b3816d005600cc8638ed11d563c0c23b85fd08b211cc2878523097e14e42ba510580661122881c4650dad43c6310817121e23bea880c2750795419683287d6a1ff071430c834103fd43e687c8f14a1fb071430d81fea063188c81850f982e23bec87c8eef21f7)) (q (ReplayFast.packedGroup 6 0x2fe00080bf1cee01c480d919d1ce239f403491ab012600ac0238041008639ec7148e69094e460c740862302c242fc73c8e8722da17cc744844721c643aa8c1c069230546ae128875a8ef303a43bc8444a3533f9c22351a582c63ab2753c1631d4d46860988122a20700e488150a78d42409273bd0a7234a460473e8e77017e39c404a821d04b24682853d1a5017e000404a821d04b2429c765908502d23ba2853c2592302429a8d3cadb02822f3a8d2d19d1d02468e34f8000a343464c73c519f8676452a8cec001021228828cdc5a7082e06b28ccc2a303f9465e12880948017002c0745195808e17f422c50bb854642ea85cc109217144e630f8642a14f3be47678eed067a04241518a07227227a2765c0651d96429c7645193867a452a8c8c2f50245463e12880710121463630f9150a3170734314911b00520be4091503fa07e3bf41158ee8a31316dc223400ba16e002a8c3c52b0ad6133a8c2c497099d460e01c91030c1e43728b8c60322e143ce8798eff0dd23bf28c0c073201145fe2d481aca2cf126c0554fc59a0634142ba4e4b882a3f1205fc0bf0129185e0328e4b22ce3c6c3118217053a03b43bb90b71fce1f8c23085b70c2e3c1c7279179894e111a8b3c0651c7a3bac8af809b01ce1ddc85b8fe70fc6433e2dc8446817f02fc1289049043a01bc00881590676055480480430082011c00090cf229639dc084915f143e169c33b50cf9cfa390c08190ce817f02fc04a4e4b80ca3fc43f190b7054603b205fc001017e1d6e34f8e80817f392c000806f2092011c020801102aa056402180bf0212169c33b821d00de0cec8a58a1f22be0d8c34f875aa2bf38f42538eea817f00ac7858e431e023aa4081809b094e440c3ec8771017e04ac4fc839705e60cbc77c83e30722284a725c00100de412402091571c963a043498e849c9728840818e470d26392a8aecfe721e9456603182a30c2207f28abc62708e542e603182a303fa42e4076514f8d3e1a5c791514b9fe2444480e5103894e411287ec035094e1112842c0652189254e8428ff08eb710cc7408f271c8e3ab40328617013600d423087e30fce42dc073819902aa044c4a9875aa1ef180c22c50f38dda1bd47934f218d3e1a7479050ed8ac615ac27a50cf9cfa3bb47548e43038a0a8c0318035013603a43bb90b70f4607e40fe833b0b7e05640898752a18b3fc430d82a3210942ee07490b903f9429e7f8861b0546089c842c7e720871e9c0fe503f8482089c778503b8c52085a7ecc5591fb140e634f8f0aa05f166433b50278676055a80dc62f08e5402631084729fb3157427a4fc98c32418a2a3c6250a8d3eae31690849f17018c85d481d80924562408c61321e5202e03a901a901301d48134807839a4022400c7031f15019e21c80668fff01648af47fb80ba43da3fcc439219d1fde03590c48feb070c817465f8df2197a3f9c6fd208515362a684b68fe3161c7e4418982ee06220cdc1790335067e0bc819e8e1f1be438741d78386075a0eec1c303b9076e0e181da831705dc0c5418d82ee06320c2c1770309061e0bb8186888b10c422241a182f206820cec179033908060e2820083f307140fc41fd838a07f20fdc1c503f51c8e37d87228e531bec39447258df61c923f6c6f91f551f4e37c8fd88e171be4385470d8df21c32393c6fb0e4d1e2e3e9878a8f8f1fec3f6475b8f8e1d6a3b5c7c70ed51d663fc87588fcb1fe43f2477b8ff21dea3b9c7f90ee51fae3ff87ea8f6b201c3da47ab90221eaa3abc8110ead1f0640e87c08f7320743dc47c390021fc23b7c80b0edd1d3e404874e8aaf1fdc2ab47c18fe6155a3d5c7f50aad0eae3e183aa8eaf1f041d5426b8f5609aa005c75700151d3e3a7800a8eb31d64005475b8eb6002a819c06521d940c60379136a03b01ac87e50078396429a0ecc5f103b13fc603590749f7b1bf481c4f9d8dfe40ea78fc62320650ab603b82ac824705fc09146ab8e021aaa13bc1cf04ed1cc637f87308e6b1bfc39a47378dfe1cda10bc1cd042d08560e68214832f05ec0cb41f3839607ca0f8c1cb03e107b60e581ec83df072c0f74213839a084a329c7030ca51c6e37e871a8e331bf438c4473887611ca17fc1d105fd06b60be81ac8e3f1bf438f4f1d87c23e7222cc43908b13c6e03d90069e3316948ab4f098c56453a77dc07b20613bbe20c903e81b71bfc06d4ed180fe3fc23aac439203914ce2c68fbc80cf130c22c4007877e0ee41b3400188c6019c0378007011a00043aa853308c618cc0238488800f14cc784800700d63bbc231824d22f23bea3aac5331e12001c0358eef08c6019c8bc8efb049a1d5273fc50f0a7d1de678a87d48a67019c00086f50dd21bbc77d8f1d1e3614f43158357202d0a6e18f83ca80cf019c2994295852a0ec414d406788c6019c12680712295019e7688eef00ce457473f87790002001c34a86e90dde3c6478e8f1b1e3e459c881515d80ce457400351038d421cac8814779800208ac2318067000e01cc30881c50ef1459e000862b22cd45f604d80e8a2f700f42245159831e04ec00f80d0800f001c00091791df61ba43778f1d1e363c7c1ab86a122b13aae325866c800f3b4400381631d5545860cc81be800f3b448b08eef1e12001c78f5161a2f2458477d51798dea00028b0c463049a45b48b05067834a) (ReplayFast.packedGroup 6 0x121c7b8810908be1f8c3f384f7216e1e9c30e8e851e6e0944038845b09ee085c8a4829d0fad3a1603082a30c363c4242ec13f1cca0104036808d1dc6217412c8e699ef21a547c0869f09c63dc271cc61d0c7904fe771813f1d3638e40368e689c9f17dc8258fe321e938e671c8f671c9b11fc23e87ef1ef138e6771813f1d3601b47278e4d08b615144e58e851c723de2742c0ad090a121c7b18f7102b639c62538a289c73090411b8f531c723caa726c10f1ee211f472684871ece3d8c7bc80690072183c224d0dd0891393e10e8ee31d123cdc0b48f5304a609647958f79006e09f43fa87951c5238fc7b3413f9dc6026c0808e71027e06647278e85229208747438f371d13093442e4e879f16186c3088f6708fe3de2742c06100e601c47b38f370c360a8c86184609c9f393c7714e838c4617fc73cd11b042e07c415a81ee827f39c4080809b1dc6018473c8f670a8a05a44dc8f5302c604fc7618e83217a3cdc038824d22913a0e021803700723cac7b18253064a3a0630581f09cf302b423c847f08fa3d8c7bc8f7102b610c401c84a72206214c4db87d5027e1d3a738c10114423b8c2a280731cd3023c0218e4f82c63b0a726c04709060242721c60b03dd390623f80949c7f11f43f74e39812e324e3778f849623167c29f485d82d23d4a401c37106d60cf458847ef8d3e3dc23bcc6f51ea5170601f90f4855f184411881fc8433186c0358113854a254a075c2b70c524012073c2b7207502fe03484608007000c0738001017e03ac73891ab022613dc6498c910432058c8968e688227000c0758e7102d239e2075c00301ce01c407581131df639e48a48f0a8227000c07380eb1e363a243748e8081d7000c05f80e704a209347408e791d0e13da05fc003017e17040004003800204240738113017e121415780eb1d0a01c41288623042e0a7489b877900ca1fbc71c8c5f18c2117c3f087e31fce42dc0748163000638c486b8e4d02d238fc194821908520e923f7c0650136185e30b80e88ef301947418617a282117a075c2af0002039c089825100e244dc3118217053a02fc2428efb1e3601943f78779213206640758617216e00e43f190eb1c9d1de63bc8e3f02de38c23bcc0650ef11fbe0328e4110063c1a076c43d01d90abe0738113017e121423f8f0104a201c489b8e4300720004253809b0c46085c14e84f7055e1ddc786864b10ba3b3c03087ee90bb17e41288071226e11fc72184851e0234146818623042e446c20a800106b20f2c01c84a7088a1f6478987710e2e030413c866e8faf019422f885d0fc643b485b87d723153a1605f811308fe13da3adc28b0c9e1d6a723c40d085d1de604d80390ef11fbe04d8779894e1de23a4c06520660a9c8a1452585e60cba281c62d042d044e00080e70a4a0934038913722da02fc8a4808d0056011c244862f1fca451c10b834d06963c6408481130d3e3c848a78d0d1a16391c32582af1e520f2c253842b0e2e1d2480985030cda1fbc2f291a89d073b34720806122f939ee13a85e29cef158c2b584f88a4b0004879869f1dfa1bcc7928f29214e453a28fc497093e4482076c5250a3d03ae076800901d538f62b4857309e91f0e2e7866c8edf169c0d6475b814209da073c0e7000239dc34f869d0d2e3a04741901b1d09170623f875a81cf000475481090ede019473b80bf01ce3b2422f87e30f8617042428e3d226e005c0208ea29c7b04248af85028b831dbc754845b1de23bdc37486ef1dea39ec77940e780de40c407384851de23ba43748ef51dee10b489440e79c7a0194775915f0072039c22285c121b93aa63b7806500023fc43f387a70c360a8c100833b02121f8c85b8ea901da39dc0a08ecb074610b476b4eed827e1d4a754d02701d91dbe05f80010ede3bb423f869f1de11dde2f7809b00720a040608fed088d1dbe00080bf1cee1ddc81c84851e021dbc7218041206244dc767801700323be40b18ea9031e448409d8587065243b4294476f85460424031876e8eef11fc0398479226e1dda782c611045642ea3bbc1090d3e0a8c0318f051c8e1dbe04d8039094e03a43bb8fe70ede111c06085b705b642ea813c199204e080280dc61d1d1717e431f4e878dd61bc47448e87214e3a2a751c50302c6128c8908ea2a02f01cc0464ee99de21bd47744f27892e133277ccecf02d23be2791c41907953c46076814104013c3e037808c9d5b3f648a94ea78306070273ec3290a51039e21881030136039a089cea71d99039e25380e70faa1112073cf150e9e039c08990de9cef02fc10e8ead08fe18e412c8e771dd21bcc3768ef31dea39ec77b4e779cee39e473e86f30dda3a1c74486a1233e1b7273bd0851df21bcc3768f0f1e2239da785c16f1cd13ab605f808901160874000825d23463a0477890851e1611e478290e31d5a185430c8f231e4e1394275901b1a1634341cc8351035a40ac0df85750b6a3b4e35290249d5b3b4c10e8ef1210a3c2c21d82a30212018c8cc90b921761e840cc80990006026c7f390d71c8e3c947568f270c56405c1cc81b7031e4692756ced31de21b041a08a0b10b227b40b18029082a3ab408c836ea1c7438c08490b90332055484c811f146245de2bf852aa1c7185430c8f231e4e0d5c80dd1771e513c467898e7ba14e13da73bc063218a3c42714d04f1fe1))) (q (q (ReplayFast.packedGroup 6 0x3b247718c930f2a0b848254ee39d92271a3f1c03d02261f8c766c4ef1ecd3a8e2ff863e8fc71f8c7bc85ff20aa00f274dc33b2261324e01e811301ce3a8a3f1c13f1c46324c7a9816b1d86457c3f14c93807a044c0738f370c3604fc711805d1d92324c7748ee31d3640740fe833b053a202a74dc03d0226039c89a8f3699270e942168f8689d700f4271811281cf01dc0734113827e388c7f68f371dd6044c11184eb009e3caa089c13f1c463a6c02c81131ec600cc64980870eca1f447f68f37233204fc7118e9b00b2044c7b180331926021c3b38fe70b6e43d2714c46502b1324e74d813f020a388a291c1430ea5044e7758051022613ae7758fed1e6e04fc7118223045a08c47958f5320723de2089c13f1c463a6c08281130a4639947758051027e388c74d8059010e059c0b880311dc63d4c7148f2a822713ac0898f7889d71d9482785231cca3bac0288fed1e6e00f46e58dc90bfa3fc47b38ecf097e13ac85245239dd6148c7bc85271925148e74d813f1c4603fc0168eeb00a23fb479b85231ece186c83d82231d9a3caa291c5fd1dd6014476784971dd617f402885231d9e00f405684df09a146c601790f4a35f012c0f74eeb9dd63b0a8d6d113088d46a6082914322b1469608287fb228746943d24feda2863de47f68f531df646a28d5c04f207146a6771813f02ce388a8d2d0c1010d46762fd824f20a9462e35182fe9cf3182c0298e78a307085c15a911aa2f701ec1a9911aa2bf013c304832d03e1450e09f8e231d36016412181050226450c7b1512d8bd244b2853c105214d044e09f8e230dde3e142938112a29b17ac7435143806617a48a0c087225b45743b351298eae1f2c2115121805a41ea879c2770795391601680591c89438e1238fe4a1bf128c22347798092063c33983010ef243d286cc105010d3e0609f81111c453c9623a80669c53063c08b881d864a04ea3f1c6f11f09044e0b68ec2807b00f47bc86951f0102662fb90f4807b04fc7118f2502223dc40858e65217a3d8c019809909c23d9c764811300963cac2fb90f500963cac3ea87dd1c521d7401e8f36822704fc7118f2502223dc40858e65013213847b38f810c26017c76487e302263cda3f1c13f1c4642f47b184e11ece017c6e58dc900ee3a0c795803d05070a0c3ca403d8bee04fc711803303b6412c1808279103a3b0c0af803d0fc63b8a85ec5fd0902019a85cc3e7032d3c967c08f251ece3b2485c82191e6d42e685c8f631f023c947b38613027e388c04c8ec91b96372403b90bd1e56430e018907aa17b014c7414067809a019a85ccf811e4a3d9c309813f1c463b24853c03320f540ee25985578fd6155a792cf81013213847924e8384963a0a276c4e709d940ce30a90d89d53063c85140999f0204fc7118e9b00b20a9c0828fed1ea640ec3e8904f1e2a3e2c79b8623049e03a404c809b1cca40cc7b3807f228e085c1a682bf04da3aa40c7804901a13aa674d8fed1ea604fc7118f8120761f447c58f371df63aa281dcfed1ea640ec09f8e23020a01647648765010d40ee09f8e23005600c40178f2b1d8640e612a85ff204f0c940f84fed827e05c47114f8b8c2a1fea788c3071e213ca62fd863c9e4b1a5c7b84f2189463c4e2fb84469def185401680ff1ded3c462fa81da9e1b17dc8bc4f0b8c2600b4086907a893312643294f0785e60da2780ce290ec93be614e80fc9def0aac76bc08720d607f2764ced71d913bd62ff86429daf3b5c7bc813f1c4608a411f82351e6e3d4c7958efb009e3aa67548ee29de73f9c2224ef18fca1182775c13f02da388a766c21d027e388c6e58dc90bfe07c47748ee31d9a01ec7414ee9827e388c0b2815f1ea60c947614ed7827e090c7114ecf88ee1162765c62f042d3b2609f8e231d9208d47954ec9827e388c7658f531d923b361148f369d9704fc11f8e229d93087409f8e2304863de42ff8efb03e23b8c1928ea982be3b0a26dc4db0fdd3a8e7148f369d0f00dc13e904a807b00f418281da9d0b18240f84e4d87d63efa71fc5ff03dd1fbe28790f88faf00fc2fb90f5060a1de63ee875d03b504fe09f8e851d0e3cac3bc802b008e01047b18e4d1cc91de609f87d71ece3a1c3bc8f791e5601bc71f85f70fdd38fe3bc8f791c7e3caa744c06b0c36436271fc06f1c7e1f8404682511fe23cda71fc06f1fce17043f7cf63090a023a3bccf2b1c7e1fbc3bc4e3f8056011c0208f631cca09f471f47ef8c1e3a140378f0f011e093479b806b1d123d8c24187ee9d1300fc2f58e3f21ea1f543e882cb03f93a1e09f80451d0e3de437a8f5304a63c3a743c045027e095c7874e85843a3a1479580451e1d3a1611b821f04663de479b87e39df63d4a3ebc7d70056011c02280411ec63cac732827d0fc64534726c27d1c9d38fe11b8e4e8fc711fc72782371ef11f5e09f8e4d209104fe09f8e6500821f5c7b380730fc63de423f808e90bb063c0dc47e38fae3d9c039813f1cca010471f808e8faf3b8c42e8e9b027e3994020845b0a8a1f5c3f18f3700e2463c0488e851ef11f8e030861b08c21f9c3d3914d23311f5e7718e9b00c21f5c7bc860f08c21f9c3d387e31e6e08ac8cc47e39dc63a6c03087d71ef2183c23087e11fce01c43f18f7109063d8c8bd8ec322923a1612687788fc71f5c34f8f788faf3b8c22d8e9b00c2) (ReplayFast.packedGroup 6 0x485e90b8c78a4534844912c8df11ea15cc0bf85690302488c0e68029087613f2908d225242231e2913c03707660f1414b857302fe0eec2b0818109a610e401481cd057623d491188df244a48a463c522584fa0a046875223a4460a9c1518d34a44715cc2b485610ade32541528cae91eb06040be80fc806f0ecc1e282970ae605fc1dd8561030200dc47a92230572489491381cb204600a4269843b245a318c62b908518dd48b6140922d11bd489e1dd83b3078a0a5c01b9223057223d42b9817f0ac206049148281244e237c014843909a648b647384ab245734841518c9ca453318c62b8c5f054609fc46f522787760ecc1e28297006e488c15c88f50502237c16b8830a44b00dc912828105a2237a90fc17f0302487a912c21d244d488e47a83b3078a0a5c01b85730ac2138c2689223043a4894913cc63043e08ac62f8e3f18e948960bf81810502239c90d84a9204634a410f8000a44713bc271817f0302488c14088e7243612a48118d291b06000430d806b05060762911c4e324431a74639521f83de072c2e5802891d30ff421148e782fe060447388e90051486e90d84a9094a31aa90dcc73095635a2909d213043e08d4618521399f208a46174ef99df208dc1158cf89df3342c10f8d2c91eb0ecc1e2829702fe060447a802918f2072c687827d02f621d477c88e7016a20c277ccc790396343c13e85730ac213442718831020232aa778cef109be362a778c61b00d63bc247ac3b3078a0a5c01b8d3118f215cc2b084390876134c6b88d8b0072186c03588f51a1e09f42fb821f11d2412c25387951b461f44778d19909c632aa47acd310876362c30d84391ae200e42e581ef043a23d46d68257188a042c83d48f5843a34c421d8d8b00d6186c778806b0c3606040be87a522b207f477c8caa806f15cc0bf85610302073401484390876172c269803718f235c46c5803911ea343c0f7821d0492092c6228dad02164676307907a91eb05ec13e921a806f15842b9843909a6485413f88e9006e484c2b085730872134c13f88e9006e172c1d9865911ea1c7c8ce905518ce09440b88c22806f17c42e5843b087200dc2558d650d3635b482a821d04a230e490ec05f1ef148562e5817b242a0a0490dc8e9243321dc90bc0b51069485662f81ef0496484e34d8c7491bf05fc0c088df11ba00a2908c27f18bd1fce2c483ef0fe539e6317807f1cf107b619381eca41f02ec0c5520d8c061804294520b8e0619463288574a413051c0a68028a40f143c29552058d661ae42f152038196065a900c56b0aca150a8ffc3dd0166062a8fec411083e1d2a8e9c3f50e350b062c891d2857b0b041dc82bca3f7080c1b54ba1870e0df45d051f9840647de00382baa3eb17fc0f951f38d862f128f1c58323c5048e28b8122a3e30fa47f451ef80ee084a8f6c67b23d7102c2ca8726a3d316847ce51e7893e02aa8f2c60503dd430e09290c2a3c71d047f440058ba200128f0c5790e19477e19486be8f8b1bec36182ef0f8a1c928eec6ff0fdd42263538ee28e53422439441a18e523e440d0500d81ba40328edc5a51f3947663ab87bb06853f567ea830ea3af19ec39151d584060aea8e9c3f51fd1197e2bc865e84f70ea413d830ea3a3081401451cf8c0244328e6c6550e3d472e106909ca3930ffc3924f638afa3d8a8dfc58307e6166c39d84191fd21cd439b8661237d471e0ef832ea38b19ec39351c38b2a3b22256c7c709593d4e1ed8f530e1547063de8790842b18a410a51bf8c4a40da8dec2f92377144c09151b9901e1c2a8dbc291236b18140f851b387c215f432a870ca35b077c89a91818e220a4a89ac1df066144c62878540a1871ab419950638d862f3a81cc125066940b603b80289c4717247114fed8812102c55a4f9988161c947c2cf91033d3dc609581889ecf173c31e4f6385de0f6c35787d302563d4e7ea83109e6f0efc1494f2b87720a4a788c55109653b36092852a9d93101436187248aaf155c25647c78f8e205a761c29104e219b2734c52d0a52014487b4e658c021afc711c5d70cd9372e09e86c106d113c610182b889d717fc0f641db8bee3a1a0cac2331d0d04fe23f9180823717ec82a411380ea3e6201ec113007a04fc7118dcb1b9213c4274811b006600bc7b190a51d85046e08d803d022604fc71184e31ee23b347648fec823700f408984ef1ece04fc71184e909e23b3473484eb1d92372c6e487670eca3f9c80c904f1fe2118479b85b7039a01dc125824f1e563d4c74380311e22412c0ed8e651f0a09e4182809f1d8601242938f63088e128c06c81951f6215d408d80289fdb04440434f8780ea045c8114f818c3607f27bcce8702161e5a775c5b703f93b3601e8113027e3b347114e699cd2044a766c05f1d993b8e08c82fe992701dc07547e38062042c3cb914c89d7044c01e84ef1ece00f408980e71e6e186c09f8e230fc63cac0188ec91dc613ac7bc907b027e388c3f18f2b00623b24649879505c21fd2275c03d09d604fc71187e31e5600c430e84811ec6324c3ea90d7205a3e12774c61b21853b8e7b3803d0226039c79b861b027e388c3f18f2b006201747648f711f02418a275cee31ef213ac7b8803d0c3a044c0738f370c3604fc71187e31e5600c476486410bca17f47b1907b0a0246b2771c7e31e5617ac09f8e230062)) (q (ReplayFast.packedGroup 6 0x14ee00484410dea1bbc37490fb048614ea87dc5610ade30d46258c53189e18d630086a10e22477c295453b8dd21bbc019912d21f61f543e8904f0d2a18d434f9243247a14ec91f8d92a4870174920c1fd05ae021a91fc5690ade363c6cb8d9b1a4a1cac3508faaa25b00cc896523da47a31cc6d28e4509de328a91ec4df09c231f47228caca477192c8364e7d82fe05ec2b0856f1cfa04ea91cc603246948de0f48290a13705fc0c085dd213548d62608458837b14240de52338a1206e2917c5050c8148962b985690c3a188427952218b9e19d290dc0871de61d9a43bc8770f3541469179051088d21ee08784a713b912ae4ed8a61016a2d3a01bc56909e9002600480370956311443d8126a42b1a546e044ab801200dc43d8d71005631e42558d0f009e17c2895c16b1aa112ae085823503b61e6c86084ab1b16017c04344ab846a076c3cd87db2182391478684ab1955330e04d82a701d121ee02380510eef31142f8c16d19a512ae2708da2801300dc2f7800883bb011c021852a801300dc43d8009198648540ee84ab1872337c34d8c4083bb002443d803707660f1414b8cc3242a1ddc140802b2256489461c8051185207743cc87710be2486604d8101018144ae2b985610882134c5a74777806e21ec0048cc3242a138c61381010eee44aa90ac28107660f1414b84a98ae61584254512b88a630e2254c4d1187e12a489545f189c6309a0eec5f103a60a040ec81dd043a484c11b830b0c52310485f8c4aa257043c4ee4ea382f6298c021804507660f040be812b166e44ac1974cc3984617be0238127808602f62b0856f0a55002643d8009017a31bc26f9220817b002443d8037017a315c34d8c750c3a330c015810500be021c3b38fe7203217bc62f85f1024d17be0bf81812046013c6358c590bde46c2661cc75043a08d47518c5e817b00ac05e869b18ea330c10e822901ce318a661c05f010e41ec3b385b70c36406463180e70496049e908904b18bd02f608884e318e5002643d80370012330c90a80bd0d36138c65340bd80be10cc08582810056026c34d92191ada014c0288d0b199e070c11a81d90f2a1e643a78771024e02f290cc10b0eed485626f869b1b0d330e004810b050221ec01b83b3078a0a5c2b9856109a2330c90c84a92436367c6c18053048600040e1914d0f2a13bc6518059242948762298b4e998715cc2b084d100120a04041803707660f1414b845b19862d3c229848c998712a434d8d9e801321ec01b802b198617c411a9233243a15cc2b084d1046a17c474387990ee21e540e1810b050200ac1d983c5052e002490ac02b02f627744ca88330952486c05880510e9e049c66640098012016406084a9242948ce66182350be23a1c3cd90c110f600dc01584df1ef2391402f84e3193d4866085828107660f1414b85730ac213444ee5215994613bc6c14cdf8c3a42b2661c87b050200dc1d983c5052e15cc0bf85610302337c90c92152046013c0f2825509a6330c2558d4102d6331a661cb37245e0e34661522f82f604ac5315215805633e402e821d02160a0491792150c3a42b468085ef088e41968328086a45f187425584a91a0242b4000521999be042c140808307660f1414b92192426270290cc87b0bfe415266fc17119be092c1278cfc99bf21ec30e8ea319bd1dde255877699bf33f477d816719bd48561d983c5052e15cc2b084d12432000259fc3c10ade4424917487b806e004c00a83b3078a0a5c2b98569077615841e0856f100221ec15d8b3f043a485411a8243047e1a446898db11aaa17fc31191090bc648be0f686aaa42b00dc1e283bb10f60aec59f8691188e48bc02182370466335c6d88d551df6058c6794b3f806e2cfc90a8691188e011c6b95231878a0eec6118c3b021e402c61f5215a42a1a44917cc47008a344a90ac5ef005609fc825879b0fb61a4490a8c7ca44b48940298047185d489661c80451a012cfe1e283bb10f60afc01b802b167e48942f886910d3a31f46d284e1243a363a59fc3c5077621ec15d803707660a5c2b9817f0ac2060481184d3030205fc8118691167d48b61a990b4967f31f46b9828109562bdc0f28203048e2cdc59f83791aa948a6664816b1a89489e2708da4a44b1a44689490782fe05f40b5815f19fa337c1a9815290f700dc1d983c5052e241c348887a997b014465e521798b2057c62e487ba42215cc2b08c7d1a26485c9128c47008e134c6b984ab15ee08dc10f887aa44b485c63e810b046a270290bc5f118fa08740ec879b0fb6485c0238051188e05b466b52198952277290bcc7d005635cc90ac4ab088d241e01b83b3078a0a5c2b9817f02f615840c09023008a013c26986911ae631f46238cd709560a04531890703ca04ac59b490795ee08a4121887b9a6a36c4311821690ef1f6c223403787660f1414b817f030200dc90c81cb2046487c014887710f60a04917487b8ac215cc26983c502f60eec63c8dc1242a0aec69882a5120e02ec43d521584961a546d6487787660f1414b9219030205fc0e580290ac215cc81184d302f6239c43b921707660f1414b85610ae606040bf92192046134c0e5802903a600dc1dd92150576489290cc03707660f1414b817f07760604913921111ce48a415d81cd005248b490c922f8d2231f290cc17b243148b6908817b10ee) (q (ReplayFast.packedGroup 6 0xa40f0901a832b00b421d817f030206540e58029009e1e8c02e80870ece1d947f387d1206636946b990fd19ad1e8e0ca818102fe10ec0e58029009e1d460b68cc0832b00b40ca8d291a4233e40ed85c39fc63c320cac02d00ba021c3b3876520321f448198d1303b635ca058c0650c42002423b910680cb015407583c502fe0ecc0c08c751882367c696810b045201946b690230522342c12f827d1381019634b8db100ba08a4085802d094e021c3b387651fce1f4422385b70ff6358202ac0eb00ca02c463a8db11882065402a87511a5a08a402e90330f4642dc2e14751887636c40bf8181039a00a4028804f1ada342c11a81db0f2a3c542e1c5c30c83138465345c3821601646614055832a03ac0588c4118ea042c0328db1078a05fc1d983bb0302138415f8ca7054e015481182911a160bc613e89d280ab03ac0588c41032a0f1403283bb09c20afc1788c75194e36c4667843b02fe060432085c31a5a07340148055048e19260b58d4c8b87026c02c810b0b85190607580b1188206541e280650776138415f82f118ea329c04d8db100b2042c7658d2d0b87185485d42f1843a08a47658d2c832b03ac0588c4118ea042c01680651b620f140bf83bb0302361c3098195057607342e184390052114c17845c39b62361c3098c41021600b424782f089d708fc6a642f182fe06040be884d20f608d411f8d0b1a9a013c667815f037b48b4676419581d602c40328db118ea06040be874901fa329a058c1bd00ca15cc2b480b10c4213f2058c1bd078a01941d980b1052200242fc8195039605fc0c0843b08f600a40f0864083db00b40198c6a837b06041d983c501620a44032817b077605f407e82bb24663c7a058c0b102f605f428381b8832b15cc2b484fc82eb05d416a82cb13b105d64e982df13cd02c60048561016205d42b78528816300242fc86710b9e171c03283c5076605ec1dd817d0e22065405888f50576342421781bc838708d411f8cfc816300242fc86710b9e18fc0ca847b00ca0eec2b480090b8e1c4439b818102fe17e433885d90bb600a42e785d702ea15842b780b10db246347d5854106ae096c02792068163065423d856f0ad214fc032800902ea02c464283c507760afc2e387110386093c91189ec83870ecc0bd83bb02fa10bc0db4195801217e47b3867082eb17e426086710b9e42b2058c065188e308c00485f9078a05fc1dd8181016219bc2e385d90bb6173c0148175032a30c415d861511ea309c04d810100c642ec10e8227242607b461a419580ca00242fc8c230162171c33785cf030205fc2ed85d9005205d42828641030205fc00485f90cde176c2ec80290bae092c02a81390d7d05d661c817509460654127922e832b065412581c2832b30d462585f3007230bc43b819482eb30e462585f3188e0f141dd85610ade30c415d88f5184e018c2758c31185e484c74387fd206502c661c8c470bf20f141dd80b102ea0aec2fc817518620a946298711039615842b782f109d7013c29842f182fe060401488df05c220ea0e1c3b3078213ac90f804f066505d63118d388163311c2fc8c2f1b9e212425186710c9202c488e8c2f1b9e09f40e1817518a5070e2b4856f049e44248bd854315f105d661a87110de6312a058cc2f0bee09f40e18431188e30841e2817502f60eec0be8c310576484c152861503b62a945788a5b0f2a1e6412d80b501621f442e187af06e20bac3a881fb05e20ff41e991289b9f30bc30686230c4230c49098c3b054a01ac0ed87fd03f92126424911d03b521262fb803910ed019600480651b9e21226e9c031005a317a6e7c5f9221a1874282863c967f08d40ed48498012019431a80eb18ea31046b6802d0216212459f8d0b03b617dc3cd90c11ef2391402f8dce967f310459f805f00b2373e6c38d6189de329a59fc605221a128c42486351ada021c3b38fe7088e16dc26f907b1b0d2126325821d045208d411f8d2d1a1635340e686290c0a487c59f80150bc501960758065109231d46b0821d045208fc6968d4d0c5245ec0b38cec9ac3042c26f8d611b0d14e602f90610a713586016805f1ab3021c3b2904f08bd212600483b3078a0a4442485690c3a1814325817b077605f431f863d049614143368d590e6a1cec39e81ba9ab30f141dd868b09c60ae2424c61d00ca002432583b3078a0a44302818102fe072c1dd863f04aa092c0f0802909c6321415c868b10761cac16a842f10910196075800907660f141488c231882137c30e860500ca30c469cc24b0c7d019661d861d0c0a18fc30d821d04aa30d43638c4f00ca314a68ac0bb13a532e634a8d8e8c6b180c31a4cb58d3e31ca658c111021631ca642c1050216315a640c5730ad213ca3a4c09b02021d22032c64b0c4a1cac271868b184e0a7404d810100ca451229dc237229903ae00483c502fe0ecc0c0853b01d630e4301902305221a54623864b0dde312c62987110cdd1f8e02886728c6b130488640eb848600240bf81810dea1bbc37486352046321465c8c811ab234543f1869500ba01646e78d3919620d540754c858486321468c87e30d2a017c02c8dd31b2e13bc65a4cb98a4e43ec65c8d60a1f7149c350818102fe408c30183b307821c4435f832f197305fc0be816702da32e46bbc35702a518d62b0856f1a8235dc6bf86351af5) (ReplayFast.packedGroup 6 0x1140be80fd053a16ea075c18102fe072c02280290876408c2b9856901d613cc34f8d6d04ae406a2dec43b18de3594075c10f094e215a058c0eb1b0631cc0ed8ca3020202c20edc3c5077606040be80fd09de0aea075cd2918e601540c0817d00d6186c0758101194603f414e81db0002087c4a945bb9f52254a178c17f030222fc460802881d734a402a818102fa02c407e829d01d6076e0228fa9032b186c035895281d7186c0358c7300aa0f140bf83b303020a44000827d043e20c441a81fd00521e84023901903b635a2058cd2918e601541e2817f07660eec0c082b919460a8c41d88370052011414882f10001019622d8c8080ab01540ca8c3f00ca360c02f85f3196231cc07586490ae615a427984f50bea34a407385bd043a02c40004195801203ac02a80650c9215cc1e2817f076615a40c08195094616ec65885f309e613d478b8291204616f42e184a71aca234669085f5845243c22e1cc6f18c6186c2e145f382fe06046e9902303d9170e83d8229046a08fc6318c5f18ce46ac77d92168b77065425180eb00aa019432480090ae60f140bf83b30ad2060461184a71872408c1488cc2832b0024075805500ca19242fc857302fe15a42b08181032a308c61d85bb185e408c2678c3900723204325866d09ea314c3888c4b0be6111c3ea904f1fe230c42dec24b01cd16ee03280550ae615a427983b3078a074c148800901d6015403286490bf215cc30e8f17208218f20e1c5f91c71065602a8cb1001203ac03286490bf2065463781c3043a08a42de8c628387017c0bf81810386317c81181ed18d6111604387671fce16ec22341c380be00242fc83c50766074c0188291010e1d9c3b28fe7209e3c4c635869718fa3c5c69c8ff118c50656075805500ca19240048573078a0ecc2b0802d0386074c11a8195052211142678d651e2e3c2c6b944459842070c1d983c503a60a44222921d11cd111621c83b3078a074c14880551962002407580650c9217e40bf818108ae00a40e685db0cde170c11a802d1a4a366c02e87111ef217d46c941c39842015407580650c9200242b983c502fe0ecc2b485610ade060422282911f8a234410e92130386073477d91090a9223b45ac8907005232f482648d180be00b465885f91e16021c68987651e2e413c6b04445984200b402a8cb101d60194324857302fe15840c09023099e11146b288d1043a092c692805d243523460c0817f039605ec57c8af714a62344014804f03d233240958b0a95f308a411f8af91a49111602a802d196203ac03286490012017c22287e70ed6021c10e87518ae615a480d84f2888b017c02a818102fe408c610802d196203ac03286490012111411f80870ece3f9c3a8824b1a111d462b980550ac2133c4e4444580be06040bf9023005a3214222875119fa34267f88461231234823a8d1ab00be1f743b5808704521d446428cfd8bf216f2222c05f005a33f41148d1d088a1f643b892191932039c34b8d54888b06040bf9023088a350267ec18102fe408c90d8d40990b092c12a8ff11a39308602a800901d60194324827d18421d948278c851a1215cc2b485610ade3f1467e805f1a8a093c88490eb1a3132166108765209e1d9c13e8279005a015400480eb00ca19242fc823f190a3c2c6848d131e2e35868268d391a8b3fc467c4d39887218740bf8181039a00a4227863c9a1309e42b9817f0ad215840c09023099e330e78b84f2990b09f40bf81811a06408c7798d64984309f413c805501d601943248c2100be017402d8d251a0633a4125921f1df6013c9144c21805a015465882db010d2be66a28efb235633a40af8cc88c9315cc0bf8561030205f463a8c411b3e361c0168cb100be192457c827d1a16072c81184cf091a35b44a88029009e333c7798767010e08a411f815f1a5a06f46a64af998ea31046cf8d87196219242b9817f02f615840c085c31a16072c81184cf091a2a145a789510052013c0f48ccf02562eb22e1c05f005a170a324c05f005a05fc0c084a71ada408c68585c3846a02c62dd8f7880cb03ac03280b11882170c0c0817f08760734014805102da333a2e1c0eb00aa02c46cf8c4118ea06040bf843b00ca0734014802b1ada0654685804f199e170c0af8cec8b8706040bf843b039a00a40158c751b3e0654685804f199e438c32441958b862cfa058c06500aa00241e283b30bf202c4325901b04960a443388443209902c6032845b00aa15cc2b080b1099e06541278fe51d96442457c8cb11842059c6754c2198421a5c6b94c218ad215bc2a18a29094e1a5c63e4af98ad215bc2a185730ac2133c6118c3f187248c473841bb82f605f40dd4195832a015457c81711a912be60ca869702e23552552c17118cd23d662e88df82ca319a426c5951f3102c6004806508ee17e4317863c80cb10ec0bf85610ade060403281cb204600a4027852a80cb002403280b10c9601542fc8573078a0ecc2b0829108861e8e2678670816302c40cac055187e1a5c62340b180ca02c4114823f242634748d58750816301546588065001217e421d8573078a05fc1d9856103020654631805d0162133c0f680870eca1f4481987a318f92126043906b20651ff634b8d68832b01546588065001217e421d8573078a05fc1d98561030202c426781950f47192c33882910396))))) (q (q (q (ReplayFast.packedGroup 6 0x170e1a08b728a771a5434f8c4709c630fa100cc23015e015402b809b040230ec03f8c310a763c14620453b80aa080461d807f00fa0eec06e83c5057230c415185c30ee230b4611800d076618d429d86170eda0a423b8cc2d18620eec1e08c3506ca089c19e8afe8edb46ac0b18c288c2f38fc30b46358b8601541008c3b00fe30c415183bb01ba0f1415c8c23001a0ecc14b8c451c7e0a0430bd21315e1170e02a8201187601fc61882a3077603741e282b9184602bc1d985c3052e311414089d28b87080461d805508d2170c2fc820122aa30ea2e1c21d00aa080461d807f1862308c04d80af00ae310430890ba8a7709e431a421582f605f40dc420188b603742b9856909ea01541008c3100f615a42b7845b0a82308c05783c50766185c14e82a7188e085414b8c450502277a10ac05500f6308c02b83c50766085429d8c4104960a44617827d0b8514ee02b845f0fc2406429d8c2f048e1bd461a42158c52192c345807b185a015c00e83c10ade085422f87e12032058c614901b188214ec617860522be41b436586aa8c2f0154611809b015e015c30b463584fa479461745c38c6a15a42b7845b0a822d442e18f17091d170e25184c1187200e490c876d0ee2413c3ec90ce8403015400685610ade07d4100821d242608ac1138c41186a17fc8d581f1064e14b2100c0550c36308c04d80af00ae42ea057c0af040204040828c22840302bc02a82011846315c03a816718b909360bf817b005e374c40e8c58840302bc02a8057021e042c61f8c2700f201dc03a8c3b186230b430d85c30fce1e9c2de82cf049a08041a08c4e8b8741d461845bda066138c623424d815e30c410e9213045631042ff913c815f0154037806d015e31740808c8e815f0154036856900e605ec0be81b9036e0eec2b983b3015e10bc058c5b309e902be02a856902f605f40dc81b700e200342b0842d0b6a02c4057812782c63302057c055001a05ec0be81b7037215842b4842d0b6a02c4036806f0ade01cc2a083bb078a01c415c80af02c6322a058c17f02f639f409d848307360252057c17f02f605f408082a3156e058c0a08c5916e60e5409d4055815e0154093800901ce02c404583b302f60eec2b0856f02fa06dc0dc85b3085e39f42954127815e002402a824d01ce049a178c06321750936047805481cf180c0238483246902c602a85610ade452429540af80aa002405785bd01ce02c46cf8251203502c602a80af039a20d4073800902fe15842b781810c6609340588605008a07c401482f10482352404b83250a610bc621d8489119d02c607380af0b7a093402a81cd106a002432585730ac2133c1e283b30ade0a440588001046e0bc402186710c0214c2126c055015e073441a80e718e600242de864b0ae6158426783c502fe0ecc0c0824d04920a4405885c30052172c33845c3800235241d9817b0782010c666832f1d460c1452e80b513a9039e02a80af039a20d42e180e7043a0944124869f1ada342c253803904fa17dc3edc8772095039e34f8009015e15cc2b08055039a20d426785bd2036039c2e183c502fe0ecc0c08d6d094e00e471e843b0052011402182911a16333c13e85f720a1170e2de80090b861a7c80d8c748be710ec27a45c380aa02bc12885c28b7b16f42f98c750f471a5463e45f380aa02bc0e688350b7a17cc12487a307660f1414885730ac2133c2b484f3021e07340bf817b030210ec014808b11cd17ce2de85f30f47369434a8d9e8be7015405781cd0ae605fc2b481810be601143d145f380aa02bc2de85f30ae615840e68835099e0f141d982910b8621ec3fe8d728f4700a43cdc43b09e517ce13c879b0be602c23cdc045243d17ce2e1827d229d16f62b98055015e15a41288e4109e502c6639827d000102be1e283bb030205f405780b10b770aec07e40b1815e16ec05881db0f461a7c6c340eb8ae615a42b0856f18de09f47e240af87660f1407582910162015400485f3015e488c2de877b04fa215c29d879b0fb62304881922a9183043c418883490af329c1518d2c8ef733e41518c908b7b15cc2b48f17209a110c27a40af816217cc08783bb078a0ae42dd83b301d60a440bd85bd11ba21e413e80bb015e340c67c8c91120a018c82680e90ef61e942218cf91df2456468545bd80aa16f441ac17f030210e402380288b7b02c42f9810f078a16ec1d980eb05220154004857302fe05ec2b485610302133c2de802911823be4324cf1709f117ce1e285bb076603ac14880b100aa00242b9817f0ad215840c08c6f087613e43248029008e133c2f9464981620eec1e282b918c6315c08482a3106d16ee2dd845b07660f1407582910162015400485730ac2192464087a310ae133c77c810f02f620d4460c8c111cf287c4ce80bb13b523060458993139202ec4e04835821e05fc0c0883490af043c0bf8181008e20d6014883504fa20c241ac69f1a151e8e00483b3078a03ac14880550bf2489478b904d090a18f2324c45b0ae615a46318c5f043e1924826869f18ea12140e184f28c93086463e85f39e2e170e34f8c748b7717641d983c501d60a4400485cb0ae6158421c87a2806f15cc22d803681d701542b9817f0ad206040e58045005210ec27a80b1030205fc81185730ac2133c0e58055008a00a42de800901d6318c30d806b0302) (ReplayFast.packedGroup 6 0x17c46558075047917c604880830012050c247823901fe17c463c42398b6e343c11182391a623bec6a845f1828635c42db8d0f0bee00fc3bc85f0847b16dc04885bf1b460f141d9817b0526015428280d68013050c6b885b71a1e17dc01f80910b7e368c23d8dad047a05b4669816719e201f43bc80088b6f16dc006804b001116de04885bf1b4616dc6d68487188a1ddc8d589528eef02442db8dad0b7e368c24387768b6f050c2b0856f0a5216dc62280971aa2212c0b78cd2909705fc0bd832d027516de0e5817f030216dc6c5843b005201f43a9c16719e116de04880830c66050c22d848e828716fc6d18091090236b40a186ef1b89050e43d85bf1b460244241816d188902460488a5d00fe362c219807b19e201dc6558a53188a241c2db8d7100ae16fc6d1817d098631e401680ff1c8a026c4da884b138e1d9c10487530286281a52eca53188a16dc6b880910b7e368c54c8cab00f2130c63c802d14b92a666988a53188a241c2db8d71012216fc6d18a9919e201f46c5861b098631e401680ff20f52a6606e8d3114a6024409e8a99010107160168e45013607143b24a9994a6311448385b71ae2024402b85bf1b46130c63c8ef709be3702529c90702fa024402b85690ade01b4038807300de32ac6988d8b19e2150430d80bf15b628843f380e32085241e10e8907012a3112483c2431b5a16dc6b88091001a16fc6d190bd043a0f141d98297046a38fc68745b78122294c038807b188a33c42db8243046a08fc6d68d0f120e35422dbc09114a601c4622803300ee32ac082807f1b16015c00683c5076605ec0c080870ece3f9c80c8a990b6e183c2238dad09463c7c6878293209603649084a998122294c03f8d8b00ee32ac03890a71889294e0488a53188a00cc54c8a5d9a62311452e8d8a953334c45298c4501220f141dd807919560ae4151810513d1297611480570c36059c6788075234a32aa529cd3101220f142b483bb0ade01b4039806f19560ae42a082a31705254e0b88d50812300240488dad0b7e368c4a98d8b09be4852261c04d098642024a9c5bf1b46274c2618d71094602446d68953225e31124a9c5e90c1e00cc4a9844693a70f141d9817b0302034c06b804b0525254e02f90dc812300244e98c4512a602424e9c5bf1b46002485e8d7102fa00cc4e98a531a6201741148a5d1b16186c7f88a9f20f61f9c3d381fd053a038c8488caa94bb34c411485bf1b460f140bf83b307760f040c0843b09c2137c3108cab1b820b0c15588c50052012c02490bf1a1e334c6e2833706162bf2529c9d30c4607340048a53046a3bd46874a53878a05fc1d98181138e233c014804b05260b8457a49d38012274c6698a531a62093c8954a538012274c6698a531a1e08742df8da300ba29743ea87d120663bc46e04a5d8b7e368c85e8d710bee46c2529c2552255274e1e2817f076605ec02489d30526077c09d49d382f6060406849c18b7e368c85e8d71006605ec79080d69327444c7894091808202424a9c3c5076605ec0c0825700aa0a4c02080d0918305fc0c081cd00fe00a23cbc5f7007e1e5c82545bf918216fc63c84ff078a0ecc482c29311db15cc0bd85610302035c068804d099923062df8c7909fe15cc0bf85610302012c4768905118233c2482c95309fe15cc2b484f500da2412460c9531b162304698807500de32ac62282292109254e03e8cf100e624160b38c44918313fc2b98569120a01dc4604907a356057c66949058b7e31e40c0804b09fe15842b9817f11db408c26690808b7f02b42df8cab120a23b4622822911da311408685bf195602b4004802d00ba021c3b2904f00f241d46c549059a6201dc02a48ed8b7e32ac056806d001116fe2df8c4501ba13fc2b980ad0ad213d403980088b7f037427f8573015a15a42df8055118301fc27a487b8a4e334a2dfcd310452026c08180591a6216fc678802d1c8a1d3e3b282a3038916fe698802d00b216fc72287670eca3f9c8278ff11b1621ec3e881ff06761d3a43dc5b70c2218646d68dc91e1211dc8bc8d708e9f1d94827817f02fa3fc46c5807d02a516fe1148d30838b071478a87d103fa07e407285bf02861d3a43bc2a313d520d62ca819e903b36948198d288ffb059c67947d98afa0f8438647959f26108a3b8c07f1d951db60bd863582fa06da30bc229048634b22dec07309e914ee2b9856909f112a62ca91c31f2240f2100c23f1a39076602a8201184e01dc6188075185a14ec3b681d904aa30d419e8c230c2e311414083b3078a0a5c1e083bb06ca02bc4eb41d980aa00341008c2700ee14ec1d983c50c2e0a5c31a8057188a308c6188c2f03b21e543e885bd1846311414084a88edb01540068201184e01dc29d83b3078a185c14b8635188a308c1408079187630c403a8c2d02fa2a6471f8c2f03b21e543e88141203918d610e8e3f2425185e29d80550402309c03c8c3b00ee30c430d8075185a015c1e283bb0bf218d462382bb054a185c30f863f043a40cc88880be8c6b14ec31a821d203518d6325853b0c3a17e402a8201184e01d46168077186201e461d801b003a0f141d985610eda406c12a82910cde1fdc6278635206d1db603a8c2d00ee30c403c8c3b232630d231ac72b01f21a2a29dc201184e14ec6204617985a30c42b483bb078215bc627836f0a92)) (q (ReplayFast.packedGroup 6 0x2fc0bf81810132342c0dec1cb009600a204cc0bf00b61d3c696809100ba1d746b680330c82021c3b38fe70131016e3a780bf02fa0a0c21d88c10092333c320816b0ffa353402d81bc8c83044408286411b3d1ff63a780bf0eba35b4141843b1182012c68585f70ff90a0e3ae8d6d00660244004817b0302361c02f82831a160a3c02580d90faa128c222428380be1d746b68033012200240bd85f70ffe04440828d9f194e131427180d71b6209e4309828320951ffe2fb805f0ffb00cc04891408ff71d746b685f700660244004817b03021f5404387970ece09e47f390df01b11f5608882391b3d1d76004804d0ea31324840474f817e020c004817b03021d4421d869f0e9e00ac0198031005e23043bb875d01b21f5414784628fab180c792474f8d3e1d4405f809100121f543a7800d00ae01e411c87fb1a511d3e3ea869f0ea21d3c26f8d2900ba024426f84ef0ff746a4651474f8faa1a7c3a880910e9d1de611c80088e9f076c911877900b243643b287d1055e1d3a3eec10519451f5605f875108762304024869f02da333434a84df19ad1de634a85730ad215842b79227195d1d766808cc70c0a050c14781f3064a098a3a8c0bf0ea21d7401580330d3e1de4004475d81060244004817b03021f5434f80d3047203443fd8279051e1f743ae84628ff7128c82287768feb015c3fe47d58012024400687d50ff6128c3ff8fe7208a1a7c3bb47d58096003404180910ae615a42b0856f04f21ffc80c87f51f8a1f5408281111922138c23147ff8ffa1d9c3f08087020a04447018c9f09c6360a3fec18102fa017c02e80591a4a327c15b80fc8ff705ec06b475d8eba1fd23a8c0bf0ea20244004817b022232e402f860f0d2a3694262823901ae00ac02582791a260a0c3fa4751817e1d4465c87d5812246723d1c27901b11de68408777898a13246b44751801200ac01980310d2a1d42100c57302f615a42b0856f03023f141008d648ea305ec0c08d731a26080626481c5851e0362075c02b20f502fe02a80eb00ee02fc3a7809100aa03ac03b80bf038a080401687a28403015402b80af0122021c3b287d1055e0a9402a80750ff9071602a8057015e31d46968db1005a212205fc0eb09c601540758077038a02bc05f8d8718ea34b401685f4817f0714075805500ea015c057809104021e9486087e5010e00b46378c5d0c1e02fa100c091015e0804307907b005a32d2100c091038a03ac100800900aa01d403b8d2519d243246cb86250b72366a100c05500ee0a741008d870d3e360a100c05500ae02bc1008c751a5a00b430d8ed68403015402b80af0d3e31cc694802d22860aba075c1c500aa015c00e80af0122002407586050402361c64f8c6f013639143b287d11e2a4564692807b01d20a741538d8f0c9618a4836864b0ae615a42b7800509ea1d4c3a8866d0a92141451047538c96006c00e83b30ac21d2612685b9206d09362b483bb078215bc35587110e69080602a8057001a02bc04882010c1e1d2403d91210c1e024462b90d518ba093446f474980aa015c0488749005a315c8628c628e93183c057809120f5080602a8057015e024463a8ca7005a021c3b287d1040233b403d8d2d0c361fea100c009194e31d402a87491b62192c0578057012200b40438765209e03ac30281c50036007404183b30ac204f487580811b7218a48368201053a16e481b87518c9615cc2b4868b0cda13d428286c9144116e6325907c8403015c048802d010e1d9478a917c81d7071402a8057015e02446e980870ece1d9480c904f01d608046858c750b723de2100c0af00aa015c0488dd321ce021a075cd8701d61fd468141c580aa01e403f8057001a02bc041820104c6071426f80910ea232b434a8ca68ea309343b287d10e9e1ffc7c58db08e9f34b434a8d348c2f11d42df41c58106015403f820104c602bc03c807d00fe015c048861718ea33b46538d2d10ae071230bc091001a015c03f807d00f21a7c2f8cca319d631cc694824d005a026c3a7424d810e391412645bf89821d52100c055015e024423489c68123002410e82010122185c2f8814300aa01fc10e8201012217c40a180550c2e01dc2df45f1848608d468545bf812215cc2b485bf09f902461008091043a07646208143046e30ba2dfc201043a185c31484eb22f6090c11a8ced1a1618140a18055001a07c4192815f199d13ae12184ea8b7b141427a4201a23e188c2de821d0bf2050c02a800d03e202440ec8201064e46ac2b785610a59080611482008287012c0a145bd8122484c10e8cfc8b6f01f429f423d8da60dba0a1c605051e07ba048c091043a025410e848708fe1d42048c23d0122353410e8143044e34b211ec091043a050c120822b1a39050e0388142847313148404091843a15cc2b48091047201b4038807300de338c1158ced203613f211cc21d028744dc02a40918bde0242093c17f030217642ed8028812302447d480e78ae615a403685bc8123039c10e8095011a121c0388e7d024e08ac0b18cce801302442df8da30012311423e8d8b090e36b4307817f02fa050c3ea904f017e1ba46788dc90dea01bc6bb8d508287050c6b885b71a1e17dc2e040098ea6024404180090286123c6c5805f1ae216dc687803f047208f477480870f2e34c43b3827900f63f9c4e08054847b) (q (ReplayFast.packedGroup 6 0x18947c0829d0b72314a06cc05900ca0764048817d21220a7406c8c3103b6065461d40d980560adc06c402b80b201940ec8091001205ec26282390986035c015804b038630e206cc06500b207642b985690ac215bc279843b01d62302032c5ef012200240bf817b0302019402a82392102034422284a3099209e407281cd005210ec223853b04a2036441740e58bde06040bd806500aa034413c8009210213242518445012205f4072909103b60a740fc81ed0401039603280550bde00242229081099206040bd80d104f2128c11c8091078a05fc1dd82b901b203943bd8837107600a2072c09101ce00242f7806500aa08e484084a3099206040bd80d104f2118c0f6847f049a35b206cc0e503da0362032c0e70bde024400485690ade01cc038808900da01bc2a089cb015e019484084450992118c00140e781ce015405780730ad215bc03785411441118e0c0817b01a209e484084a3012207b423140e78bde039c0474447a10200240c0817b01a209e425184450122111c6858d6d03db17dc0f640e78bde002411c80e68b7b30fc34f8c408a7715cc2b482b709e511de03684f488c7359469090851939111e0bd818101a6128c0688279049a17a40f691a2849b1a7c6b442019aca065469041f98ae615a42b0856f1f8a065467c41ed807e1f6a0e2c06b1021070e13c8e4f185d03966b48109193903660008109192102660bf8181118a231c0144065847202ba02dc07903b50166004805b0bf20164032862101310196004805b050601640e2806501221de402a80af00ae021c3b287d101b201dc692903309c6363a06cc56900ca15842b9856f0012016c14180590e9235943bc8c6f038a02bc048805500ae021c3b39019167e3f143b28f150fa210c41e283bb193e070c04d8d8f057e40cc1538d2501ca092c03d88c31dda33a202cc5730ad20164279805900ca002402d81ed01b21ddc6818623039a0a0c2fc80910c9607e46b284390992178c3d1866c83f3360c08887f503f1036603280591b0604440f68283001202440bd81811a4a017412681d3051e080406c80330946486a126c05900ca349402e8d83022207b414180090122340c0fc87511ac907e601880870ece3f9c0bd81810f2e19047894059850610ec460853b03b610ec14188c103f2017402c8c9483f30eec21d828311820f1415c8463030205fc29d80290396426c0f6805b0012443c048847703f232746908d01054600c4480808708ca1d946bf87d1204a466430c8d7a83f3072c02d8009221e10ec14188c1012200cc04387670eca3f9c3e8824d03f2128c78984470ef63baa0fcc091050610ec460805b0012443c0e5824d0066021c3b287d10c4217e40bd818101b209e431e879708ca1dec0fe81f90c320cec36e8d18849b05ec0c08cf9049a19043cb453b80b60024291c6210bf2129e234863c88ef118c23b86971ad22074019914288ef05ec0c08d131ae600c43cb808704f21d9c06c8fe71e41093667c8d210062419478941ed80ca0a0c004805b012215cc2b48055015e17c423b824d00f207b48378648849b0244141806500aa02bc2f8847700ae006c00e800900b617e4637802d010e1d943e88e3d00ee34948198d8f0c96187433685e3049a1d3a0e1c5bd038507b6048828300ca015405785f108ee015c00e800900b617e41e283bb118201f403c8ecf057207b404387670a7623d41e083bb06ca05f43a98d2119c6325421884a70136214c4db852314111d4e3ae816519ce1d4c647453b8012095480d853a8ebb350464c8753894e21da2f8c057003a360c460807d00f233ac2f881651a9111de826805b08ee110c032805b0012070c3a94477a09a015402b80af00ca016c048800908ee31bc01680870eca1f443a9861d0b7a01dc03a8d2519d2366c3ae90ff1b2d1d4e34b8d8e80cb016c032802d005e1d4c6e98c5923562a923a9c0090506019401880330ea61d44680475380120a0c222c17b03020a3c06841c5806200cc0bd81810e9207b468084c50389019614180090ea608e422280648eef092c0a144458ea6116c004805b0bf202442b4864b0ff619b433784a3098a132413c828f088a19dc15b87dd022234a44c987768fbb017c3cb88d0856f06040be82b700ee03f2231c1110fb9111602f808308c6340408884448ff70a0c3a9800902f60604069866b01a11f5600e90768f47187432585dd0bbe426c12682390e9d093632583b30ac2093439590368ea7017c04880af1ab116f602a801b0bf2187400e864b0bc615cc1e28569077616f415c868b09ea14143a9866c8b7b406c2b98569049641bc2de8f168e9f15cc2b4874f0d151d762b985690b721d3e07c84f48e93120491c464189461e8a2ddc621001a01541e283bb0b7613bc15c45bb802600542fc83b30ac2192c2f1868b0e9219b4066866e850715bc2b0800d00aa03ae02680490a5502fe0958184813311ec31e405b81220f141dd818102fa1d3c02d8d2d0132361c05f800d01d604440828d9f194e138c2dd40eb8c3603aa05fc74f00b634b402e80bf0eba35b40198083012200243ea87fb010e342c3b3860502860a3c0f98fe704c60c9c86b8db481331d3c02d8d2d00ba02fc3ae8d6d00660244004817b0302026400680790faa1fec65380871a161d9c3b2828f1fce1f4406c91990946462204cc43b0e9e) (ReplayFast.packedGroup 6 0x1ef441087229c9f10441f58e458e8610ba721c26504ba01c48474e3f97ee10441f5817d03be260c37f8e0304da3e941498fb505ee38fc020804904b60cd40de8e4181f6423271fc26d1f6a1bfc679898312fe1a242614e0385ae2e626e9c0430669311633d8c451b9f3e448f54d71883a35c26e5d2090bed37263618722918f163c4634dc587d6324406783250521370685a8f0e9b6b106c7d24db181920a426d6c141068d36967da83bf065d2bc62c58af09b4701b43b74d9f8d8204f41b74d9b8b2a40f26cbc00d0425364e8768540920f0fe44834c8b824a322a6c1c1251b05363e021832e900f16a420f88069b170f543854d878da61ce242bc17b10ae0f2a2b0c561239a00226c1c0ad030935ee36191d685530aa43914d77840e0aea6b9c685206935c6342867f193d35b6233848a9acb181419b4d618e3e4814329c2750ca531f663e85409ab3187c1304d5588ca122a6a8cfb1206d353678c8c790c5a0aea6a4c1e5065d351620e8685057618b457a4cbd815a0a62403c807197a2bd26a0c711066934e61e9823893832c140718aa2904b27044124d3588ca13da2f7c3b7077e17ba698c7531a5b3e440ce4d298ea6372c0ce4d2583a2328a592c8c3164934868f5900d1069347605682b69a33203c3c1857d08921c3405686551c9932ae3448caa9a271c0c13883ca988b16546224d0f91862e32648c0cf1921342e1f583cb065e07a483f4cc181ee3302684c06d04b5340e2be870c9a030bb426a42a987520aa41a24cfd880e067a67cc0f922c933ce0bf82f51f4933c62be83e119d20622658c0f5196133b6099920299d7074c1974ce99f9e3c72673ca7b04722f5a671ca6f04722e3266bc137065d334e0648028999f112c903485787d60a1c42b4ccd825a04cc0144afd8b0e2bf2664c3ed2125331e325829299870fac1df831b052133060788028900f086c403807703b132f6649880700f606b265cc3bf07620f146314cb5877e0ec41984cb181de00a2657c2f70d5507be1988333009e07ba656c65b16b532ae20e8ff8994f0fac09b858b032e0a3c19a4653893a194a651c2f50051327e1f58fa51f820bdc2f14c9d8b0e112c4688528855f0f7c2be82af118132663508f18992b0b6458c4c918b1e065a647c143066d322e356833695331b4454c4c8584e600a2640c587099931f62b584f298f30aec62f82be98cf0fb40bd82f318cd31ce20f81be91db09cc16145738ac215cc47684d098cf107437f86d10d96318e7e08e7b0795317e03b911a85c70b8c16e8afa98bb0b3c58c4c5983be097a62bc2f5025a46ea627c137066d312e20e8ff6988f0bdc1e54c4581c6067a61fc5c90b8a1b7261dc3cb1f8209c42f1479b887a1e6a57cc3eb15f130e6592823914ad30c63ca903c985f0b8c1698b0498531a942f14c2780da0762610c5a9037d2cfe0388212961709b41f580091f5e0a4257ec44b09992be6149831507952bde0ef885295eb16a420f873895e304dc0cb4aa5831e0cda54cc6cb0bc529762888528893309c424c4a5387f23ee24e0c7630845264e282904092a70fc40678296920f0df42114901882e0f2a47ac1df075e0cba46fc3eb03be0ebc19b48d18ad61332463c3eb026e033c0cb48c38cb24782460c57d23fd21ee3f6857d1f9e47fa43bc1e70bc5215e0c7832e90a709b4149484b88ca151213dc3d704f5212620491c48be3125c2f8483b87b23dc2417c3eb2269147e024851e8f7f01d43df406380c64662135c1c704d51de61ee87788ea716543a946418b32190229dc5990a7511261f08448888f160422345b98c4a16e240ec06b1f01204603790988fff08ac8ac47fd8dd241ca2fbc5a70bed070e30281c281b30c7c06c47fb887623023fbc0531c851fd61f491e28fbb16448e947db890a46523e8c053200d1e8e205878d1f1e16543a9819d0d8204f42a14797883a1a143bdc2071fa51de62bd920e8eef15ec2118fb7241d1d962d9850c8ebb04d40cb475388161c923a8c3e10afa1e0c407818921863c723a7c203213919262cd84190e69190624b850709f108e62bd82388bef106c07d81ac8be345c426745ef85ea130a2dec74d1fe516ee0a7919a8a77160428385b489e3105427845238b52107c39a43af877e0ebc0ef829289870aec15f809f2059118e1f58f37066111262be818a888f125c28384d0888b29f405a8be0856f062c157c78b10321c32100c20109f109363358fbc847302d40c54201a12201e427941f9865e04b483f41db83be09920ecc41f22fd070e025828f03e506f6300923a81d7183c019844881b304648c540bd80ba0aba04cc5870a1e13ea048c58700cb125c3f7405982fe06040de403f807e457201bc5050ced00ae260866c801300241e2817f0776060402c806501b2309c01580eb006e30ec21d81c318620ae415181db0122240429180288123016403280d9038600dc61d843b01d600ac004817f0302076c04881cb03f1024602c8065006e30ec07581d90012443c06c81c3184e30c4151802b03b602f4048846907760f1415c80991cfa096a0fcc4690051076e2b985690b7613e20e1c05900ca00dc61d843b0506230201bc02b01b200da075c06500b200ac2de40e784f2039601f8e4e81b3016403280d900f230ec03a8c2d00ee30c430d80570122002410c84610fee311c3f38c4f0f4e)))) (q (q (ReplayFast.packedGroup 6 0x2ae47398b048dbf03b420883b9076e0fac0de80ed081a1b7c399cb75059e2c4a36fc0ed0822109c20686df01da109c77980ed084e10441db81f715720dfc04281411dbe363c70c46df93822a8c597884d02821b7c4058e8d067e3a5236fcf0d1db506f60ef885c81db03b439981be81db1b7c56a82e90e66250c4a280ed04da0fac0be8a830c523e0473d85f70b9207ac8bd807b03820a4c1488cd3037a2a92541cff901d91b7e17487a901da1ccc56a86df037e1bfc4a1894502fa35147d2820519a6335c54146df8e6606fc39982e915aa250c4a280ed18be0bcc106820f04063b5c6208b190dbe07ac6858f1498bf1ccc1748bf91796101456a81f501da09b43d48f17057e19e43618723103e20844078d190f7a2a0c78f83a707060d1256ac2e90e6603b47e98eeb15aa1a247658bf898bb102c2ca8d2d23d51cce0768c5d1d460e6c1ca8c5f1c8205ec7cc8e070c5a18a410886230e663e2c136839b1cfa05ec0428f289c0f0e6c1ca8e069f031c0c7c04e07a23600741368c7900e20fac7f986811f1639ec0f582932036021471082371c0d3e662168ea29c8306e462fc1af01da3174751839b072a317c3148e409e5331547108fa5046e0c547034c5f82fa09b48bd8c5f223631e40d6801d1e5239ec2b38f818c962be2751cc5d039a03b413683eb1f023a8c0ef8fb5040a0a4c0dc8e3f019e172c2ec866c9d473e041f580ed085e06e40bd8ea301da31741f5842f04da3e4c3a14c419dae1c0438185e2986b13ac620824118693e4e3448f190c5a31e27c8c18f052139ee73d906c9f030fac076842f1ffe1d0a6a2c17d04da1bfc6a282b52306317c03d81d89e2f03ec0764c5d9dd63c5c1cd83951f0203b413682b901f206e40bd826d1fa639f43448c5d1f17393c5974f81885a3c5e1f580ed085e3c5c7e94f29801a005c1f581eb05260a4433480d29e2f1a243a14ecb88163b2a778c4ef0a8931760428c5d18aa3eba68cc3e11a3139f61f58e7c9ddb0bcc1b24eeb81da09b47744e4f954612a458940ed85d203b46d2c2d716f9309e0378c2699a70efc17a8cd29b4714042594d1d815a3bc2076c0ed07363dc262ece0d043e381a15bc3e10afa0ada3b4cce90891085e40c870e83f30a241e540ed85d20fac076894512861da439681df042e0bcc104832f038204cc0fc421781da06fc17480ed0ed21cb40ef8c5d042d1da6076876903be096c0df8c5d9b4a0ba44a189450382368c0fcc1df07d607e23b4c2e901da1cb662e8b7c834f33043b740ed87d603b40d381df1a3a393c0ef83eb085e3b4477582650c46401403b81b902f61cb4417832f1a16344c0c782950cda3ca43a185a50a0a3e02396ced103be3bac1328623200a01ec00e82f7075e17e491d87430ed21b7439691309dd7077c0e683eb00e2369480285d3037207e671f8fb5077e07e268ec7a9034e335c0d785cf85ae29ba10bc2650c46085c80241a781da069c2e78eeb05e63bb43118d1c9ddb0fac0d380ed037205ec2e78eeb05e60b5c58280851dda215c1e582ad072637a40808de09ddb30dc1208c428ab315642ae84fc9dd7084c03d82d7160a2dd455c8e73810a0dfc0a08dfa9a3b18fc685c3eb1e2d085e03b8e72834f03b477582f31dda03b41f58eeb05e605f43b8807b0346069c0a282170ba618a468e8d0b079604e483f4f21892e13f268ec57109f9173e0388f2081db3dc40ef825b04ba173c07681b899af077c1f583e119ae20bc19786ad024a3c747e78fa299af15f41f083bf075e3ed432a8d1c8b9f077c1f58cd71b4a07441df82f5075e3ed42fc80cf018619b42ec85cf0052022431e44cb80de054a076cf7103be096c6d2825d07d610bc0d78f8b099620bc19780ed00da07643a140ed8bf60fac0be84cb1a26023c31c87430dfe16a47e080ec899705f40e883bf07860bd41d78fb50e8616a40ec806d013e420c01484cb1f613e2e0be81df04b6369412e83eb00de068c0d3808f090e11fc31d86390e861bfc7e08f8b105e0cbc68980ed8d6a03b27c5c3af1f0313d433b91049ef3187c39c4f7185ae3d9e1738b049e6f1b0c4264f2588ca167c2794da380de368a790c3eb229244dc04681e9065e0efc1484da583be0fac02180411b4931f62cf8c7c9e3f230c4638bec9e2f07ac2fd83309e2b358c6df823b1a353c4e30f86d89e0b3c145ba4f0d8b2a102c76f819d067e1e4c41187529e0b2b2c5ef8ef9880e3112076c0ed0bc53bde2e4863e9deb1ee43c04ef386fe3cca6c7c3eb00de363c0464ef18ec21122776c3690c5a085c03b876e9b1f07a46c74eeb842647bc739c07b0edd38fe0648e728f530ba45fb87a9073638fa73ece7d01193ba607d82b89daf0ad46798181001202bc0148655019a274a767c07501493b2e13682b91fa6037433c8dcf9b9e20d2751c2b51d0f1bfc3a147a98f5238fa73ed137246d38fe1738b2c8f531ea471f81df07d6393e179832f026e06e23d4ce3f1c9e1ea43a14e7b8e02327a739c3eb031e030c651832e8f53077c1748bf70dfe104c3d4825b130625fc0dc8e0304da08146798cd39f6a030c66947a997ba2bb473d8141070601bc044806d1ce604240718edd17321ea42864e7b930625fc0dc8e0304da33cc7da8041018600a2727c1df05d22fdc1f5842f076e0ee442ec32f10ba3ed271fc2e917ee38fc7274e718cf2) (ReplayFast.packedGroup 6 0xce41f6817b085e1d0c37f8fc10b162bc409b8cc91f32342c2f745379c9e103c19c83ed085e1d0c3448536993312743f7453785c214da62bc5a10e7131161f68af1026e311229bce4f081e0ce40d780ed155e2d0c0a08383080614dc17683bf057e0aec06e81f5033647041a1453781da393c207833907da10bc3a18c991eaa23c40bd86ff1f820f2c29b82731de60fb476b8609025a34240144537867203b47aa8ef31c9e103c1f6817b085e1d0c37f83cb04e635244788fc10bc6162c578820701aa0af447883ed02f61bfc7e08cf90a6e315a7c0d1eb081616547c24d09840a342415e4f4b8e1242a41424f45955e3b365a184a916cd39f667c82b923ce474270bc20705793526381910099731a0434385e2984f143c2c3844b0a511b460a5814500511b2e07d85f71e3e01ec15c43398382393c07683391eaa0b8420782f304060d9c3a783e3085e23c43a186ff0e561b2c36886d305760af465c81a303ce3b5c408825a86730b84727840f07c610bc3a1868901da2d9453383e1201e2d0c4788e4f081e0f8c6a480af085e1d0c37f8fc11eaa39f4085810f1e2a06e41c18ecd0d5a0ce4613870d102e1d840c4812506660efc17a8cb1057d309e348869b1c2e3d147a58487184d3b361f085871e3a205c3b08b6116a60624287844b1d9939f65b28a6707c2403c7c084490f16206438686910de63972158c6db210e168c2ee82f7188e0ccc1988273009e177c1588e7c88c7118c5ee4d4987c6393c20780ed015a3ea47aa8d491f021ab47cc90a30d120afa7d4c3e31c9e39162078e44988f1c046234f998092012c19a4f8185c23e026a4c3bf04e603440248d489f1729ec3618a969f032d943b48a669ef303b47aac2e71e530b8457d4f1f857e0ae4314911a9e2f161c8104f159e2a299c05a8b5a9e2b02cc82b4c27984e023a676c58f07da33b2786d149226e065a77bc5170ae93bce1f681331a913bae35d8cc88a6f1bfc2d284970aea1ce429b8b609db705ec7d8858f12d9311676b91af065d0c5e18b8c449a531654205878d1f1e34a276bc32f0c120cca751c41706cd240617989009cfb48240d64877826e332419a82f710ed39ee2bc86590e1d07be198860503dd39d660a8bd709522b92739c42f082206e2727c2d701da0b845994e418dfa024271fc07502a50aa62008f8f0f720aa426a4e0780da02326e2c04d2145363e2d181ac9a633e7c78e4d2d8b46053c0d64d198c561b62204c40108122f7a627c62d0db1311660f8c4515d9308667488c088c7307c79b8aec842f1e2c10b4317880e102457743158ada157c295410d821a37a2076c3eb01da1bf418a84631a3205ec2c88d310fba1c7c3338661062e1d2c20e87971842327a18bc0ed07d634642c88d310e3e198433387dd02f6118c0ef83150dfa363c1cb874b1b8a16a440391fd1f623f0462785a903be0fac17b82f5062e178c0cb8d2d0192030c12f8c270051371618a81be9b1f03b41f58d190b2234c4653871e9a8b479c9044d318d7603b2610cc211f6134b630e8f789a330c540e04d0b887e10e42984cd39f6e108a639d091001a420a62fc2e905ce2c6242ec4650a81118e18a846301da1bf41f583a3042a07040df82f3082e0f2c42e828b15e121760768315038216441f5885c8423479c343802904220b0a42bc06d00e20ae2231cc5f062a03b437e83eb19a608540e081bf1f4a3f042c88463063e0c740cb88570b4e3ec242bc6fd0b22215c330826d18e633cc6588e3f240a084415c4cd398be0c548ba4c5f862a1cb242bc3eb18be215c1df831d0525317e1f58295065a065a231c5910dfa0fac38f8c5f077e118c7c8833488c70fac18d846298bf0fac1e58289066130be37e852301b616a43128d5090bb1aec38f472d985e1cb2231c28f032d0c5607683eb062a0e6c0ef8463081e09b421791ad1f6a0a4c17b86670cd61c4419a90cb06c20afc15c80232475118e07683150736118c17986bb105d118e07683eb062a0e6c42e842f0e7a077c37e82151f82118c33386610cd61c444178cb5066a0bdc7da804906c2005c01185e318be2df4847862319a6335e16b8b7499a7334c16b8b9a88c703b418a839b03be1aec2314cd387061b0c7a786951ea9317e12e825b0c72023a42ec1df07360fac1db83b9082221725f6c4011af50c5662f842d17d907e61f5831503f1317e07686fd07d63dc4207842f0e7a08547d28fc1056a0bb41738b2f16261b0c1c184051c9e317c33c872310421ef463cc347027a17da62fc3eb081e10bc37e8cf304da423463c85d318bd31ce1f581e91b61317e65881e905220a4c06690cb1a81310639e87f297db1fcc0764b7d8c521a2a36fc6df17352cfe2d287370e6a19f454c4213802e084a56ac6c1027a34c20dec61f1dee1b620c3c0b5030d03b607681bd081e45d2552c3e104712a0e11f824304523cba4e0c67923d506f607681bd082631ca3d4c3e11f4506f617481bd17f22df407683f707720edc3d483eb1382105c5e58a830e5a077c7da81c10526063c6e28655066e2fb435685790e0e20347c78d7a950706f417480ed07720edc1f5872d03be3ed4872832e938306fc0dec0ed084a06f2399cb9b16ea1b7e2548ab8837b03b420883b9076e0fac0de80ed081a1b7c8f78213167e01ec20684110e66109c54189c11546050473a4a83859e)) (q (ReplayFast.packedGroup 6 0xddc1864eb584da03ec2784ea5879e438a154c2a90371397617790ea9cb301945ec4e419f723eea671c3db11851b461c28cd3107513a60e581cd04b90aa60e082a905ae2c12154d0ff0b9e13a415483d9081205f416b8b9b16ea1b0c5c98e4119c62e343c087870af602d42808f8f0fd61c8c39286911e2113a62e7838d01021df420883e5055205f437e8fc107321b441ec82d719c62e3409587870af602d428087eb171a243c2d386fd02fa09e42c48ea51cae143472c84e91cb939662c486fd0d221a5472d84b31cb2198433384950c721c4c2f14ea5971a3f8475286911d6e13a62748b929d4b3ad425881c301ca3a92274c17d1a5a13a43f74fe1a1960124339876e8da305f437e85a70b1a125c2ba8fb10a6619ac289851b0da23f82154c2a921ff020487ec2d716dd43ee0f080d2a1e3010406946d1819a031c36881a685531d0c154503982563e8a181c80d0f020f647d183031e3934261ec857d20723e8a154c77d08220f9421790c906e210246848a9514de2a5c53d8f8b0df20f6c35782ef20961c942a585530e160aa44064d098efa0f948648d08a1d71bec36182a8a1cb415c5ee4d099a12207c4078fbb1c05342682b8c1f17322fb45ee477d9a1242dc3be84a71de51df63be81c0a1c70ffc86ac38708451df60dc808105c22ce485b8afb21c62d0c1bb8a6702562d9c20282ef081e1bec1ec81770bee03ec09e90d50efa1e040b9810b0309438e5b3909d155e17dc0a78b60a1bf0fe41ff8bdea1bb1e347c7883523d6037486e4d778d421b647e58d76a1bb19e416150d986f22f7a86bc6a10db143563dc84d50686099c0fa82b8a19f3f740c24e4f9c9e06126c3c4191b0d432620690c5873210ba861c6210bc542f6025825aa177162481b50b785c20b5c5994d7ba09635ea1d5c7b5075510262048b75215b10145cd50a98d120aea84ec41504060e6484e879310461d4c8f586c10cf247da84ec3990816165441a819d01ba04f484e84f0a14f100c3dc878d0686066c0fa80dd057142761df874ea1370ddc1c28bcaa127144c28882fe9a1334241708a670102415c59c40078406001c8fd81a309e1423e3dc84d504ce17dc07d813d057207d41a1508785ce42065968a570afa02043b98b0ca0ef1e2c40c87d2a0eb083415c507386b20ae2837c5ff03e1312e3448c4a9f9b09b47e6881f0f1e3482835c67b1ead41963b080bea0c31e2c40c8fbaa0af15f43b9cd611f7509ae3b9826aa0a315f441d504d8a1e4132827c3f908453f361f0857d0f06203c7e64d2188163482826c6c10a85412e177881f10421ecc3de831102c60d1a821c043027540e63c2878b0f6a2064186870d03a61954149502d954a3f3c46150238b8a1afa810c80d0fa53f362248fcd0e19403e1368ffd88361b2a7f2c78303113a060298e809f5f1e143da830c9ef317ec35f4f53815a056a78ac40f085d393e7ee83109c2f0bbc1bb857d02563d4a6b0c8170ec220ea476c0110032023210bc57d07c2085c2244339852e0a4c0258e84856311f42a041ef846e08d4709414b8096012419741458d86306a076ce571c2203fc749408186720fbc0a28af10672051481080ed01023de480c8e4f037e1d2c0a583bf08363ff20a5c6fd07de106c7f2817b031e0f2c19b827303ca03520a2c1c101033ebc7278339094e393c19c80ed01020bcc77582f30372052c1f7840f042a352437e8fc105621ae40f7874f0406051235cc3ef002a4814199804f06610ac6179820f1dda0d9c0d18625057907be1f782f30d7607bc803408186720fbc1588af10d720bd417b833907de0ac42c89021035e3de4727840f0dfa08547e0818f1f320cd40f383bf11da0ae415f8205049232e4801802301011ae619c8eeb05633de480c8339042a393c20780ed03721ae46b083bf05ee0bd415887151c2d39f6021825a835706ac7d88cb09c2f0fbc37e8fc101f6169c15c82bf1f6248ec33281e70bf2035c19a8265008639f2158c1b9042a0fbc38f855b0b1a035c78a8e1701f617dc15c82bf1c560814158810902b2395c85787649c2f0b848114d618d720ce4727840f07de1bf4076833103ce401c38a900f0b4e385c24b87138a2215d235cc3391c9e103c38887130d720efc1f786fd1f82169c7d88d608d730ce438986b90d660fbc37e8e171c9d408e1c18b429c2f3f0407d85a71f62385c63150218d760ce2476c8ed19f140663f98338894f1cf47f9408191da00a467c820501020af41318627094d403e6a4833103ce19c26b0c3ef0e3e1ae43598cb90576081c6b04e179972385a806c59508160672803c3ef0d7640162c4871e906b102c41a4c8588ae04e47fa48ed92ea167c7d8414586ce068c0a7814511da177c2ea86d691db23b436b85dd190a311a476c5d30c4a23b40144fff845e38327f2c5a901f617dc24b86891e323c8627c8f210a0a3c22062c273018a459a7f1c6ad20713f162328d938b3e364a7c2c67905790ce619c8f849f7b19e406e82bc86730ce47d7c39b1ef13ea62258ff48297052c8e5433986723e160768ef385d20b845a54c678c0219ba36ec62d0db923c641287268a6f09cc8f34339867214dc1798cc90a6e393c207833907da10bc0768c6705c223c2633c7431e321af46334d0b839e073415d4d0985c22d9229bce4f081e0ce41f6842f0e861a2429b8e4f081e) (q (ReplayFast.packedGroup 6 0x32c26bbc6a705fd32461f88c908743050485340ef874203bc1738b2e874303bc04083a105ce2c321d0c0ef0742317a592c58b0ebb0fc4064875c874335dc59286fd07ca03bc04080bf02f606bc6d6826d081e0f2c21783a106963b2c1738aa2964b35dc0778da51b5a09b420781af05ce2cb455186af07b612cc4068b250e1219544a94e5980f6400a6d6c0ef1ee136960779086817f0b9c05f4d7b8b4643426bbc0ef1ea9118e32d846281df08740774d5f81f606fa6a2c3cf062103be17480ee983f106c8474bf982f602425efc14f0bed2f2e02687468aa73e3c72e85531d912bbe2c587ee853f0a7c1a14ad58c5641623f4c7910f7a10223a7cd9b0f221ef436184088e6709a41eb87568dbf0f6c231c6af0e11102617783771b590c3e1ed870e81df0c3c07781bf017e0b043ee83f50dfa1c1404084090cc24324399860102f6103c1368fc11a8a0f2c35185e3040e32e47e944098fba0b041fa85910dfa118c204840f085e0dc436f80810fd20204577817b15aa1d3a577c60102f619c432582751a920afc06c918b032e00443a34ad59cb20bbc20581411b361e443de8347012205123a7c2e1155d102623187dd0d5a102436fc2e116cd1026782840921fe1b7c1c68ef9155e0f5c3618d7a88c70fd48644317893a19c207ac377062103be05f830f0fba02040d78bf9062e03bc5e58e710d86369420d826d1aee0e7c7ae40ef817e0c3c0d78317128625141fa85910dfa05ec20b8da504da0f2c27882f901de03d46588ffb069303240cb43179d6a02fa187c0bf1abe0c3c0df4313882a080c20585950e9e2b541b3430f817e02041f38ef321920c3c60f831717822bb45ee8b990b2a0bbc2078ecb08c607d406e86c30282423433c8348861f0f9c86480811e8a103c21787b706e209b41898aef17be1abc1778141214e0c3a189c3db06e209b41898ecb0966091c40682911186033c73a431387b62b2c35786c3080a0bbc187904b06253d161f390c90e670b5c3994d0f901e02446874ef3817e0f9c8648ee88f6f2b0c3db8bc29dd30b847a24d5f810206bc5fc8bf71d6a36945d486af083609b41f883db0df603ec1c684f117960e7c20282ef1abe423c1874eb5835e3bca656ccad182619745b24cad8cb232b2720c3871c8109361f9824c855307841544d4593062f5c684c3f3079530e61748da494af0a4432586050cd91aa620c85a50d5219f439c477d883e1bfc0be8fc118723fa205fc1c1017e06e2187c3db0f6220341878d45208d02fe3be8a57195602fa52bc1b914ae02fc3be85891a11393e1bb83469a130f9420986ff02fa3f0439e91f1187319846174a578b9e380c040905721f90eae09583d902ee295c186854f075530567ee883a94af0f640958faf1075234e7e083cb05262f5c35381e30bc51aa62d285e315321a0c39c42a9819a0a4205fc1c1017e06e2072c6a90a2e0bfa05fc0bf05521df459783e5081e234c37e808117862a5c1ec826d04f205f475a83cb21b20bb40958a57182a02d411c85010f0e1e143f587b501c9295e1ec866b0a660a5c35680ad1c9d234e0408bc30372307c1f28a9704da04ac75a8bdf05de0ddc68440bf8efa0aa41368081017e295c58683d91f16234c5518fe116323ba461c87810f061f2c259841516260dcc8274fe191a62a8c3be8081161a295c1ec826d081e3ba461c84b30f01234e20d8081161a295c1ec877d04da3ba461c86cb071a04ac4694ee987e619ac19c853291a71bf420d83f304da05f41e582fb05da0f6446b88d30f0a1ed418681d30526198433385e3041e3ba27e6c40f07ca3f327c5c0bf210139c684d8ba906fa2e92690c203082a3b2a681c2ef061d339e10184151fa523c61ff88f08e5311f40474349880a1ca41a440bf817e070263cc70105fa0f2a5ebc5dd004e0bfa40dc01f0022034a05fc0bf03711fa656187b789522e92259c78d1f1e3482189c7b90e460d1433c81f51fa502fe3be82a9010202fc53a838d1d6a29ec7c582ef080a17dc07d813d211a39c41a340bf85521df41f2817d081e09b40408d030dfa0f2c17683131d6a02fc5d28bb7070615ec05a86c30a022ef42d187b70fd216242878575092a12cc32a8fbf10a6028c87d47b7880a1ee463c40bf81021df41548d0307ca05f4207826d0dfa0f2c75a831305da0f641c687b7017e339c36180ad080a04ac41d82910a96074c392881b06191ede040877d0552340c1f2817d081e09b437e83cb1d6a0c4c176878107ca0e341ec8177081e1bec3db8bd69a8b19540e9885297af1e143da87870fd60e341ec827917ae02d4095850101cb0c340e988530caa039425847b7880a423a389c5891fd10c4e1f2817d081e09b437e83cb05da3f047e8866b0a663efc42986ad015a074c18989210e250c4e1ec831320ca1eda189c3d902560c4a681c0811a0635145e08bb71b970f848164d459a0605dc20786fb07b235143c08eb5071a439420282ef211d35161ec82392072304a681c3e504da02046818921123a372c14881e1177a17dc07d8d449b97031c066891d1242372c5de4d0387ca3f441368d031fc202b414881cb07b204ac7d190e29fc30f6405f4d0387b20f942078743085e1e2c40c8fd11fc21954681897f21c7260c3894fe187ca103c1368853048e3ba2389c58702fa169c07d8497211a32e438087129e23) (ReplayFast.packedGroup 6 0x347c10e914d0c3a453a8a6cd1f043a45348a7c2191aad453610e87030dfe4526345829d032945163818701039610ec8a18d4f0bfe430a8a1c2530c66098a8a0c7010dfe3c4a899c5410db51b9e033829684a7094c1248257043a44cc6a78d2f0dce362436382570492087412991331a5e1b9c6c4819504ae36ec3738d89049234bc10e87010dfe0a946d9914b06763f2a89ec7030e02072c21c860b0bc51b9e12b824904a61c0c2b883c90ace157c2b681cb087644f43738dbb15aa182429446e784ae0924129843b1a9e1c0c38083bd0786072c36083672282178c30486e71b6d4506697833f078e0ef431382bb1b660a945b8846b16e544f621d8d2f1a9e1c0c1e385710e020f242b383bd0abe0f0c0e5860b08f22b542f18dbb06ce189c19f82bb1b660a945b85133a2661c0c1e383bd0dfe44f434a8d570d3e189c345900b1a9544f621d87030ae21c041e485670abe072c89e8ad50bc6189c34a86eb1ba944f630286090d361bc46e35133a2661bd46a38d1f0d3e352c2719085193544de37a91358dd23572899c6950dea355a2f3c5e90bce35e2880c3e9220144b630390faa257197432d8a2c8c531874314825ea0e70efc8394d718dfe35c239cc4150e71407e24b901e844308848c94f0380de3c0a894c17102de37e2763c305060e3b1a890c1691bfd447e016822922b544760b68ebaa22701741148086a22301c4781510f8f061ea2412c825239144362bf8528a21315ac2ae8528a20f165c89851058ac616d284dc3e3213610ba881c5870a5144063a0871aa1ff16140cb50fb8afe3e5a82fd20d0cda1c0c82f45ef85ee32e42f746658cca1adc38f50d5879e43527fcc399000d061e2bd81868d03106c7fc40eb80be03aa29bc0f30a6d194e34086529a170f14004865507660a5a261cd0b09851f1620287c4a1d70fac8d64803827a200a7e4c06b1f91334e1e98cd298f305fc63c45f3887a17ca669ccd3031543962b384f4a1c73f3c32f4f8d8ea211241df8f8c900b0ff44024cfd81c633f2321ca990c85378e08281010212378a86cc5670ae213e2862c59f0a813776088810f1bb9217e2b1885ea17701f42394f1b8c5e178a15ecf1b0a7d09de15e8276a14f15ac2ae852ca1370edc1d68330a11f44cc27e506583964192843c5910e3d2a6e3618a9aa103159c2b884f295e30fb45784faf8a263eba0aec51302b924060be89008eef0f743bb5065839e0a4a830c655001141662fd85ff0661384e6f0810f1c21382e1f792050e3d2a0e5418e0b045609047044e0b9506382c1138e12a073086c29f5019a03226aa54cc1cb153140664c88779136d3f8605a8a3e9fbb0bcc20c83649f5f0bd48d04fa38b8a48827b8c7551ee13e2e35e83309ee314ac19685289ec717f42944f5d801e003407e4c3b87d630ea54cc1cd04b5292605b80b314911ce654c87389e471bfc1798f229d6b17fc89c4d2d80ea01dc7764ca387da05ec649cfc119460f2a4a1c80f0cbd217e2b584fc8d970f441ea89e286eb0e0c50241d590be07547f98c9286a705f44a181ac83ab03bc4ff80ef03aa28e21a5c7dd239e0b020eac0ef03aa283442f89cd06ea3ad20eac6cb081a07541f3817b10be03bc4e681af085e26ec649863704da3b2c1aa8353069628c41e5859f0ada36fc2a484650c891b2e42f80ef07110eae2c4871d0e3507560ea81b88713273416d89e083ab217c07789cd13fe0e2420880ef1346217c4e689ff1472324c07d8d2d141a1b2c20282ef04ce09b41d581d513c134b62088d2d1461324e0778c3993de234e16889cc8e67102417787330f75217e64985a51f3a1a0c33e8ff301de27bc7b189bb02f23d74506840113fe0bbc42f84130e6a1b0437f81b902f60f9c61c8a370df20f6c35784090f76203c3998757208e2784133865511a53d8e7ae8a0d13fe0ddc0d789ff134616947ce867d0d063d74506886310be104c39a8f63146e0fa485d4f5d9dde28c2649cc9306e20e6475a4f4590923f1c4614eb581de28e44ff80ef141a0bbc20286fb0e9e26ec20881af134605dc1ec812b1e8a28dc1f48eb5211e43ac4f74eb58f021ec475a4f4587b241847d14f058af620ea75ac3d9025620ec18885770d5a1c6a649cc9301de28e44ff8a0d080a3ad43a789ba9de7143c3d14eb5882206bc21789a3079a0fa41f2812b146e27847d18fcf0fd9324e07790c907d20f9c1f28c929a1f3f1c3864c9393fe28dc4d189e10afa35843f64547a1120f2a077c0ef0a8e3fcc7b84c3982f6324a2a3ceb50a8e02fc0bd80ef0dfe3fcc2d28c391f3a0f9c209842f0cfa1a0c7e0873507361b0464982d716de2ae45cc8b7508060f6c2048b931a1e1eea75ac0ef083202fc75a8e7187ce4312649c5911aa1317e20187e897af182435f42ad855a0d6a266c39907360bfa0f9c7d103e618142664943928a0f2a33fc0191c7d151e05f81af18be02fc80c80ef035e148c06d8625083e05ec37f8e7107e23f044a1839f187209b433f83cb11a625143538bd703b2151c64981e30bf209724a1c0bf035e03bc37f841f02f639c41f88c3904da13c41e582f905d2250c6d8c1e11b613ad67f98c389ceb162c2954e719d6a02fa72ec357073d25161ae89449c6b378c0b68e349b5b01048414019803e006407e4c299f6230a42ba4da58b4a137c7ce4945823a35da4a1c9451286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e40df40938b06440202fc62b0ff100be029802b0ff639e2015c02f00be0bc489e802b1d02025c6a583271b521bbc3728092812f1bb437a80939b56187c6d0405f812e024c015805f22be050a0f3c0811399050e0b88c2a812700ac1788e8100be0c9c8af8cc50126025e01582f109060252049c16d186d017e01582f100be182c192855f0ada14b202fc2f1012612041e482f10126120424184e300bd024e01582f1076a182c3fb83c70b7e1b9a02fc171188500be178913d005e18ac27f8625210101161f08fb90fb100be0229137005e0bc4305802b0abe15b402f4045805e0bc4015860b0abe15b4022805f812e179a022c02f05e2017c24280451b1213fc89e860b08721c0c3808d4f012611d46974093844e1b1c10c8dbb0c4a36ca02fc4ff05e200bc022802b00a615c42b38477012500be01782f1227a1a7c0f38d890c3a1a5c6c8402f88b613fc38182f108721c04305847505e244f4017805f02221a74306802b048e18743128daf1a5e050c11485f320f5091e12386971a6d091e088869d05e244f401582290432370c6d981430c3e14e46ea802d1f91017e22d84ff094a310a017c02f00be30cc624822b0431017e34e802b00be090c1238f010222021c016853902860d8a29cc21918fd091e34e802b1a6634dc0a18f0b18c900be319869d05e244f40158625048e090c0178d331a7a050c08885f30a7100be178913d0c4a1a74017805f0222439c889402f8c660bc4305802b005e17cc0a1803d19aa1bac1928d528be70bc4305802b005a316c19285f2848f0bc489e862500563a0462886eb186e0c9c12345f398ee321c3758c688bcf0c9429640458056011480b44e38dde1bd46ad44e180e20232260c57121c9129630e908088eb41b484043638432370a1aac7010dfe18b41aa86d8864b013c81342f1894a00ac8af831484a71c0c37e866c84971bf474341e783ce00ac8a187f6848f1b8c62641e7839617fc861402b848e0c940f383631b0a00ac1258d890e061c0437e869b0d2a36346c886050cda48ec2828850848f0d8c0f3802b049636241238d4704a60bc40ed87010dfa1bc45eb8d9485e30d8c0f382f10056042c638804b020a32841238d472146063c66543638056072c1b1860908ea12962af856d0a5111d617881e70056091c0e5860b06c605c46a343c99a9e1bbc6ad43638e061c0421d8f1a864b1a7434f81e70056092c3808d891b5e1a5c21d8605247636ca178c1e70056091c12582530e061c040e58c43186e30f421d862f0bc618248a641e78056091c125825303ce310c37a8c3683cf079c015824b048e07fe0b88d4e83cf1bd401581e7227a18b4123913483cf00ac123817101d6350a05ec7010dfe18b41b186e080cf1c0437f805d8c5a1b5a015c25303ce00ac619805d1a46019c0758d2680cf10ec38185710792159c2af81cb0dd234f456a860900cd017601581e700ba1a7c69540678dde34ea02ec02b1d36079c129913d04aa1c0437e869b1a6613043778fa31a7631645eb40338e021bfc68c402b84a63a6c01581e7006631343718c5118aa1c0437e86ff0d2a31243a283991f9500ce2528e9a8057079c015803300ba45aa019c02b0f4a43043d08fe703ce3a6c10e87010dfa019c01983250c1610e40e580bc806700cc033c067094a179c68386ef1af1019e38086fd064a019c30b86ef1b29019e03384750d363632033c60b078e0ed42af856d00ce14b414b82f0817b1a7c38185710792159c2af8d851b522b5482e403380661a7c6b5403380ba00cc82280870a02361434a81051b4e13bc652402b9d361c0437e832503ce00ac2f3821d00ba40cc3ff861103fe0cec34f84e10dc6138c01980bd05ae444c866876689c71c0437f8d7d1f9635d2270cdd11b52138c65944a58e021bf4192402b80ba079c10e90330056129434f8da6894b00ac0f3913d00ba3a6c38086fd0c4a1294873911f09c21a6c37185f30bea070c5eb8c828beb1c0437e8bd71b8d17ce30587030dfa0c9c0ef8dc71906132433a44e18d3e36aa252d13d0c4a189c38086fd1b321b8c6ca8325864e2f5a015c21d00ba40cc89e860b03ce3a6c12a82530e061c0437e869b005618946e184c10cea1bbc62c8bd71ba100ae34d805d20661ffc89e860b0e061bf42528627064a00ac01e44a5a27a18c430b8dc2864b1b8c89e863109c632cc293816d19190bc619287d083cf3a6c12a8253188634bc10e87010dfe0bc46d0811103ce1a5c6d984ef1b12452c2fa833b006600b40178fcb1ade31dc6688dbb013e0d047c38cee83cf3a6c12a821d04a6310c69782f11b421c0c1e385710e02159c1de855f0dfa072c15c8ca921b213d42f982a30c4e44f42f18d6f0c0a18240f38daf1e4e36dc2528b8f0d5e2db2178c05d210a362426f84e11b6632a430a9033020a1e9417890c10fbd421610c908521a636ca8a1d13d0c4e36cc8a18c77051e1a446d75143a27a189c6d983c7076a02b414b86170d2e3682869c4e3195141e638086ff233e1b6274dce9b02e2451274dd143228a094c0e58c430bfe430c61e8e9b1866186c035821d0c3e314486990789d37430c61e8c33229e314430d806b043a1c0437f8e9b0db1453e61e8c33043a1b1a861c7030e0210ec8614c5b805a00bc62d514d8de23132615c16f1855332e0b58ccaa28b094c13191451a8e) (ReplayFast.packedGroup 6 0x34fc110cefb06aa1522035c61d0e061bfc12791491a7d00c60fd8dbf017a3674031802b1a362c7412782591a7e315430d806b1fe200c43f387a70ed649020fdc1fb017a367438085670dfe15b41108d3f1f56094a110c22104a71ba46ed42218056346c112870e83f71a546eb41f5a17e14c205ec015017a376c0fa86e91b7e188438187010ace157c0fd85e312b216d429d84df04a6375c3488dcc83f7157c2b685fb0a5107d605e8ddb08861ba46df40bd80c618ac7848cf7017a36fc0fa81fb223107d603181f503f709640b38c5483eb157c2b690bf0a5102f60158d1b00c602f462a916d1a7e08942f58f0919ee1bbc0198dd9067642c40b187a119ba3f9c29385c11b0102f6784816719ed018e6b1806302e23152031cd630056346c1e38567077a0f0c2b6823300c601b4038807300de32dc15c8d3f19ee0d94151833d03f615245b9406380c634fc6b181f5017a1d9c6b140bd8e02159c37f856d017a3eac29f40bd8442358c05e86188443358c0fac16919ed018e0158d1b1ac6018c67b81f5044236720fac3bd078607d41b2803319ee07d40158d1b1ac608cc2b3856d0a86402412e880280c7358c03187679e1218663768dda80c7358c03187a50fca3fc46ce41fb80561c0437f8aff1e26390a031c02b1a3608cc0fd8d9d0c36407440e806306760a744058cb683f700ac68d82331e12376c30c81fb00c6375c2778cb68e1f189483c4235843a00ac68d8235043e31548888d3e8de3143c29444bf832e14ac296804d0c0e12fc22c46eba14a4612373c015052e0a4c04f90108dc718241494675802a105413682f3056a33cc0c08d0b029600a469690748c6b104c62b4631877e0ec41974611871a0e445834609802a016402a45f5802242ca2f0c3d3120d17763a587f288eb0f4c23a45cb881a172a2ecc40f1fa5174e39e8f9c8b970e547834539885a099222dd03f046608dc10f8f2e887f3dbc34a8f6883230f1c0c8443987c619d219fc27f1ca106ae68791ea832300ac149401d80560f1c1da8292802b007400a402787aa230a00ac027002a223c2fa859f12e9009e43180ef08b60c0400a888f02f618d42ec85cb0bba1d0c35f89830dfe1abc013866d0c123b040c8879e804f1bfc25185a51db50056753801506e206ac48786e312420f640c18635067e009c21c839912620bbc18887b10f6a3e3c4098bed1f7626244c1873d03a910e616888d6804f10e421f86ad0d5e18c44c140158dc607542e985d90a72260c0d5890f0dc624840c18635004e005439e89890d1619ec09d838d1d6d06ae0d589890c2206ac7f98988871738cc718830704fe1c3a0d5c1ab0dc6075219fc027002a04ea0d5c6e31242060c31a85d30b96009c00a81ab11ae10b41c5863f0c6e04ec75941ab8e421b8c0c185e10ba6009c00a85dd085a0cfc4c186fd0dce427445a817d1ff21b5c2dd858903551b9e39089210c6a174c01380150bba24c436c83790d8604ec75c46118e7a1842371c30108b51b867cf88e88c6b049431a8125087210fc73a4635911e04ac31a89208d8f0fd40cb4675872a391a31ac6350c2110ee1f1843a8963230c32c88150fd612c231ac439087e1aec318c5890a61185e3a580ee8c1b1b0c1c081f71e6117fe2c4852a8beb1bf40bd85911f6116ae1d7882e887b3edc0c4443b85e60e54199432787aa241a075c2f3072a10341b2401d8b320c9c2849163064e14242ff8599087610f427a85d90ba616c4075868b01f6007437e87411f620f260bd81b6803b0c9c28485ff0b3210ec21e84f50ba61764075868b01f619e406e801d0b960f2431f87450b560cfc44a8f8110e116ae45d898f213a12a449a43c9836a1d12193c5f5003908a62c1859b0e7616d2075c0eb0dfe1cfc31a83c881d705ec2c28326803b10ec21c801d00471424244401d845224f40da8887003a16642bf85b50e8218c200ec023045224f40da8887036622b42d7801d0b560c9c37e896512c220d41f0857d0f1e1e0c306401d8b66005400e8229127a023c0da861701d6233a30bc3b30776185c21740eb90a202146294023845224f40da8887002a00740478851087610f421c802301ba166427a850712a2034c05a86750b56308c6378c6b01d631d233ac43b087230946388c6d01d631da114c43b003a005433a84ff0b661b1c2d582291b3a36fc04780eb18a91b1e2d98015004605ec44388510a0e254406980b5191119d621d843d0b3217fc27a867901ba19d40bd858503620c9c456896507fa373a33ac43b087a166427a8851084206dc0d185f705a6240a306c189024a1832318c33f12c118be2cb85408c2f009c00a839b0276183230ac40f20b5184619f89828c1b10e421f91768c1716842ba460992da19644c145ab887a10fc2d545ff8b321e6a2d5c5af0b5615d22fac5d30b9618f21b1c3630f5117ce17983eb238d179e87187788b7f071c0e48756895b15f425687d8867f0cfc29cd05708b512961778e4e845312942d985af0451129621c8f611ad635a41e44477824a1ea223ac3ff0845116e431808112410f262d685b11f610d8e7e787d8867f10e421f857f067e14ac1a6c6ad024a33c219fc439087e4432193c6ff0b363ec2178c655048f02b415b4229887235fc6c085ab1f61089e1a691728433192c32782be81cf063c07380d683f70cfc15281fa8287)) (q (ReplayFast.packedGroup 6 0x64433490cb057217e42e285e5012e19540048fa5063e0ad4623828f19e609e4217830108420a7410e81db040a08fc0d985b10e7e1bc436c81530006075c07387990f5e0bac12182411d1e042479d42439ebe042474b424182d21ba4770423f832217e420781db04da19a486582b9040a01240478489012e195400482b519e6063c0dc8e290bed08ce00b911a83df07bc1198241047e3812119c1ef1dfa090c70041ef846607ba129cb2316423f345284191881e025c32a80091f4a0f8c7e080490bd5025e1f183c300560cbc20783c7012e0a440c7814b0662064430081250d5a10bc01887030e021bf437f852702620c541298743036616cc456886d19e222dc765898a90db21b47658890915b08bc313861d0911025e1f183c300560cbc09283310d5a1c0c1e385710e021bf437f840f085e22ec0da81b30b66319c45a81390a4e04c464088ad00d2233443a899514c608bc28080971a9523366788b6913c62ac45ae84b30f02061a45dc3e30dfa1bfc72248b587c60f0c0158f8a915b018c18a889784a60ae200bc017001a034a44ac1df04da214c7da90eb0cce1c447cc85ea806f167c23280368f2b1e540ce488f8afe112c7f7856b0a55221e335895290ef1aec653900690e3364c27b813d0cf23172332c6892119169e11d87348b1b1b3c364822e8a37163433286fd02fa169c80f8511092e13e433b88710c4e146c38f4871892e13e433b86271901218e23290c490a309b406180f323cd200e24b8f208fff166c39f84130e6910f61e9843d08e91fee092910e8fc714b43f185288fcb168439847df87fe1f6e1e78e408fa314248a947a18f06203c3d48fad0e151e7e28482288f371cec3b3c3ef0e351ce62cd85830e6a08ec39b428d8d0619f4117428985120a341e5471d8c3e1a9c117470fa1da42ba354c09f00920052321c6bb1f2d08ee3128fe90c9608ea313c64b0c4e08ba319c5950c25186e3c0880d0c31113e22780cb099d186622487d9015a1954223461388161e347c788350e4e037433c86408bdf3e7c19341138b2e39fa00ac015022517ae00a85ee8bc7005439c45c3802a30ea2e0c0151c15159e00a8d248a9b005464944e3802a328a1d5c0150755137e00a8ccc89a3005435444c3802a32e2108c015042111ce00a8876834f00540d34461802a2cfa221c01519f10ef600a8cc086db00546584355802a35c21a0c015193d0cf600a8c62862b00542614059802a0162185c01524750c1e00a9208860b00549024261802a3fea12ec015237d095600a907e84a700548364251802a1c72127c0150a9908ee00a9036845f00542f14029802a00a2112c2551d6901c63a180ee808f011c039847908e6024422c406380923aa201fc11721b500c6018807100c600fc38085670dfe15b47d5913681d30424074403f806201c403187030dfe00fc112869516fa355a112c3c7077a402c34f8d4a807f1bd403840338b6636a2018c0710c66018c015803304c21bfc01f8b230dfa2c8401886e909c61ab43a28743036a06cc5288a9f1e3a3f1c3a9403f805600fc1128cfe807f00ac11d822f19f500ce0388063077a0f0c01f8365226e159c37f856d006644ca01fc02b0c6609742af856d1e0600fc2954237a13e14aa112c23b044a347a058c0b10cb6196459b40b19772197459d407180e202c437e870100c6093c7bc855f0ada3d8c00a802b0e061c0411b424f802a00ac3818701076a0f0c82c8237846e178c311825b0c8908de2ea8642846b1c0c37e822b8bf219b2111c02b044633fc68b8309197d088e66c83070616331209fc5f90cdd02c600a80710e061c042af856d027e02c40e6862304a2178c78185fd0a5502c60188063078e0ed401580b105221c0c2b887010abe1bf437f83c30ada08ac71c9059044508ae01882350b6604fc031822b07860ef41b38f09210108d6125803084571bf437f87430dfa1bfc82490b503661d1209fc063077a0f0c09f9141232e0d9209fc13f00da023c0218047062904fe2b3856d0a8604fa0ffc5b3037104fe1e383b5005600c403180b1052204fc01887030ae21c042af86fd0dfe15b40ff82239ef214a42fe87db0cde1d0c2d984d083ff018c2b883b50ace0f0c82c8e3909f902c62b88567077a0f0c2b68041231e023c039806f00da0d940d68541228207fc0c780b1037107fe1de83c306ca00ac0ff822319ca33841828cba844705a41e383bd0572357464d8d1f0546170a0ffc02b07860ed419783bd06ca07fc6ae8d1f19ca0d045d141ff82d205bc65d407180c6353c038816f19a101c60ff802b044609740389124844702540ffc1ff188508860478043032d07ee0158237045633ea0fac9430f9502f611b821f1a5d01ae44b889d058a2262034c02b00d601a4688406b84fe09f463d406985023182031c0310dfa1bfc2168744806307ec6df8063006208d410e802b1a36157c2b6821f1a7e188c0fa4063802a02f40fd8dbf006208742fe9139046a33740158d1b0e061c042b3856d0a7e25542f186231a7e088c62a804706da058c67b403f808e0db2018c1fb1b7e02f46ce8063006200fc6eb861300d21f9c3d3806b1d1234fa035c5670ada0882034cff108c234fc0348efb19ed00fe00a803103f636fc05e8d9d00c600ac68d87030e02159c2b6861d00d623342f185e50bfa360401f87e11fe2) (q (ReplayFast.packedGroup 6 0x85c20784130822176c2ea801b00421a2c31e847f090e03f427b42238066000420683ad03a2072c471822311960e6c198832f0d7604943568933026e0baa111c40d081e0b1447d403380021044019840f113a2264164882a806700cc0008413081e01a603488f6806700cc000840f0446000420683f704d2238c164884084d309a4164874f11c109a637d8179107a20c4361873284472374206840f11f623e437d81790282088c3c7900c8447103420788fb06ee0bbc1eb83f70f6609ec3ab421991f2103420788fb0822006c012815302820ddc2128ede807b0a9c1528e8c80671ab401e809311de00f400084110826103420786ad012600ca034c2cb122500ce4c288b1125a242c019891c807b0004207840d0826104410c8069007a1954209840d082207ec11186af124a1654764881f101e1f6443e81b50acd00f62ef8413081a175436c840f04d2196c01e426985962442111c6af122907ee35788a0807b00f435789250d862452034c98b124622dc499891100670f5c0bc859504d21f12000c0010066173437e85db002600840348001071607ec37e8567006607ec2e685df00021bf435f85db039a072c68b8d3b1bb209f410f827f085a320c6e3818f027e088c27488c880d303443378068871707ec00085cd0bbe1bf435f855f0ada116c296403383f617342ef80010dfa1afc2ed82191bb20e2c3378dc70d3a00ca1c5c1fb0b9a177c00086fd0d7e086437f87431bb107ee00083b50dfa176c2e681d1039607ec1cd8331065e19bc3568125026e0e2c03488f319e221d20fdc1fb0baa173431f43cd8d8624ca0fdc001076a1bf405e8217079a0e540fd43cd91b207440e58331065e1ab40928281826e33c44394217873613a20fdc6ff11b617542ef86d911961b0c0fd91371b7507ee46585df0dfe175436c88db0d8610b46ed40bd839a072c0fd80bd1a19000600081cf03a20fa410b4259890614ba000c001039e006c0e884290501000612c800107c623cc2e685df0d7e08641f188e107ce21d40e5842b19e23d6c79681251d8d0006000825885030f2c0bd838b00a9000621583e700020e2c140433f8cb624ca140c1cb05020cfa1c5c0130042034212cc1cf03a2085e2f583ca800300247e0800107ce0f8c4138865107a07ae2be8d610fb100060048fc107ce0f8c1e68013004a072c01080d1000204ec10b825903d621cc46488d9117e11242be812b0f162064214838a84b300040e681cb0852096a10bc025002604ec0e681cb05b2085c0428df1043e37ca000c01300360234000842909d1000630e83e707c6072c12c810f000209f42e68013004a177c09d82170d7e086475f425984b20874009802101a2176c2e6801b004a072c047813b090a19bc7308e491cb61f5c71b461d8026006c21484e9090e023a2f5c013003600840bd80d100a917960e781d107ca419483083ca8acf2474357897e8ac319ac1f9906489d710441f48fc0898b073400d802503a2055475181588913135c847445b802600940da813a86ab060c0db4341833206da196c4050fd2366a18fc3fd07fe22f218dc86508ea0c2e3e587831a72141c4b742eb99e221fa129c50b0b69090e1ec86d084830ddc1bd8916847f05ec37e83f51f8108ce2ea81cd0bbe07441b2836b08321b5a10cc8e10d5e23ca10bc8e1025621d20ffc6d31e3107ae45f80b310e5075e36787e48237378c6ee8deb021638b2073c0b7016a29a204bca390d86283202cd12b13ba19644f1400381ce342c04b840f19e609b41f183c102960c54217800306660cbc0ef811b00b2215c0eb81cb0cea425410b8c351dae086434490950cf205ec2b4856f02fa07ac0ff8b2a843315a42b7853e83ff42540be81ff1535085e004869b1b7107fe33c85690ade31747e6813d0a922ca435984c283d7296451e8c5d027a152452a4191857e0c2c15c40e78322000c20783e3085e039c0f5828f1a8107ae80380e78322103c04b8fa507c63f0413680e70f1207ac02585ea81cf0644207826d07c6311c04b8fc1000633cc14783350c0207fc06780c7019a132426286630a9a0c541a0885703ae0c2c1aa861d0c52123430a845b06da039a0ffc00303220a3c19a86010d5a1954056840f012e0ad413683e319e610bc336864b04320c5406e80c9009a07fc04081b30b621cfc9038233042e292c53c8f37152508ce5758bdb1e6e30720ffc1ff03661cfc11982171476283c79b89bc846726444d384a9133107fe51b82171345064604b82b5081e3e9413683e31f6a0a440f481910ace03cc78f41db8102288a0c8c3e304da0a4420780971c9a18146238fc10986423403b85d8800709b404b83e3081e000c6618d0b0795000e04b840f19e609b4024831500061e240f581df20aa103c13680030f120f8c04b831b079601640eb817d031e10bc0ff819083af01e403f82b8832309b4001878907c6103c04b831b0796016442b81df065a15848328675031e10bc24882150e7e103c13688570ad205f40738a8309d601ec6169131234d039e1298a9e8007012404b840f19e609b418a83e30caa192c0048c470006132430190cb112d000e20780970caa002415a826d07c63f040248cf3062a10bc0c780030b66131400b90cb1e3e1a2444a87428007025c32a8009056a103c0c7826d0322171433490cb057208cc136840f07c6) (ReplayFast.packedGroup 6 0x13bc05e81cd039606ec0ca8cfb03da348a0ddcd0503da359a035c6fd003601aa068c0d1043e07340e781cb0376103c00d83e50c2a1bfc00e82910bb617340e680fb0cda033c43641bb8066087c2ed85cd039e072c0dd88808067087c21081fb030601ac0fd8183084200cc0e041fb8bb617340e781cb01a20dcc0ddc3f120ca0a44067866c81a30004413823f082a107420d884110d212a44154025883a0f2a010c835054e47aa00dc40f0bc9000606886fd043e0fcc0008fc10bca06ea000c321043e176c2ea81cd00360094010831f047a1094213840f081a00042b083230d160d840fd8153043200f41558ee502c23b1210cc40f0432227218fc31f08360ca2190c21f07e6088c068835708260c821abc21f07e6088c18f43518ad6139429f432985d20b5c47e4323803600840d480fc864308fc0dc431f81a206fa18dc50f10b908e61ec823881a30ba4068430b88ca1c3a155c1cd1e663d5c74a8edf055622740a088fa84f70ca41cf40d181a206d4068823f0362229c16b88fd083a10544a584a9125101ae009802104f60c2c03540d184f6004c01080d106171584069427b839e072c000806b07e60a42000c1cf03960fa41488000847b05f437e84ea84670f4c2bd81888343068448b40bd87ca08740e685d9081e41942f2901b017907ee0e881cb07d60cba0d0c033123901a67788af4806700cc1b981a1046601a41c581cd03a2072c1c884290ace07ec1d683670da613120fdc1cb03f60b7c47141fb87a60fe482785eb058901a601985cd002600942ef81fb04660684034837284670684019837303a2072c11e8391046609ec198832f0a4e04941e984230f961e0c30e8185015a404a13dc03304660fac47983b507660e44019823d0b2e0dcc3bb809912dd068601985cd002600942ef81fb21de0dcc0198371034205f436081cf061609ec37f841f0446449c274430b86e2116c36083cd04ff053c6bd427b839e072c4c588690afa0b7447b83eb1af60c2c022831b19a5068601985cd002600942ef81fb06e600cc0d0827b04fe165c210850f0a860c2c2a6860c86170fe41ff831f029e24da13dc37107a6108c16287cb0d5a1e0c13d41a184fe00cc1b985cd002600942ef823d034207ea11ec3fd07fe0fe445b898b047a24ca0d0c3710b2e0f4c21187cb0f06143c2a1813d06160e5c0a788b70f2a152c0d0818904d31ab4134430b8b2e0dc428785430afe0f4c21181cf003600940a9817d10ca0c2c37f8223083e15d48938323214d0c2e2bf84210e8a0c2c13e431b8caa32f213fc3710066165c1b983d3002600941a8831b024a04ec19083570da6088c499827f116e05042f087950f96152c7f243578a1e0dc42ea85df0db20d5c1c0913086370dc42bf8597084217342ef90fb0d7e0c8c1fb874513160c6c13e43f780360094369822302a644c4232895c86a300cc1b985cd002600942ef81fb06e20f4c0e881cb06a21b4c2a6822304fe108c16287cb0d5a1e0c23b833686a30dc421085d50bbe1d1436c8351072e0fdc22dc45b0a9b0c84274c32321f50fde2ea85cd0c7e004c0e7801b0042236c1fb863711ee36fc6de83eb0a990e060e7898b08ea1f243d188b7070224021c5c0330467173400980250bbe07ee35f813b21f506861e98423058a1f3446c875f0c6e1bda034c3eb0acd00ce1c5837312ee00cc111905703420fac174883c8067009400d8155084201a40fd8371046600ca0fdc57d07a613a440c870b03f60ff4368891a89d30f4c3b1878b11d21ea409588a080d3073c0e58069089202b41c88fb309d101a6012801b02aa10840e6878b10321f6431483711fba159c1f580688c531e2c40c87d90caa073c0e5878909d313a41fe862889d30f4c21187cb101e13a2314c2df113118764b78d3910c9183611181b68bd71ab43e587fb0669159e0e881cb0abf0cc41a6832e89d31fb447544c587ee23da214c3ff07a615f4214445b87fe0f4c0e881cb0afa0b14645843c88530b147f1843c87170dcc1c585df0baa1b5c0e6842906e213141b5442992ee25ec1ff83d303a2072c2be82c5087a1ab4357812512360cdc1f588eb05ba21621fbc2dd10d10e2e1b983d303a2072c1fb898b126e0e2c1fc85e1058a1f2c35686af0f0624943d48125066e0fac47b88c110d10fde1e981d103960ffc1fb84750f961e0c4078977008a0b143d484491f7619543568125015a246c19b844707d6259c05d88ea87ef0df4495438b86fa24da1c0c46500610dce1748826867f0dcc1ea8a530e150bae1ea83870dc21f4a034c06906f60cfa162cd310845088e0be8222854b20d47de91ea850318cc3e4423d882e07340e8814f047909fe1fe83f9114909f62cb85b484f71ea4134c12521f50906059818484471bfc20f8fc0843f000403542178b221b1a035c06b03430ba416f883080d7211417088e480670904019406991ca0dec4714033922a0e1449440018002103c20980690bbe0004209840d0baa1b641118033081e10441fb81cd0036009410b839b02a601ac2ca821f118a1b0c0a08ed905460a940d0421f839a072c36181411daa087c76c4217839600041d6803303a20cbc19885df082610342ea86d90446103c0e6821704f609a430688be84f707340e588c50d860e04798821f1dfd09a616286bb024a1ab414088d8842f000401985cd1532)))) (q (q (ReplayFast.packedGroup 6 0x2a94457418987c215f42248189015a0494337462988661d1419444af886210d428084ac886718a44a68329034222a421981a1115205f437e85090cea1e043c38f8f0fd612bc2a5857b109224fc47f849701f62bf438b84ea895f10c421a8941012224fc28080b5095d19d60d088a90a1219d449f849708962bf482087110e2e19ac297806309d519d60c38239024a24644a086bb21f518a63a08328887705dc21d461d834212c60d981b510dd10ce0d88882834314240d084330962160c114894d0e821f42309c847049e21aa258c1a10f3e12c2308c3f5003512c621982e910d510ce25885090866216a2e9c39108e912c60d085830a121f443a0843305d2250221dc437086a15ec05a903a868316143e841a1865206844bc85b303420d044c684338b2a102c204c61101ba067c42687930d82208c4e0850908ca44ec792434183421cfc4a482e910cd068621981a10a9616544be85090682224c25889710896309c35685c0868306d44a683910c6e1f2c4078d8b0fa61ab4493831b826e43ea0d0c433034206d4210843b0c3a18a409e888b0b2e0c6a0d0c4330c260d0435483fd07aa19d40c785b302f21be433b85d30af204f41c886370f923e3c2c281a1081119de3e586768d5310ec441894d0df205e4354880f0ba615e409b893f12320f6c4a0844b063e1ab40c787090caa42aa354c40b0d55184e219843b0df205e421b84350c26253420586a90f561aae40f878f0ea60674360813d10962502354c8830b0a15e449f8ccf1281184e0cc86a90c2606da354c3fd0df205e421b84350f821eac3e4878f0c6e05a40ce46138af216141fe84330d521e4c0ce813d02d218dc3e48f8f0812333c309897c8d531f3c33bc3910c6d19d61c887948c531be40bc900d18ba1e3c33c85d30c5215e42a68888881325c44b48409239119be447893e8c6f0f54474443b8df205e421b84350afa0f843e087ab0f021f24406878f0f5220ec385903d024a1ab421d863702c223a487d89408c6f40340ce83fd129910ee0928163201a249c21d8938886718dc219464b8da642ba31bc1830e7e0d02219c4330e7e06640db83fd07aa1bfc0bd82e910b60e4421187cb0122203c31b44338e7e166c37f87210c3a25040bd85850a12119442384330122143c49f905f0a0219647b2464389ca14b4303920684a7160412944b187c210c44358501016a12c231bc8c310a918a6232888a8c4f19643ec461d91061cfc44944ad8cb212b2308c46510e118362d191308bd70f8c83845e581022862143caf1026e0fb46228287065d178e0408a368bbf401c35d8c8e845b3d44710822d1e69176e1c9861080431e347c780208bab20ec77a84a48ba710d421b87aa8b9b141c81745c18b0e33c478e8125102e34748c345a78b061c7a2c6c415073247e22b4c42d0005159e28386768acb076c5d8456388860b0a2b0c3b71f8515362cc850722d100ce300864d045d0006000803281a3000406841958002065228dc0010d5113ae000851a89d30004313428d80020a32272c0010b1908ee000823a8037000400d44df800219d2268c0010dcd017e000805e802b000400a44c58002178a261c0012185126600085c088ef000461443ab80020eaa239c00109bd118e00084d088c30004261445b800211ca0d3c001034d06ee00081ba8887000422143bd80020ef21b6c00106d908f6000823c860f0004183430580020c12130c00104c10976000825c889f00043fc425180020942127c001049d08be000822e80530004014421fa18e1c6a000c21f04f20002214c655056d10961dd85690e6d10262cb904c87ef106c035435f83c6214a15ed147057901861af83590795002e030809b0015048e17c812287af15942b190411b063ea21e6c511203d088e1fa9086832310541df82fb03210866111821886a315941a8428980560a221c5c58f089d0e062c4864286e705f46da4367876e41ca1abc02b1d0509f62bf827c865315fc3e841d183a21c72191c0431e1d0c861f28f14863f15fc378403f809200fa155c5fb21410a9e3318498847f0de4825423d8dfa3542108c5d5042108660be8c2e83f710747c941f987ae118a0f6c4030e9d004e00986b883d700ac0fc41cf881a39c20e6c4030811072e1f9877c8377106423041a1889646120cac5a10b1a1cd2068c5a100670fa42098032817b0bec355403d8a1e218a019c73d0b4e174a00dc73b0e71000610f85db0baa07340e781d1003600cc1f290650caa002406880bd000201ac3458427106e0c8c01e8e9d05463ce205ec3e520ca073c0e58291017a033c2ed85cd0cd903460e781d10dfe104c1e540bd817a244416b8864817b073c0e583e5052202b48328655056e21e416b88268067006c10f81cf039600cc83282950f120fcc1f880ad034203444a380bd110103460d080ad01a20b4c1fd837310ca15f41c38cd281a30dcc48880bd8afa41dc2244033803600cc16a8329106d01ae37e8d088067195410f85db0b9a01ac05e8947006619b205ec001108901ae32a821f039e072c14883f307e20fac4a3888103d6245a019c0ad019e0adc440401b8066087c0e781cb01a2060c035801b128e02f43c588190fb219543c49057122d02f62be81cf0396112441d80ad1f66245a00dc29d039a004c0e781cb0bb2006c1f28615003a0a4484184a30992) (ReplayFast.packedGroup 6 0x1bde51880210e7e0ca451045cb87c2172a30cc70f036a285a2e5c783101e230c30c8a2889a7277c26982df142d134e4ef8021059627b451883458e7e3fca181c5910cd614cc24b80cf1922149c269420987c60bcc3a886e880431bdc4f6871d0412285c37b89ed146a00843e485cb13fa102c86a42098b9627f437b89ed146a102c0bc820914660b448f689cb103e208441187bd0f2620d415082a3060626843af8a0b05de0de436183448ebf1df40e7430387ca28d437d83d90eae0bbc505877d219108262e589fd0dee27b451a8021101a102c37d817907b60b448f6867b1186272c40f882318ba28a43c9813d106a0374150875705da0bbc1818a0b134210341cc8b25019e32441b2812f041200a439cc25523cd172e37b89ed0b961c7616589de8b971bdc4f68a3505a20b5433d89cb142e317409e871d07360bcc2068eed0b9620bc10591508e3b0504505471b836a1d0a37bca350e361bdc38e431385e60e5c189471b8e361c7638e8a168e6f0b7c4ef471b93421d7c519871b134227f40cc81b90e6e1ce238dc9a10ebe28cc1f4840f0e3610bc3bec74114611d7e7e689df05b612a44e5909d14151d3e13688868e73277c4fe81ed1416427416d89ca8e6f1fd4207826d0cd612cc51487811e091cce3a087f28e370e5438d471d85be277c16a89ed05ca272c690871b8952282a387c3f10e1e28cc38cc1a10e2f0b544f6470f8e1e27f41ea839111d21f2c463880f118628a2387c3d5070e23a43e5880f0d5e1f4c82385790caa28a406784468e1706c44d046f7836a28c2374c78f103e1d4c80686c1027a172a370c1b314611b461a887ee8ca314142194593847613a429f44b18b420eb41d987372416065221dc5a10a1e162437e87191fd21adc1d683b3032a194439b44378cfa065221ac395000506260c48861086a10dc25881890afa260437e857b12d615dc24b87ef12e510de0c48214886b062421a84370876261c37d84b102ee164c3e087810962062404086d08b27062421d89870962164c2ca88b312e6143c040891f12b6119485791310d8204f40a7892f080a175221dc189087625ca212c515195d08f637f8737084a0eb411e85750c9a3fa2256c49d0cc2200221dc189087626042d080011d4e12c20d3c45508ae0a3425681a710062bd2368c83b123d10ee0c486d10d5e10ea368c4b119d20624258857d107610ea258c189096225ca325c74d01dd12c60c486f7130e143c4ad864b03121b44459817912b61bdc4c385a1111a05ec2c586ff0a1e15d4497840302820e0c25883e701a2104c4c086f90dc2049409b891f05de1abc1ed83110f621ee426a84a504ce1b041e592010a7e11b480146e1831222342c586f7130e03444c0895b0dd22182258c4b10da306244ad86f7130e1684446817b0b161bfc28785750dc20624368895a8def0624430818901de062437b81bf03121bdc45984a9125e218477c890d213a0b9c46a46f78312223439081af0e951bc60d184f68dd30624040850f111a162c38286bf046e42ba0d6c5a3060e06b2373c50515f901a603481d88a37143c01b84971f52146c82044cfa212133a370c49f0d8d1b46232860c8d8f162c0a6830704c2170235fc58b1f2d1ae628790ae8d571b5412846a989da1522337c5911f2d184e09b83808aaf1684287841f060e2bd40d684ef0a9104b628b8147025a4642256c4ad203d12c60c481be895b144c1de40018b12000221dc91f0312020443044318e763fca1ebc471011d06261eb86a9031224ea1ebc1b5036612c430981890cde05dc2bd83d70862257c455824f0fea258c32a86fb0b2a10ea218c4a3086210dc21a8867095a20b43fa86fb0b2a19542ab466f83122212258c4b10c270624309853b129d184e39f818912c606d4309874103661bec0c48437086a22ac442866f12bd184e0c4894e895b1aa40c488551052184c25683d710cd1aa60c482e9109d09a640787830f5209a478e46778b2e434233ac6330c3514d624b858102fa16642fb80fb0c82159c34390bb0a6a00c42ba466f82ee15f42ca87c10c3518a622c831e8c3b15ec12144b1831212b2257c19921dd12b6280884e87af10c421a84ac87770eec1d9801a8343107400d41898a12068425783d7031206c4174882887af06841eb84af895e20b21ebc18907a60f5c0be859d095e219c37e8583045216d443585d310b61f2c28787830aea12c442a8465093e08cc3068125060e170622992068963112c6678c27024a1c447a98184895f0ba40c443d783120ba41eb4433889617043568c9d22121954123904087af06241ea81a1105a0f5c43583ff036220a42be857f0722216c21e82c50a1e3eb21ebc1a1105a0f5c0d8882887af068441686ff02fa06241ea9057072220fc16f883307ae0b1402286ad0caa196464e885487af0fe41fd8843056a20e20c4c3d7036606240d0882c87af211c0c4c50907ae10cc2588883045225242be83e1095e24fc0c4844b0f16170440c86ad0e1a195464e44b187ae06842848433036222a2219c1a109621cfc2cd81a1086210d4219857d036616d42c088af016a2a943c387eb0cb212d2219c24f034218721ebc509034210cc31483d70c3b06cc45c43d78c3a06cc0d0857f07ae16d4216905710f6228c44d800305ae227a1ebc3e10afa05dc37c8437086a164c3e0878107ae)) (q (ReplayFast.packedGroup 6 0x19a4331822e8b97172c01446dd8daa1b343ea4695a0de3a0424741f983f208b2341c25500d519f60a6830704aa02aa2d4c0c30b5119061de851709da431230dcedf02ce38622f8ce811d0a14a22e9d20b054d115622a91028b9709548b345a981920c1a2b4c26d0ad1010e02182168ad30fc46d844d390be431210ac0c309a507de17c806a828b01cc394413b83ee0d0a08cc2550795001e010815903761d043708159085a15a4001826d084e06ec39e8741079a0fa437e8021037208541e581190312001c3854119977a0e34548812b0db62f640a28eb901b20464299813b181e012405a8e5e800f001c8128ce68ad305640dd87410ba50cd63189181066910ce0ef8fb5052a1c4465a43cd82b20f340da870b00410f360ac81b5004203bc0ac81b5079a06ec010873d183602045748433213a15a20afc15f1d7515a660d8bbd15d207b45ec4469825e1ce4130443398362e4c77c8ae8879b06bc0ac43579b8a3c9a19ece4b041e0cf20acc75102b22b4c1ab802108d206ec1e683f303422fd42198d2109522f220acc357083605f40dd86fd004217dc07d8433079a0fcc13683cb09e2056415c435786ae0082178c2f10f49159e24e825089a703240144477a41a19c2234c75f0041119e3338661045d113620a91d4879b0b841e6443385d20b9c58b435b86b61a9c36e43cd85d22d221abc2d705d22dea0d3c6ff0b52407c28983cd083e069a122c7831f1907e61228ffe837706ec0108727037600842b38aeb03f2307426982e71652427423341f983f21cfc7f981bb0ded062638090288017062400542f183121d620ddc75101630d5c21981f9016211340dd84770366008443d83450c360bc4234832107360b9c5508633165511de0d9802110f61cfc30d82f10ad211a6556863316c50bc630d82f10c66415c5df42f1a0ae2b020ddc1f9089a02c40d9802108d207e40588021089a06cc2e5832903f212dc33e86830ffe02c4010844d0366172c28385990b021bfc24b8477037617c422a82f088ef30fc0ab8477234e33d22e5c73f08d3186c2e586330e1d114e32c8da28163008422681f90c8206cc23483450d2a3f3438e90570f061e2c40c87d901621ba443d84528c83008422687190c811a566e58c108c83372c5c544699b962b8a226c1f90ace0084525844d15263be453684a914f24274234444d889a00822b3c1b303f111a61738a54889b1cfc7f9871688670d5c0db802103f20d5c54087370b3a05f46e58beb0b02141c29a80fb0bee19042b3846910f62d2421980ad019a031c15b80290caa047c79384c7089a1c0423044339b962fac283901308f2046a1c5c50b08650d5e0fc81b503f21cdc01083570b0a141c24b869520820e2c2258329031e14ac3a286890ef91a5624b85990b0a05ec01885750ee6033c648851d20250d5e0fc85850e6e00843bb859917d619642da87451f361dcc3448beb0a0205ec1f8826d164a1df482f8f6f18963f4c149869501f20d5c7b4477d9cee144c22147778a122f8a3b9c2e1169107e601081f90ebf0ba45f8475185d2008239bc71916f51c9e1748bf283f330640fc81af00422a442be80810ee62ef238ec8c1154a2d6238cc2d700411c5e16b8a6c8e1f0b5c5cb42f185e23c9a37bc02105ae2e520fcc1f9037d13ae1bd8c3084130e5410441f9804206e42758c1b183202045748bbd0ba607e440687b90dee1c2e1738b268def02045de86891e321b040e68bd919ce1b861708b6083f31abc1ed88c303f21c246078b610caa18660678fde8ba7008416b8b928b970b5c55b44eb83720f9c01084eb183202045748bbd07b603bc2138ef91726214413684b31d9620344618c0f164a3244067895304c20a4410291b489d7008457484eb0b9612a45ec45cb96c2427416c8b2689d72d8401082c91725134e5758ef91729119e2548bda88a712a45a0429f8f1e1e443ab87bd053d01861f9801a808b317c81e4021804226e43708a17008a0b7c30c4045808a28cc3708a17146a0ffc030854b004226e451881b11342090c4fe84d30722401c35d843d024a160c2d9852f0a5a180c289851109d628a43bb89df0cc22884117845308ce0ef487644eb8d760fbc3f883bd09d5134e01089b900c228d45188045146606c44d086e1142e0ffc2a582430fe627f2022ca3509a601144d0438f8f961782022c0610dc2285c16f89df07aa0ffc2a587df071e27f41628045087a334c3568655024a02b446f8e4d13960b344f6438f86e21b8450b82df13be1f7c1c7837b13fa272c505855f87d6077c179855e89a728c401081b11371018601089b91462134c2c181b3142e018451a873b03961cda030c021137228c43858021137228c40d98a170e6e00844dc8a3109a606cc50b83d305aa27b420d817d04da0fcc37e85d307221f244788f8f0cf2472436180fb0bee282c03082c289a700844dc8a310e1628cc3708a1705be277c2e58a350042134c4dc45cb87fe0b7c4ef8a31004226e42e5881f10921c9c4f686818cf21a02370c0210dc226e20acc11d02b118664ef84d399561c5a0acc07b02b1008651886f70c32134c010824f0e1e285a37bc6f7142e134c30c83f300421c6451846f78332008430c824f03711866269802114621bdc30c89a08def28c451984d300421bdc50b85cb05aa1f2c4f682e50d12272c67385e11415) (q (ReplayFast.packedGroup 6 0x11a211ec23d0e610cae03b832a90cf196c60b48498caa05920add04102b61c4488440e781ce28ba421c17f0a2613ea15fc46108860afa419c83316bd1dce4218a4915550cae8a3911b0c461242139c18104e50a6e195829a86ff0dfc50a436f882a08341b74751841e0dba22dc5130ea105862cf84970ee5057e0af816083cb07946e943318d7a116a124c24906611eb631c863b045d18c60f28e7d0c610db61f18848825b143c64240c5883604b4676836d018a06b227dc6ff0b4a13ea142c80d102a13543d682ed19d60a12373c17b109d05ae2e8902282cb125c373415f82be05ac0b28ea082c337fc70c81611bf121560be884f812200c428dc5050a3600f2151cfaf0262047c88b42a180623c5a137c26f22cd010602090a2853f05e40a0829f03360a8c15091d8904f3404694407d80fa0552359c6670d6e088a2dfc58910cd15162bd85d4847f08fc3924475a07a01143c786e50f6603d2212c6b30849045624f81ac801705e41e983ff0df611d43e585bf001502e62a28644801716541e9857b07fe11d4669855d087a1f2405c81150f1a002c0cf47a18a1e213a0e4c3f3087619841d541c7838e072426a401b87de006a3cfc57f0a591df61f087a0869b077c7da877d069a18c217fcc1f0f01087e13683e903ee209c107820d042a119c7ef401181261fd4300874107d2160c37e840f04da0c843fc806b043e06d418c846708c2176442a820705fe004440d879e90d714246aa48699072044a433c3f30e3e401c19c45fb87e6199c2fd871e90530fcc333835e83ef09b420a81f6832303ec0c847df9f6e08ca368c6ff0fbe1b4c36847878f0e0efc4144865827a1b4c33b486182f60fc4012485989e215a42214831964a09848de8028905f04f433b471387d621620bac83102e903261f98712801f0fac480400d801e0034064882e90bb0e5429244e985e604dc5788eeb072e13a209dc401027500062d2800084e709cc423485b877e0ec4199485983be13721bfc9d90ef2266a09dc37f0275215e21a89ae90ab42342ec8231041e119a275c3fd09d5213e2c4920d08750f3e1e883cf13a921261cd8f148b83085c2e080d4908f10548384845932202ec4d540d18b220342421c0b71fc1210632c865d156120e637e8795093e16240bd872708de11c412888388bbf177c05a80b714b5177e68a899681cf039c4d380bb13c917062c485c0864b0fc4192452780a2149a055c2550155114e2bc845289d30fbc2ef41ef885a07ba25fc56b097d001600284e88d231a74348479582f62bba21bc43723b503d61ec80f4834f05f40d340b18e0a02c2143c3bf050d17ae20685ea86b30d6472c44f184da13c2244c59f09110b161e982c48abb0ff43ca44bf8aba12fa108c4430421137e1f584de8d571bf40be8aef093e167c0a786ab0b751a2e69a868b0c4a0c2a41fc13d0079190e232859f007a01d480086430a7d20f60a7803c907309843374837822a002a355c0f70b221bf428782610e4e1aa4355866e848b0fac122483185d220c2419c65916d120c616b82e1166120be23982168087010402144e9a12e13a2034c14f0da601a23fcc0090ff2342a416ced1105a4312122c80f0489084e8f782128fab1f140ee808c848b46cc12242138b76084c3ea41199aee0462416ced120711c9e3818c988d17119471e84650b3e34d439390ed0d1520ae00e8af8864b324406783248c7f38ac0858de88a8b151431f48298c020cda0cac413032909c61388cc6886f104c21b4827881a0622286c03d0a191e761368fd10552081c3ce8442900707fc3a1423184da0f94118480180ea400a3fdc009015e1fe632a89d28fd31b64237854086a30d443f242378a1e08dc85747e58dfa16243f7460b8dfe182a2ffc50f0bfd19f63b78147035a127c33e454588d6187c2a247df8b42361a3ebc491091617f482a46478b92191a3eac5bb1b2e06b23e7ce93020a38423e6c50f03ba1f140474527a1ee149c38f47c580de01cc89847c384a211ac31c848e8f830efc13883690d9a08ba05ec51501791c9e2328fd8829308540c781238292048a27ac59f09ee13d489d849d0e4d02f636680bc8e4f189483e4237846e14b2118cfdf0e4e0a4a116c7010cc600720fcc22d03f238641188f328f5f44a488e8e1882bf057c76f47ab97be403a3d2c07700da098a3cfc26d07ca46dc7ef479d98f208ba2b7c5c50f85086e2cf84650a1e44c410d90ae81cb15bc072443f887e1a46348869b1ed51e660bf879c8f0f3b0c14a477d83be32d47da47778eee37b40858e2e8eef04140808de48d17482c34546c9a12201d42388544864b0a441928605852e181414845238312198a072c56d01ca0f2a055c029042a02aa1ebc86307ae4312187cfd5061d03d6177812b01e90a3606d85230d920a323b9c71d08851d7e2ad88d08eb30fac47a475182623ea222ac6bd08a91ce6287853f00fa434239bc6d306d51ca622b80cd02b50fde13683f68e4f012c841468d9eda1a347b944ad87e61624287859f0d921b3c3958467095a094438f45cb877a172a38ec17f1ded172e2e580c70051009637f826d00491c661fe90d48dd71bac648437587220dd238bc07520011bae0bd858f019e125c375470b87220e0c385470f82a20524014470b871a2e7a37bc383161d1b86903909f0d7d0dbe179836e8cc7) (ReplayFast.packedGroup 6 0x4c0068bc1031a2f7c87e418d802600340778ba503821cf45e1840507061b0c87e85f701f64234137813d0cf20bb4845872282672d4c1648b8481770a7c16482ce802705f44388013146e15e400980bb146e00344ff87d310321d8c3578a1907b60fec19f8bdf13dd02ee0098a37035e268c006905713fd004e09980bb0e7a28e41f4800d13fe004c4d1817d109e28ac0c68a0d029e00f4511418d8af61bec1ec8405031a0bfc4f7418d85de10142bd86fb02560f640bb837917da1e043d8881f031a0b2c34b8757015a27840e98267052104ce00981c0817700340ea401382fa1f9424f8a230d8e00f2006c0130176155c040800d05be278205dc0bb001a004c253873d01de025c4f040bb810202ec0d7800d02fa268c51b89e10bce21c205dc00d0026155c2de808113c20b1c4f7400d826602ec00680f1051a0ef41838fae8267070405dc013195606bc25680810e99003600981d9083e02ec2d4867d19da04cc00681e90f0d02ee0098081195607640a6814702fa070414685cb017630e2146c081002632ac4f7817d03d20a3414a80cd0176234a146c01302fa195419a873d0cce0a3219ac081134628dc34882b7024a02b44278786818b106c29b81ac802702040be884f002603140be81af01761eac61c40bb93460f8c1cd81df1ce602ec056881b002e07d432a82b7146e1bf419a87150a3e1fba0fac1df05260ebc0a5825481770d342198a36802728ac06281af13c2035c0098bdf012d004e50689e1070603140d789a30ef21e2c40c865f146e004c04bc2cb13dd004e37e8a39141a101406281af13461de43c083dd02ee1bec1f1841102fa17dc29b8147029a00a460f82ed1a920f2c05d82db139a0e6c31880971cbe18b400940c590de02040e08a19018a28ac5ef8a0d06f6437c2fb814d10e6178c2d489e10bca0f440fa84228bc7020451583ed032e085c2bb85e307aa108c3e5880f0e1a197c32a8fbf13c121ce0c7853708e521c64278a2a90df0204436ca190e9b0b544f745e58c2628da1fdca1907f61794211472d8e5a28644f782cd1399155e0e084ad943221b45a580ef0dfe1d342b084ad164a127c2ab486d85c228623c3c3eb052a1e1c14845f3872e17ca17fc17706ee0bbc17f883a90a7417c14c419f87c2214c0cf400b85aa002a0cfc5950df6067a433cedd02ce384237bc3910ded214e2ca8f448d3319b435e86030a5d181e30385a689633e0c7be86991ee90eee3fd84d684330eec2c1850f08761e8430581b709620862412c3ff1049210e39f8eee90831abc3e7433d882a0cf241bc00909af1d0413e80930d62143c2cb858323e21bf42ba80330daa135c2a147cf87aa18dc2ae87cf0f951e6e2c1879a8ecf160c3b3435583320d520cfc1770cb2067a419c1b1095d11de803850f0e4e213c23b44af94ce12bc51f81b314be0ba44ca44af932a12bc52f8a67106629a439f82d71fe6296a419ca6114ca102c533825f8a12097a417c12b219e1a5a3fed05701022dba002c4970a0e16642e6800509f10d5e283858106ae111a3ddce3702de396a34dc5811e4d18d631a817102de37ba31acdfb02da3a7a304c8330cba219a1e2c8411556196c573428382fe0a0c22143b380121a6c6de405580aa18241e283b300121954482432d878600ac197429f960a0b6459940d1941a27fc14f8a37035e26ec0f683cd01a228e214fc1af137628344ff829f1472025c196429f941a27fc35781af13760f6c38281bb053e18d436081cd008a1eec3e7c54b23710a7e4ff837707b61be417784030d120a7c4f742cf859e2bea3e3ca370cb228aa3e0c4530f8e338a34bc2ef02563c4230cc1b913760204561826d081e0f940bd80cf1922221c30c8291024a2bb432a828903a60f6c176869715960ddc18687b510261b7a34fca4d1586415c5764697857e06e22f2c391071a17945d446918102178c1b189a2838f19641b1419f87c2189c1b182b7101a00d43c681c7033a20dc0cf443f8d2210fc34b869f1eed1d4620a86d50ea109061ee824089af135c089440988161654134881f0f1e1d4c0ce86c1105d0866326821884bf165420441e183c2339c3e084f107e2097a0f0c1bb03c213c407c81488e371c6c3a241e189e2078412fc3e501f606da0f0cce709e2080c136809f002e206c84190f109a2078475585f904bd1f061368a571f7d1e763678d728f2f17e4755472f8e021c0c11746d38da61ff47a686ed1efd1b4e35686e50ffa1bcc7a745478e5e1b4c2a342378b1608da398cb4b192a2862371c7cf021204446f4466987e2095410a8290867f27fc19f8a368b4b0b544f845538b3215d219fc33f14190de61bc85528b0f196c32c8b468a5b125c87c42bf882a0fc40bd826d0312324406782910c0a00ac0278799057d148e344841d1a9913161f581df0f2e119c42942ad9e321a2429641fb87ca3c6434481fb0bb21fe40338024854f09b41f28fdf1a16148a0fdc26d07ca104c37f85a50cca3c6434480f90bb20a9c3ce81fb098a0ab433486e28ac31e541e6452d80ce15820aac06f02a9149e2c4852d0a4e14a21adc41523ed087e0bd821e80cf019c1ad43f78b0e210a0fbc17f03ed09be0be83f6818f031c13746438a1e190a2c9c5931fd11b862c586e08c8305f432046a98b3e1aa21dcc3b90f810d6e1df835a866b0fcc19a4469964a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc60718407033606ec0a08eef0399003e0e68031056a05ec02a826d001e442a171c1b500a90b3e2ad9104858f1dcc42289b6816f02dc2554055951201541678a4680ab2a241638a7d133a015454583e90e820bc454684a905ce07348648a50858f0bc454684a9039a0b5416f82e514d60b1c53042a98b061bf428786bb200e02447344055950e267402a82e1095d01561548a7d15120b8c1788a8d133a291c77c8a6b081e00c476582ff0a0e125c25481cd041a01540f242ff948e267477c8a6b055229f4207826d096620340188a850ff2338c53985eb05f712a40e642f1855229f4544899d068a0b5c53542e395120b3e15481b314f90b1e6908a5085530ba44ce41fd85d226d20e6ca07039a0b8459e41cd839a2f145e881fd17a61d04503824d00220b5c5b841fd839a2f145e881fd036a29da0fec3e1140e07f48168bcc83fb07345e28bd103fa2f5439f850704fa2f3a0fec1fd158e19d45e841fd839a2f140d98bd0839b0ba45034129a25a1162070c0ef1445037e8318c068163037c5ba84210d5e1c144f780e1035e2ae4058821d1ecd038670b8a6e81bf27bc06f87fd14de05ec2c586d11725037e382807113dd02c65cc89ef01022dbc35783db0ffa29bc0bd890916ea02c401d8e7b109e2e3201dc14105de100c1c6880d10261e343dc87b5033607341a18d030622038406f86c503fa00ec09482f081a3034414d40bf817e0a6a14fc00701dd0a6e13d81b885330f8c42e429785962782054c0a907950a36171873084f700340104277982a03d2109caaf035e12ba105cac3035e29d20fcc4a91471078e201817909aa099c1d041dd80ea42620b5c16b22a107161c68393161906b634e83628353160424b855282e700340df4115801a056205bc279016e239c0598a8481e338ec0b38de081b7031c314405380a6036c0d284d281b706a4029c05301b603c41de83070a2e431206dc0530b46045427e4053801a044c06386a10b4644c40a7850f00a60ec40d981a309ee16cc06d90d71f560b0c0ba83eb07e605aa063c31f00a243ea029c0c700a502de05b88e6818f05cc00685b301b5014e0068173018e053c02983c70b4605f40f1821d036616cc0d185af09fa217c244849f093a06b40ee81f900a243ec227862d041605b47378ebd1d8a0714757420b9bda386c71281c51c1907e60ee852b063e09ec02790d70c5a35620f4c39b065d078e00680c7029e078c0d983a283cb15fc3f741e3818e014c0f1814f0b46068c27e885f057a127c24e827683c700340b985090c8a0254063814f00a609b410981b30b662a0c8298b2320d62c0a0b9c6f1018f0034063817304f90636258868d0d1e1a4c7bd4173801a1dbc02983c702fa16bc26d40538b46014c2b68571031a13f2029c5a300a6068c8984053801a06cc0b9817d079615342d185bb09fa13dc42f876f0ab2127c89d85b30a12051c0a68029128a1a9c06d81e3105a1b642b7861f00a607a40f2829b0a5507967cc81e5012a07e43bb89c683cb07947ca41e9905605d2029c04d00a60a640ba41e38b76313c16141d9a3e62fa20b9c173001a076427b81a3018e1fca0ecc00d02e616cc3f941c182c63b7a0b9c00d02fa0f2c2d1804a818f16cc63e404b82262514898401387e20d22006c04b02fa031c3f2849f02e60704006813523fa06b2006c1c102e6012c00680c70d5605f43f2849f07ea1bf42c58727042e19bc00981d923fa1dba009c0c7009619bc0be858b0e4e09440d780130b461e7430b41d982fa051c0d285a9231643ca0e0c04b018e20e4287818d834643120b9c0ef0025031e02581af0c96004a062cbb10d5e302204ccc0b0d862f42025c01300961c1404c806900e1026642a80c7151e026406283770382012c382801301de19640b98a970b9e32ac21680b701ae171c72d417399c6203407782ef07b61be420282d714de03ec60f842d0aaa325c08087c0818f0264062804b20a21e143da86af01e90316025809920ae29ea04cc013001a03145db809921f90316025800d14ea372c0094099801a29d40e0804b0026031443d8b388097012c04c81c110aa304c00686fd07ca104400985a302fa0b5c5c680fb03b103161f285f701f609b43d58147029a031c15480288133012c2d1817d02e62d945ad86fd0131012e00982e10026012c25180d7016e06340e080ef085a00340be8b65167204ac280838d1c66395c16b82e70eca2ccc57d850f0fca162401e80fb018a12743f181dd00a21f0a0c6c04b095e05ce1708012816f02d405b84ae8097004c0c6804b02e6078c07d81c1002603bc39e8cd703d204f416b803d170907a616b8b9b14de1014361854483c7004c077818d009605cc0f181e9047215ec3c287b50382104439e876f027a335c07a86e50baa100485641e98b9e004a0f1c3f30dfa00342d1817d083607040ecc26d211a0d4c1a8417381de2f7454a837707b204ac11c80b5105e1e140e9877f05d22fdc20881d90ede10b409e817301060214596825b00e2199440341d981f6380a025c01317be380c251801301de070437e85bb01ee10b4215814f17be105c0be81d90d9a1b54233804b07960d941dc850303c60a546d685390b1217ea025c3bf05f20a4c14b804b077907662dd80f7029e2f7c20b85a306d60da41df82f905f607643b890e883b3082c23384d0831b) (ReplayFast.packedGroup 6 0x1e143da8099001e01540608c0501261ab406d80f50399036e05b80990f0a0304602824f180e024c35681b315b6102c20686fb001e01541ec87b50f0205dc095838d06220ea441383990c662c7416d823281831e2c40c800f1f76015205bc78b10321e047c7878d0132003c02a80c10e7e1d047dd8c0d016e07340d98adf106a1d4c8f591ed01ba1b0433c8b87211a16345aa82db164102de3c680b70131030604c87850f6a030406d80e18a76026206dc1cd0b2e0c04007805501ea1ab42bf827d0a1e036c3f185c90b8a19dc8988da50db1031656c88c315bd030604c88430b2e1e2c40c8781001e015429d80c11de6289c7dd83bb181903060078055025606cc4da8ad91f7602d456f84d70302336c1b08c88816f366c0d98ade813b12a404e4099817e003e04c81b5001e05ec4278c02813300d45f2800f0a0e166401886eb00772d141708a12801f003c0ed800f176200d45f281af15ba2ff406080b7101a3e3c04c80c51446003c01d82d7170900ee0078bfd018202dc01a8be5035e2b744068f8f013230241738b1f07b6255c14e80e100760732070c1e105c22d4a04cc03517ca0384511873d18160b9c77c8753163e2e1484e8098818300d45f281af15ba196432e8c0916a60384511873d181607b477c81cd170a103410f8eca816f003c01a8be5035e2b745fe86df1812038439e81331815003e0da800e813b1ba40e6400f806a003c5bb82d7006a284a007c035001e284a039c50f20bd003e0bd809d016e003c01a81b1159e030401885850b3216cc135827900e62e9c15a81cd028203fc33c868918ba2fa207fc4f708e206ea039c03517c22f9c2bc83db19c620543f58073006a19e434481ab17d101ce28084f91cee13dc24a905f00e6114c74c80ff1c3909e6135809d0b66003c01a8be117ce03041f88279174e0a0423490fe850316640188585015a08543e084950e3a41a48ab84f884f3027400780c110a209b4018858510e6004c7cd84e284d70274007803517c22f9c06088510b320fc4018858501f2098487f80ad042a09ac5d38f9b19e509ae3e084950e3a06ea060c03505c22d12007c09d006a003a05bc09d006a02dc007c73b0e82003c5f440b7836a00d45f0865917cd027601a81b51426027416b8b76813b00d40da809d1fe62fa204ec1b5006a003e0d88acf006a003c5f040359fb60b7c17480b7144e00d44da841d04f2027430886ff07fa3e8451283d5018223a486a890706e227e426f81cc818321841768279083a184451287cb0f66203c0138a1f1922033c092839115e227e43578d44813b09e42188055006a28942be89db136a09b417289c705d627e47da81df015a10a43c44035853a02dc13c817d08360ba44ed8a2703621bfc03080551f4e28940bb86f920ae27e415a8373039a0bb41fc83270f921f2c26a8783101e11243d480270fb200d404e865704d603020fec3970abd06761ff90d50f923e3c1c284210b2a1d4c16c855c816f0b9405b82e9138d02de05b81fd033908e62ce817d1e2e143c33b849b1fea115c183419d80aa067413c82e91fb614d44da419d84720a043c087c9101a0ba416f8805144a276c1b884490f523c74056830903390a063198278847309e41408fdb05d20b7c40289db07e619ac690826d0526077c5d0419d869a27e205bc3ff033a08e40e6837d0d8607f402a83d30bc220943e4854b1f1e0ba46698bed0e4626d405b868113d107f613c81b1033a07f211ccfdb033a07f42108bdf02b1067625481cd1fb634842ca83ff082a0c4c10182cd04721f243c68f8f21ba06743a983bf1b3d0b361c382df166909e61748a2281bf037c0ab86db234e3b9a11cc8e91d4a0f4459a41338472003c13c8133094608cc2cb850f0f461e041664239801e09e409984a304722894119840905c508e677c800f04f204cc11c8b551b960b8a11cc00f04f215fc09984a305f608cc2cb850f0f461e0417f82d304720b8a17fc3e5094610d41ca8f710a4a2e1c09b8aa500a90b4e5b5909d05ce2c22166c4a30e821fcc0da80550af620ec59a89f900220b5c5b54233837600845a880111df22e0a007c2fb04f204cc16e87c9001e08cc7528ef9142508ce16e878105a6276c4fc8a13059a271c2f98125026e08cc02a42d38332038c42686c102b2165c39c82d3174e2d140db814915e1003e0078fdb16ed003e0cc813300620bfc00782e9174e2d141e482b4801f0cec4ed89f9001e284a17fc27905ba1f2417f8ea514250bfe13c813305ba1f247528b4504f215fc16e8781047201540bd803102b2143c2cb8575060209b46908b2507e217c47c884be85bb1654205878d1f1e403439282d9827a1b04152c67702b109e60998b530aca07b40e68a231df22e1469082e7163d04ce099881f0f1e09e42ca8a2319fa2e148e182a5039a080c197427982661e3c806813d103e1654205872523d61b0436186790cee07340ac802119fa2e0c16c858d163904ce17f878d0f920b742b28a231d4a2f940f681cd065e288c13c909d02650b7617f87830ef20154407865f05ba1e4c411859508161c941e686c110d10b766048a25036a0b745f3432f85b22c7a17fc7830ef20154407865f05be128c19782ff036a2f9a17fc031201a04f46cd81cd05fe0fd42c5817b079a165c28786d50aea159c293432f85c2288a17fc6770799)) (q (ReplayFast.packedGroup 6 0x2832025ca3900be28dc50c83d50096283427581151375017e02f80970bba00d2025c5950095025e506805f053606bc0fc89ba80bf00d46208035053621b4578829b22c226ec50c818f053600d41f68591032e107c0bd900705be0b944f081e70516311c2624035806a015613d81be809709ec4dd403581a200d4010829b0b1605ec368403583aa092c14d80d10e8600d401dc6b3164a162c0bd83cd0ac2143c41c87270b3e127c38785490dba20c201aca3913c2025c14d81af1376034484e8388801f09840a14009884e10ac1e54005800a003c02a8009006a00ec5f383e1205a00d40048a12800b002401a8be1006a00245f285070b0200ec5f3800517d2003c02a804b0f1620643ec86551e4e069c0db404b806a00245f2800f00aa00ec5f3800517d215f41f0818b015a404c0d3805e807700d4004800517d22f9439d858300be072c01d4005806a00245f287211426012c356809d174e026480380af05461fc40598b77000a3be41de8ace816700d400480af17ca003c29a81b6815f002401a809d174e02641f7804b0d5a149c2878be28133002404c87210e8902660048035013a2e9c5f287f317ce14ec04c409d80be05f40048035015e2f9c37e830100961ab45f2857f001e027428780c7109e149c3f18641075a363a057c6af0097002401a804b17ce1bf45f2857f0e42017c0be859d013a143c2ba80af016e07640598ba6816f143c35d83ef200e0c7c25e85268167017c04e803500122f940be804b17ce1bf42bf859d0a1e15d405781cd001e01541ec82770a96101411f40af829e16ec273860c813b00d40048be280bf002400781b68097012c01a800917ca15fc509800f00aa00c478e880d17c6165c2878c2119e20b745a28125159e08e487d852b02fa115c29085d30936017c1839130813300d4007800914262f846e58054809700d40078009142611143b48054801302640d9804b001202643fa8655049e02dc04e89f9144e07b40e6802f906e0082004c0990096024c12787f50e8202dc04e800f0d6200241268467015e165c237811322621b5485a8673025217fa004c09d0132012c00482c9049e3be45ab40098132012c12780b7013a003c02a8009005e04ac5da8133175900be0178099001e01540c38241170200445a740af980e04cc5fd4009809602643a080b7005e003c02a824d001202bc0958bae815f003c02a824116a1002604c87410fea195437e859704fa12ec0048f16809702dc04e802f0132003c02a80b307b2414441d812b071a153c2bd818517fe02b4062824116aa0f940608b87081e09b47ef80af0522074c14482ed061a1ec40f181cd180a0a9c2cb901500950306062802f001e01540599051107615ec5ff809d0132030429d40c5805e003c02a80b320a22892059c0b713f2003c02a802f016e2ecc224809d013202cc59a80c50e7e2ed477c8fcd16d5031605b800f00aa00bc5d98aa501c22eb2060c73f1df2303205bc0b7013a10e41ca840d013215fc017800f00aa1cfc01880c10f5211241048125015a301c14c81230b2e143c7b8812d0b66289c3e680af1182046c2f58b571a5a0952060c0990e8230140628bff025a0302062c0990e7e1d040998c0c818302643a0873f181a30142878597006215fc2d98455144a3be45c3800302c2448c2968fd70ae502de04e802f0132003c02a81cd016e04943d480c10e7e1d0406d40c1801e015401780b7024a1ea43f98099144a061c29d8bfe816f02dc06087f30375030604c8741037502de05b809d039a100c04c857f005e003c02a90fb0a1e1aec06080db0afa11243be80ad0f1e05040cd80990afe165c0e6809d0f9a03142d98de281b712a460640c58952289a060c57f0a1e14ac87d859704fa030486b862b226242d42838128818309f42bf850f0a56165c33b8739216a054c094817f09720a8205bc0990e7e02dc87d86bd086d02de3ff873f0b361bfc2bf83e321c21ad417b86a5066e0ccc298822507361d543fb80b70766131a05bc7ff0afe1a9468584fa813b027456f802f001e01548288abd07c6112405680b7156a103c4da887b1552000c1368fdf1a1607ac14840b785ae26d204ec0990e8202743f98abc813b02643a0802f001e01541ec883b025615ec0c28ad9049a0304554402f813202dc01781b3013a2af2017c02f0132093c05b87811f1e1e3404e8bb5201a1d4c09e86c10cee2eba04ec0990e6600be05b878b10321e047c78099001e015407a80db0e7e03fc017809d176a1fb45ab842d0006289c16b8b88805f15fc00780550fb219541f08f1d00622af406287ed0b662aa43948f2701be0f8c207826d19e6000c221829307360ae401785cc81bf1cfc5708ab51fda19ec372872281b703d43c0878d01b6037c56f8ff3170e0bc451240df8f16206400780551e3a06ec356809901b612dc2bf827d0a1e0c7c66f86ef1b7a136430540db8f16206404c800f00aa03fc06d8c0704fa189c2838c0081b71e2c40c800f00aa03fc78e86ad013215fc07a80b7013a2af406f85970f9a26d40bb836d0736036c55a82c9155105de54f8393010a1b943778e191c4e38841ca86472271037e07a80b701fe027455e843901bd027605b87830132003c02a8409013a2eba07fcc0d01ea02dc3c18bb3013a2b7a07ac1b30131036e0ef909a818302cc4da40b7816e) (q (ReplayFast.packedGroup 6 0x7a402d89e283d306744d5822113b20e44010803505ba1f240f488e8833b08844ec8021033a278c1ff823283d30f3c30981e8846700d437e817d0b06024423b89dd13aa1874419419d844227641ff8391006a00841ea8423030e1f2a019c22113b2008401a803313c61b2c1c8819d13ca0ffc21187c90f960b7413488331355067601a8eef13ae241c3e5880f118614ec4ee403384420084019819c845b0614752419d93b21fcc4ea8035095e08640db89e502fa0ffc30e884f13b900ce01a85830dfa08844ec80210b2e05ec1fa82c10fba180428787f30d6206c42c9857513aa0f3c4d5803303ae06744f24221806a008411089e3036626ac12789e50952275c01a87f50caa20da110c0350042088401a857f045a279439f87d1000908b601a81b5081212ba112c41f003508860d989aa842f05045894099a15e0c2c28b85150132110c3648463042e1d120cad12f0441043e17281668073396c0878f43021638542438f4909063cf401c847d1e82121c0ca8f4880731f847f38038843f0eb47954213885a03d2107c63b0009082e16f89dc83f7141c34d41f989de015208ac6bb022907b62cb9147057a18ba054c0a90ae907a61e983d1095d079e0df81cd83ce07343298223058207a400386b70d620944230820f0daa10b41ad41e985821cf4774803483cf073485b8034839b06fc16086fd0e7a073455c8b9b095200ec5ba41cd8582088c1fa817b0ca609b402586fd081e03840e686a306be11843bd822e83ab2b2c390803500e2012c57480ef0496185c0bd86c3070614cc3378ae50a020b5c55c80e1211210b40ea850d1e8d076e2a5902083b30b9c16b82e115462ae4278821283ab2b2c202804b15860ddc01a80ef0dfa05ec0c181bf085a1b0c0ea8f59128a0b5c1708009157209b410941d58676055c361813d0d5a012c56184a50f7a19bc410871720022fb4391807b1f0a2ae20c8c03501021a7a0b1c1df0f0d0576123834c823f175c7718d1282031c443af40a1892e141c792884b0b7214ea01cc5e9007243d204cc11f0995016e0c2863680630b9c0c5805b00620ba458d80a104da09bc2df8667032100c60c5817d00b60ba458c80a10132415c6e58b0703b60ad41c58030813306c404c405b80b6001428481d881330b9c527405b8316016c7fe826d0141016e05083a3000a026402d8dc1007a056204cc1b707e209b481580990746040407c8f0d013a38440b190cb02da3ac202dc4ff03aa079c27f81d5000a0cac0f4809f0142057422580cd091635b402d8079045a00a428981a882bb062c050826d000a13fc0ea81e9013e0ca407d80f90a460d840db874501aa21dc0e6815c83d7063c06a41e989fe026404e41e79abe1cb20edc2e716290766396828d04da3ff40df4163864a033c04e404985d20122080c1d51d26040472b81b7031e3ac481881631db907561d180990dc5057687d815d0f3d07361f987110671062e1748166816302c45b740a185ce0b841748af280930b9c54e403f822e012401f80290142449c0c5906683970a7c01a41a7859e18ba0cac60f08b9062e1a79126830f06c413484ae830b0b743e44179836a00d2057c0af041505de2fe8e3882d3119c14a416782ce271416889e682cf0b9c16b8b0082c30f04156414b8552012a0a1c387108104ee65581fa82670f8c0f440678782019a023c72f008d03462c480d0816702cc24c412d876a0cb2094c767009504563cd804a8037006c025410d87b60c3a084c72f0b85041e0ac824f037502fe05f88668207100c0a081030a9611d2081c2770dca175207fc00702b247c40dd40f581de00d2070c26d07ca103c1e540d581c20352076c0ed013b027470940ed81da04440858e3481db05bc6fb810f1bbd03860b48634812f03b404b810d1c55037e6fb81091bcd036e1c88a1481ab18d40b181671be903463588a5c817f05c405f40c58f5a0992060c493000902fe0b48dfc816f43dc30384588167160c02540b181622e62057c183017d0276088810b1cad02661c986f6812f041c0818de080bf12440024055891a0012025c081006b015414d805f147206bc4dd803500960e5404b828701320c4c4f74099806a0a6c57880a107da012c179839502960a1c09b83cd02f60a74427875b0eb2035204bc03500960e5414d83ed02f617ac09b832c80bf00d4025829b02f60fb47918267072a0bcc578813709d2332414380ad0a4a28dc35681df03a602bc4f083df1e95009e2f78026809700840b98097085a0a6c0d789bb009627bc02f80af01320272057ca37006a0a6c32d87c7118e278204ec035053628340a0805f146e02743c887bd015e28ac4638296815f017c51b8a0d006a0a6c2bc865f11861c1c4f083a70d5a329c09d85ab1399027609b903d079a152c38386ad0d7d026614d803515e202b42c5813700be28340bd880d102a1e343f5903d079a15442a5884f14561f1c25a8441240d012e14d803515e202b409b8a0d0706012c0d789bb080605e4209805f146e1be41f6800313c20f7c32d8099101a0a141d481e28133012c344829b006a04dc578805f146e230c3848a2b0d5a33b41fb885b0629025e04b804b00421b3c8f485a1053600d40bd858b0a1e482c04c819507360cc204cc04b004247a43448c38812f012c20987350b420082025ca3900960a6c0d789bb0952) (ReplayFast.packedGroup 6 0x1d0c125808107ce0b845a1804f027a335c13685a102f643442a386e0809f03d41708b43049605ec02780e119ad013e007808101ea10b403882e116861d0c01c8cd7003305ec2c5872700320f9c0d78665100203e432181951bf500ee16b8081016100e600781ba803300640d7804f02ae06d401c804b007500e600c81af0072055c027c04f02e2024201cc171036a0e6400c8005001e02440418077014e20242c781e10b8e32b401c4083873206d4048804b00320014041800f035e064c0c781050166202404282bf03c102ce0b68e6a814f00641f381af00ee07740cb4091810607ac08580f0810b17d440487470406125c28281f304b501c61c683831749019616b80b0809f06d41094019800a02e405381b50106003c0d78081009e0194232807100323d74048869501660544334407183fe01c2032c00f036a02140278b2d01022c3405c80a700ca06bc55180dd07ce07fc07c80f3165e20d43c7880f018e098409180bb0885031e2bb87d28177065c0658bcb240d019602781b50175013e0da8081000a02e40538083001e06bc1cc8065018e03bc02782030435013e12d8263009e47d2077c399010602cc0a8810b01de42443a38203217903be65685c70f75031e05380b9000a06d4040800f046e02460d7840d07ce05ec0c7850f007a42bc767835d0daa181439783ca80cb163c0bd81cf012200ac0324091873214e412d820f0c461cbc04840b9836a02e2053c1b5014e02e607a842d0172063c03bc17100ed02e60da80050102003c11b40a7836a0014040800f035e029c0598e3f0a2e1b8485740b38106084c06a40a7800a06bc38b803c814304140888e6c80ef020c082863e8077003c1738f2900e20b5c05881ff0275003e00781b501dd003e2c886fd035e05ec3a0873d007601dc14e840f03ce02cc33380e104da03e4079800f042a07dc17e8121023a118415d8c4f0d52001a007c591035e003a03bc741035e01dc38880c680ef16441f3871f035e1d0439e804b01ee00ec18180a101f6001c053807701fa01d421686670e82040c12d80b882070a3c286809c81fb10b47ae87a50205029e37e80fd014e1e52081d1b503de2a8c5978ef9160903ee0d7803b0dfa01b407e80a70ac103de3a090b680771d040d7803b018f0b5c0e6403b8e2202cc33387410e7a1bf417382d7018e00ec0d7818303b20752063c17b17362cbc428908d01c2185406d82fd08c100ee3a083e70076031c2078851211a1854136867908c2317463c821701b715a41028028818f12a45ba403b8dfa00ea059c7410e7a06bc17090b71eaa2abc5b3909d1d9902860e2838d17862b0c3db8ef9213a2dba01bc1b108ca00dc07b80fb0346028405981fb088e0d5c02685ca8167145c317406985d21692030c18102fe00a2017c3e1003615ec01a86591186205c3b0802f035602cc0d98061003615ec1f08659005e06ac01a81b3059600cc16889a900d2415c4d740b3803615ec1f086590356230c4068f8f016610146e440b3806a06cc4d8402f804200bc33d867900360f8446188170ec219642bd8183006a06cc1b182b7203226b409280ad07ca42347ef826d081e20ec1418291135e43ec18e828880c326b40c18363203204ac42b402f805e006a02dc4050e4500be205819e8037006c50a8035005e28bc39f8329000900be03089b700b628b401784a9141100be01789fb003628540bc899f00c208244db405b805e27ec00d8a150e6600d200dc42101b6006c02d899f00c226dc1e98421006a0614474401b945e02cc01789fb0832006c516805b133e0b7c4ee81fd05ca2722059ca2f005e27ec504837d004202cc08a8a2c8167016c4cf83d300c226dc47487cb04d200d202dc02f13f605ec03089b70722031c51784a91412016c51686fd01661f2447483d1030d02ce01789fb0722031c517805b145a1bf403089b70952282417980210b2a0fb40bd878d1f1e403441a91c923d604f406e86c10cf210940ae8273108e0dbc13a8751067a11cc1828d650165016e03089b70842016c01a40c7806a16140bd8061136e07a450486d1004100be0178a1500c226dc01a80c7133e08b451781e9141210643088a2d0286219401040c7806a01844db802f142a0ff43ed8a2d0e321f2416e8a2f006a1cec0c18219004100be03089b7006a06d44cf810320ae282451687f50caa00ba030c035036606c450a899f00c228240638a2f033a28b412e820a818f00d40d980db142a0ffc0308a090362267c1e980c713f6090c2a588250d8209fc0ac40c7806a031c01a81b3142a06c44cf80db145a15f41ff8035087a0b1409286ad21f606ea030c0350362267c0d98a1500c228b419387cb04d20082030c06113f600d4063c17d0dfa00840a581e5093e1aec2878863018e0c1a030c035036628540308a2f0362267c1bd83f907a6090c2a586c31049018620f803504660b7c4ee8061145a17843e58269020d08ce01a899f046606c44db4233933e07a601a810703d228b4210833b006a0dd40a087cf02861ab418d89fa83d300d4308841d02b9067682b89fb02fa1bfc16f818793ba0ad40aec2d513d501a61cd815c806700cc11089d900420e440ce89e5006a1cec36589e300d226ac31b87cb101e09a446184af0dce2772034c035036201a40c384af071e275a0cec22113b20e4401a819d1356)))) (q (q (ReplayFast.packedGroup 6 0x440528231064217e411a87971c4619b407085d91f121334113914681bf01fc26c91dc8143028406f41038ade04242e340fd810215d207dc039010603e603b81b681ef144435080ca80070f94136829100563f7c32a840f1616000a041c08300ad03d604084f2805f26fc4de802f1321019e01680671e4d03ce05e822e81e3020402b40ef85aa270a055c08300fe1f3201bc083006d01ce28780d8808f013c055862b008d00de03f8072801b00dc00640e9845a003206ecfeb0019036e0d3800c81b345dc00640cf9d5a0032065c79f0019031e167800c818706a400640bb86ae003205cc25f001902de421800c8167086400640b190d60032008c011001902be1a2800c815719dc00640a78a9a003204dc32900190266089800c812b1f440064093863e0032048c2290019023e87d800c811b024c00640878a760032042d0e10019020e2cb800c81031664006407f8afe003203ec73b001901ee0d8800c80ef1d0400640758e7e0032038c1b3001901ae285800c80cf141c00640578b6a0032025c5b3001901162d8800c8077161400640398b060032016c5810019003e00c8159001a00b4007801907e206c42c2803b21fe004c2708045041a01ec1ce8038808b003410a81490a2e07b201dc00f007601fc03d804e807704bc10a802d07e204d401d4039a22a0352011c00d08ca008a01ac509001900b600782050ad200641f8826d02f600d4016856b0ada0f2c15980ab0a2e0562016c00d001e00b410181b1003208141038039189e1b6c2cb90d7008a150428c8152808b0034016800f04061b6c2cb8019073e15a42c2853d009616d40228744809705140354039801a00e40ab85970a7e11940024039801a05642cb8542806b0034016800f04060064103820507e209b40d883b707860d6401a879910a2036a01ac00d07e243fc10a82fd0db20a92016c00d001e080c1f881b102f61bfc20e802521260d6478c80670d12015c7fb400f801a012c0078019073e00d4016826d036201c43d78065216a055c2cb800504a6445401c4071801a003c00c839f006a00b41f881b102f61d142cd802500e203548448f1880e3424c0ab89450b6e400a025c00f00320e7c01a802d04da01c43d7804b0e3501c60068005001e00641cf803504c6083c01681b100e211ec035848102ae165c287853f21420c7a038c00d001e00641cf803504c6001410783f10362161488a8fbf00e201942da859702ad01c60068019036216140169115001e0fc40bd87451f36009408f80d90cda112c267406b801a16cc032c61b02e2448202bc00d0b0a05ec276862e806b0034016800f036200d42b483cd00ae132c0378117046e023a02bc3cd006a15a428783d6809710748544035801a003c016801904da161404a85230e8a1f42016c00d005a06c400783f1079a00d413686fd02f6006402284cb023a0f2c4148057043e095c1118117008601bc047804b0b66026484a843e80af132c08b804300de023c02587110cdd012e1a0800c808b0f340068839220d00d6006859700861f14046402d801a01140078019073e1c2c3a783f1034206c414e8159006a012c10e856904b6013c089861f0db2435c06885190b4e1d240a98e3f0386015c37180651c1e395479f8e91005a026c043877501d1019622f87e70f4e1dac40e8e091ca600b4043404fa20e0032025c00d006a06f40894035801a013c02f85090069011600c883902b100d600683f1164a02da007c00f006a07dc42c4035801a003c0fb841502f609b403583f1006a011487f821500ea0d9a022c00d001e00640fb817b04da10541f8818903622c9435981f104da44540224035801a16143ae800f07e207dc0bd826d082a062435981f1006a01161088168806b0034025800d001e00641d2836b03ee05ec136841507e206242c290ff042a00d470382c3047616b43e29024806b00341f881eb21fd003e0068035192200640f085db074a0fc487f80c30b0a004c0bd8045001e1c3c39b400f801a0fc401a90ff02f606c400c85850026030c64881e1074a176c0228025001e03547038160801f003417c859b1e1e01f41ae8649206a16cc34287d7001e017a022c26d082a06243a28d6307960be403280450f7e0d9a022c41506d6057c36b8e070089019675d870f0381013e2478004809700640d89114806b05ec136841507e2062401a81e119ce3f442304035826a00d2022c625058500d601a83f1019e00ee13691b71f7d00d60068019074a05ec136841507e206240d89115006a0dac1b282f90ac600343128045052a3a045eb803a808b00343128e651d56180c01dc31f204a3fcc36b4035800a003408b8323003206c488a841504da00e43df8035058500e600683f10b0a05ec2cb850f0be2214a01ac00d036201f428487d6803306d4006c00d0069003e322820f0c7900360e5804b003200340b9800f007600e4565403b801a00640b980f5001e1cf40c8817b015e0e34177858b23ba12541f38aed0d5e0b8455782d71572186457286590af21f0408680ad03a6137201cc0f50e7a01940c8400f837203d43a5800f0e8500660cc81b9037e00e407a842d084e0204007874300ee01c4027814100763c64360801905c22d9459c86f907b60bbc02281e303b5006600c886080ef00e4007808100cb0194007880301e9013e01c800f01ea) (ReplayFast.packedGroup 6 0x4c3a240438076025400c8745072200ce00a80138066010c0098051016100ce01d809500321d1406f8795007a184c24f800f0e1e02a200ac03b0032025406f80350f2a00f435c849f002a1702017c03b079a006404a80df17f1001e00380050376066400881b6800f001c0cc8005006a03ec03381b7005e02bc05b402f8a3600842578097001629c200ad115026e04d413080151cba01bc03d402d80fa1e8418b80d4800f001400380f306aa00bc24b8993005e2124056802d01b60adc0108b68805b00bc03a802c805f033c019802f0306035c2e3803501b618240138e628067036c0678c1700a62d7a003c00701ee00141aa80db019e00ca06dc067037500ce06d80f701f2038482b8b91177600cc203809b085a09143c7819b107e06ea070c0f701c103e607b805b01c3036c0dd80b700ce002c5ce40db81ee060c0cc81bb012f01b4207826d07ca00d4232809701c20ae426083590795025e13683e50462002404b86050cd9033e03a809a816f00d423280cf00ea02dc40580da81ef0014079c0390306066407c8094800f001c04340ed8ca20012003c10d000d03a60ef813280af2fbc5a38a7f0b0e015a073c4a101f9038e39584f681bf1bfc37e8744815319fc0854081810202a2052c0810149027e040809e80930204158400180920002018c0310001034607680008143028400040b58dc6000204ec09d0001025e040916e80f7025c000406d8ff60002031c7770001016e6e5800080b3046c0004057855e0002029c87b000100ce0718000805f02d400040278a020002010c2e10001006e174800080170b5c000400380020b8455340018042143c00280270036000c000800b00ce119485789b300a61b040a78a050cf2016a013c8630009006e411879310421ef440f880f0f06000c00087210016044400d813d201a26cc03d814f0346266c1bf8a050c4e101450d8375000a1b0c1a3810b05da09ba001c11100e200640008721004e000c0174027800a004603b809a8007043c01040018222006c008800100aa01dc51d8659003210b44d382b720ae02b40738a0300060d344f982d113a100060088019000201d40888027044201642e380af0222035c00d8e670596177a013c01102221fe4040807500fe3e7402b80df004100460058a1d002201f402a40118016286c088801b004e266c31388170ec219640db9057056e071c1bf8cab13ee02b409281630021009e0bd807b000a00d40ac810900da01cc232803d08a204bc26580628017008404080270a1e00cc2e8846f0a7e1b543678fcb1422034400580531361034604080330a1e0444237853f0c3e1b3c2e886d51f9610842b7874500be0632019c4210eda00cc287842101a2001404d80350d72218c23287450e5613dc03980530e2d03460198421000a033604d81090e8900ce0028033107a10840db8081084203a401980d10dfa143c03f817b07ea15d4066856720090336287864d019a17b407940e981021bf4287807f0eda06dc2ba83f5058219341d540d180fa3bba019c0810a1e01fc0138111006626c40058a1100fa0414083834b0479002e08880270722108400d800b01d2266430989f48067108403d8033016501a6040850f0fd24342013c113004e10840ac833b006e01a400280b381021bf401c850f02fa15d424f86b910c602cc07b830700a20342059c6b908ca3f2c0294069884205640138113067643bc01b850f0c26003c00288631016042a01bc08107e6143c01c807d020a1e842e8859303ad00ce03e80b2804f0444019801b00f6009c019817d084205641fc8111003626942bd82431402047408a8a3b00e60012019c42105be00cc0db8111084205640bd80370036009c1f882e500d2273c57b800e823b020439084210e8a01fc02f8056822b044400d8125026e26943ef85e082270b7c0194111821a0082087c0670009043628d800481a71c4c007404d8102013426380d2821700d434540cf89ea033a084c07f0da1041e00081b6820b01f40e440ef806a34d2070c0351f89035603e843a819b01fc90640138076004a063c3eb03e902a60c080a8818701dc3f940c196f20b5c00d40bb8a5214bc289904281730014003809a814f23b40aa40a580fe143c3ea409f80a2180c336807f024e147482f4011831600440778166810b022c044802880e701cc228806d80fe1ae439384e480cf102c05c402d805a025202fc0350009015604d80048083144c06c401d8d42021200bc159011a06ea008c21d021d002604f8019003a36b4069804d0182007400c8dad00e231cc06b8011013e034c026823100aa01042ec828304da432c00b85f9098610b4004835901a90156040916f04560152020c79703f100760388019003a017c033806d0082424434380a480cf017c277801d0992018e245800480bf00742648497005a01c400c8081014e080403c840f0506017c020806300ce02ec2fc84c309da031c03b813f085610b4745864f1a92113480180d48177007426480a7003201c404084970402017c02080c080cf1884060405f881e01e414590150149007624b80710032020403380bb009a007410084ef00e2006405d8067009a0074848806d02ca05dc02f401d8506007422180e10242030a052c40f00e20f9406680a50cc631e4221401780e2006404080d7002e206c63983e50ff2)) (q (ReplayFast.packedGroup 5 0x1724023401385e6092407540118016003424180930171003e0528017001b003c0528007002a002c007800d0d42000c000839b00221af400c801b003e04c417a845b21e203a42e380128037143c03f808901160184042801b045e1cbc073401b88d61b540a9804e802b002c007800d000201fc052850f002a022c06c801b00ee003c0058001001a01fc00a82ab0045006e0058001010600643398048801f00340058001001e0044067816a8023002c0088000802b120c84f807701e1003e003800b0002003400e840d0d42000c06183e305e61af41ca800f01d605540538811003e05fc289804108b60064074812d02060134009c2c7078a1eea007c05d00ea10ba006c0b90d72002e05580b8800701c4000c055000a000c000803502b200f435c84650346038a001c005007605640098001800e003400d8a450002000c04380050042063c00a4003800e006c00280010dfa0034522817b00fe0564309850f157603f41c68033006e00b2000c043000e003400d8a45000200bc0024001800e1bfc006801b148a05ec0018b2507e200040058ab3001e0094136841d19e6034c09b83af03be0c541388698804301ac043844b1f520404297400d82b200340024001800e00c4000400d801a00840c181b7004e00f40d1814d029e051c1cf83a3044a00e4042805300da1bf401f4039801a009c0c181b7007a06940d1814d028e053c1cf83a3004200e4025806d0dfa016401fc03f070100e601083ef00da1bf409480dd063218041e5864f0ce21a0c145808b00c5009e01e805700a2060c0db800d0042068c0a6814f028e00e413280270096018c06b828f019100e60c181b7028e068c0d28057001a01b401086fd0072022c042806501461fba032c67d0a6e05d202bc183006206da028c183036e00c40c181b7001a01440d281a3029a053c0a38057006a009e0108039030603c405a805907220e0c38580d7018e1bcc0b88bc70e22009c70f40578c72083c006806d00421bf4243847f04ae022c042805707e61a0c12a82930cc2019423381d10849019612a80e502322c4202bc021012200340c180d700a714dc085405180a211fc0274051830606dc010806500fa004a006c02103060014035800d01f5008600d8021008700ec0024021800e010c56b80211956002c5bf4043800a001c076805b00762b440108cab018100ee3a2809a8043060c00d802100b603b402b4021803600845a64015889601ac0ad4013907a02ca003c007000a05ec01d8199079a02540338019005e004c03e803d0d72033403987170e5603ba009c03b003202543a28043002600541c686131755004e01d80950032) (q (ReplayFast.packedGroup 3 0x6b45664011802204e40988055008a0004213804b085a0f8c03b800b05e600140dd850f002600a4007808102e21bb437a86f30e021c0c0158c5118863134062913e80270544236804e8023001c001800100aa01dc0928019085a012c007838d158a290400281c70ca22afa007c00b0002027400480b4801b0064000400b801a002c000807f001e14bc12c80cb214e023c23c848501e210b43698ed301e9003e005800f0112003400180111022045c8008093017a114423c801b01310046005807f001e0224045806100020034046801101e2006403a842d0856005400980bb0896114404f804701fd005605c80690126) (ReplayFast.packedGroup 2 0x4001842d00a9000e02f8003001600040688009016a05bc050400380020154025842d0006002c00880b9001e00141c180b50e2e01e40274005800e000400180550022003403b8a43159a001402d86511591003e003800100aa012c216800d000601dc092800b001e40041c180bf1486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34646 : (runProg 6 (evenMask 217) (s34646,get4 s34646 0) p34646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h56 h60 h64 h72 h76 h80 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R Z4836 u72 72),Z962,Z962⟩,⟨(R u29 Z1564 29),(R Z5760 u36 36),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z6795,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z139,Z4146,Z139,Z139⟩,⟨(R u24 Z1111 24),(R Z5142 u43 43),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,Z6090,Z1856,Z1856⟩,⟨(R u103 Z2829 103),Z7089,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4382 u36 36),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1307,Z5329,Z1307,Z1307⟩,⟨(R u56 Z2046 56),Z6362,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7522,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4703 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),(R Z5542 u36 36),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2357 109),(R Z6568 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7844,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R (R (R Z4862 u36 36) u43 43) u72 72),Z991,Z991⟩,⟨Z1606,Z5875,Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R Z6873 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1151 24),(R Z5202 u43 43),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1917 109),Z6136,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2921 113),(R Z7187 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4452 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R Z5380 u36 36),Z1345,Z1345⟩,⟨(R u106 Z2179 106),Z6410,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3211,Z7552,Z3211,Z3211⟩⟩,⟨⟨Z750,(R (R Z4762 u43 43) u72 72),Z750,Z750⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5588 u36 36),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2420 109),Z6608,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4002 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z5060,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R Z2677 u120 120),Z6949,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z270,Z4256,Z270,Z270⟩,⟨(R Z1199 u88 88),(R Z5241 u43 43),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨Z2999,Z7284,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z518 12),(R Z4531 u43 43),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1380,(R Z5448 u43 43),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z6494,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3306,Z7700,Z3306,Z3306⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4784 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5645 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6674,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4031 u48 48) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1039,(R Z5092 u36 36),Z1039,Z1039⟩,⟨(R (R Z1788 u36 36) u39 39),Z6048,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2769,Z6996,Z2769,Z2769⟩⟩,⟨⟨Z305,Z4318,Z305,Z305⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5276 u36 36),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u103 Z2010 103),Z6240,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3051,Z7356,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z568 12),(R Z4584 u36 36),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1404,(R (R Z5494 u43 43) u48 48),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z6530 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R Z7747 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z921,(R (R Z4808 u48 48) u72 72),Z921,Z921⟩,⟨(R u29 Z1510 29),(R Z5708 u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2520 113),Z6720,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z4840 u72 72),Z970,Z970⟩,⟨(R u29 Z1568 29),(R (R Z5781 u36 36) u48 48),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),Z6807,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z177,Z4155,Z177,Z177⟩,⟨Z1128,(R (R Z5152 u36 36) u48 48),Z1128,Z1128⟩,⟨(R Z1865 u108 108),(R Z6098 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2833 103),Z7093,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4401 u48 48),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1323,(R Z5342 u36 36),Z1323,Z1323⟩,⟨(R u103 Z2061 103),Z6372,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3180 u64 64),Z7531,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4708 u48 48),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1427 12),(R Z5550 u36 36),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6580,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3979 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),(R (R Z4870 u43 43) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1644 80),Z5962,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2614 113),Z6887,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4211,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1161,(R Z5212 u36 36),Z1161,Z1161⟩,⟨Z1940,Z6148,Z1940,Z1940⟩,⟨(R u113 Z2939 113),Z7206,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4470,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1349,(R Z5406 u43 43),Z1349,Z1349⟩,⟨(R (R u106 Z2183 106) u108 108),Z6418,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3237,(R Z7556 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z758 80),(R Z4768 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1477 29),(R Z5603 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z6620,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4008 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5064,Z1018,Z1018⟩,⟨(R (R Z1736 u36 36) u42 42),Z6016,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2681,Z6954,Z2681,Z2681⟩⟩,⟨⟨Z290,Z4262,Z290,Z290⟩,⟨(R u24 Z1204 24),Z5249,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,Z6198,Z1969,Z1969⟩,⟨Z3037,Z7307,Z3037,Z3037⟩⟩,⟨⟨Z554,Z4547,Z554,Z554⟩,⟨Z1386,(R Z5458 u43 43),Z1386,Z1386⟩,⟨Z2241,Z6502,Z2241,Z2241⟩,⟨(R Z3314 u120 120),Z7718,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4790 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5657 u43 43),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4046 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z5101,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z6060,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2779,Z7039,Z2779,Z2779⟩⟩,⟨⟨(R Z323 u39 39),Z4336,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5298 u43 43) u48 48),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u103 Z2019 103),Z6258,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7490,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4599 u43 43),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1409,Z5508,Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6538,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩,⟨⟨Z926,(R (R Z4816 u36 36) u72 72),Z926,Z926⟩,⟨(R u93 Z1530 93),(R Z5716 u36 36),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z6737,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R Z4848 u72 72),Z981,Z981⟩,⟨(R u93 Z1582 93),(R Z5806 u43 43),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z6831,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4186,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1142 u88 88),(R (R Z5178 u43 43) u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u108 108),Z6114,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7119,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4414,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1330,(R Z5357 u43 43),Z1330,Z1330⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6384,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3195,Z7537,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z710 80),(R Z4751 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5558,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2365 109),Z6588,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R (R (R Z4889 u43 43) u48 48) u72 72),Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,Z6903,Z2626,Z2626⟩⟩,⟨⟨Z256,(R Z4234 u48 48),Z256,Z256⟩,⟨Z1190,Z5220,Z1190,Z1190⟩,⟨Z1947,Z6158,Z1947,Z1947⟩,⟨(R u106 Z2978 106),Z7240,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4496 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨(R u106 Z2187 106),Z6430,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3258,Z7586,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z807 80),(R Z4772 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1486 93),(R (R Z5612 u36 36) u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2477 80),Z6658,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4012 u36 36) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z5078 u36 36),Z1025,Z1025⟩,⟨(R u106 Z1752 106),Z6024,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2719 113),(R Z6958 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4280,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5259,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1974,Z6212,Z1974,Z1974⟩,⟨Z3043,Z7312,Z3043,Z3043⟩⟩,⟨⟨Z558,(R Z4556 u36 36),Z558,Z558⟩,⟨Z1393,(R (R Z5467 u36 36) u43 43),Z1393,Z1393⟩,⟨(R u45 Z2303 45),Z6514,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,(R Z7722 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4798 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5667 u36 36) u48 48),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5114,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z6068,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2783 u120 120),Z7054,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4352 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1267 29),Z5313,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2023 103),Z6274,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u60 Z3067 60),Z7495,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4619,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1413,(R Z5522 u36 36),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6550,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,Z7810,Z3375,Z3375⟩⟩,⟨⟨Z933,(R Z4824 u72 72),Z933,Z933⟩,⟨(R u93 Z1534 93),(R (R Z5738 u43 43) u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),Z6750,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R Z4854 u48 48) u72 72),Z986,Z986⟩,⟨(R u93 Z1592 93),(R (R Z5855 u43 43) u48 48),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R Z6838 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z4194,Z194,Z194⟩,⟨Z1146,Z5193,Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6126,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2852 56),Z7147,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R Z5368 u48 48),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z6394,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3205,Z7542,Z3205,Z3205⟩⟩,⟨⟨Z724,(R Z4756 u72 72),Z724,Z724⟩,⟨Z1444,(R Z5579 u48 48),Z1444,Z1444⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6596,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z4897 u48 48) u72 72),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z6918,Z2664,Z2664⟩⟩,⟨⟨Z265,Z4247,Z265,Z265⟩,⟨(R Z1195 u88 88),(R Z5230 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,Z6170,Z1951,Z1951⟩,⟨Z2990,Z7246,Z2990,Z2990⟩⟩,⟨⟨(R u106 Z505 106),Z4511,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1359,(R Z5438 u48 48),Z1359,Z1359⟩,⟨Z2233,Z6438,Z2233,Z2233⟩,⟨Z3263,(R Z7629 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4778 u43 43) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),Z5623,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),Z6666,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4026 u43 43) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z5087,Z1035,Z1035⟩,⟨Z1761,Z6034,Z1761,Z1761⟩,⟨(R u56 Z2748 56),Z6986,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z298,Z4306,Z298,Z298⟩,⟨(R u24 Z1213 24),(R Z5268 u36 36),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2006 103),Z6224,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z3047 u124 124),Z7330,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4570 u36 36) u48 48),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1400,(R Z5475 u43 43),Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6522,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,Z7730,Z3325,Z3325⟩⟩,⟨⟨Z906,(R Z4802 u72 72),Z906,Z906⟩,⟨(R u29 Z1506 29),(R (R Z5693 u43 43) u48 48),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),(R Z6708 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5132 u43 43),Z1095,Z1095⟩,⟨Z1848,Z6082,Z1848,Z1848⟩,⟨Z2787,Z7084,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z345 103),Z4370,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),(R Z5321 u43 43),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7513,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4687 u43 43),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),Z5533,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),Z6560,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩,⟨⟨Z957,(R (R Z4828 u36 36) u72 72),Z957,Z957⟩,⟨(R u29 Z1554 29),(R Z5746 u48 48),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z6763 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3856,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R Z4837 u72 72),Z967,Z967⟩,⟨(R u29 Z1565 29),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z6798,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z141,Z4147,Z141,Z141⟩,⟨Z1114,(R Z5143 u48 48),Z1114,Z1114⟩,⟨Z1857,Z6092,Z1857,Z1857⟩,⟨(R u103 Z2830 103),Z7090,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,(R Z4384 u36 36),Z357,Z357⟩,⟨Z1317,(R Z5330 u36 36),Z1317,Z1317⟩,⟨(R (R (R Z2052 u36 36) u39 39) u48 48),Z6366,(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7523,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,(R Z4704 u48 48),Z671,Z671⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5545 u36 36) u43 43),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2358 109),Z6570,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R Z7845 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R (R (R Z4863 u36 36) u48 48) u72 72),Z992,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),Z5954,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6876,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4203,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1154 24),(R Z5203 u48 48),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u113 Z2928 113),Z7202,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨Z1346,(R Z5381 u36 36),Z1346,Z1346⟩,⟨(R u106 Z2180 106),Z6412,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3233 u64 64),Z7553,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4763 u48 48) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5592 u43 43),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2421 109),Z6610,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4003 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z5061,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6008,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2678 u124 124),Z6950,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z281,Z4257,Z281,Z281⟩,⟨Z1200,(R Z5242 u48 48),Z1200,Z1200⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,⟨(R u60 Z3006 60),Z7285,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z524,(R Z4534 u48 48),Z524,Z524⟩,⟨Z1381,(R Z5449 u48 48),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6496,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7707,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4785 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5646 u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4032 u48 48) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),Z5093,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6050,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2770,Z7011,Z2770,Z2770⟩⟩,⟨⟨Z308,Z4322,Z308,Z308⟩,⟨(R u24 Z1218 24),(R Z5279 u43 43),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z3054 60),Z7390,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4587 u36 36),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1406,(R Z5498 u43 43),Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R Z6532 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7761,Z3339,Z3339⟩⟩,⟨⟨Z922,(R Z4811 u72 72),Z922,Z922⟩,⟨(R u93 Z1527 93),(R (R Z5711 u36 36) u43 43),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z6723,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4843 u43 43) u72 72),Z971,Z971⟩,⟨(R u29 Z1569 29),(R (R Z5782 u36 36) u48 48),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z183,(R Z4167 u43 43),Z183,Z183⟩,⟨Z1131,(R Z5155 u36 36),Z1131,Z1131⟩,⟨(R Z1866 u108 108),Z6102,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2835 u120 120),(R Z7094 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4402 u48 48),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1327,Z5343,Z1327,Z1327⟩,⟨Z2067,Z6378,Z2067,Z2067⟩,⟨(R Z3181 u64 64),Z7533,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4730,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5553 u43 43),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6582,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3458⟩⟩,⟨⟨⟨Z35,(R Z3982 u72 72),Z35,Z35⟩,⟨(R u24 Z996 24),(R (R Z4871 u48 48) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1648 80),Z5964,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2615 113),Z6890,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,(R Z4215 u36 36),Z244,Z244⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,⟨Z2942,Z7207,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z471 12),(R Z4490 u43 43),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1352,(R Z5407 u43 43),Z1352,Z1352⟩,⟨(R (R u106 Z2184 106) u108 108),Z6420,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3242,Z7559,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z759 80),(R Z4769 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1483 29),Z5607,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2470 80),Z6624,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4009 u36 36) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z5067 u43 43),Z1019,Z1019⟩,⟨(R u106 Z1749 106),Z6018,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2708 113),Z6955,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z4266,Z291,Z291⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5253 u48 48),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1970,Z6200,Z1970,Z1970⟩,⟨Z3038,Z7309,Z3038,Z3038⟩⟩,⟨⟨Z555,Z4550,Z555,Z555⟩,⟨Z1388,(R Z5459 u48 48),Z1388,Z1388⟩,⟨(R u45 Z2297 45),Z6504,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7719,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4793 u43 43) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5658 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4047 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,(R Z5105 u36 36),Z1065,Z1065⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨Z2780,Z7042,Z2780,Z2780⟩⟩,⟨⟨(R Z324 u39 39),(R Z4346 u43 43),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1222 24),(R Z5301 u43 43),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u103 Z2020 103),Z6262,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u60 Z3061 60),Z7491,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4603 u48 48),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1410,(R Z5511 u36 36),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6540,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7804,Z3359,Z3359⟩⟩,⟨⟨Z927,(R Z4817 u72 72),Z927,Z927⟩,⟨(R u93 Z1531 93),(R Z5719 u43 43),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6740,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R (R Z4849 u36 36) u72 72),Z983,Z983⟩,⟨(R u93 Z1583 93),(R Z5809 u48 48),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),Z6833,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z191 u76 76),Z4187,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1143 u88 88),(R Z5182 u43 43),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u108 108),Z6116,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2846 56),Z7120,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨Z1332,(R Z5358 u48 48),Z1332,Z1332⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6386,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3196,(R Z7538 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z712 80),(R Z4752 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5572 u43 43) u48 48),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2382,Z6590,Z2382,Z2382⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3991 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),(R (R Z4892 u43 43) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,Z6906,Z2628,Z2628⟩⟩,⟨⟨Z261,(R Z4235 u48 48),Z261,Z261⟩,⟨Z1191,Z5224,Z1191,Z1191⟩,⟨Z1948,Z6160,Z1948,Z1948⟩,⟨Z2979,Z7242,Z2979,Z2979⟩⟩,⟨⟨Z502,Z4506,Z502,Z502⟩,⟨Z1356,(R Z5426 u48 48),Z1356,Z1356⟩,⟨(R (R u106 Z2188 106) u108 108),Z6432,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3259,(R Z7587 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z813 80),(R Z4773 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1487 93),(R Z5615 u36 36),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2481 80),Z6660,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4013 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,Z5079,Z1029,Z1029⟩,⟨(R u106 Z1753 106),(R Z6026 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2731,Z6960,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u72 72),(R Z4294 u48 48),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1209 24),(R Z5262 u43 43),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨Z3044,Z7314,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4565 u36 36) u43 43),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1394,(R (R Z5468 u36 36) u48 48),Z1394,Z1394⟩,⟨(R u45 Z2305 45),Z6516,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3319,Z7725,Z3319,Z3319⟩⟩,⟨⟨Z883,(R Z4799 u72 72),Z883,Z883⟩,⟨(R u29 Z1503 29),(R Z5670 u36 36),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),Z6694,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R Z5117 u36 36),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R Z2784 u120 120),Z7057,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4362,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),Z5316,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),Z6278,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7498,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4675 u43 43) u48 48),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1414,(R Z5526 u43 43),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,(R Z7811 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z934,(R Z4825 u72 72),Z934,Z934⟩,⟨(R u93 Z1535 93),(R Z5741 u43 43),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),Z6751,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z4857 u72 72),Z988,Z988⟩,⟨(R u93 Z1593 93),(R (R Z5856 u43 43) u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z6855 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4195,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),Z5196,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6128,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7165,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4446 u43 43),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5371,Z1341,Z1341⟩,⟨(R u106 Z2170 106),(R Z6400 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3207,Z7543,Z3207,Z3207⟩⟩,⟨⟨(R Z745 u16 16),(R Z4757 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1450,(R Z5580 u48 48),Z1450,Z1450⟩,⟨(R u109 Z2411 109),(R Z6598 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3996 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z4903 u72 72),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,Z6921,Z2670,Z2670⟩⟩,⟨⟨Z267,Z4248,Z267,Z267⟩,⟨(R Z1196 u88 88),Z5236,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1953,Z6172,Z1953,Z1953⟩,⟨(R u106 Z2991 106),(R Z7247 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4515 u36 36),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1360,Z5441,Z1360,Z1360⟩,⟨Z2234,Z6440,Z2234,Z2234⟩,⟨Z3293,Z7689,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4779 u48 48) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1491 93),Z5624,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),Z6668,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4027 u43 43) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),Z5088,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨(R u56 Z2749 56),Z6987,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z299 u72 72),Z4310,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5271 u36 36) u43 43),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u103 Z2007 103),(R Z6230 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z3048 u124 124),(R Z7331 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4571 u36 36) u48 48),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1401,(R Z5476 u48 48),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6524,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,(R Z7731 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z907,(R (R Z4803 u36 36) u72 72),Z907,Z907⟩,⟨(R u29 Z1507 29),(R Z5696 u43 43),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R Z6712 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1096 24),(R Z5133 u48 48),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1850,Z6084,Z1850,Z1850⟩,⟨(R u56 Z2796 56),Z7085,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4374,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),(R Z5322 u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),Z6352,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7514,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4690 u43 43),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1419 12),(R Z5536 u43 43),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2338 45),Z6562,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3388,(R Z7836 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z958,(R Z4829 u72 72),Z958,Z958⟩,⟨(R u29 Z1555 29),(R (R Z5755 u36 36) u43 43),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6768,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z968,(R Z4838 u72 72),Z968,Z968⟩,⟨(R u29 Z1566 29),(R (R Z5777 u36 36) u43 43),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z158 12),(R Z4151 u36 36),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1120,(R Z5148 u36 36),Z1120,Z1120⟩,⟨Z1860,Z6094,Z1860,Z1860⟩,⟨Z2831,Z7091,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z359 24),Z4386,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1321,(R Z5335 u48 48),Z1321,Z1321⟩,⟨(R u103 Z2057 103),Z6368,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3158,Z7525,Z3158,Z3158⟩⟩,⟨⟨(R Z692 u16 16),(R Z4706 u48 48),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z5546 u36 36) u48 48),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2359 109),Z6572,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,Z7846,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R (R Z4866 u36 36) u72 72),Z993,Z993⟩,⟨(R u80 Z1638 80),Z5956,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2612 113),(R Z6880 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1155 24),Z5208,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,Z6140,Z1936,Z1936⟩,⟨(R u113 Z2933 113),Z7204,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨Z1347,(R Z5385 u48 48),Z1347,Z1347⟩,⟨(R u106 Z2181 106),Z6414,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3234 u64 64),Z7554,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4766 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5593 u48 48),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6614,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4006 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z5062,Z1009,Z1009⟩,⟨(R (R Z1734 u36 36) u42 42),Z6010,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6951,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z282,Z4258,Z282,Z282⟩,⟨(R u24 Z1202 24),Z5245,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,⟨(R u60 Z3008 60),(R Z7289 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z550,(R Z4536 u48 48),Z550,Z550⟩,⟨Z1382,(R Z5454 u36 36),Z1382,Z1382⟩,⟨(R Z2239 u108 108),Z6498,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7708,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4788 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5653 u36 36),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4042 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),(R Z5096 u43 43),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1796 103),Z6052,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2777,Z7029,Z2777,Z2777⟩⟩,⟨⟨Z321,Z4326,Z321,Z321⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5280 u48 48),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u103 Z2015 103),Z6252,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7394 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4588 u36 36),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1407,(R Z5501 u48 48),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6534,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7771,Z3351,Z3351⟩⟩,⟨⟨Z923,(R Z4812 u72 72),Z923,Z923⟩,⟨(R u93 Z1528 93),(R (R Z5712 u36 36) u48 48),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R Z6730 u64 64),Z2522,Z2522⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R (R Z4844 u48 48) u72 72),Z979,Z979⟩,⟨(R u93 Z1580 93),(R Z5788 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4171 u48 48),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1139,(R Z5156 u36 36),Z1139,Z1139⟩,⟨Z1867,Z6104,Z1867,Z1867⟩,⟨(R u56 Z2841 56),(R Z7106 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z366,(R Z4403 u48 48),Z366,Z366⟩,⟨Z1328,(R Z5347 u48 48),Z1328,Z1328⟩,⟨(R (R Z2082 u72 72) u120 120),Z6380,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z3182 u64 64),Z7534,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z696,Z4731,Z696,Z696⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5554 u48 48),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2363 109),Z6584,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3983 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,(R Z4874 u72 72),Z997,Z997⟩,⟨(R u80 Z1651 80),Z5966,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2616 113),Z6893,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4216 u36 36),Z247,Z247⟩,⟨Z1186,(R Z5216 u43 43),Z1186,Z1186⟩,⟨Z1945,Z6154,Z1945,Z1945⟩,⟨Z2946,Z7209,Z2946,Z2946⟩⟩,⟨⟨Z491,(R Z4494 u48 48),Z491,Z491⟩,⟨Z1353,(R Z5410 u48 48),Z1353,Z1353⟩,⟨(R (R u106 Z2185 106) u108 108),Z6426,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3243,(R Z7565 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z776,(R Z4770 u72 72),Z776,Z776⟩,⟨(R u93 Z1484 93),(R Z5608 u36 36),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2471 80),Z6654,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u36 36) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5068 u48 48),Z1023,Z1023⟩,⟨Z1750,Z6020,Z1750,Z1750⟩,⟨(R u113 Z2713 113),Z6956,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R Z4274 u36 36),Z292,Z292⟩,⟨(R u24 Z1206 24),Z5256,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1971,Z6202,Z1971,Z1971⟩,⟨Z3041,Z7310,Z3041,Z3041⟩⟩,⟨⟨Z556,Z4551,Z556,Z556⟩,⟨Z1391,Z5462,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6510,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7720,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4794 u48 48) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R Z5663 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R Z6688 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z5109 u43 43),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨(R Z2781 u120 120),Z7045,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4348 u43 43),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1254,(R Z5305 u48 48),Z1254,Z1254⟩,⟨(R u103 Z2021 103),Z6270,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7492,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4604 u48 48),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R Z7807 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z931,(R (R Z4820 u43 43) u72 72),Z931,Z931⟩,⟨(R u93 Z1532 93),(R Z5720 u48 48),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R Z6747 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z4850 u72 72),Z984,Z984⟩,⟨(R u93 Z1590 93),(R Z5810 u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6834,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4188,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1144 u88 88),(R Z5185 u48 48),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7127 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4422,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5364,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6390,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3198,Z7540,Z3198,Z3198⟩⟩,⟨⟨Z715,(R Z4753 u72 72),Z715,Z715⟩,⟨Z1440,(R Z5575 u43 43),Z1440,Z1440⟩,⟨(R u45 Z2398 45),Z6592,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3992 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),(R (R Z4893 u43 43) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5986,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6909,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z262,(R Z4236 u48 48),Z262,Z262⟩,⟨Z1192,(R Z5225 u36 36),Z1192,Z1192⟩,⟨Z1949,Z6162,Z1949,Z1949⟩,⟨(R u106 Z2982 106),Z7243,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4508,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1357,(R Z5433 u36 36),Z1357,Z1357⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨Z3260,(R Z7622 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4774 u36 36) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1488 93),(R Z5616 u36 36),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u108 108),Z6662,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3566⟩⟩,⟨⟨⟨Z87,(R Z4015 u72 72),Z87,Z87⟩,⟨Z1030,(R Z5082 u43 43),Z1030,Z1030⟩,⟨(R u106 Z1755 106),(R Z6028 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2734,Z6983,Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),(R Z4295 u48 48),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5263 u48 48),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1976,Z6216,Z1976,Z1976⟩,⟨Z3045,Z7318,Z3045,Z3045⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4566 u36 36) u43 43),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1395,(R Z5471 u36 36),Z1395,Z1395⟩,⟨(R u45 Z2310 45),Z6518,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3320,Z7728,Z3320,Z3320⟩⟩,⟨⟨Z894,(R Z4800 u72 72),Z894,Z894⟩,⟨(R u29 Z1504 29),(R Z5671 u36 36),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z5122 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6078,Z1845,Z1845⟩,⟨Z2785,(R Z7067 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z343,Z4364,Z343,Z343⟩,⟨(R u93 Z1286 93),(R Z5317 u36 36),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),(R Z6290 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7499,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z618,(R (R Z4676 u43 43) u48 48),Z618,Z618⟩,⟨Z1415,(R Z5527 u48 48),Z1415,Z1415⟩,⟨(R u109 Z2328 109),Z6556,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R Z7814 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z936,(R Z4826 u72 72),Z936,Z936⟩,⟨(R u93 Z1536 93),(R Z5742 u43 43),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),Z6753,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z4858 u72 72),Z989,Z989⟩,⟨(R u93 Z1594 93),(R Z5862 u43 43),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),Z6858,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4198,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1148,Z5197,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6130,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7169 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4450 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R (R Z5376 u36 36) u43 43),Z1342,Z1342⟩,⟨(R u106 Z2171 106),Z6406,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3208,Z7544,Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4758 u36 36) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1460 u76 76),Z5586,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2412 109),(R Z6600 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z5057,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5996,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6946,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z268,Z4250,Z268,Z268⟩,⟨(R Z1197 u88 88),(R Z5237 u36 36),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,Z6178,Z1956,Z1956⟩,⟨(R u106 Z2992 106),(R Z7264 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z512,(R Z4516 u36 36),Z512,Z512⟩,⟨Z1368,(R Z5444 u36 36),Z1368,Z1368⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨Z3294,Z7692,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4782 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z5638 u43 43) u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R Z6670 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4028 u43 43) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z5089,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),Z6038,(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨(R u56 Z2750 56),Z6988,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨(R u24 Z1215 24),(R (R Z5272 u36 36) u48 48),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2008 103),(R Z6232 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z3049 u124 124),Z7345,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z564,(R Z4582 u36 36),Z564,Z564⟩,⟨Z1402,Z5479,Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z6528,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R Z7732 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z908,(R Z4804 u72 72),Z908,Z908⟩,⟨(R u29 Z1508 29),(R Z5700 u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),Z6713,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1107 24),(R Z5138 u36 36),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1851,Z6086,Z1851,Z1851⟩,⟨(R u103 Z2827 103),Z7086,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4378,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1299 93),Z5327,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2029 103),Z6358,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7516,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4691 u43 43),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),(R Z5537 u48 48),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2339 45),Z6564,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3432,(R Z7839 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z959,(R (R Z4832 u43 43) u72 72),Z959,Z959⟩,⟨(R u29 Z1556 29),(R (R Z5756 u36 36) u48 48),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z6771,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z4839 u36 36) u72 72),Z969,Z969⟩,⟨(R u29 Z1567 29),(R (R Z5778 u36 36) u43 43),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4152 u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1127,(R (R Z5151 u36 36) u43 43),Z1127,Z1127⟩,⟨Z1863,Z6096,Z1863,Z1863⟩,⟨(R u103 Z2832 103),Z7092,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,Z4388,Z360,Z360⟩,⟨Z1322,Z5341,Z1322,Z1322⟩,⟨(R u103 Z2058 103),Z6370,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3179 u64 64),Z7529,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4707 u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5549 u36 36),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6578,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3455,(R Z7848 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),(R (R Z4867 u36 36) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u80 Z1642 80),Z5958,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2613 113),(R Z6883 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z5211,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨(R u113 Z2934 113),Z7205,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4467,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1348,(R (R Z5403 u43 43) u48 48),Z1348,Z1348⟩,⟨(R u106 Z2182 106),Z6416,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3235 u64 64),Z7555,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4767 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1469 29),(R Z5598 u36 36),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6616,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4007 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R Z5063 u36 36),Z1017,Z1017⟩,⟨(R Z1735 u36 36),Z6014,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6953,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z283,Z4260,Z283,Z283⟩,⟨(R u24 Z1203 24),(R Z5248 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,Z6194,Z1968,Z1968⟩,⟨(R Z3025 u43 43),(R Z7291 u64 64),(R Z3025 u43 43),(R Z3025 u43 43)⟩⟩,⟨⟨Z551,Z4546,Z551,Z551⟩,⟨Z1383,Z5455,Z1383,Z1383⟩,⟨(R Z2240 u108 108),Z6500,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3313 u124 124),Z7710,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4789 u36 36) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5654,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4043 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,(R Z5097 u48 48),Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z6058,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2778,(R Z7030 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z322 u39 39),Z4334,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5283,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u103 Z2016 103),Z6254,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3056 60),(R Z7397 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4598 u43 43),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1408,(R Z5502 u48 48),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,Z7789,Z3352,Z3352⟩⟩,⟨⟨Z924,(R Z4815 u72 72),Z924,Z924⟩,⟨(R u93 Z1529 93),(R Z5715 u36 36),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z6731,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z4847 u72 72),Z980,Z980⟩,⟨(R u93 Z1581 93),(R (R Z5802 u43 43) u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z6830,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4172 u48 48),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1140,(R Z5160 u48 48),Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z6106,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2843 56),Z7118,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4404 u48 48),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1329,Z5352,Z1329,Z1329⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6382,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3183,Z7536,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z708 80),Z4732,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1430 12),Z5557,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2364 109),Z6586,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3988 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R Z4875 u72 72),Z998,Z998⟩,⟨(R Z1654 u88 88),Z5974,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2617 113),(R Z6900 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z255,Z4219,Z255,Z255⟩,⟨Z1187,(R Z5217 u48 48),Z1187,Z1187⟩,⟨Z1946,Z6156,Z1946,Z1946⟩,⟨(R u60 Z2959 60),(R Z7226 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4495 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1354,(R Z5411 u48 48),Z1354,Z1354⟩,⟨(R (R u106 Z2186 106) u108 108),Z6428,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3244,Z7582,Z3244,Z3244⟩⟩,⟨⟨(R u80 Z806 80),(R Z4771 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1485 93),(R (R Z5611 u36 36) u43 43),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),Z6656,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4011 u36 36) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5077,Z1024,Z1024⟩,⟨Z1751,Z6022,Z1751,Z1751⟩,⟨(R u113 Z2714 113),Z6957,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,(R Z4276 u36 36),Z293,Z293⟩,⟨(R u24 Z1207 24),(R Z5258 u36 36),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨Z3042,Z7311,Z3042,Z3042⟩⟩,⟨⟨Z557,(R Z4555 u36 36),Z557,Z557⟩,⟨Z1392,(R Z5464 u36 36),Z1392,Z1392⟩,⟨(R u45 Z2300 45),Z6512,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,Z7721,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5666 u36 36) u43 43),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z6690,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z5110 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),Z6066,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2782 u120 120),(R Z7052 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z340,(R Z4350 u48 48),Z340,Z340⟩,⟨(R u29 Z1255 29),(R Z5306 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z6272,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7493,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4614,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1412,(R Z5516 u48 48),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6548,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,Z7808,Z3373,Z3373⟩⟩,⟨⟨Z932,(R (R Z4821 u48 48) u72 72),Z932,Z932⟩,⟨(R u93 Z1533 93),Z5723,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),Z6748,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4853 u43 43) u72 72),Z985,Z985⟩,⟨(R u93 Z1591 93),Z5816,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z6835,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4190,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1145 u88 88),(R Z5186 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6125,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7135,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R Z5367 u43 43),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z6392,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3199,Z7541,Z3199,Z3199⟩⟩,⟨⟨Z722,(R Z4754 u72 72),Z722,Z722⟩,⟨Z1441,(R Z5576 u43 43),Z1441,Z1441⟩,⟨(R u109 Z2409 109),Z6594,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),(R (R Z4896 u48 48) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5988,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6912,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z263,Z4246,Z263,Z263⟩,⟨Z1193,(R Z5229 u43 43),Z1193,Z1193⟩,⟨Z1950,(R Z6168 u64 64),Z1950,Z1950⟩,⟨(R u106 Z2989 106),Z7244,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4510,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2231,Z6436,Z2231,Z2231⟩,⟨Z3261,Z7625,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4775 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1489 93),(R Z5620 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3569⟩⟩,⟨⟨⟨Z88,(R Z4016 u72 72),Z88,Z88⟩,⟨Z1031,(R Z5083 u48 48),Z1031,Z1031⟩,⟨(R u106 Z1756 106),Z6030,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 Z2736 56),Z6984,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4296 u48 48),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5266,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u103 Z2004 103),Z6218,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z3046 u124 124),(R Z7319 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4569 u36 36) u48 48),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1396,(R Z5472 u36 36),Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z6520,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3321,(R Z7729 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z905,(R Z4801 u72 72),Z905,Z905⟩,⟨(R u29 Z1505 29),(R Z5675 u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z6700 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,(R Z5128 u36 36),Z1091,Z1091⟩,⟨Z1847,Z6080,Z1847,Z1847⟩,⟨(R Z2786 u120 120),Z7082,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4366,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z5318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),(R Z6292 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7500 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4686 u43 43),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1416 12),(R Z5532 u36 36),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨Z3384,Z7833,Z3384,Z3384⟩⟩,⟨⟨Z941,(R Z4827 u72 72),Z941,Z941⟩,⟨Z1553,(R Z5745 u48 48),Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z6756,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R (R Z4859 u36 36) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1595 93),(R Z5868 u48 48),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2603 113),Z6860,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4199,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1149 24),(R Z5198 u36 36),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6134,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7177,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4451 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5377 u36 36) u48 48),Z1343,Z1343⟩,⟨(R u106 Z2172 106),Z6408,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3209,(R Z7545 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),(R Z4759 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5587,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6606,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3999 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z5058,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6948,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z269,Z4254,Z269,Z269⟩,⟨(R Z1198 u88 88),Z5238,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z6180,Z1957,Z1957⟩,⟨(R Z2994 u124 124),Z7269,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4519,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1369,Z5445,Z1369,Z1369⟩,⟨(R Z2236 u108 108),(R Z6448 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3300,Z7697,Z3300,Z3300⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4783 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5642 u43 43),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R Z6672 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4030 u48 48) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),Z5091,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z6046,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨Z2754,Z6990,Z2754,Z2754⟩⟩,⟨⟨Z302,Z4316,Z302,Z302⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5275 u36 36),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 Z2009 103),Z6238,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3050 u124 124),(R Z7352 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4583 u36 36),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1403,Z5480,Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R Z6529 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7746,Z3333,Z3333⟩⟩,⟨⟨Z920,(R (R Z4807 u43 43) u72 72),Z920,Z920⟩,⟨(R u29 Z1509 29),(R Z5701 u48 48),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6714,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1108 24),Z5139,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,Z6088,Z1854,Z1854⟩,⟨Z2828,Z7087,Z2828,Z2828⟩⟩,⟨⟨Z354,Z4379,Z354,Z354⟩,⟨Z1304,Z5328,Z1304,Z1304⟩,⟨Z2030,Z6360,Z2030,Z2030⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7520,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4702 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1421 12),Z5540,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6566 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3434,Z7840,Z3434,Z3434⟩⟩,⟨⟨Z960,(R (R Z4833 u48 48) u72 72),Z960,Z960⟩,⟨(R u29 Z1557 29),(R Z5759 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R Z6778 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34646 ok34646)
