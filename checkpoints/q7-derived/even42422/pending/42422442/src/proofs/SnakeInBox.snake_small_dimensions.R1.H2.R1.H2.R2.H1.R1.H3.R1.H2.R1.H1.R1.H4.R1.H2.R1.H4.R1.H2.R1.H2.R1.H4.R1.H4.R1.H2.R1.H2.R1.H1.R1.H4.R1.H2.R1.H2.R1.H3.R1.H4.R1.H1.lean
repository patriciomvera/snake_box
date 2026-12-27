import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s40985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 6125057704176870785044) (lf 57349)) (node (lf 31338833174565) (lf 900825483422728227) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 7379508369780556333096) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668560) (lf 1130511268542185492) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 40134926016521) (lf 3473755) (lf 882806686598234144) (lf 40134926016521)) (node (lf 61026049777679) (lf 1144031961552699459) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 9371810775139363586092) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 1130533261190987832) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 109964249595920) (lf 1153049058962374692) (lf 14161207443)) (node (lf 134702322458773) (lf 1144013269854748688) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 7527136372163099492404) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 675614713043927048) (lf 7986913395) (lf 7986913395))) (node (node (lf 120958896808076) (lf 1008898681950724136) (lf 1153051260267364422) (lf 120958896808076)) (node (lf 1466539) (lf 8264925057125391384604) (lf 1466539) (lf 1466539)) (node (lf 6510256201) (lf 9372081002112122585152) (lf 6510256201) (lf 6510256201)) (node (lf 140753999036600) (lf 9076870015751124008968) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1597587) (lf 3211559) (lf 828744798566613014) (lf 1597587)) (node (lf 7046897705) (lf 1135012670153392192) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 7527172394363048755240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3260777) (lf 1044943972181000224) (lf 13624270987)) (node (lf 385069) (lf 900805692213133328) (lf 385069) (lf 385069)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1130534361642156102) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 139646432993296) (lf 8560226090190170095654) (lf 117110136283269)) (node (lf 101717107957911) (lf 918844280247222288) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 9371900851529957670964) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 1062924286098145288) (lf 16980549875) (lf 16980549875))) (node (node (lf 6510092321) (lf 963864884029186092) (lf 1153051262549065832) (lf 6510092321)) (node (lf 12953559213) (lf 7896026204447548293148) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 9371954912317672259668) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 140746883858444) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 1153022669743390742) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 1144024264971190339) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 9298122875837170237480) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 138004547862560) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3375485) (lf 1108016358136594464) (lf 112711552835717)) (node (lf 532497) (lf 1008898681950502928) (lf 532497) (lf 532497)) (node (lf 130305886822541) (lf 9297978763947629002798) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1130534364192292972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145159) (lf 954852741669879836) (lf 1153030368606601272) (lf 118209782145159)) (node (lf 31339772813353) (lf 1135024762163740688) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364884) (lf 9298059833138968330294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1153012773199069192) (lf 2023543) (lf 2023543))) (node (node (lf 99517145063557) (lf 1135002774548742190) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 7822338307344378200092) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1130517864806744072) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 1153035863212032012) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 747687700647411744) (lf 2617434119)) (node (lf 130303739125925) (lf 963886881576763476) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416009) (lf 7822230229749414133804) (lf 5436416009) (lf 5436416009)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140973581) (lf 85766403489808) (lf 7674728330355460833316) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 864786790262095888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9298077843139431333934) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 7674476113383164837896) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 270345) (lf 878297596123529256) (lf 1153035866970128452) (lf 270345)) (node (lf 12416622761) (lf 6641602571436743295004) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 9298059838636526469184) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 8560181037701221892104) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120682653817520134) (lf 1008913530995081268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 6641602578033813061672) (lf 106115624304824) (lf 106115624304824)) (node (lf 1040479) (lf 1130534357749841932) (lf 1040479) (lf 1040479)) (node (lf 3326211) (lf 1153035863346249742) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1153011674492731412) (lf 1138821)) (node (lf 2751782921) (lf 918839888039215168) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 9371756729744811786280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1130533258775068692) (lf 942183) (lf 942183))) (node (node (lf 92368171745412) (lf 3375457) (lf 1062950674377408544) (lf 92368171745412)) (node (lf 105015105872015) (lf 1135030264486920288) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 8265042159511796252716) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 140754334187576) (lf 15638257833) (lf 15638257833))) (node (node (lf 29139004465171) (lf 116559171977232) (lf 1153052357497307172) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 954863182198259728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034097868) (lf 9298023803242437673012) (lf 15034097868) (lf 15034097868)) (node (lf 16577880275) (lf 7674521149379438624776) (lf 16577880275) (lf 16577880275))) (node (node (lf 14899396750) (lf 783720904101576748) (lf 8781695128555888640080) (lf 14899396750)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 1549291054145634376) (lf 9298167929425630068808) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1107967979624333334) (lf 1409359877)) (node (lf 92919941079177) (lf 1144019866924638272) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9298059825442386935848) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 140754333909014) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3482023) (lf 1044949469739221024) (lf 42333143932939)) (node (lf 4362461201) (lf 1008892084880637968) (lf 4362461201) (lf 4362461201)) (node (lf 100344827939109294114897932) (lf 9372080991117006307372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 1130531063778312272) (lf 8389500973) (lf 8389500973))) (node (node (lf 954862087049461892) (lf 878296495806578716) (lf 9076843010646034153510) (lf 954862087049461892)) (node (lf 135802102669463) (lf 1135017065582231568) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852433477) (lf 9298167918430513791028) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576181) (lf 6125057697579801018376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1153055660864077932) (lf 1368227)) (node (lf 12685058205) (lf 7527136358968959959068) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 137998775836694) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 1153011673955860492) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 8560181045397803286550) (lf 11074183301)) (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 9372080988917983051816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 135248185573408) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3473789) (lf 140753998102560) (lf 918828891447050372)) (node (lf 12282405043) (lf 810742494416699408) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 7822284274044454305838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999))) (node (node (lf 2214780937) (lf 963877533110681628) (lf 1153051259327840312) (lf 2214780937)) (node (lf 3825655849) (lf 1144052852273938448) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 9371864823832450269238) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 8707691939896383438856) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 125906229436549) (lf 864790095440904244) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 9371864809538799108124) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1130537656016338952) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002305) (lf 1153051256375050252) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 1044925280483049504) (lf 10134560903)) (node (lf 130303739076749) (lf 1135023665269669972) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 9371756731943835041836) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 18143082815497) (lf 94568939094032) (lf 7674737337554715590692) (lf 18143082815497)) (node (lf 101716973740181) (lf 963865983540641808) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 9371900848231422787630) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 1152998479547695112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 237595) (lf 878307491728326696) (lf 9076861041537218084932) (lf 237595)) (node (lf 499739) (lf 7527046286976412385308) (lf 499739) (lf 499739)) (node (lf 1108007568553951430) (lf 8265060184905422045248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 1153030365385375752) (lf 16577896633) (lf 16577896633))) (node (node (lf 127005338443943) (lf 864791188510081078) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 7527046293573482151976) (lf 140750441922744) (lf 140750441922744)) (node (lf 17114587351) (lf 1130485979371716622) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8560172037099036901396) (lf 1138823)) (node (lf 57727112241161) (lf 954868679756505152) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 8264961092519480180776) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 140754333892628) (lf 1990885) (lf 1990885))) (node (node (lf 109962438189190) (lf 3514795) (lf 891820483057057824) (lf 109962438189190)) (node (lf 1071961176664260774) (lf 1144052852273938499) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1679437) (lf 8265060173910305767468) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1130533261996294212) (lf 15638012073) (lf 15638012073))) (node (node (lf 29139004465157) (lf 117660831105040) (lf 8707691956389057855526) (lf 29139004465157)) (node (lf 31339772698647) (lf 1144014369366392848) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 8265042163909842763828) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1153003977105915912) (lf 2007157) (lf 2007157))) (node (node (lf 2214830097) (lf 819749701120606252) (lf 9076861048134287851600) (lf 2214830097)) (node (lf 8389140541) (lf 7896017197248293535772) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 8265105227498765598796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 8781325796003048243212) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 9076536757075279380502) (lf 2483134469)) (node (lf 128104447402121) (lf 954873085252239432) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 8265060171711282511912) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 138001057775648) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3342709) (lf 1107999865461932064) (lf 42334217805837)) (node (lf 3020234769) (lf 783718697226534928) (lf 3020234769) (lf 3020234769)) (node (lf 130305886871749) (lf 9297969756748374245422) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1130538760359821392) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 1153055656166457382) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 1008918473160097808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 7527136373262611120182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547861) (lf 8707601867903835865096) (lf 16443547861) (lf 16443547861))) (node (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 9298023790048298139676) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 1130485978969063432) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 8707691942095406694412) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1153035863883120662) (lf 1105927)) (node (lf 15772016811) (lf 1008918473160097859) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 7379481350381815316524) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1130494776941264932) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3383707) (lf 8707610890496253411364) (lf 1171471)) (node (lf 16308953267) (lf 918828887084204048) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 9371810776238875213870) (lf 5436399631) (lf 5436399631)) (node (lf 8523735087) (lf 140754334695542) (lf 8523735087) (lf 8523735087))) (node (node (lf 466967) (lf 1134996726765027356) (lf 8560181070686570725444) (lf 466967)) (node (lf 106115288719541) (lf 7379454319987958022172) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839052823) (lf 9298122883533751631926) (lf 5839052823) (lf 5839052823)) (node (lf 17114783975) (lf 7674728314962298044424) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526037914533249156) (lf 900818886352986164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564847) (lf 9371900838335818137628) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 137998104789004) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 828740400520101902) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 828753594659684384) (lf 11208351879)) (node (lf 1062944631225090188) (lf 1144030862041055299) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 8264961094718503436332) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 2214731785) (lf 107214061027344) (lf 8560226089090658467876) (lf 2214731785)) (node (lf 134702322573461) (lf 819754091852234768) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 9298167915131978907694) (lf 6510223377) (lf 6510223377)) (node (lf 7449944145) (lf 666607513789169672) (lf 7449944145) (lf 7449944145))) (node (node (lf 85837127537679366701088780) (lf 918826693899681832) (lf 9076734941847163109446) (lf 85837127537679366701088780)) (node (lf 94905178124558540946620442) (lf 9297933718055750565916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553853078) (lf 8265096213702441074752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 1153035862943596552) (lf 17248985321) (lf 17248985321))) (node (node (lf 127005875364007) (lf 954863187500105782) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 9297933724652820332584) (lf 581699) (lf 581699)) (node (lf 6510223393) (lf 1130512367651176462) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 882786895388737556) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 8707908119275567382548) (lf 1204363)) (node (lf 31338833158153) (lf 963877535526600768) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907571875973) (lf 7896071247040891846696) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 1130504671606538262) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3260771) (lf 1098986069003108384) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 783712100156669968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 140754334285892) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 138549404860432) (lf 8560172046994641551398) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 963875879145439248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 9298077846437966217268) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 882780298318970888) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 53328528777233) (lf 954857689941966892) (lf 1153056758496673872) (lf 53328528777233)) (node (lf 4094009373) (lf 7084369465202851627036) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 9372081008709192351820) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 882782497342226444) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 7305739397988488773654) (lf 4630814725)) (node (lf 128105521160329) (lf 1008916274136809539) (lf 128105521160329) (lf 128105521160329)) (node (lf 963880284776317062) (lf 8265096200508301541416) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 138001997414432) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3342711) (lf 140753058463776) (lf 112710479093899)) (node (lf 368657) (lf 900812289282998288) (lf 368657) (lf 368657)) (node (lf 114912724033677) (lf 7527091332868290822190) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 1130537662458789992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 900805692213452828) (lf 7674737348549831868472) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1008922871206674448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 9371810780636921724982) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 7674593206973476683784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044026257412) (lf 954870335063883822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 7896107269240841109532) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1130494775062216712) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 8707754992490189996044) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 9076861016248450646038) (lf 4764803079)) (node (lf 3020201997) (lf 1144026463994478659) (lf 3020201997) (lf 3020201997)) (node (lf 7047028805) (lf 9371729710346070769708) (lf 7047028805) (lf 7047028805)) (node (lf 7986815079) (lf 1130531060825522212) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3506559) (lf 8560118002699601379364) (lf 11745222795)) (node (lf 31339638464533) (lf 1135001672419213328) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920481182422974478) (lf 9371846805035894243374) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 8523735087) (lf 6124949611188743929864) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825377289) (lf 1144021518205829148) (lf 9076689904751377694788) (lf 3825377289)) (node (lf 12953526455) (lf 8264898035527627112476) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 7527172407557188288576) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943))) (node (node (lf 56628540153895) (lf 954870335466537012) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362575929) (lf 9298167905236374257692) (lf 4362575929) (lf 4362575929)) (node (lf 794719) (lf 1130511268005314572) (lf 794719) (lf 794719)) (node (lf 1157564759124213952) (lf 1153011674090078222) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 1062940778772611104) (lf 13356032135)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 7822284272944942678060) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 1130511270958104632) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 105564055535632) (lf 9076734923155465437220) (lf 10134659219)) (node (lf 101716973625493) (lf 954862082686615568) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 7379517383576880857140) (lf 53331750395921) (lf 53331750395921)) (node (lf 893033) (lf 7674512142180183867400) (lf 893033) (lf 893033))) (node (node (lf 103914386137229) (lf 954870334661230632) (lf 9076843028238220197958) (lf 103914386137229)) (node (lf 2056381) (lf 7084333436405832597532) (lf 2056381) (lf 2056381)) (node (lf 712789) (lf 9298122889031309770816) (lf 712789) (lf 712789)) (node (lf 140753999134952) (lf 1153049057083326472) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 8486322021408760414342) (lf 1008913531129298998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7527055300772736909352) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 137998641659924) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 1071938082556870676) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548871) (lf 3408153) (lf 7674584206371291693076) (lf 548871)) (node (lf 22542605918217) (lf 900825489529700416) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 7822230227550390878248) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589652176) (lf 1130512368053829652) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 891813885987192864) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 1144031966183538774) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7527172396562072010796) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 1130534360702631992) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161436819) (lf 112155286593552) (lf 9003074047650059616292) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 864791188308672528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 7822284277342989189172) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 6124994647185017716744) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651824268) (lf 1008913530189774888) (lf 1153052359779008582) (lf 990895282651824268)) (node (lf 2056371) (lf 9297942725255005323292) (lf 2056371) (lf 2056371)) (node (lf 794709) (lf 7896161336625625464904) (lf 794709) (lf 794709)) (node (lf 140753864818872) (lf 1153052355618258952) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 891795194289324054) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 1135012667535679552) (lf 7046766601) (lf 7046766601)) (node (lf 8412634141899923931268) (lf 7822320299542938452008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 3309929) (lf 1098987168514752544) (lf 909820592747806859)) (node (lf 4362461225) (lf 918820090991050768) (lf 4362461225) (lf 4362461225)) (node (lf 100344827885064449117683724) (lf 9371909854331165917228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501035) (lf 1130537660177088582) (lf 8389501035) (lf 8389501035))) (node (node (lf 810733704834072708) (lf 139651063988240) (lf 8707800042780114944038) (lf 810733704834072708)) (node (lf 105015777091751) (lf 954873077803057168) (lf 105015777091751) (lf 105015777091751)) (node (lf 7852433491) (lf 8265105214304626065460) (lf 7852433491) (lf 7852433491)) (node (lf 16443662549) (lf 1071931485487104008) (lf 16443662549) (lf 16443662549))) (node (node (lf 303139) (lf 1008900885470511148) (lf 9076870070726705397868) (lf 303139)) (node (lf 12953559197) (lf 8264961085922410414108) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 9298167937122211463254) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 6789140486433576091660) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 8707745990788493377558) (lf 10000375941)) (node (lf 1044936279962468488) (lf 1144024269602144328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453701) (lf 9371909852132142661672) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 138004682096672) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3391869) (lf 140753461166112) (lf 112711552966797)) (node (lf 1466419) (lf 1134999473395925008) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 9371765740242601426990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 1130537662727225452) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 963870385950048390) (lf 954848888547205148) (lf 8707800052675719594040) (lf 963870385950048390)) (node (lf 3825655861) (lf 1144031961552699408) (lf 3825655861) (lf 3825655861)) (node (lf 1098995421161226388) (lf 9371846809433940754486) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975260727) (lf 7305739390291907379208) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229469349) (lf 1135014320159031342) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 7896125283639350624284) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1130531058946473992) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 8707908114877520871436) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 828752495148040224) (lf 4764917767)) (node (lf 130303739125901) (lf 1008922875703066708) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028745) (lf 7896017206044386557996) (lf 7047028745) (lf 7047028745)) (node (lf 7449927719) (lf 140754334023716) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973577) (lf 107212852920336) (lf 8560172045895129923620) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 900815587817930768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 9371864819434403758126) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 8559919828922833928200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 466977) (lf 810740302842593320) (lf 8707908145663846449220) (lf 466977)) (node (lf 12953526441) (lf 6715389547731715719196) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164759) (lf 9371846814931498893376) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 8707754990291166740488) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952352403462) (lf 1135006073083625524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 6715389554328785485864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 1130537656284774412) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 1153049057485979662) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 7674674278363839266836) (lf 1204357)) (node (lf 7046766631) (lf 918839882200670272) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1130534358286712852) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3408225) (lf 1071957873766367264) (lf 109960357789828)) (node (lf 131404458746023) (lf 1144037459110920259) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 9371846803936382615596) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 1130512371275055172) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3557007381) (lf 116553870237712) (lf 1153055656032239652) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 963870381587218448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034097864) (lf 9371810779537410097204) (lf 15034097864) (lf 15034097864)) (node (lf 16577880243) (lf 8559964864919107715080) (lf 16577880243) (lf 16577880243))) (node (node (lf 14899724438) (lf 878297596391964716) (lf 1153049061915164752) (lf 14899724438)) (node (lf 4362575925) (lf 7379508363183486566428) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 9371954905720602493000) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 666609712812425228) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 140747554947094) (lf 2483101701)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839069255) (lf 9371846801737359360040) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 137999715434528) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3195253) (lf 1062963868517138464) (lf 24740957921293)) (node (lf 532527) (lf 1134992876326060048) (lf 532527) (lf 532527)) (node (lf 114912724082885) (lf 7527082325669036064814) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1130533262801600592) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 1153049059096592422) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 1144024264971190288) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 9371954894725486215220) (lf 5704818709) (lf 5704818709)) (node (lf 16980549861) (lf 6789140484234552836104) (lf 16980549861) (lf 16980549861))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 1153055660998295662) (lf 1400995)) (node (lf 16980091061) (lf 7822284264148849655836) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 16844587035) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 8560036924712169029644) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 1153030366324899862) (lf 13221666949)) (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 6641611587432091074604) (lf 5436416071) (lf 5436416071)) (node (lf 15906676933) (lf 138005219033120) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3506557) (lf 6789149506826970382372) (lf 918828892453707914)) (node (lf 12148170899) (lf 819749693805658128) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 7896071250339426730030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 140754334629998) (lf 8523735143) (lf 8523735143))) (node (node (lf 270359) (lf 1008895937198424092) (lf 1153052358839484472) (lf 270359)) (node (lf 4362543157) (lf 6420223628153316507676) (lf 4362543157) (lf 4362543157)) (node (lf 5839151175) (lf 8265096208204882935862) (lf 5839151175) (lf 5839151175)) (node (lf 17114783987) (lf 8781478916191355863048) (lf 17114783987) (lf 17114783987))) (node (node (lf 6641602578041397330052) (lf 878307492533633076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 7896161312436369653788) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1130538755527983112) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 1153052355886694412) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 1062939679260966944) (lf 11208302727)) (node (lf 130304812884109) (lf 1135023662652096579) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035271) (lf 7084369473998944649260) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1130517866820010022) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140957193) (lf 94562496643088) (lf 8707755005684329529380) (lf 1140957193)) (node (lf 134702591025331) (lf 1008901980485435408) (lf 134702591025331) (lf 134702591025331)) (node (lf 663625) (lf 8265105211006091182126) (lf 663625) (lf 663625)) (node (lf 7449976937) (lf 639585916024897544) (lf 7449976937) (lf 7449976937))) (node (node (lf 1286173) (lf 900812295390167080) (lf 1153051260133146692) (lf 1286173)) (node (lf 516147) (lf 7822194192156302082076) (lf 516147) (lf 516147)) (node (lf 999917328870719638) (lf 9298077853035035983936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001705) (lf 8560226073697495678984) (lf 17249001705) (lf 17249001705))) (node (node (lf 100616656707719) (lf 878307492667850806) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 7822194198753371848744) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827031) (lf 1130493675953225742) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 1153003977911222292) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8560181044298291658772) (lf 1204359)) (node (lf 3825541157) (lf 954870336271843392) (lf 3825541157) (lf 3825541157)) (node (lf 112713432342661) (lf 7379562412976084877352) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 137998775877654) (lf 1876163) (lf 1876163))) (node (node (lf 109962438189188) (lf 3539297) (lf 936856480001851424) (lf 109962438189188)) (node (lf 1071952929991475342) (lf 1144052856904466556) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 42336231399437) (lf 9298077842039919706156) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 1130534361507938372) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801187861) (lf 123156241842192) (lf 8781478932684030279718) (lf 46732801187861)) (node (lf 65424767508519) (lf 900825483422728208) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 9298059832039456702516) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 738665108095631368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 4362346525) (lf 864785697394393132) (lf 1153051260938453072) (lf 4362346525)) (node (lf 4094074925) (lf 8264952078723155656732) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 9371909871923351961676) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 1153003977374351372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1153011674626949142) (lf 4630618117)) (node (lf 101716168319113) (lf 963880282359513160) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 9298077839840896450600) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 107756703186971) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3162487) (lf 140751447654432) (lf 80999653353768227677749252)) (node (lf 368681) (lf 810740295393411088) (lf 368681) (lf 368681)) (node (lf 112713566560397) (lf 9371756733043346669614) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 140754334384208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832446984211) (lf 864780749122306076) (lf 7305793459875714990136) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 1135019264605519888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 7896071254737473241142) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547829) (lf 9002749773083725561864) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414894044227608610) (lf 819750800632234030) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808193998979228) (lf 9371810766343270563868) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820749) (lf 74768938393608) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 1153022669072302092) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 8707908120375079010326) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 7895990184446622285868) (lf 5436416069) (lf 5436416069)) (node (lf 15369543845) (lf 1130504672546062372) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973575) (lf 3408255) (lf 9002758795676143108132) (lf 1140973575)) (node (lf 16308920467) (lf 954857684640038928) (lf 16308920467) (lf 16308920467)) (node (lf 7449665551) (lf 7527172397661583638574) (lf 7449665551) (lf 7449665551)) (node (lf 909359) (lf 5239505895649074839560) (lf 909359) (lf 909359))) (node (node (lf 2214764553) (lf 1134992876326379548) (lf 8707755023276515573828) (lf 2214764553)) (node (lf 101717107974313) (lf 7527028272577902870556) (lf 101717107974313) (lf 101717107974313)) (node (lf 7986667543) (lf 9371909859828724056118) (lf 7986667543) (lf 7986667543)) (node (lf 17114783959) (lf 8560172030501967134728) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412526040113556504708) (lf 918833290969448500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 8265105201110486532124) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976408625308) (lf 1130493675819008012) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050817) (lf 936826793187606542) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 882796790993436704) (lf 13355835527)) (node (lf 1062952877763674252) (lf 1144030866671910996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455598217) (lf 9297978762848117375020) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 98966985670672) (lf 8707800041680603316260) (lf 5435957257)) (node (lf 103916265447589) (lf 864790088797028368) (lf 103916265447589) (lf 103916265447589)) (node (lf 663569) (lf 9371954891426951331886) (lf 663569) (lf 663569)) (node (lf 909417) (lf 6051198663690790535176) (lf 909417) (lf 909417))) (node (node (lf 85837127663781805736280084) (lf 918841537642201128) (lf 1153035867104346182) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 9371720694350722990108) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 9298113881832055013440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 8707908112678497615880) (lf 17248985273) (lf 17248985273))) (node (node (lf 6715398561535624495238) (lf 954863182198366262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 9371720700947792756776) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 1130531059349127182) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 936830091722489876) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 9076861015148939018260) (lf 1335435)) (node (lf 57728185999397) (lf 1008911880586788928) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 8265006128515753967656) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1130511268676403222) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3342691) (lf 1107993268392067104) (lf 11476770955)) (node (lf 3154485289) (lf 810733698323546128) (lf 3154485289) (lf 3154485289)) (node (lf 51132458639373) (lf 9298113870836938735660) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 1130517868967493702) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 138546787147792) (lf 8707745999584586399782) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 1008911876090232848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 7896161325630509187124) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781667380) (lf 891787497707929608) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 53330676293661) (lf 954857684640227372) (lf 8781713156148537688168) (lf 53330676293661)) (node (lf 8389107757) (lf 7379517370382741323804) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 9298122900026426048596) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 936825693675978764) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 7674674279463350894614) (lf 9463472261)) (node (lf 828755251310133384) (lf 1008916280780783688) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035937878814244998) (lf 9298113868637915480104) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 114354578259995) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3449251) (lf 1099008059235991584) (lf 112711552835723)) (node (lf 4362412049) (lf 918826688060915728) (lf 4362412049) (lf 4362412049)) (node (lf 130306960662733) (lf 7822239238048180518958) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 900827138327379996) (lf 8560181064089500958776) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1135023662652096528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 7822320307239519846454) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 8560036922513145774088) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413531813) (lf 1008901984982138926) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 1130504670667014152) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 8781541968785162420236) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1153051257046138902) (lf 1543626759)) (node (lf 7315234853) (lf 1144026468625399884) (lf 7315234853) (lf 7315234853)) (node (lf 4899512329) (lf 7084360466799689891884) (lf 4899512329) (lf 4899512329)) (node (lf 7047274567) (lf 1130533259848810532) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3539327) (lf 8707691955289546227748) (lf 11745222791)) (node (lf 64325255864357) (lf 1144008871808172048) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054862) (lf 7822338317239982850094) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773485231) (lf 6789032397843495747592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 172041) (lf 774711505823563816) (lf 1153030369411907652) (lf 172041)) (node (lf 12416639145) (lf 9297915703657241051164) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 7822320312737077985344) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 9076680864566774104072) (lf 16577650871) (lf 16577650871))) (node (node (lf 88858040197222780681601030) (lf 963869287243235380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362543137) (lf 9371954881531346681884) (lf 4362543137) (lf 4362543137)) (node (lf 8523620447) (lf 1130512367516958732) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 1153022669206519822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1071947978161569824) (lf 1122313)) (node (lf 3154436111) (lf 1135024762163740739) (lf 3154436111) (lf 3154436111)) (node (lf 936859236700815496) (lf 7896071249239915102252) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 1130512370469748792) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 105557613084688) (lf 1153035864822644772) (lf 12013707411)) (node (lf 134702591025317) (lf 963869282075574288) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 7527091336166825705524) (lf 5436448785) (lf 5436448785)) (node (lf 893009) (lf 8559955857719852957704) (lf 893009) (lf 893009))) (node (node (lf 103364630315148) (lf 963862690173468712) (lf 8781713137456840015942) (lf 103364630315148)) (node (lf 1564851) (lf 7527055294175667142684) (lf 1564851) (lf 1564851)) (node (lf 6510272585) (lf 9371909865326282195008) (lf 6510272585) (lf 6510272585)) (node (lf 1153056760913526968) (lf 9003074032256896827400) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8264925063722461151272) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 1130493676355878932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244303) (lf 1098959680723746836) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 8560027921910960783380) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 900825483422752832) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943860034904130) (lf 7896017203845363302440) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1130517865612050452) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3539291) (lf 936849882931986464) (lf 110512261111943)) (node (lf 131403384971431) (lf 1135030262339436640) (lf 131403384971431) (lf 131403384971431)) (node (lf 630859) (lf 7822320301741961707564) (lf 630859) (lf 630859)) (node (lf 13282128667113555558440) (lf 1130537659237564472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 945853788350218387) (lf 112155286855696) (lf 9076861023945032040484) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 900819985864507408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 7896071253637961613364) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 7231799291609604079624) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819030159) (lf 1134999476013858856) (lf 1153055658313941062) (lf 12819030159)) (node (lf 2056363) (lf 9371729701549977747484) (lf 2056363) (lf 2056363)) (node (lf 696393) (lf 9298122893429356281928) (lf 696393) (lf 696393)) (node (lf 2056315) (lf 1153055654153191432) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3260711) (lf 936831191234117654) (lf 1089541)) (node (lf 57728185999369) (lf 1135014321366990912) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 7896107275837910876200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3285391) (lf 1107994367903711264) (lf 1155085)) (node (lf 3154452497) (lf 954848888546885648) (lf 3154452497) (lf 3154452497)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 1130538759688732742) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954848892909928580) (lf 756694358065217564) (lf 1153035864956862502) (lf 954848892909928580)) (node (lf 101717107859607) (lf 963880277192015888) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 9298122882434240004148) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662517) (lf 1107960283042938888) (lf 16443662517) (lf 16443662517))) (node (node (lf 319523) (lf 1008900880973979692) (lf 1153052362329145452) (lf 319523)) (node (lf 16980123837) (lf 9297978754052024352796) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 9372081014206750490710) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 7674584201973245181964) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 1153029266813255702) (lf 11074117765)) (node (lf 1044936279962452104) (lf 954875282128011340) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 4899528773) (lf 9298167911833444024360) (lf 4899528773) (lf 4899528773)) (node (lf 15638241477) (lf 138005084799008) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3416479) (lf 1108019656671526944) (lf 774704907278172292)) (node (lf 3691421747) (lf 1144006672784883728) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7379562416274619760686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 140754334613612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675913) (lf 954870333855924252) (lf 1153035866164822072) (lf 1543675913)) (node (lf 35737953558569) (lf 1135030259721961488) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 7822338321638029361206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 7674674271766769500168) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 8265060165114212745244) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 1130533257969762312) (lf 15101304989) (lf 15101304989)) (node (lf 17249067261) (lf 1153049057351761932) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 891802890870751264) (lf 4765048839)) (node (lf 103915460010125) (lf 1008922871206674499) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614661) (lf 8264952087519248678956) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1130504672680280102) (lf 7986798663) (lf 7986798663))) (node (node (lf 2214731791) (lf 92369915805712) (lf 8707745998485074772004) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 918829986595848208) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 663629) (lf 7896161322331974303790) (lf 663629) (lf 663629)) (node (lf 139654017663150) (lf 8707493781512778776584) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 466953) (lf 819747502097350696) (lf 8781695121958818873412) (lf 466953)) (node (lf 864792845495992488) (lf 7084324429206577840156) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804653068487) (lf 7822338327135587500096) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001717) (lf 8781541966586139164680) (lf 17249001717) (lf 17249001717))) (node (node (lf 100617059377319) (lf 1135014320561684532) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 7084324435803647606824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 1130538755796418572) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 9076861011850404134926) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 8781478922788425629716) (lf 1335429)) (node (lf 31338833174537) (lf 918841539252813888) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 7379517376979811090472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581))) (node (node (lf 900812293645844612) (lf 3473761) (lf 1107986671322202144) (lf 900812293645844612)) (node (lf 131403384938639) (lf 1144037463741677664) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 7822338316140471222316) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1130517868833275972) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704491029) (lf 116561319460880) (lf 7674674288259443916838) (lf 5704491029)) (node (lf 9002857885867424645268) (lf 1008906378532012048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 7822320306140008218676) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 8707538817509052563464) (lf 16309182643) (lf 16309182643))) (node (node (lf 14899724430) (lf 810742501865848876) (lf 8781713142954398154832) (lf 14899724430)) (node (lf 4362575917) (lf 7527082315773431414812) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 8265096220299510841420) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 8707529812508821061644) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 7674584207470803320854) (lf 4630585349)) (node (lf 101716168335497) (lf 918844288233209928) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912794631) (lf 7822338313941447966760) (lf 6912794631) (lf 6912794631)) (node (lf 7315726437) (lf 137999849668640) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 3277173) (lf 1071971067906097184) (lf 42333143965709)) (node (lf 385041) (lf 1144000075715018768) (lf 385041) (lf 385041)) (node (lf 130306155323595) (lf 7896017207143898185774) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1130534362313244752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248516) (lf 783712101566103580) (lf 9076861025044543668262) (lf 954862087519248516)) (node (lf 135801968418967) (lf 954875276826345488) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433429) (lf 9372080995515052818484) (lf 7852433429) (lf 7852433429)) (node (lf 16980549845) (lf 7674584199774221926408) (lf 16980549845) (lf 16980549845))) (node (node (lf 1466531) (lf 1144008874291871788) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 7896071240443822080028) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1130480481410842632) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 8707610877302113878028) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 8781587010278994346006) (lf 13221798021)) (node (lf 15772000427) (lf 963882483530252364) (lf 15772000427) (lf 15772000427)) (node (lf 7047028807) (lf 6715398563727063498796) (lf 7047028807) (lf 7047028807)) (node (lf 15906676901) (lf 17180131355) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7674593222366639472676) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 864785690750451728) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 8265006131814288850990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909415) (lf 1130538762775740532) (lf 909415) (lf 909415))) (node (node (lf 3825393673) (lf 1008892084880957468) (lf 1153055657374416952) (lf 3825393673)) (node (lf 3825639465) (lf 6641584557038233780252) (lf 3825639465) (lf 3825639465)) (node (lf 6376054855) (lf 9298113876334496874550) (lf 6376054855) (lf 6376054855)) (node (lf 16577880279) (lf 1153022668803866632) (lf 16577880279) (lf 16577880279))) (node (node (lf 8412526040113757855906) (lf 900818886352863267) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564855) (lf 8265096193911231774748) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 140754333794312) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 675618011578810382) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1107975676205760544) (lf 13355786375)) (node (lf 846771849111306380) (lf 1135023667417153620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614601) (lf 7527091331768779194412) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375))) (node (node (lf 2214731789) (lf 107213926793232) (lf 9076689887159191650340) (lf 2214731789)) (node (lf 99517816152213) (lf 1135002771930857488) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 9298122879135705120814) (lf 5436416017) (lf 5436416017)) (node (lf 7449976913) (lf 7674485120582419595272) (lf 7449976913) (lf 7449976913))) (node (node (lf 18143888187405) (lf 900827139132686376) (lf 8560226107782356140102) (lf 18143888187405)) (node (lf 516123) (lf 7895981168451274506268) (lf 516123) (lf 516123)) (node (lf 1108007568553951382) (lf 9371864829330008408128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001657) (lf 8707800026287440527368) (lf 17249001657) (lf 17249001657))) (node (node (lf 127005875314855) (lf 900819985864613942) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 7895981175048344272936) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 1130494775464869902) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 738671705165398036) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 8707754996888236507156) (lf 1335431)) (node (lf 2751766537) (lf 963875884313002048) (lf 2751766537) (lf 2751766537)) (node (lf 125908377215173) (lf 7527136365566029725736) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1130493676490096662) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3162467) (lf 1044942872669356064) (lf 1138699)) (node (lf 1071961176664260750) (lf 756690501989793808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 9371864818334892130348) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130537660042870852) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 123151745310736) (lf 1153022670817132582) (lf 99516339626131)) (node (lf 65424633159703) (lf 918839882200645648) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 9371846808334429126708) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 747672307484590088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509830173) (lf 864785690951942188) (lf 1153052360450097232) (lf 6509830173)) (node (lf 4094074909) (lf 9297969746852769595420) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 9298167931624653324364) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 738667307118886924) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 8560036930209727168534) (lf 2483200005)) (node (lf 128105521160357) (lf 963880277192015939) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023044231) (lf 9371864816135868874792) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 138001863180320) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 1062977062656868384) (lf 81000834017446539126980612)) (node (lf 4362444817) (lf 819747494782369808) (lf 4362444817) (lf 4362444817)) (node (lf 121510062301381) (lf 7084369475098456277038) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 1130533264412213352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159251) (lf 864776894858919964) (lf 8560172056890246201400) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1144026463994478608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 8265006136212335362102) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 1153011673687425032) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274378863047984037892) (lf 864786796906020910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7527172387765978988572) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 137997836353544) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 7305793435686459179020) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 8264925065921484406828) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1130511269615927332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154255887) (lf 3441023) (lf 1153012775078117412) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 963864884028997648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054918) (lf 7822320302841473335342) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735147) (lf 5534653800828964536328) (lf 8523735147) (lf 8523735147))) (node (node (lf 3825475605) (lf 1135014318951071772) (lf 8781541999571487998020) (lf 3825475605)) (node (lf 12416639157) (lf 7822176177757792567324) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 9298167919530025418806) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783927) (lf 8707745983091911983112) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 2089151) (lf 9298122869240100470812) (lf 2089151) (lf 2089151)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 1107963581577822222) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 936839987327189024) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 7379562415175108132908) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436088337) (lf 107214463729680) (lf 8781587017975575740452) (lf 5436088337)) (node (lf 103916265447573) (lf 900818886352863248) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 9372080992216517935150) (lf 5436448841) (lf 5436448841)) (node (lf 909393) (lf 6124985639985762959368) (lf 909393) (lf 909393))) (node (node (lf 85837127663781805736280076) (lf 954855490918711336) (lf 8707908146763358076998) (lf 85837127663781805736280076)) (node (lf 1548467) (lf 6641611578635998052380) (lf 1548467) (lf 1548467)) (node (lf 6510272597) (lf 9371900858127027437632) (lf 6510272597) (lf 6510272597)) (node (lf 16443580601) (lf 8781695088973470040072) (lf 16443580601) (lf 16443580601))) (node (node (lf 8486322024707362447522) (lf 954870335600754742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 7084333443002902364200) (lf 680003) (lf 680003)) (node (lf 141302345490641) (lf 1130534357884059662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195149) (lf 1044916484389994516) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 1153051256911921172) (lf 1597579)) (node (lf 57727112224777) (lf 1008911876090257472) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 9298023796645367906344) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1130517865746268182) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3178857) (lf 140750642249760) (lf 13624254603)) (node (lf 4362461229) (lf 819740897712504848) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130531063107223622) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 138551552344080) (lf 1153029267886997542) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 1135012667535654928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309182611) (lf 8265096207105371308084) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 936823494652723208) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362346513) (lf 954870334929666092) (lf 9003074085033454960744) (lf 4362346513)) (node (lf 8389107741) (lf 7527091322972686172188) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 9371909876321398472788) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 1062926485121400844) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 8781478923887937257494) (lf 10000343173)) (node (lf 1044936279962468516) (lf 1135017065582231619) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486466154191170060422) (lf 9371900844932887904296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 138002668584992) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3187075) (lf 1108015258624950304) (lf 95118293049477)) (node (lf 532521) (lf 954855485616750608) (lf 532521) (lf 532521)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 140754334580840) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429642887) (lf 918820090991370268) (lf 8707755016679445807160) (lf 14429642887)) (node (lf 1515577) (lf 1144030862041055248) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 7896107283534492270646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 8707610875103090622472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95119098552453) (lf 1008901980485607470) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 9298059818845317169180) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1130511267736879112) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 1153030365653811212) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 1153055655092715542) (lf 2617368583)) (node (lf 7315234829) (lf 963886879429279828) (lf 7315234829) (lf 7315234829)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1130534359360454692) (lf 7047274535) (lf 7047274535))) (node (node (lf 95667109314694) (lf 116561319460899) (lf 1153022670682914852) (lf 95667109314694)) (node (lf 64325255864341) (lf 810743593928343568) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407022094) (lf 7896125293534955274286) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 466965) (lf 783718705078321192) (lf 8560226106682844512324) (lf 466965)) (node (lf 106115288703145) (lf 9371702679952213475356) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038389123694614) (lf 7896107289032050409536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421719) (lf 1153029265873731592) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120685952419553314) (lf 1008905283517022260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11806208975238779568160) (lf 9372080982320913285148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778327) (lf 1130531059214909452) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 7305793436785970806798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751602697) (lf 3391835) (lf 1107976775717404704) (lf 2751602697)) (node (lf 7449468967) (lf 1135024766928781398) (lf 7449468967) (lf 7449468967)) (node (lf 1044945627757707400) (lf 8265006130714777223212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 1130517868027969592) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 107215269134352) (lf 8707908128071660404772) (lf 14161191059)) (node (lf 134702591025301) (lf 1008905279020367888) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 8264961099116549947444) (lf 6510223433) (lf 6510223433)) (node (lf 860241) (lf 8707529810309797806088) (lf 860241) (lf 860241))) (node (node (lf 120956816359564) (lf 963877533915988008) (lf 9003074066341757288518) (lf 120956816359564)) (node (lf 1564843) (lf 7822203199355556839452) (lf 1564843) (lf 1564843)) (node (lf 794711) (lf 9298167925027583557696) (lf 794711) (lf 794711)) (node (lf 140753999134904) (lf 9076861008551869251592) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1384489) (lf 1144014371850010678) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 6715425583125804515368) (lf 1728707) (lf 1728707)) (node (lf 140752589668572) (lf 1130494775867523092) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457297) (lf 1107966880112705556) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1106053) (lf 3375389) (lf 8707601874500905631764) (lf 1106053)) (node (lf 3825541159) (lf 900827140743299136) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 8264952085320225423400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 1130531059751780372) (lf 942181) (lf 942181))) (node (node (lf 110512261111941) (lf 3318163) (lf 1044936275599491104) (lf 110512261111941)) (node (lf 131403384971407) (lf 1135030259721961539) (lf 131403384971407) (lf 131403384971407)) (node (lf 876619) (lf 7896107278036934131756) (lf 876619) (lf 876619)) (node (lf 15638257865) (lf 1130538758749208632) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 112163272884240) (lf 1153051257985663012) (lf 1220629)) (node (lf 9002857885867424759956) (lf 918834384642424848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027423944) (lf 8265006135112823734324) (lf 14027423944) (lf 14027423944)) (node (lf 16443662515) (lf 7305586267904576503816) (lf 16443662515) (lf 16443662515))) (node (node (lf 12751913102) (lf 1144006675268616232) (lf 8707908152260916215888) (lf 12751913102)) (node (lf 1126004373065187498) (lf 6715425576528734748700) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794697) (lf 9371909869724328706120) (lf 794697) (lf 794697)) (node (lf 1024123) (lf 639588115048153100) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3309863) (lf 1071939182068498454) (lf 872488965)) (node (lf 101716168335525) (lf 1144019869408149568) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 8265042157312772997160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559947) (lf 3457393) (lf 140750776483872) (lf 15944059559947)) (node (lf 385065) (lf 963856087935844368) (lf 385065) (lf 385065)) (node (lf 100344827939107644646129676) (lf 9371954890327439704108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 140754334302278) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087519248530) (lf 774708756574732316) (lf 8707908129171172032550) (lf 954862087519248530)) (node (lf 135802102669479) (lf 1008916274136809488) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820741) (lf 9371909858729212428340) (lf 6241820741) (lf 6241820741)) (node (lf 139104664576213) (lf 140746615422984) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 9076897092324469669996) (lf 1351843)) (node (lf 12685058221) (lf 7379562406379015110684) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967398977738) (lf 9372081019704308629600) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445872513900345000124) (lf 8707601870102859120652) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 7674737329858134196246) (lf 13221601413)) (node (lf 3154485291) (lf 954875276826345539) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 9371954888128416448552) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 135247849324571) (lf 15638241445) (lf 15638241445))) (node (node (lf 918820095354028164) (lf 3441021) (lf 140753863868448) (lf 918820095354028164)) (node (lf 7717969971) (lf 783720896249823248) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 7527136368864564609070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 1130537662861443182) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 188437) (lf 963856087936163868) (lf 9076861034940148318264) (lf 188437)) (node (lf 4362543159) (lf 1144037459110920208) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269653250196) (lf 8265060179407863906358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386390102) (lf 8560117987306438590472) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 9298077833243826683932) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 1130534357481406472) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002337) (lf 9076861010750892507148) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 936838887815544864) (lf 9597689991)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 9297969755648862617644) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957263) (lf 107213658325008) (lf 1153029267752779812) (lf 5435957263)) (node (lf 101716973740197) (lf 954858784151683088) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 8265096203806836424750) (lf 5436448785) (lf 5436448785)) (node (lf 139654017630382) (lf 9076428662987640897544) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330428900450144256008) (lf 864783498371137576) (lf 9003074065242245660740) (lf 10330428900450144256008)) (node (lf 516157) (lf 7379472334386467536924) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 7896125303430559924288) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 9002902895471056437256) (lf 16577896681) (lf 16577896681))) (node (node (lf 96218610196615) (lf 864791194952532022) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 7379472340983537303592) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843423) (lf 140754333827084) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 675621310113693716) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7305793440084505690132) (lf 1597573)) (node (lf 57728185999399) (lf 954868685058244672) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 7896026211044618059816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1130538756333289492) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 3490145) (lf 140749836845088) (lf 900812293645844612)) (node (lf 855780147877691534) (lf 1144052854756982908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1053954476615417994) (lf 7896125292435443646508) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241449) (lf 1130531062973005892) (lf 15638241449) (lf 15638241449))) (node (node (lf 5704687637) (lf 117653516083216) (lf 8560118003799113007142) (lf 5704687637)) (node (lf 1499191) (lf 1135007169977434128) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 7896107282434980642868) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 8781325793804024987656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122058542596238) (lf 878300894926897196) (lf 9003074071839315427408) (lf 122058542596238)) (node (lf 4362575901) (lf 7822230220953321111580) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 9298113888429124780108) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 1153002877862707212) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 128105521160359) (lf 954873077803057219) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 7896125290236420390952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 101158828113947) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3309941) (lf 1098992666072973344) (lf 42334217707533)) (node (lf 4362444841) (lf 774711497837576208) (lf 4362444841) (lf 4362444841)) (node (lf 114912724082829) (lf 8264952088618760306734) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1130537660848177232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 878297595318222876) (lf 1153051258119880742) (lf 1237015)) (node (lf 135801968320663) (lf 963882476215304208) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 7379562420672666271798) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 8560027915313891016712) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 1144008871808360492) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 8265006121918684200988) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1130484879457419272) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 7674674273965792755724) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 9076734915458884042774) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1008918477656555596) (lf 11745452171) (lf 11745452171)) (node (lf 4899528713) (lf 7084333445201925619756) (lf 4899528713) (lf 4899528713)) (node (lf 16443547845) (lf 17181925408) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707908) (lf 3359103) (lf 8560036937906308562980) (lf 918828892453707908)) (node (lf 12282388627) (lf 900814488306286608) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 9298023799943902789678) (lf 7449747527) (lf 7449747527)) (node (lf 1040495) (lf 140754334679156) (lf 1040495) (lf 1040495))) (node (node (lf 188425) (lf 1008913529384468508) (lf 7674737355146901635140) (lf 188425)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 7986667591) (lf 8265105215404137693238) (lf 7986667591) (lf 7986667591)) (node (lf 16577880247) (lf 7305793433487435923464) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412490009117514285188) (lf 900818892459933748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 9298113862040845713436) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1130484879725854732) (lf 14832738461) (lf 14832738461)) (node (lf 141304358772929) (lf 1153003977508569102) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 140748494503968) (lf 10134610055)) (node (lf 1062952877763674276) (lf 1144030864524427348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 7896026213243641315372) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957261) (lf 95668450738192) (lf 1153030367264423972) (lf 5435957261)) (node (lf 134702322573477) (lf 1144009971319816208) (lf 134702322573477) (lf 134702322573477)) (node (lf 794705) (lf 9371909855430677545006) (lf 794705) (lf 794705)) (node (lf 909421) (lf 5534689829625983565832) (lf 909421) (lf 909421))) (node (node (lf 85835946946058649289785356) (lf 918826688060915747) (lf 8707800060372300988486) (lf 85835946946058649289785356)) (node (lf 417819) (lf 8264916049926136627228) (lf 417819) (lf 417819)) (node (lf 1108003719927611542) (lf 7896161332227578953792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 8781587002582412951560) (lf 16577798329) (lf 16577798329))) (node (node (lf 100617059360903) (lf 918834384642531382) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1130511268139532302) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 828743699054985236) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1153035863748902932) (lf 1597575)) (node (lf 7046766629) (lf 963875879145463872) (lf 7046766629) (lf 7046766629)) (node (lf 117111478853765) (lf 7822284270745919422504) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1130494776001740822) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3195235) (lf 1062957271447273504) (lf 1006739467)) (node (lf 1071961176664227982) (lf 774704900767711248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 7896161321232462676012) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 123158389325840) (lf 7305793449980110340134) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 954868679756480528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 7822338320538517733428) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798484) (lf 828737101985218568) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 35736342732817) (lf 918841537910636588) (lf 1153055658985029712) (lf 35736342732817)) (node (lf 8389107765) (lf 9371756723147742019612) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 9371954907919625748556) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 828739301008474124) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1153012774138593302) (lf 4630683653)) (node (lf 128104447385737) (lf 963880284506996808) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 7896161319033439420456) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 108856349032475) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3277175) (lf 1108013059601661984) (lf 95118293049483)) (node (lf 532525) (lf 864783491727163408) (lf 532525) (lf 532525)) (node (lf 130306155323589) (lf 7379517380278345973806) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 1130534363923857512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 1153029269094957112) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 963886874261880848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 9298023804341949300790) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 6789149491433807593480) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414891845003001860) (lf 900827139535339566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 7822320292945868685340) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 1130493675550572552) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 8707745985290935238668) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 1153049058022850582) (lf 2617319431)) (node (lf 3020251149) (lf 1135019269370642508) (lf 3020251149) (lf 3020251149)) (node (lf 44535120437257) (lf 9297942734051098345516) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 7674674287159932289060) (lf 9961448974183116652550)) (node (lf 1482805) (lf 1008900880973791248) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 7896107279136445759534) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735143) (lf 630578716770140168) (lf 8523735143) (lf 8523735143))) (node (node (lf 270357) (lf 1144000075715338268) (lf 9002902928456405270596) (lf 270357)) (node (lf 106115288719529) (lf 7895963154052764991516) (lf 106115288719529) (lf 106115288719529)) (node (lf 47834326425623) (lf 9371954895824997842998) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 8781532959386884407304) (lf 16577781975) (lf 16577781975))) (node (node (lf 30239724216359) (lf 954862087988478004) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 9371909845535072895004) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130504670935449612) (lf 6510338135) (lf 6510338135)) (node (lf 17248821441) (lf 7674584203072756809742) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 1044926379994693664) (lf 13355901063)) (node (lf 1062952877763625100) (lf 1008923977362178134) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 7527136367765052981292) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 140754334040102) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907356971112272592904) (lf 100066497314832) (lf 9002947946860493013028) (lf 82209907356971112272592904)) (node (lf 134702859493557) (lf 918833285130780688) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 7084369478396991160372) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 6789068426640514777096) (lf 7315726417) (lf 7315726417))) (node (node (lf 85837127663780156267462668) (lf 954855485616971816) (lf 8781695123058330501190) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 6715398554930970476572) (lf 1548459) (lf 1548459)) (node (lf 5839167561) (lf 8265105220901695832128) (lf 5839167561) (lf 5839167561)) (node (lf 17248886969) (lf 9076842994153359736840) (lf 17248886969) (lf 17248886969))) (node (node (lf 8486285992611741450374) (lf 1008906378532118582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7379481348182792060968) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 140754333843470) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244301) (lf 1062930883167911956) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1153052356423565332) (lf 1335443)) (node (lf 3825541129) (lf 1008913531800387648) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172896167502018) (lf 9371810772940340330536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3211625) (lf 936857579513495584) (lf 11476787339)) (node (lf 3154485265) (lf 864776894657298448) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939109294114947140) (lf 8265105209906579554348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1130533262130511942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 139648916504592) (lf 1153030367398641702) (lf 117110136348821)) (node (lf 101717107957927) (lf 1144019866924613648) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 9298113875234985246772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101521842143284) (lf 1044909887320227848) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6509830161) (lf 963864889196724268) (lf 9076861061328427384936) (lf 6509830161)) (node (lf 12953559221) (lf 7822239228152575868956) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 9298167936022699835476) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 1107962482066194444) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 9076626829067826954262) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1135017070347386952) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 138004279394336) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3219847) (lf 140753326932000) (lf 112710479093893)) (node (lf 335889) (lf 963862685005709328) (lf 335889) (lf 335889)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598572) (lf 1071986461069115419) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429905047) (lf 918841536836894748) (lf 9076689898154307928120) (lf 14429905047)) (node (lf 35737953558581) (lf 1008923970718318608) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 8265042165009354391606) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 9002758780282980319240) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125905692598437) (lf 1008913530592428078) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 9371846795140289593372) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 1130512367248523272) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 8707800028486463782924) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 1153056754604359702) (lf 4764852231)) (node (lf 59926403915789) (lf 963886874261880899) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 7527082324569524437036) (lf 7047094345) (lf 7047094345)) (node (lf 7986864231) (lf 1130537657895387172) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 89620666875920) (lf 7305793448880598712356) (lf 9346855575561)) (node (lf 64324987297813) (lf 819750793317302288) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879004368910) (lf 8265060175009817395246) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017663206) (lf 7305541231908302716936) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3825475593) (lf 783718698635870248) (lf 8707800059272789360708) (lf 3825475593)) (node (lf 12953526453) (lf 6420241642551826022428) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 8265042170506912530496) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 7674737322161552801800) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811084653856798556166) (lf 1008905279020490804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728441) (lf 6420241649148895789096) (lf 141300197728441) (lf 141300197728441)) (node (lf 8523604055) (lf 1130533258238197772) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 8707800029585975410702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 3440987) (lf 140748628738080) (lf 4899086345)) (node (lf 7449468943) (lf 1144031964036055126) (lf 7449468943) (lf 7449468943)) (node (lf 1044949476249747592) (lf 9298023798844391161900) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 1130531062167699512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 109955995164688) (lf 9076843009546522525732) (lf 12013723795)) (node (lf 103915996881045) (lf 1135006070465789968) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223377) (lf 7379562419573154644020) (lf 6510223377) (lf 6510223377)) (node (lf 1657385143260479568) (lf 8781316786604770230280) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 120958896808084) (lf 1008898686447255592) (lf 9076861042636729712710) (lf 120958896808084)) (node (lf 2056383) (lf 7895990175650529263644) (lf 2056383) (lf 2056383)) (node (lf 712777) (lf 9371954901322555981888) (lf 712777) (lf 712777)) (node (lf 135256306679992) (lf 1153051256106614792) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2751782949) (lf 1144021519950659638) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 7084360464600666636328) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 1130504671472320532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522833) (lf 140747420729364) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p40985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221c3f843398cf201b421e4337866e0dec19c533580764bf2956c1a325594cb60d2932ca66709e43725331834a09ec0ef80d710464cbe45a87faa65b197403081e0886f0fe421b532b80e610ea186c1c102420c26186837506114ca62df93278bc617ea914c07924514c76280931ca64b05940ad8feea647431c83782df1ffd4c860d38045039540868108fef02a23f9a810c15d028e408298fc0f902454c762df85fa8d8f006405c91c88d871b1c30786c2a63705f407c91c8a633196c34253178ca6074a98ac5350b4d4c4e1b993118bce0632987c5c125c107ee1e683d103f54c362e292e0a6170f2c198530990c2231443553078f1a1b920dac1a30062097c0da5305878e46ec0c5930381f204a2980c0f501ca03b47c452ff8132037297ec09901914bee0c680f90132008a97cc3a125c70f1c97151dfa3be169a972c11725c94bde0d492f58cf607ea979c7d70c014bc61e29244a5df0374125809904e9180e1fb8602a5db0f1c1f046038b7e170421346018c06164c300483991b60dc44228838a5d717ac2b452e986364b9e46a8833917620ca972c5cb02fd4b8e1b183e0a52f067c94b52e18bce17ea96fc099018d145628a870e9157215445f88aaa5bb06ac1258022a5b746ec09152d98626078296bc3c507c14b5613c86e2a5a7005431452d187e2019421752cf903222b645288aca59b0b241c352cb835219dc31452c98dce1fb2963c22d0cee01ac0fb481581062054962c8bf0fdd4b0e373889ca583020c42988bd0fd94afe124828e918f3a1416c8e0c90df231c45d886ea57b010421247098c521e3c38485a6a577068c91081b8a57316bc3ca440987de102295bc8bd10a54ad695a907703fe41a295ac21704164182959c31318194ac60d181b48f2f1e1c3cb47958f0e1e52382c78f0e094abe1f7863108aa102240bc7f7102d1c1638285a6a55b0b643198035036d4aae31884590d093e1e7c380ef01c23f4a7c3cf8701ce3e6a954c73b0f4d4a9e07c8124a54b062c1ea83d10dc9033e2f683d50f81032e0658009019d4a8e2e3840f09894a861e4878d0e961f343df529d87361ab43cd44a98bca4a72251c4a30b1a12a294fc78b0b921cb43d5529d8f1a1f3c94dc3c90f814a662c9818ca52f06440ce8baea52b05a429681728f5317343d4529389de1b3c8ca412d8f161e9c3d487030c9218a2093c127001604b21f5c1a7007e194417d823303a10fa61d6817a81270fac1b983e88123024c0038090a52301a4048528f80961082946c09d095e032221fc077087d4a2e2f987b3251346fc44448059176201221fc3f90ace19e421f528787a61f0a942c645083d4a0e323822b0d254a060d48325045e07e293fc6330369497e29985370b4d000e001800124bd49f61688386a4f71cd43bf527985920cca93bc04b025149d645e889ca4e703e40a147c38f1a1f0a938c46524b549be28985a6915f119c93147df8fbe22ba936cdf50b4d49ae329804d084549a6443884ea4cf22fc40a526588d6498e337925aa4c303ec1c3481d80920c0409447e38fc6207292fc6310d0a485c2054879914a21e292ec5a706f2060a21cc3f90871496e1fc843aa4b319d433e8290a4a30fe49285257837a008a8e2c5db0f121b3c26e87b310db471443652558d2e1b7a929c78d03f619dc33d87c2a4a319f421d524f8cf607e2926c1a903f5492e28085faa493171440748698bb216c426b85f310d223444445247823a045c011524584920a52921c5c70a7d49061fc843ea47f21d42f9523d87f219f421f523b835219f40fd52398f961f343e28d7ca46f144c2a2523590961fde45a87f6a4670e941f3523191a221a2917c5c1098948b63c587a8a45722fc42452298cfa07e2913c80911151f963f2886c90eb230c445483590ea224441a52258b9e488e1d18180a443213c443881aa43f0e848f9521d8d22120243bc849117e21da8d9c5cf2365486e41788bb1015484e2e89212a43309248f247bd8f1a1ef290bc849117e227a90ac2c105562b8a909c3b1030148461dd83c11989483e34b86bea41b20bc45d88c6919f19cc36f482b85c6233c468882aa4170924148520984921ae40df826ea40f186430f86dea40b183430786dea4071f9c4655201814a1a848f951ff824210742a348a78fca229a8ecc39923b147f68df88c0a3f71e242f086cf0f5d47e61d083e0a3ef02fc0c051f5835606b41c351b58f1217841dd86cf236a0f728f9c24904e547c6068818ca36b46d43d951ef903e22f442351ed8916169a8f5c78b075e1aec3d551c78f0e471a8f4d1cf07b9479e41f8809918a20228f2c1bb23c70e9c13651e181b606328efc101031520b6462882ca3bb0fec1fe85a6a3b703040e28274a3b316f4354879aa3af0b248eac249074e0e1a8e9c1690b7a05ca8e8c2b705822b3a8e7c8c3107d473628785a6a397064c0ce8aa0a39306040be83a90251471e2de87989087193c21246e7917a207a372c6e50c2e1b9a3f4c7e9108522563c485e10f651f763ee88950c15471645488d6a38703e401151c18a261502461c8c5118546fe46888cea37b0f841ba83328fd7233c46b87eb0fca2304436879b0b1a136a8ddc35d23730e7c1f051b7874e09ba8dac8cf11a220f28d9c0c3101f0eb40c047e78fce203a8d8c4ef235f17642f951ad82d216c41c7819b02e5) (q (ReplayFast.packedGroup 6 0x68c0db417582d205d20bbc16902ed05be0b4816e82e305a40b8440587de1012203c3ef080d10361f7840c83c706940f141db834a076a217c3f1085d077e0d281de83bb06940ee488787a247823dac7890f691ec63c487b08f5f1e243d748858f0e47623ccc7870f311e6e3c3879a8f671e243d9484588b243e2408c84510211ffe42287fe90fb224443e48659122223a41dc89110c91f8641d87e08fe720ec3f9485b910e216a3fcc8870ff1218e45488628ffb22a43fe482f917620ba3edc8c50fb52186462886090f7234443d483191a220c2441c8a5116d1fd645f87f4800b22f4002460b9132182a2c8c8850b212206440859090f721ec2c8487d910616423edc87d0b2100163ed80048fc31f84002526b8cea10da927c06526a10ce61fc8338a477113c9b551eb87f24caa0fdc1a903f5471e0d393168a2b1e3c28a41b58c7206d23d4c78b0f5143c610d92aca1d30fdc94750e1878a47e286bc78d253543361fb9284a00719c4941470f8f1e1c3a129c1ab04a51eee3c687ba8f7f1e343df47c18f1a1f020fbc1a903ed07d60d481f4891f0fec24741d3834e074a0e8c1a703a107360d381cc839f069c0e741f3835207ca210c3f70841109e1fb84268d3f1e4434f47a78f161e9a3d2c78b0f491e8e3c587a2887b0fe421e42d5835a0b5228fc3fd0a3d072e0d381ca8f571e2c3d54fd7873a471a211c3f70845107e1fb841e9f4b01d49274f2d8cf24e9243fc0752501033e3c680ce90af01e491d484987ee49aa40fc5cd23d510ee25c8422850b0e041be833284ef10ec13b8f2d10ae01a414290f10d020224020847888770a14796929110ad0a1613b90e9050a01948668f2d045a4e1a205c5130ad109de796885704ee102c9c34277a1e2433410590f11e5a10ec23490e10882433432e81a510ae01a49e092ab2006227c44e88bf117a212440f938121ae09dc00081df04f209ec7eb8fa501b910ee1fc8f2d10ae01a443f843aa58f11649e050f78e5a1f62205c22d245109de42b80f91e5a00f4878863107de102a0f0c65d034a4ef40f0427184e20ddc13b502d88d2496a42bc85720593e96796803d21e218c41f7801901323e94019840b88164af4290934921ed49d60369240a1f719e492d50f9806e4ce287ac06d21e719d492d50678d2e1af2429c65b279a49d498c4285a0ce3cb414290f10416214c816806921d2196c22686f321ea00f407c93cd117a2274342934525564eb487d862b21e6438487b879f0d2e0fdc29d86bf02524cfc9ea4853a1e243a4226828502a2214c99b90f921ad475e325936e90a7069432d83f12632227445e881f10a64e5c0f048b58796475a142d0cd116a400c9c38f2d00d608b42a341f9845a01ac0d492c70cee0a1414581f8a7ab0e9c96e826ca7a719dc36f53c781f24f1a9e8c2d702514d86035822d26c120a641d8828a79f472495353cd834a0fc440f885303c210bc9e5c30f279315240a153c7865e050a0fcc1f9278b0c7c1c353c380320372943c5e9250d4f0601b92ab242e4ce2945c5db25154efe10792d9277b4b0c34253bb81124ee600480dca49f06a4197924e8d8f173c363536183524d8299cc3ef0c624ce287cc62f21f21da487b53b587e24ed291ec07924794c5607e85a68a7314e498a53a78c924e9a9dbc3ef08154dde0d281e0a67f011c99f52f580ea06a419792f4a67f0fdc878865b26324d14315937721e53cb699f8f2ca45306a491453b58aa210ba99ec1a5267921fe87886750de643d2438c59110e222ec43f5229864a48a29d9c09d0b4d4ec60399240a75f03ac04153ad8c5e4c629b0c67b26c14eae34c85a6a753485c98c53a78f3e1af22afc5650abd226e414860b1076226a9d2c3f900ee159c21e53a38b8e15029d0c66f273f0fe4036843aa713083402b866727114e763358692a73718ec297871c906f00f4047437191a220dc1b853998d1e18a29a7c1a504124d3a9cbc131085d4d8e3209362a72b0f1c0c3539386224d429c8c03d01154e3e348808aa71b0fe4337846f08754e2e0d49228a7134b6438093678e924d9c414535b8eb60cda878d0f126b64e1a2a3c03d0111150e2a185950a8d4e1e9c090d6a6e701949b953858ed6024a9c1c75b0add419e80188b582ae419a42bc14b20cd1fee42b88b50ff6035a212c3f708494e060b19066a65f4cbc42b537f8b9605f29bec60f0dc54dee2d0859d0ad14de61d1817aa6ef1304213536f87ee011c9b7537585ea0ba41c35373a69a4d1c96cc1a525b14dc613c80dca66f0fc418a933726a24d1e9a3885aa6df1304211455f8abe169a9b6c74b0c514dae02c934ca6d3119c3495367907622e244bc8bf112e182a427c1a903f11f7e3ef884e916722f445953658032033296cc66725b14d8e34b86c0a6c30c9c0fc535f87de00b4205535d8d2e1b8a9adc77721f54d661288386a58b4b14424535782f204aa9aac02d25794d4e0d28667062a07829a8c1a50cd20782940c67125014d3e13d81dea69b0fc4332854f085d4d2e1ea85ed03154d2617e8128a68f221c41353458c5a1a129a1c6730ec6187c3745341a56e227299fc16120cd4cf613e81dea57b0fbc31d8529081515c61fc8469257915be2b7859b0ae1494603c9250a677144c2b647038e06193c31453398a56102a421c3f710854cb618a932ca66f19942ad842e8fe3) (ReplayFast.packedGroup 6 0x2568a3919f220a468c0348095253a4dc48b480f90072406c7f288510fc606dc16c942d011102568a3919f220a0b5c04a4fe58a564eda04ad1a300d20224045823108ee11d4896919122d2019433484d100723f940db809510254dc68d1806926e2208442a8089046244b40328669249e4f2c217537180d248ac9b891a7a34e45a29b8c039276e1484295812920354a7603491a788ea022a8a3d105234601a4340865b089a18cc9b8929d228e508c342823d113e06a4915926721e2406c07c808b099a45a41fb8473004646449df82d705b604a429d91a6a77f06cc12c8fc7013250729b8c025008200f401d916920363f1c295825920b14a7631980692846022c116912d00ca113432d91a300d24dc4429916901f2503a3fdc05b22fe001401f929d233e1fec8a3823328451fee01f94230ff608a489647fb807e11348d1806900ca1fec80d80f90116214c9b8863122d11fee01f865b067a11348d18107258e45a43299371084a42f41ed87fb232210ec7e3937f02da03b45504095a56e02542a4842ea6e311cc9e8529d807e0014034823701114a0e39a8542a34707f48d1910523c300fca1151a3842e07fc109919f225a21fc8a35059842e1164a1a47fb88be17c407a929c80b700148d1806900b647848cf405b80d2498a002c0051f8e00ec02d917f00da1fec8cf846f01151fee02d917f00da00147e3803b27ba022a02dd05926e23f9402d80051f8e00ec2a893bf0ff644b40359397011a467c0fe82290cb61134882842f0c664f8a3fdc55100b600ec13d86692506467c3fd885d10524f1c0fe80908ff7154421787fb088a46448b4864508754a0e334844d04164a0c21753bfa0b215447f2805b08824f348cf865b085e217441493bf225a082c9e353bf888241642a88fe500b64f348cf865b085e216c451806b283a46442399169277e07f495553cd9fca11dca0d5371800a3f1c01d8067011200147e3905903fa5054882943308824dc48968231233e18cc9ee917f00c6154432d93e3085d4dc622093cd00c207f404c80670aa219a4217885d10524dc2a19c0051f8e50a6033941f8076022a8f0c6f3283d1fee2a8844b085d001682c87fb1fca0014a1491e1282b08cca1951e1a3c2019c052910504e20964567941522d250e6020808aa86f00fc13854358c7e4ac491093b6a853019c052808d008200fc8b4910504e20964a0a91e1159d50562298459088a4644a0a919e800b00149e6d17f234711bc23693d1233d001682c87fb1fca00148f084290aa215bc55f93cd2346467a9e6c0a508ea11dc8b491910266125c59751a380ce082c896927f0de6468a002c7fb000a3f928f0c0ed217900160fe844100ce4164a1a912d02a2451c1198239220a467c01882591152204c00293dd22fd1fee82c809701c24f3422094290ff6151c0fe91e1225a50d6116943382a2451a8f0d1e10cd219748bf846f233d1fee02d806d00d645fc89685510cd209ec3fd842ea85350a482c54318ce2191ca17c84f03ee074445a81cea857194c0e853cd81c2024482c942b285e05449e6835b228d50be0489059269e45fc2268151233e50b611c9146a85741642b7806d011600f4a14c1472035509e1be8272a84b194c0e7542380d20222a10c03f0395507e87991a2a83b13447f2541b89a24642a0cc06d2719505e1e68386a82b49948bf5413808211d40465411867a0cdc1888c0ea81f4b1c80d53dd88da4f4637e9190899b00e49db81b70a424f42263c65d0422077a099c4c70b2e133204ac6e7281a493c00c93dc800b19a403281a507e21b9c95b940d249e10bc04a813300095036334806528171b9c9b8d37103bd49361468677249949fe146927ea8130f3419a52af913e48ac27392aea76b018c9da540791a61ecaa02c2510c51500e2a98748a80314ec21353ff8c2e1af29fec3c707cd4fee1039372a7f31cd429e53f78cd64d7291ac637012e00cc12e80b5246a10229fac53d02514fce1e78386a7e3481c3b143218642050a9f7c87b100d4fb633a9240a7d716fc29f53e987aa4f9e2f6818ca7cb18c434253e3a56e4f8644e9318a7bf48ac44f92aaa7bb0c3c0a153db823204129ecc62f0d094f5e31d93b6a7ab04c421753cd964a04c458253c784f6077a9e0c0410c8a108a9dfc187079a0f440f953bd874605fa9d2c2cb02094e5e118939380d602329c4c7750a814a0694090d90416432a9c3c5cf02f94e0629f85a109894dbe2ce85faa1db15442a990eca6d7108c210864f0a814d462f38188908714ec421534f80da10e2929c06d24a54d2611886710d254d1e2f6818ea67f122c05153399cae169a818c311062640c299bc49708114cc63208692a657017413d865d03bd4c5e9a3924ea55b192c21152a98cd61a4c3e59204a53b2c4c94a8b26a5370f3498852958fae024a948c7cb0c014a3e2e2817ca50b166c2a0528390ba20a40ef52818442081c867527f8cee07da21ec67d0879494e337843ca3ff16c494a47eb8f0e1faa8fbc06724b5478602e9330a3b319749df51c589de471287cc1a924a510ee1fb843a91a301d49e348c5889a4eb245fc313271122f602b934e8e070fdc38148bb80ca4cda45bc065272522a60d1927e914b1e1c94e48998f164aa2448c5c723fd05ce0b48172911f173c8fb479d8f0e1e720d9c1a3036506e60d181b8836f))) (q (ReplayFast.packedGroup 6 0x56e415582a1159956e656382b715c1205e40b80b4ab6f0d54183430180920c02960c059258248eaadac66b0dbd512e10b944aab67012c98f55b180b210baad7c697259556b61fb83f908f956ae32595a4ab53196434255a7838a09b2ad2c4b70845568e2a78a60ab430c4c5fe559fa5761022acec09701c202d2acdc409258a020a91ac49d246907de33881f6a4db09f493648998b920eac44c54538cfa01e4a295599816205d2a4dc4e30b5a02c40ba949b2af9565e32586490a7956562d791e90f35564e2f5875b027e15b2ac8c7910d36169aac7c5cb014202642d38379030156362d894c0ab1704849415589a426010caab5587826e04f401155858bb61e240b485b10fb5560e289853e86030c04ab05581849e0a52abfc3f707f6130aabec5ad2a511ca639487390c5155ee1e685eb027e062aabcc5d70bb635eaabbc5b1033255a2439c7e510e555d61e6813b030d55ce27885d92ae316c40cc95692adf489c2f947ff8ffe224aab6c0bf030555ae2d0859d0ad955a61cc80ab02e9559e499819911f107ae0f58336aa1b1e1ca86556587621e9aa99c5d12a65555e2e89556a1fb3cc487e821121a1558e0398572aac319440e9555f87a60a5e3a985e90f7d0a4e14b837d052555760f28336aa1b54343cd555b8bca1f2c1e987c0aab3170c2f287c70bfd555e1d8817eaa97170caa541f58cf607d2aaad5310c02170428354f18f9e0e942e194f10f4d554e1d2922caaa31f5c2fe554f80e207caaa6c5e50bf91fae36787eaaa6b19340e754e7820e539aa50c39929421c5440888cd2a69552e3ea922caa9316e43cd554780ea07caaa2c5bf2949550e199874123f5550644288c12a7f46fca9ec3bf29e554ee1bb837306ea079414887b7066554e61d295378fa652b2a9ac6ad0b721e72a99c3b1245954c62f287cb0bf922962dc88a4aa5f140c13b552d8eda15baa95c6510efd54a624284a4aa4f1f44a595525907a548e8df94f2aa4307bc985551f87761ec2a8ec6970c921af2a79c5e129e5546e1cb87150f3154661ab83e0aa2f1f4c04954f78b860ebc2f287c7079e48b43df87c10d6253daa8ac4290ad1544e1ff853caa230b24183550f8c961092a86c87d1195542e16294fc906b20d418d55098a8216842645507875e1f442e187a6aa0b1e6ca81c83b093d540618d92e7a5ce1ec2a7fc485093d53f638a920ca9f717943e385fca41b0e5c9068798a9f317140bf54f78ce604b2a7ad1bf0f6553ce36787b2a9e30f242f283e50ed21efaa77c39d0b7a1a843cd54ed83760c12a75c3a1295953a6289856aa9cf1c44183431983ae0c62a72c5c32949538e24284daa9c3041c18454df80e2008aa6ec263070e0b54a45c61129151fae3f587b2a9b71c54906879aa9b31f341f353f18ce64fc2a6bc3c306b20f82a6ac3c329a70d641f254d1874a52b2a67c679086d533643684d4a9971f5c1f354c98bc2531e24294bea98b02943508272a9871b643d954c1821605ca906d20d05c552fe3d9886d09b552f61c0826ea9770f243e783e6a9731f5ca5a54b7823e05faa5ac35f012552ce39787a6a963143c3ed54af8e5a1e9aa56c3c507cd52ae2e293bca9531d143d854a78fae527aa52c5e30bf9528ea4d84a0a9430e4c2d980b1022605daa4fc5bf0bf95276902939ca92352440b3549b90c62032a4cc03f011d525e33c939e907720ec46554959192218c252549387fe127aa48c8091005523e29e948d80964ab2a35c04928d5522e30f86bca91301240e5548783ca0a3aa42c5c50301520e03b8438a90318fc961547f842651caa3ec64728f700fc0e7547984264b0aa3bc46f011d494e2379252a6d319149b454758c8619148b3547380724f8c91092bca38701bc8e154718cd2077aa37d2c301d62052a36c0fb05a94936038924ca8d703f40915469805603ac40a944aa8cf17ac0c554658bca1efaa31c2b92561518603990f2a8bf191c34953d78a5e4f5aa2ec4db28b71f94440527f80e249fa85ec65d0d093df632e92aa800b001485e8f7ca5ab4b540ef54418ca65102a2cc7f10105506e024941a899b18fc26654578bd60632a2ac70705a94d5e0219356a8a7194c026942ea8a307dc45a884ea89f01d4192884ea89b0124328830103a1512e31992c2a893194c0268426a88f20fc1ee54458d3a094aa21c451263151060268424a87f12ac2d3543d88ca10eaa1dc63f08124ac4248825525f950ce32284710875210e02588428877011c21d5431894a218c440542d8c7a4b0a9e5c645279550762a49240a67b198c99e541b846a191ca0ac2f903a14f8e16d93e2a81f01dc931540b8c7e10229e6c66f27994f8e31e81b6a66f18fc99b469f89121a7a9eec2c9066942f60b090bca7a34b240ef53cd88d647aa9e5c46708454efe9dc808aa6e3019c04c940ca58700c412c92b0a53b502c40951a780c20c449bb51a38ca207423fdc039088e1fec0db519f85920f2c19a51918b2615b28bfc60d24b545a61d391f2a28f01a4047512d846e00fc0359430a20b191c0e7501b878a46ea7e3c20b278e4b0c95547fba4ce227c98c4095807218fc7f282d900b721443f181b6800b001402d917f23461fec8828095004a010401e803b22d2406c7e384450a560964a1a4095800a01a404a844101150256002805b22fe1fec8a3919f220a01a404a863f234d) (q (ReplayFast.packedGroup 6 0x5c5616488b507961e44b2057138ce61d8ab56d6ad10195c4628486ab21551b7636e86db2d5d5c3e39981c306115c3627d8d90ae174774096570987a61b7414897078cf659ba14cc3d30bda477431496bf0dba0a62b82c5092109530e2f094c2ae07011c29f570183ca0ccab7fc6910f055bf6b2e88daadf74e2c2b754df86f60e04a6f56f98b2a168426556f7835a5ac2b7ac0a50f365bce9019616ade3230c40485bd2c2e1e6c05286a122d15bbe4618809074e16f4a7396170f3653161c094c4ad8f1e44b6356ed874e071c3998304add7019c04656ab81865aaab2bc3d52cad5ba6276842b09ad5b9e2de879aadcb230c3cd56e385964752b70c5bd073a5b640b956df8d1a1ccc3bf56bf81b65afab6ec2ad19995996452883b2cc955b608d956cadb708f40358244adb3480c7eb56d781a24d1ab6ac1c525bd5b4e05e8022ada31c043ef56cf831a0264b4756cd838e09d2b65c1150236008ab32c5b90d5a5992b64d587031543e687c807127cd4df6306937cad8f09341c356c58d721042b61d0c321721bac85f540587020ddca0256c187020ddc18256bf81b2008ab5ec47f096e11f2b5dc18b23be050ab5cc2cd0e1d5ade14693e68fbf1f7c9eb56b5860a0c1c02481ce99231aa464856b38a1249d2943c753250d5ac616580228ef71ccc3bd56af874e47548fa82cd0c51593e2e3840f2c9e14f2b56c8632cc55aae2e78182ad531c4418556a783ce036c14954b78b9e0ea4a5b888f02fe221c36396a5822a008ab51c2bb056a2fbab50c2912d360a52b4fc04709015a660bf9699030150168fa9405070d5a76039847cad3701c4427569980860322b4bc18102fe010c97e5695859a0e1ab1fd63f06155a4e1c391f5049a18a2b39c3a72ce55a46618961316b15a3e0c5818d00de0372977d2ef2ba6019c977568d808e109ab45c01902855a2615d82a917f55a1e2e790b3097a0602b42c2b918f95a0e28490b2ad0312f4284567f80ce4d1ab3ec2c106c259ee15f8c1aa4eb120493a8478acf301ac0f95677ac3a576c067567589e642cab39c26f2ce30b9c1c3566f8bda0f543e1566d823e060ab35c8c32cd30e44aa456678dba18a2b15c5cb2c555996057966389ce54a2b30c24d0d3d597e1db91e8acbb1fa41ee565b9fae041c3888542acb30eb40618272acaf03449f356558db61a7ab29c7552c3959461d494b6ac9f1684261564d874e047c0618182aa931a9caa4564b83860912b24c5bd2ad110462088654ac8f103c2a15645858235fab21c8850b7a480cab456418c521d3c0f88332ac7f0e0413a474f8e9e1d64314540985925022b1ec3a902fd51be10a946e9f8f19747e3528b8f124a2ab05c4472c154d2623b9348ab2b0e44aca549b8732526a960c44f258151a610b9468a0b300e482c47fb8c7e1fea363c0090d8d56de39a95b6ac770f04a6156238b96588a0fdc07903f558e631795a8abef18f4afb557d89c655f2ac6c1952b1948d60709234a9830e54a604f7d841e3df2a76c3a729d94cde0189336a86b00e4a1a4fe5806e3f92190c0ff06414f1e02e93c6ab330e64acc54a9877e52a2b0dc3ab2c35585e1ce9616ac0f01b4b03540b8072502aa38c06528e151d63209474aa3716d4a8d535588b64d529ebc03727ad52de2e594b6a9f7170ca7d532b84164caab1bc3c72621583e326960eac130bc4b0454018c9e5002a12c04d2849552e1d2954aaacb1744ab2547d846e51f29e0c475278110f603c843ca38f01348e3563587a61b740f4920aac6716b4b18c4f70be556662dd9598ac5f179c2fe562d83025624064562b82fe060404c9246ac5304740c155b78592047cadb54e7873a16f440488c302e6539c7eb56278b6a04341ce8172a617079498554a98bbe52a2b12c5e5079e1efab09c5bb2c25588e08f96218e6a1502a6fc2cb29bd587e3aa8334a5134a243d854878796521ab0ec5ed07aa1efab0dc72f0f4958661c08375037609baa6fc291052a0264a6f54bd874e52f418256178b7a05d2b0acba7015a35623d4c6bb0f51584e0568174a6db1d449b6534787aa4d1ab08c6d919ad583e022826903a512fe25884bf0b4d583632495aeac17196c3189319005a227c44e922b256e4edc9b2c5792b6107ee33e92410bd607ec0c55357808605e49b29356ac1303eca2a44c780ae131ab03c46d2bad58163268267039d13369159267099950060259400ac070104047560188ea4e82affc0390c7e4edaafec06924e557ee34b95f98cea1b7aafbc2df036d57d6003925aabe712dc35e55ef8c7e57ba02dc63f0072016aaf7c0392bdd016e9eb82df00b54b5633480650dce4b52af8c0390c7e4ac2969c01725a557be2049221256157b6087810d153557ae0718082abd309e40ef55e78c62102245ec669117956ae23295aaabcb1194af055e3a47e1e6aaf0c4b71091577e33a86e2abbb0114aee539b8ec20cea3efc7df273557763268269039d576e33986e2a6d319bc9b455d9959202c457b55d780760232aeac63f0072205640a92b0aba701cc23f55d18406020aae7c5bd073a1e6aae6c67526b9572e42495c9896e09caae3c7530ad1570e01c863f2b865202ad2c64b008211ccad255c58fa60f9a628cbf705663142ae1d2210811570630986210d8156fe3e287a6ab7b0b6c5f04407a58a101a390c7210f4d56ee13686c2ab73) (ReplayFast.packedGroup 6 0xd7c8f257e787a25f9abf5c5c7099616842a257e98d9e2a32bd7d1e52f5e46e61e891b8afcf5dac06d8069030d47968f29684ae4b5c9469a834918355f9612780b9267d538638894e0afc7590c5ac57e188de4502b42c2c12d095f7e28997dd881e490abedc13b2a415f66b328d68afaf192435f57d58562306a0e4c11b03920c22be9d6fd0f655f460d581a905215f3e18197ad039d1ed63a287b4af9b0b2439987252c814d663c89358af97144cbe4c5c7081e14f2be3c6170d7d5f1609d813500455ef6bde8075051d5f0e2e391c0ad2b1e3cb4a57c18086011418457bf857e0ae45f757bd852a0a3cbddc677109d56fe2e683ab0e5e56fa937c5c724dd3c4e78f8f15040a3c4abdcc00701b95b06b609564a88b027ca2257b7aec600ec00880c4af6b1744a99970b0d2e033abd9c72f0f8a5592bd8d67f011555b62e783a92ad95ebe15697aead4b59441d485cf111e1b1cb5257afa3ca0ae462a56a5ad4a58f2b95c3cd2e55293e5278a5300455e9639a85cb2f495eb61818651060d5eae1e68332af530ea408d8309008a05eabd3c0770285505e1649416af4b047c8e057a3860a1934b5a57a1807a0492bcfc64d241d5e763e69652aa47548c403579b91a653cabccc06701115e5e03e8166af2b473c7eb579385823334bc8c29f18f95e0e1e3818caf03171c26157538bd604fc0c756d98fce2362b24d6d92c911e76408879cae133cdc794821b1e755b6e2d185990a7d5ab6ba98f1720e2084484354dfa9be0a7c1528beea9bf2fec1588c54a3cb5e0c1b083a72f225e0c8f2878b2d5a1744bc087ab0d621adcb8494ed29be5abe1608a1ea9bf0b2c1bd81ad04925d741d381bb04da5b6ca6f866b2d5d5e46b84976185825b72b6dc0b72db6008ab8fc5ed23b95c163359760ad830bf4aab56adaf060d848f296ad2f02207c5e284fb2e122ebcbc194ed05925c7cb8256ad85824794b6086a12f02207cb849783037635a42dd80ad2d5a59f4083836106115b068f297812f060e9c3d585c906c206ec1d394ed06125b04165827500860492bc7d1e707b95e36124826eaf0f16dcbc35739aec600ecb9c54bf8bc252fabc5c2c907960e1abc4c5b7071e5e1e0868172af0b019c035828eaf075c24b3dc2c12cf55e0639791e4aeb70e04177826eae171e2cb0e80cf0bda19ccb855689ad125d6abbdc26903055c261af9708aeeb0e9c1739774aef3109ca24804704d95d761d381c52e595d0e30d86210dbd5cfe1d381c52e855cee2f5813d031d1ce61d387390d6e1e92b8bc26906095c26a8b91e4acfb02b40b851e5a3ca0f44b3e56f1873a584ab69c21f04460824887567da3ca0f54160967d2e2e35fab5bc39d23a559f61e391e4a8a314643a687252d714796bae967d23ca5144b5b975ea8a347941aa91e52cfa5d7412494510cee5dec36f5451aef20b046bf977905825d7412482951a6a0efcb7851e5aef20b04b9f975d2cfa5c243c68a1b143e51448ea81e72da647945d75709aef20b0450d8a1f2eba5c54bae82492ef20b046bf8d35077e5bc414a967d2e7e59ec33b8a1b143e09241d381bb23ca079c1378baf0d2e5b4cb769708ade35de4bae973f05821b3c27996f0acfb5cecbbc967caebf033c3b6966eae775d74124828f24160b04bbc8a1b143e0e9c06d80d92e761e3436e96e3038e5afc137826d00861924baf573b85825de450f8a1b2eba482c124828f09e61b24b9f8d7f240a5bc41df8d3505920ccc339973aade317840688a1b143e0e9ca7994bf11a61214b788d69175e5aac08d81152d7d5dfe83f8313211d5df636790c2aef71e4434b9672ae7722d43c787910c515c26b9d92caa8a309243c69709116a5144b4d8075268d5de61af97789ef33d041058f78ade30e74b785779a1c25d72bb9c2c906615d761609773199a0a94160977318360d84bae567f80d259fab69c38105965b4abbbc4fb09495d2e052974a8f3b23343ce577584c20e1abb9c35f2eb95dc60989028aedf062c037818caedb0e9c08d80bd02f55dae0449763007a05eabb4c8c1237e52a2bb3c59b03155d9697f8186aec700ec04456f59b7608846e151e583760e9c1ce91e529da0c0c38881071fae480c8e951e58b7a0e741c0961923ca1a84b7a57618cda1f0abafc3a706120c1c0e296b0aebb0b04bae575baeb63332baec3a707c25b72badc2a5183559362e5964caeb3019c97f57578a3e169abaad7550432083483057559e2a08047895753aea6083c1068f1eaea741dc1128f14aea31b3c8455491873a52448e9574f85da0e1a9ddc06727755d3688a8f4104324352ba5c7e72c2d5d260eb83491e6d5d1e164875506655c5e66686d10fb25c5aba2c06902855bbe1ce96eeae7f0b046be835f2e7d5d0e01d826cae83002c0a1573f858235f41d392ecae7b01ac427573b8f1e5abab69d1e5016e5b4ab9cc011018d5cde2208684a5ef091411e806b25ed5cd601e8308ae675b1c314874f03da0cca36ec3d30db95cc62949136ae5f0f448ea572d817a09b2b95c75b027e0cd2b36c5cb2cd95ca62dc84990f3507d60fa885703e601d42b7571585925bb445a878f2e295c9e1db834707b95aa608396a8aa13171ca845725869e0d1c6085723a59e1c7287cc5ed07aa43e2b90c2cb01f20c0ab8fc34717455c761c88798ae371d843e157198bbe58eab8bc6e52185)))) (q (q (ReplayFast.packedGroup 6 0xa3411596c29fc322ec1e8824903ca0d6ca43930b24165d0c09a96be9ee31f84c2a9845020609ac1e8824904e253743f09855308a040c1358271075e1f641e882791ee2482c34b95fb0dbe1a2483f8fa120de42e4853983f28953dc6146977c8e0f3e840758f2684d70ebc135870691770f4430e86230dbe5f423d0c7d923ca423c0c6985d30ae17ac16094068e0f1f64c4586910a1659d234fd38f0475079e1608d34820761541e887e10492079c3c5838723ea1a7c8f9826d0d6206f43838103248a3dc41474103a3ca0f44124878b070e61fc35b86b10d7647d406c96bf091e14242799877020603fc31481e90d12482cafd867311761e842d385eb20ea427c81290b10ab60c546a748bba95e46648929051231645ccbbc88bb088e4582383c3d104920794a4382cf30f2482a34fd1e507a2092434f8707248a0a3c0f48fe10d621b7a7f0c24907a21e2c1c38fe125321eaa7f0d88d28a91c1e34f83d104921e2c1c391e50e0e482c90382d5001603fc07d92df0f52207c3b990208e0f47941e882490f160e1cc3f91f503d23f84bc686bb0d621adc28484f325be18a43838277008e010c38696af0f4215147f990af288e424ab57d4af232e458480b94478a5e0b7c68e469f87a21e2c8fa8249070e07941ad9487059e482cc41987883cf1f84c2a984523ca5ccca2381e70fc2615412491f307a21a7ca6ed245051e1a5c7b8c1e90dbd1a7e3ec87e130aa092413681bf23e60f4434f850909e61af47e0869701d63dc4905469f84920f440d381bd2d7e61dc3ec81bf0d3e1acc90598850c5203fc07d988683cf1f84c2a98452e66079aa23c94f13c2287c54489f9072a0eec900833f288d3f8606d80d907a209240df81bd018e008cc3b869e83cf3f84b5781e69fc30b0450d41e78fb261541e887e1049247940f394dd248a0a3c28484f3240e48147f095af01c65e347b8c2291ee153761e892df0a1213cc00581bd1d665374bc641e7b0aa0f443f082492412030405d9889248a0a3c90381e72fe6008c9ac988d81fe061ac44d8550fc2092406092090fb20f44b5f98770d3e482cc4280ff01f6622434b95fb09821b7c34486732172432483f902b214e427422388bab11361541e887e124161f64bc69887311208d4c45d0b90df242fac44c7d928ce1d8c3c08691046e142c2798f71202e051482858878d1219cc3c082331e4e3ffc0a2902ab10b0f4472783868d3f09240f4828d0c521acc34f58778f1e0b4c1c3573387a209248f281e5290e482c06c86c9310a5ccc8f9826d0d2e069c0df81bd30ed62164f08a1f151217841dd87b330b6253ac3bc35b30ed5cce124948701b603641e881e524160d6cc4192df24125d0c90398812e65620e0de803b0475620630e86230dbd5cce1ad8023059e5ccac3fc62500420b52c3ec0190016031ac3dc019018d61e6ba196beb0ef1d3cbe2955cb0eb03fc0c5551987420f14a8c58738e2a16d4087920c8e0f1c1ca2a97f300164b7ac38c6c90f5d0b861a182e0b0df0f0ca8c47b58bbe1ed2c36c72d103d61ae8e98fd7020e550ac34c10f1799619e1cb9548b0cb606c901951ab0c717ac99d58618d22498ac2dc39d30b5617e1a5978f2981501e6838d77288a177ca035857b0ae34a2c2ecb9306962ebac2dc8d311b65114b2e5859834e06a411e5857869635f2c2ad76130a761141568bfaa9a71f4ca6954af8b9252ba8fcc35923f21f82c28c48509ce136ac27c6cf0da633cac26c7d33059486e089921ab09706f40608270b09300ec06358478c1a1b82c22d2f90fc104460988110b0870b3c19a5813872a16f4c0991d2b0830e841f3583f90261b9ca38583d89e61352c1dc35b066560e6c1a936cb06f12fc29e58358b9a60d2a68c5091f351f86b4287e10fa65342a6fc5bb2cc553463f094d129bd60d635a872b0f455c6e1e7971ab06719bc31458318e5a1e8aa6fd4df2f2560be3e29652aea70f34ba9582d86c60f8aa6fd4df0fc2545e1b19516b04f1a4412157e3879e1d54bd7c7cd0f7d550e38891c0aa470d0c1a58d34a88b0e74c1347e18fc25a12974c28728891f86bd797e325d20ae43f051bd83ca0f1c8de47e186c647946328b6f2f3a329c3f081e53042201c8df83c707c20dd4aa147e1af3a329c8f28c6518aa0f043f052e9afc60d8c15c80930f9a31c465383bf23ca31945b787e1aa466082088c3bf0e8a4ba4a544109821204443f057e3afc62fbac15c64703a160a63238270b04f202446191d305ba3f5ac12c41b0ca9608e39887232ccd60862de94c0b03f19c4b4d581d85be3f5abf1d7e31889606e1ca85b7022605caa7ec5bd022653f2c0cc83f302f0edc1ee5201873a16f440488c32401605601e8122b027202c408882f119a0b843cd81af0d4209bac08d6f124065522900d61724021e6ac07c7510d25603607f82d4b0170134a155809901620bc1705807878a0f8a90dd21b05c5601600580130111600e39886288f3b16f41ce879d2c2d6006139826f008a468abffc2ad057e2feabfec01b001a031aa59c3fd07ee14f238fc3ab29651c6e39785cd2fed181e38f86070e355fee1dd94f2accf1b6cb335741afe25d0406457f9800e0492bfbc3ab2f461eaabfac30700920c12bf9c28f052a5d0c96557f18022001c06457ef803a003c06257ed87561cec2e487aaaf5f0ae465251e5af5e) (q (ReplayFast.packedGroup 6 0x4364c3c820104325c22c3cd10f04063d1a86cd0d9219e083479758778bde068494b8195153d61a61d38047009658fa76bced71f3603ac78e4ed781de03cc76b577380de01c4bb95847815a2d92c18d8473061615e2d785ad1ad55aceb59853ead6347d4b588386a0f709fc13d907ab0ab21942f95831b0aa60c4c2b8be4b0ab313c5fa82b115c1611ec2a9846b0bb082ca384319877a0c62c2bc29b053e2ada6c7c5af0b5a16ac6c74ab5869e0d1c55a5847b08e2b1c1578ab0b0ab0ad415482bb17bd614e2c18b22ad170044b455847853a0a8c5575831854a0a6c56658038026001c09547238e46600ab73c5c93061098e131818ea3f30e7440488c32c2e5b9c05291f8b08b58ec8fe9548b08347f43cd52098e224822c1fd2b512fd60e60d88d06aec34c84a44817a863f0e1c18f828ead0b4b543f6567b8b960602b3ac35706ba0b52b0cc35b03ca0a14a43432d8ca21cfa143c64d03a5098e196838681f703ecb57967b04c60f542f6818b27d203ecbda96af019e58743c697612d0a1b6c14383ad236647d41c3832d01fe5db4b0c96750c261af2b87c3612e1d5cb60de972cb05b172c29f57b587aa1e341d891f52f691c2e1ea9653052e050a196c32d0e151c863a5936d25a6007c0a140fb81f61c8494b582581e203b477040fb81f607f4390967aaf730024bdc47218e42098cbffc3c930815fcec029744af6300fc044472b8d6e1cac3d256dd88fa142ab3ad6bf2bb54f9e1ea969b27cd1f8635798388e1703fc38582d48e435ec4bf945158bc20354b3a426385821454bff87e10e4254cc9098263075e1e2cab29557304a58241c383d12db960963c583cd070e0b3c164981da95e54ea390c515252e1c82c09c5c90a796046324873ea98f0efc2f086cf298d1f863908515252e5ffc16087e0afff5a1428ac5152f7f0e849fe4515af7e145439097b1857206445b756c98bd65b22b55c3ad2d551c8639097b12cf558a62e583ad017a58a2bd8d7b129d61c84bff5809840a3daa3dac3bf0f695fce15f80faafa7042cc3457b18e425efabbfcf972642418aa69c3a50786534abafc3a5295d1c860fe872085c70e2c171489b859e58d2390c2c10e4106960d2889b03b95cce41e970ba37e5feab61c3910f355ace02392fc8e1319e438456af87464ff2b3ac6d930a158d61ad930aa413041c171519586860b8a3d4c6e50cfd1c8607d87a924121c848ca9565076217443c596dd07a209241c3960902fd54eeaab958902511c8607d87a9232a4824a9995650c9217443588a1b143e1c841ad874f0c521a243c0520981f61ea4b42919587624ff23d4c7a901f53246461954891a3483c34b98468f5314543d487e19afa35fc36784f3236635a428486a7232a464c90290668f535a1428ac3a3078e60b2208c4111b2a1aac65244118d4e3242081c3af0f5103ee08180fb2cf5040e20881030a2a0b0491c4515820661543f080fb08220b048f28d07175e462cc328d691ae2286c50f8baf2c6a09249f488d10db61edcc1192090c5214541ba82d32d7e548e0de9020a41306fc34786b9304923461e985ed0316287c50d92091a0e59bcbaf928724162344a91810b1fdd48261e981e51ee21d541ad983b2a760b4490496668e430ebc3904411b0aa1f8408191e52cea1e341e996c3019e1b6cb0e85ed2c6a0924b2982972d5e4fa4bb7818b26da0a340df868f047a08fc3b4974500165ec420886b90c965acab61d1f5075e2a12b57ca8930fe5a461d78386aceb0b040819855019e1b6cb0e80fb0fc247946838baf143e286c2799865231635c46b490b326da608c28581bf0d1e5b12b22d3a30b424912a8cc0a12489474ec0e91d2a48b171c2659245099153761368697288f193435e521b872a486cc0d529987aa1e348fa92992459501e00c801301b94e3e3a9933a8f871d543e15245881e142a07dc7e130a6092408183c907421e348f2838705ca2d649228c11180e17b41e487cd052e4a8461f82d50262042c07d80ff1fd50c6e1a1831aa5331ac4b855245af3a040a172c3a105c912ce2e385a7096615128fcc6a104e146661ca810b301253028c5c39d302144960218122a043030413642e587921f34c16410382060b94b22470d8e1a146c16a42e5820661543f08c4707420f14c2691e51a56369c1d08bdb0492042ca8c8d57058a0d0cc094103b0aa040c810878b07a21f841d78249070e0b0c8f28c0716b20e540b487890bc2416461896910b7602b424284e7100e2034405887b10c620bcb3184a10d424a7c1378c39035e044c29282e4a0b30ebc35d9801103d40860818c45204247946038b5918360eecc2d97fb183540860818c4530aa1f841d083d116b216f48f28c07072a092408594c11016204441788cd2dce1a8413781af23f2304416282e09fc30b441994f7183ca0f2c9054d9187765f4a208c1bf047e09c4045841125bd1c3e236808a8a3b147438747a19f2e03bc84247079b2202b45e9426b8a7e1504398842284cf142c85941e78a564162081d8550fc2611408183af0fb20dd41e8826b1ee206f47f0870703ce0efc13392450d921e82133d8550fc2611408183af0fb20dd47b881bd1fc209ac383826720411c1e1198706a04361543f088bb037a0f449059743240e079c06c87d920fe423cbbf8311219240ac33995870ec5099e13383af0fb2) (ReplayFast.packedGroup 6 0x358460995332c365b9c39587a5306a2e9c67f8d5b18ea356408981b101621aac80393571f4d0d160ec868f0c8a190434687670ed60af461496e70e5660d46118be7068a3082365c3d503150d1635591a883b3645434786450c82191c346862b0ede1d9c336876b20b607643658a011802567c1a28cf894031b2c3b5866d0ece1dbc34686470c821914347991520b607645008c0d067e44dc8a490dd0d4e1aa4af74a018ed619b43b3876f0d1a191c32086450d1e645482d82bd03b11b2e3b5866d0ece1dbc34686470c821914347991520b607643aa86cb057a30aa365c76b0ece1dbc34686470c821914347866d322a416c0ec875b0d960af461246cb8ed619b43b3876f0d1a191c32086450d1e645482d81d90e821b2c2ef951f11a6230ca8d82bd1846644c2be8c268d970af460041d98c2218ac67f81d90eaa183c31586cb1ac64814367910905b646aa365cd63140a280489b914d2292437438986a70d46502c42387dd0d961b7c8a541d9940a304c67f8a011a5e0d0489b914d22924374b9887130d4e1a8c6ad8d592816171c423853d0fba144c0ec876327ce445282dc62b297a416c6978c1305ae0d24acf505b98261d6c1648d5d2dda0c1463a99370d52460489785511f4a416aacfd1372292437435386a90072567aca1c8093283222c8d854bd856e0af4a5e8be6b27f1704a985731ae624532c9dc44508b664eac2ad8552a3d64f6322864721ce644422d92531e6964ee7a69939a73e4502c9bc37306ea3cb421e8330b26b16fc29e511da23e111488e5927b24e3d72c99d9331e6a08047a65933ae9a3d7421e84451ed164c62d085970a7964662cd85f8a31f463c294915ea35364648d4421984323cc47a482011e790866c988219041a4342c98d0db04064442c96c1631e4144c601c8201325a44c440d8529325f49a4206592d8372080416d9130b257644488f8201228164a62e3853ca57700e429482db2575649e8738219226d648e13b9161232e648c01c852925774aec206592589fa13fc590592384ee465c16d9144a25f45248838201225d64860b190aab23f1d6c9c557f980265fe2c8dd91b323b059422d9136b2373d747a6844502a23da47968f10a443488420659198a5245aac89c5bf3225645e9678606b22b1dac3b78092b22714f42cd85fcb22343bc22290e6ad930f1cb6447a78faa1e9ac87c5bf238158fe1d381bb2c7d4eaeacb86bd0f224eaa088c2c5022164361d287d507cd636e2ed8391077617cc444888b112646fc46187e92a3e1e641ee87410e220cf43bf58c38e5e636ac60c5b13182630c2d58aa5321a2a7c396881f056e2a5a3f0c7c52dce1f84b0e590d8b6216ac55298c32ebf1f4cbaf47bd87a61ef2c85c66f086d6426abd8a9c90731a1c23c42478f12091c41c963ab20f0e540b9577baeea1664bbd51bd86ae46f2ba3c3552e8d59f62dd967c9f0f4c047c3472b875e1caab2ac2512ca9530e1e094c2ab6f0ea4adb55f78b7e58baac6c0352bed14761ca958c85a70b4c28e485380ca214aa1dc039287554361c8950ca82304bca0855e38b5e578ac82c3a92d965bdc18559038b0e160c6ad59018b0635d265ac3bf196905d61c78174b1ff085c0ff9120b1fb1d6c2b458fb8afa161c2c18d8299870eec1dc83b7198563e62c38583184563de18298f590860c0ac79c39b0f3163c62d785b112a95b961c896e4b1df15ec2c08a6082eb5e3c0ba58ed914a2b32770c0e301c2039c77058eb911617ca769c0f301de3b4ac74c011000e0312c73c67d0c51322e2c38c8aad1b1304b4658e58b0e15f459258538b0e614ac71c583157962467d285689dd7624477580f31fa5638610e8203224161a6c348420aef70e9c17c977ab1bf16842cb8540b1bb3cb40c458db87561eaac2ad85511b1636614f8c80b1af0dec1b98304b1ab006400580c8b1a712747cd58d181fa0492c5cc1a73171633e0cf81a111f95b561d3826f2daa09cac66c5d10f55632e1dd928ab1935f0496f58c78b5e16b461958c5813e0e1ac61c5af0b622aaabe7c00b05960464be7566d875259b29edc51727b563062d885ad154562fe0ca88e2adeb5bd410f82231cfd62f6b65817eb1770e3c0ba58b9835609bac5bc5ad0b563592c5ac5ad0b56336ac59c5af0b5629b2c58d7c125f962be2c18b16b15b62b45b282a916bd62b615a829f16f162ae2d685ab16596236c4690a8b153096c12c8fbeac5b174490980992c59190e32186470609629e3228424a5cf16bc2d58d72863b4b9c18e58a58b062f42c51c5830afa35ba6cdc5830afa366ac50c8750f31627e2d885ad0b562f02c34c04d30d1627676d80ef1e895d6e1d3975ab04b3b5cb69c0f530493d1eb698f470416088479b4f47ada63cec1038f46aeaf0b2cbab589b8ee60c2ababc383059a5d5ac4cc3a92dee0c1c18281a72d95625e0d381a90481620e0d39882a7b70b2c9ed58958c2a188c362547b8c9a51eac49d4250a89624607180e71e39623e2d785b10b5a2f1ac46cf1d08ba424ac45c5af0b5a2ccac44d66f07aa621e796818aad270e9cb4958858b5e16c42d58bce820b0dec0825883835208eac3fc8092b3161e6325841ead1b192cb465709893a320ab38c06d29310bce1799670a7e71e3416493f2a1b34364c3f9879040a0874b84587fa1b208941079708b0f33cac10890caa1b3))) (q (ReplayFast.packedGroup 6 0x1a540d24cbd9cda0c4c1c2837f0cea0a4475b827d196e10c465e855302ba387cafe8e06a3570fe47368e7f0f220e142d2878f0b3e0dfc2cc8383034e194c23487090c523aec199867506260a4475b827d196d450601f87910f1e069c8a083f92292194c31486750df21bcc37e8ec12b563ab28a4c3f90f221e3c0d391490c52195c33a93e5232f1bcc74951858de63b028a4c64d0ca2452432e915b8df239ba8a4c6f927b23b0a8a0d149228246148ad91971efa3a2a8cbd0610f221e3436f867326e63a5a8c2ce7b20c239e28b9c65b0cba39a28adce6920c2399a8a0c7910f1e069c1fb86530c5219cc8a086f91cde56948a6c6fd1cd545068a086f90dfa45349b98e9f2b4a3a6a8a6c0052b4a3ac28a0ce872b5218b437e9140a29345248a5c6f31d41452637986f91d82418474995a5228b1bf475651419d02569473e51378c6218bc74a5131a8821404a2447a7874a1e9a897c06b045a023288ed29d2be1445612d92b0a217193cc875109ad165a3a774cfa101e23ba2873c4f70d4e578a86ec6ab0d522cca830c631088e4c62803c5290c761c727edc54f0cca1d22176c2ed28d93f66789821d042241820cbc1972c253ea6368928a9f0b0e6c35495e28dbb1e3436e4f69874248027aec3ab0b86549a7a6c3c92f5d28062f383c703151d9e01a863d037118261d391d52d8e1b8a206c069106d076602a876b08823d747ed81d9081a08c488e8f2d02a240da206cfdb08821dbc3b5991a880328047a68f6883b31dac02a8fdb1fb21dac3b380551eba3f6c0fe844108b611142008f2d03b23da48c282370c7614a4c88803927c6206c934840d0922141a200c76b1eba3f6c3b784410802182411b991a88031dac3b38fdb0ede3ea4222845b230a465c2008f848c131dac02a84450c12054482546098ed601547ae8fdb0ede3ea4294863b08b607f4803803905b64f8c0a888131032414437388ad279a1c747e78609278d401e3b584410cda4e7c79a4fa9888213840ec8f2d08a63ea22b2c565299d3f6e7ed8041088201543b58163200d416e01882592b3a208c3fc8605103651e2803c1511e8640aa411d3c72b3a1fdc4114fdb8ed601540b281631e4d3d7622081130cda1a4a0ecc1d922e6114c8ad4f4d88b6456a500c445089e3d720ecc429089607624b2c96512ce0cfc4b1405580aa1dbc3b58a011e9a010423a8fdb1e8641027edc76b0ede439a7d9c06701153d0e034808a816b097405a4a018ede1dac0b0908e909b009c10493ae8e2f00acae840558ede1dac38b8f4d00aa03c484740558ed61dbc89b8767229a1c5c7a6935510a21fcc0168a01184e4454426805900aa45048208f2d0d223e92426c08303fa2132613c0570412020a438c8710ab921360a78fa520811c5e3b7876b1e86451438b85f1211d1c8633492d08e2f1dac3b3876f2e62453489b863b14023d0c8a287171f66125c202884d10f2044c33685890a921bec37a92532292452c8a086970aa21b7c82087550e420084ba247178ed61dbc7a1914514021d9c8a691370c765cc4089866d200e452482d90dd00724af4423884d10a21b9c45687e3221207f43488231286a445412a87172296133c99e914100c23cb461347178dce1a5c90792d50f26450438b94610c124f1c7ed5109a29a416c86e8039257a21443f1863b225e442488581b6a213453482d90dd00724af442887e3108e1b9c33681b122124454898914b099e4cf48a0806124a6159c61351318d2e4cc496a97e0a25f50d4885c1ff222a44267d2904121cf052c847505b846e5772803c76b0ede3d0c37d91449e87044c33684770d2628043b587670ede5cc489b81fd046e4374a1a825504b609648a48fb3097a1b0cab280ca94031dbc3b591370cda1104c9d41d9a2c211148b9411382261914320876b1e8607648b58445230107667a181d902261914323862b0ede1d9c3b59911200e111401c9141230a4f8c500852910361a9cc975007a26e3f660b1909c9f5344dc0a89044984f41748208c2720653d0e33681e30d1a4e7a613c03927c50d1612d95f083c7076408986450c82191c315876f0ece1dac0f1991d068a3e1479a8f4d140300e429482db322e4f8a1a2c76b0ede1914089991d1eb90a0696781b683c7078c7bf845b22d5078ec8e86a90d4e3cd47c28f5d0a5257c401c922083b3044c34786450c8e1a343b7866d0ed628040ec992708b61114c998f350eb60804ba68f6900f2213a0ecca010c8a191c3b581d90426439a0ecc1d9184e1aa43538a0102261a3c32286470d1a18ac3b787670cda1dac229844532463d0c3ad973d325644c486a8f2d00da581c9e690f3068a3ea47ec903300c2442401983110502198c20691ef03c53d0e222862b24a664f495d9184984f044c34786450c82191c3b7866d0ed645ac897844500d6213c8c0875b24a5280608986450ede1dac89b845b1e9a044c3b5876f0c8a44dc222868d0cda64e20ecc2bd03b2645415f8b1c8f4b418c83882031e2d1e8e899845b1e8513f601c81b8880301b49324345a1ce14a488541d98226645432286410c8e1a343b3876b2c365b9c39598350f46170c15e81d918f2160463e41d983b2340c6b281b10d56441a0ecc1d90d5634046b481b109fa54ba0ecc1d9080216046b441d9a1ca1604c1c4113b22a1a3c32086470d1a1d9c3b581d9068a) (q (ReplayFast.packedGroup 6 0x1ea665e84c704f21e343d4485b9cda015c75b933d104e1fc44268ddd10b6198c329943d1d3a4ed4a5e8e1eaa4f0be48e346e98f220e141bf878d0cea518414786e8a59f1a2c11a8155259e370aa5ece6d00ae0e141bf82911d6e4cf426988271be61fc4037884d25fe3772a0ec76d1d794f9e0788e3ea59f058471f49b9997a19d475b92cf1bba09a44dc52cf997a19d475b838506f2029413995e50dea3aa2345d2cf02ca1a2a98bd3170e414b3e9f38155034e370c3238689197a36f49fa87910f1e4b3c31453439b961dac6e652cf9b721e443c692cf283a4d0a9fac7910f1e0fe4c1949c582be38d2345c68b1cf232f49f386891cfd1a2e0aa824302aa36ec9fa8e7b089239941c2837f0f1a069c32389c50d1619ac1488e8304fa33663678cd8938b39943c883850f1e0dfc3c68629286a0a44741827d0d9e2712a1ac78d2e8550761c2837f0d9209f41488691136d4fd63c8878f034e0fe49f38e7f0c8e60ca9f3c1550d02090a9f2c49d08114ebe3c893578f1a57e29a1c6df1b8d389e3a28e871cea0c4471352d9a59e36f42278e8aa59f111422d8dbea34f01747e341dd889a39ea0d2c45908be3a320aac1bf234e055422081dd1e5a0fe40d28233046e1e443c781a70efe1944314867508b2465a910c3db1c69469e1c281dd197a19d40aa8441007e194c2b882331e5a069411b837908be47bcad2843b04e6469a8f7c6f31d59469e93d81d283bb08a41198155034a07743ac8cbd0b3e168c8b9c7570ad145062268e3883bb07741c1837f066611041c283790eb2194c2268e7b1cd23a94189845f1d36569421d83e11c723a7c1398ddb07b6097463541dd8eb2077465e4759889a116474541dd888200fc1c283790b32168c306844d08b2117c3ac8e8b1d3657f4a2095a508761504139873503a5076e1ed8e3883871bcc76541a5846608dc73f81631c7d055611b8155034a076c74e41a582aa08dc0fe81a50dce08cc73f82291cda070c70f92b70f1a0194a38924f0e424cf413c830f23de15249a18eb683b708dc114823302aa0fe40fe81a50dce39fc73681c31c3e1e442d2859f0b32069c0ed8eb70cc609f40ee914106261c2475d51419d6e19344dcc6ef1d69076e21f92ce83871e443c68061234e0c4499e865703b6488475b415582aa06fe2cf837f031505560fe82290466450444f922b02aa195c32e81c322e505560fe8233034a1b9c3c7878d137206fc9bb830f23de055433c85670ec5055695b81fd0dce4cf49bb830f25b2077c13c878f0f1a4d5cafe87630ce6382c0aa8e42a6af1e443c68549085e4eba96cc78f0f1a3a0c33987630a92159c2178e7aa3df0c3c0fe81a50dce4cf495b823323de3a1c74192cf269a39ea8f7c1fd034a1b9c99e92b725b23b249678e4b1d4a1c842a495fd02aa383a0dfc9b90452069495b81bf1cd24aec8f787910f1a233a8f7d34d1ce906fe11482331cca07f48a0889f245600fc1bf8383037e0ccc0e191ef02ba37f28f7c0692bfa10c404541c384520fe401f87910f1e16642d181a7197a18a47338651038639cc9eb91ef1bf906fe1fc87910b4a167c2cc81a70cf23cb43848cbd08da19343288e671cd639bc0df8e72937326e421f9356a75f33547505357845208cc9ab49b9845208cc4dc9357a5a2058c71c80651c594b4673d80651cc94a7673580651d3526e61148233007e4a744dc52bb8de639c294ed29d25764532967c23307f208dc3c8878f034e19d4a958628a5774a7495d86fd1cf94aee18986fd1d614a76034870e9a87167c65bc37f031926e61c1837f045208cc19981a50dce1e441c2878d13720a3c65b8d43265609f48d58df49a871e443c68ded04fe46ac7384cb783fa077465b8ded08da39ac0738ade937308a411981fd034a1b9c4dc81dd1a8526e611487910f1a09e44dc8e7504fa3b248d5c6750dd126e611482331372350e73281631c5926e61148233034a09f413c838306fe0ccc03488b313720fe43c8878f0f1a069c06e968b0a9210c43a486290dd21c043288ec6937308a4119827d07060dfc19980d108521e346a185e12986235c3f286fd09b9069644e8847046608a411b81fd228239fc73681a51d3a4dcc11b822903fa08cc44e9141108e069474e803f034e3aec8d592bb0ce632f4747929d13714aee1c2837f05223adc2698df300ce037404c8ddd1cfe0de41bf83e11c7e03b41ed8ae09373211c3c8878f0c523af43b28eb900420e141bf859907061c4431d93d70a524af4a598e07080a00cc4dc81290922377414794ed31614a7611b81fd045208cc44e91411d1e39b442381a51d3a19a403291ab03be209c42d87210a923aec01f878f06fe16643c683830b46183432881c30ec63ae419893d71c0e47be07c93f4a35708dc75d82291cda1e443c6827904fa3adc66ac6730dd132f63c8878f034e0fdc3298628837f18d429484950809069611b82291cda08cc3c883850b4a167c1bf85990b46069c1fc91ab1d1e069475d87090c56193432881bf0a7a3ad475c8529257a10140198491092a3774754933508da0a3c6f9827b19a9069611b8229046646ac74783ef07f239b473f81fd0f221e3c1bf878d0706069c3a0866706260ccc65e86290c5619343288eb51d721c040d28eb723de488613c86e8a3df39b4189866700da07f40ee8825110650743a441a584fa) (ReplayFast.packedGroup 6 0x222a21c2211cf1505618785492bf94aee6148c230e2a3002959c03f05f2601409451d9866608349594ae380ca47624b4c049282925861bc837f07c1244657189610c8e000c3c8878f034e1a1c314859f0852168c3a085690a9e25f415f891092c32b8c95d864700061e443c781a70d0e18a4969800f30560de41bf89610ed61dbc1f189691f4a239ca2182091cc925a64b49443843e239a4b4c14f1c31239e47382c112d125864b0884f06aa05947434961870a0dfc73a820911ce50d4156829112c14d7e763944d1c15400e48e86a7120d2b8e9af80030c8e4e74196838506fe1e3480182912752510c15f8ae2a8871e3436882bf16554ea661586d117ed4d7e95d80030c8e4e7419681a71c861e443c780f11572240410486290ce239c295dd2bb2687000c23b8090a5774aec9a18dc91b7a191c214832d0f221e3c2cf85990b46069c3a0853d0ad214a42a78d8314c24b3e3438628a577000ca268daf0eea05746dd51458f221e2c35e432da5764d7c001980b088251048a2832d259e506c9d4844f275b36d40b18dbaa75336fc0b08e38a6bf451419692d8a68b000c2d28599098a57742615307a60e36fc2308e9aa60f113c2258dc0a59f16642d19620a5774aec8a2832d1b86113c74e52bb865a451423191ab889a36fa8add29730ee2c6c0c98aa89beb133c6fa514586fe4514033859f00d2063a8a6c31107b6302a8a2c441000652624e2c45f08963a72196c441065a36ac4e24e2380060e141bc81cb03a219341394dab800659c20b6c16d1c7d0cb6196815508c63a3c4dcc155000626e4a1249c5865a36f465e86751b8e11040aa8dc30de2370400194250ca60e141bc95e50a7710ec139432d88b2000c0aa845b1b861104b384155834e191c9fa4003800608ac19681551d3a14ec8a54155800608ac1138155034e1c24326867d1389335637c8eaa938b1e443c6868b0df21bcc36f8ec08e131e443c783f931cd05561968003045605543c8878f034e370c6df83f90cfa1c2431448278f1a1b7a196c155065a000c1158dc30f221e3437993d31b8d1c2632686f91b890cb6001822b065a089c345c1651cfd14ee3c8878d27a50cb60b28003065a1e443c7865307ee4b2c11384a58de63a0a196c1fd2c160cb474a865100061e3c3c686f91d221bcc74997432b5d0cbe3c7878d0cf60cbc3b1432d8006089c19689c51cf10cb60fe8003044e0cb4228865b00b200b466a95e70a4a4eb444e88a3256e1fc4ad88083255e12940788e30894b057c0758dab090a17742d9878510f6217c37c84a4865b18bc22893a8800705540fe868b259e000c6dc853b1cce0cb4b058e68865b0fe43c885a50b3e16640d3832d1cea1c24326915a865b1174318802d0f1e1e2c32c95a9258e227c6fe922b05f2335495e8521065a39ca29dc003259e14ec7348cbd0cea4aea316c1611c5914ee00192cf229a000c0fe868b259e05546dc8451197a195c1c2859f06fe14ec01380291baa37f425c94011ce6231444e92b72b6248ec9da85491cea385c33983290522442229dc00302aa36e429d80f11c5914ee00181fd259e05546dc8cbd258239d433992ba800714ec0aa81fd0c5a227437380031b7e019499e8dc7260e51c2001c53b02aa4b3c316889d0dce19740fe87910f1e069c1fc88271c4619d48d58cbd0c5209e46de865103be000c2948dc89c4714ec0aa8dc70de64b3a413c53b02aa1a2c967836108820e141bc845908be36f46e08653287a572c8e346e98f221e2c37e86f91b8257cc6e2462d8a7605543168dbd0ca64b3c32e81fd0f221e2c37493451b8a1bf435e84b71b811ba629d81550c5a36f496784410dd11ea622f8dc08dd31bf437c8dc12bc23712316c1550a764b3c32e81fd0c6241843428dbf08821bcc3748dc68a774b3c34587a9104248ac29d9145259e14ec89b92cf0f521b9c44e81fd288618b229dc68b259e1ea441387f10dce227431684510a76015c0fe884d0df223146f194bd2c1e3b0a29dc6530f1e1e2c17d873f0a761dcca95462d8f521b9c44e882124564b3c34581fd0c5a388c9af552b82b63842711ce23197918b6316935fa28a44dc23190bca28b1e3c3c582fb0ca21cfc29087731d323356318845d26bd18b6270914519aa18b28a2d14519ab1dcc66a51458cba4514b9b95e0a28b451423295278df23a7a8a2c653070a0de42cc85a3288210ec2a082732a4d388e37e8e9b0cea47ba3d4d2cf08c61ea266ac1c3275e3a9a316c62d0c5e3b0c75795e51d451ea6967868b03fa1ea466a87731d3200b47114cd5a59e1ea48a2952b00ae07f496787a911461fc4426889d267a4cac26382791d2637bc6ec809919aa4cb470d806f2356503474551ab8f221e348d54cd59d261e443c68cd51d2d54ae96787a9228a228c3f884c7005a485e1568c26a28b44dc0fe90bc9c4718c43c7878b05f6194439f8521276e485c85e47a980ae4b3c0fe933d0f52388c8a254bd8ca61e443c582fb03763b0c6f184c10d89388ea5e92ce8f5307f4967865d2656015c99e87a9113a228c3f8884d1c4652f6263930784f24c1a711d2b70ca637d46f0943d01323a84a0693b500de388a3d4c1fd00ae4cf465e865307ee4b3c34582350f2216942cf8599034e1ea433987091d4223143b48ec68f531be402b933d197a52f433a87a8a97b32f433f95e51d81))))) (q (q (q (ReplayFast.packedGroup 6 0x11b4968454d8006082c1118db90a9711b4b384405a32e0cb40d38405230a19343849148880b227c915832d00061bcc76095dd1bc200cc42292bd26bd057e3c8878b268a15340468e9b02aa310a046c40502be152c04687851d522b8c7578b53065a000caee864d044608841058dc11cfa39ac01f936112d2388c75887431c092d4e04684051d561e146214ae3844608846e083eb1cf91e1620293450c8e451404684051d561e143778eac8f0b1e443358826811b1e443c687852b6a10149a28859011a25ce37d8eb4811b10149a288590f0a057c001838506f21e344b7808d014a09cc4b9803f240a073a4b9c6f725a125be3c8838506fe1e3436f86e50cee0a3a046c15f080a10a4001927f12de01144b98223011a36e24b9c20b02bd0236033808c92df082c6ea4785899e10149a288590df63b023a1c2d72da1152e20293450f221e2c3a18e8f0c8e152c3a18e8f080a3a343c8878d0dda56d4749408d88f202323a1c4051d1a057c00184cf09a23a4c6f7927f0416399a2a5c6bd1d21102674686fd1d1d057e202815f268a1e443c58409288e3a42204c40502be3a3420486f71d1d1026323840502be3a343c8878f034e1bb4749866b286a18a20afc405268a0cb400187910f1e069c2a584090c8e057c24a8dcf1841057e20486470a96057c2029345065a000c0d387430eea057473e4743820e1e443c785990f16168c2a28eaf1b5214bc6e786a7187510262a5815f020e10149a280030b321e2c2d184090ca215143a186f71d5e14bc57147439d523ae424a852f185910262a5863702be00dc202934507e20cb400187910f1e1e2c3c681a70f0a3aa424a8c3312e625bc61a84090d4618a442386ed0cae1b9c75b87dd259619cc7368ebb0e86493a3c2c6f90a9710149a287910f16152c2a6d4471d55152e0af8107080a10a419680030f221e3c0d396db0a9619442958c2312f215322a5c15f020e5b6c202934508520cb4001854b1bc614bc611847910b21e122a5c10700060de42cc80a5092e060c616810d16a5057e00185990b46152ca26853d02bd378e0018ec32bba378a6e7c973259d36a62948c2298871be4754415f82be152c202934510b23aac001944d1d5e1e2c2948ae398761a9c616491180664f9242cc7910f16511a0afc0030a96513420293450f221e2c42c849502be191c35e87858c8e000c3c8878f034e3b0c3c286290cd6133c76047858a5225e2201c4cf1bc1057e24b849500060cb43c289111846100c571815f1bba36b402c906111464abca2c415f800657747408dc502be3902571c0030b3e0dfc4bec40d03152446202842908f11e16001944d080a10a4196878b12d20be432687851d8521660018405268a25cc1968c2108521e443c781a708f2191c967454b880a4d14214832d0006381442c8c212db6152c616847b0a520fac70648598006125424b8e092bba373a41cc6f91c11152e2028429065a000c1bc878b0706069cb6d854b0ca2191cbd68e0d0f0b11e495d454b88521e443c7859f0b46152c2b48e0f0a9e25f4612854d907218a22a5ce050f221e3426788cf1c15101619680030f1e1e2c42c941d0cb61014328944d2db61cfc17d854b0c624b1c6ff854d1c1e1d94708454d88521e443c7859f0f1a168c3a0854f15c615a44be8c431bfa4b2c3678e0a8a971014328878f0f16000ca2696db0e7e0bec700815d1cf11016a0e865b10b22444214832d226e1014342889d256e4ed470d854b1bd24d946de454b8b46166429e832d0006308c8f0847c880b507442c960b0cb60cb420285291b9237a49558e25113a4adc9da4405a83a44dc2d185990a7a21644888429065a000c611847d1bd21e3461e878b1876196c21487850b3e168c2b58c370a9e15442a6854b1c4a36a49ec889f245610142dc84850fb6234c8fd541d90b22444214832d0006167c2cc85a31d1e507429e8eb90a52308c23e8de90ad6387c2a88c36a83b2444001878f0f161944a2696db0e7e0bec70b48599222000c42c94431b865074a26815b1c0d507648894431d1e21646e18eb926aa211c95b923b1d760594a0e8e7ea8872164a2182231b79510e488885900061e3c3c596f5288652f6328944d05f65b6c39f544392222164214847d065a1e3c2cc85a30a7a510c32682231b9214a41058a311b7256bca4cc6f31b8d510e42c86f925a3088c6e252b38d9e3b0242cc91100062164a2683eb1c2e4b4495982211bfd4b46001891110b251341f594431c2d4ace001832d12222164a26865107d6385cb6d88450a56211c95b92b325a21d9474452d188521e443c7859f0f1a168c2b48e870a9e4d345308d9d25a24b2c3678e82a567000c4888859289a0fac1108e179c0e057473f4859922216642d1853d10b2385c9598de91c3d4ace0a88e7e9c2f385c7038de9028e387a42cc5a30b3214f401f832d0006196c89b88591d2a4acc9da94231c494ace196885524563f947068e1704423a1270bc00325652166a5e88591c2e52643b6820b1ced526610581511cc9385ea5e8e169f8f082c1108e649c2f37a41058e169bd300fc001942290b352f442c803f000637a4a118e1a9bd35264028806700d237a47e38e1690b344dc32d832d0aa24ed442a8859245621e4441952b0a5210142c484910bde1422a95ce971cce1c0418a8fdaa97b01aca4cc03f0006) (q (ReplayFast.packedGroup 6 0x17d42fb8e3523b9382e1fb9092986b140461a4df59bea2b8a702c39f07cd37f61dd83dc9beb13841fb83f908f211ec00b800f169930d62e08c349bdf462c48b4de1922e47944f044998932425a6e7c8091186596cb5b4b4d8d220222571cdcf147616f46f08a3115c6222c2ec85f309c22d342718a2c9bd3480cae74de39012230cb5b852f1fad37866e785831475373e6e785c1145a32f451887930c42184c1fb86bd0d4e2f2c84b4dcf8c42186ca988a430dbe1b3c7218dab8bce477265ec3f707fa16fc65e8da98a7e334e38881072dc132f61fb83fd3269310e3c685e523b930d61fd83f72afe13143508c33814a2fe6b7995ce979714a429596e096a70fdc84e4b4d87f60fdc1fe85c70a7a5e0426287110d4202943ce4ae3918620241fb8fd72d6e1c44083852d0a8628c24dcc3f907ee1184227914e922300ecb4f432386464f12140c63d00720a0480348ab821e042c5aa485b980604345a6485980d620da422c6e7256e4f549bb481580b200ac40a47a7b106259a384c39b0d5216bc3cd46f7892e570a31bc63712211ba637490230aa64292374c5510a9e40a22b8c5711fe214a47fd45718a5a14ac84c453789a23f52046c6390119129625290a9089a427a252c45f08964282196c4b70c92107c29b85330f3e4eac2fa850282bf00e49db41558b861e9a046c25b04264ac2013d45300071e3c3c8832d011a0fdc3298cbd004e12943748e7d000614840aa8ea902be4b2c8f7415f82be15c40b28dc082bf39ac1108e9b26e61bcc75886731d5905562528027011a1ba473e8cbd065a055433686711d363ac49fd8e6a8007129401386e91cfa023465e859f06fe0e0c2d180031d52055433686710ad20ccc0a8815d1c3a059470295fd1b81000e25280270dd239f4001815f289a0574702415f804e1294196808d197a000cc0582d702be3aba374c027094a000c046980b05ae32f4329832d05f625a47578e050a5a1ba4754815f8c5e47bc33a86770ce63a6c94e815f1d611ba6001808d30160bec32989690b32168c2a094410d0e32f2252c003011a50941c283790dd2000c046980b0e6a000c046980b284a129432989690b32168c2a0913128925aac1af878b0f1a1f648ad8e4e894b02340019425070a0de425286e9a89212e4ae4453b8cf61dfa252c08d197a000cc0582d7065a148429d847308e211943748dbb1cfe3a1473d862f00b2057c743867309491bc69da8e188dd3023465e86e90cf619cc29d847108e60cb4b7a86f110b6370a378c08d0a7611cc65e86e90ce60594a4c46e9811a14ec238800324f6602a29dc003011a0de43299425070a578429d46518dd63b122a5c4310ad1100e1ce91e92b9d05b6750854f1d91009e37e802682bf1c049a688ab0e39009e01386fb011a32f4001980b0ca650942cf837f0b32168c2a5840308ea3ad474e95dd1bba057c1f589692ef63ae42a08e070a5a17c43398ebb0ad2153c0b68bca8be31bd475b415f804e023420184750a963a7465e865307ee0cb43c8878f1cfe194473692cb02bd100e013854b011a32f4001804d0806023c033896f0be119461039373099e3aec3398eb68a9702342348daa804f009c0468cbd0dfa26e4201ce9d0cd61bd475040278f2202341fb878f0ca6009c9658cbd0ce21bf40af4027811a32f432980270dd21bd46e1866b1b8d009e37d808d197a000c07986fd0dea194475b8ec10a9619b4aee84031d92009c9604651811a32f432b832d00061e343358eb51cda57746ee802726661d0a2f8c4d11be9152e1048e70880b25a49d1415f899e3ada046c08d080a05540af84e1268a1bec42c8e9e880b057c04684051d3a194437b8e9e880b10142a585f10ca21e449ab8ec08ca3057c270934510b117c6378815e8a9710141fc815f09c24d1419680030f220e143c7837f0b32168c0d38eb51d1e57743268ddd0e1218a424b8e6d0cea3adc148827d19a62fe4218820719ba39fc2bc88450a7a336a202c3f902be13849a287910f1e16642d181a7080a152c7478eb7092a19d431486511d7214f429484e10b3e166471f85fb0be236322a5c6f702bd1016376815f811a057c571840516a63a742a58dc296a705549a18dbe880b2b8c0af808d16a63a7420287771d4d10160468c330d0e023420287910f1a1bbc36f8ea0986739ec323832d00061e443c781a7185a18a410f896c985b39ec1bf83830cda19c475291d91cd12d4e0aa8ae3275e3adc0af86ef08092b8e0af86f908092116001878f0f1652f22a5c0030a951e1613e84c6880b023400184051d163a7caee8ddb00661e1474e914b000621146df947b04aa57746ed80330f0a3a74318832d10b21244af3884b24561fdc44f959d1be249fc734820b2179211600195dd1bb600cc3c28e9d065a1e443c680eb0de63a8442c93d3092239a4af392c5184d1e1600195dd1bb6193419687910f1e1e340d387851b7e03ac4228e690ce218a4ba189230d9e3a82422c0eb0f221e341048057184e1fb4373933d2b6a3a823c2c32d00060e141bf878d08ee4d249ce8e691d420a449d482071d4e1ddc73d4405865a000c3c8878f034e0fe40aa84051d1e3ad4aee864d1bba1c2431480331cda195c33a8eb704fa1d0c2a58dc28e870824075805727a2309a202c7910f1a57e4202454da7be4af2202c1a7080a1534384864d24a2) (ReplayFast.packedGroup 6 0x1b7c1f284010c260fec1fb83fd0b8214043498a4303fa1b3c2f385fd0b4e1dc43bb80031d263b1c74194731cb925e6987897915261b3c30086210c361b7c52b84e5215a4c344aa81930fae28924bcd30d25c21a8c30083e50c42184c2c985bf0b821af43eb876b0ee2373c4bc8193141925e635384e507f20fdc8b7918f12f1373e1fb893f128a1a9c272918e940f373c310861b0dbe248c80192b29203461475a43e59b5610046f1890107ca281c51f819d0d45378e1f286210c260fe400783f7003a11e42808dab0d7a37d47058a0d144a1a9c711878d188621442e280c71bc624da711c6210c361b7c51586cf234a3b044284e0b8a020b046fac8fd120e24741c886a32a9223048df97fb1246310c2e2819311c536ae2e1878b1b5525b642890c287cb25b430986250fae179c1e385fd07ca170c2df839f0e7e1e0a6f7c6a70d52265a6f4c37910a1378e0568fc89b9f1404480496d87f2005c00783f712da11f41b180889b53178c2b5496d880224041af840106c625b430d8613002e003c0e887d706b2213c95a81912d5e24ea53bc3c728ad294e1e292be9493179c45fc5c50bf91e8e31c91148dc357a43704719851a03722c0c765019d10062008441002e003c0454503903222b438c440187ee0fe42818cbd14921104310861b0c26113c22d86931b521e8c20081d90ee245648ab8581117e29dc31d8e230d7a294c8a948bf8c42186c1fc83f701a65fa436f91548b031c040fe845b089e0fe41fb857b0b0222fc88b822b21be00ac31e93e305b65c8a6d4c3f707f2140c65e8777080132f6227846308b6454261ac5e90b4d2936222844d1ea518ee3968bca8a07293428183f707f2111422c863b1ec1294e52986a7151129362818a490c42184c1fc8a4d0a9211142bd8a771c462f2c52986bd15121a9c7b14bcb87ee0ff4c094b538332029a526c5031492188430983f907ee0ff42228b5314ee388c29e85c90d7a29347b14b5387f2140c22284591ec23d9c1fb83fd16a614f42c981d90ad12d4e28185291492161c5334a77b1de29dc2bb8a668a070fdc1fc8f4f089a3d4c281863b8ee21002281c4410c26186c1fb83f91e9e11347a986930a060d8c524862116a615dc2c08a77179617a431d8a8c97970fe41fe93850ad12d4e22086130c360fdc1fc8f4f089a3d4c349850306c618841fe80930ed61f343e98f5b16a6388c29e86bd0b263d542b4854f149b29343538a7c96a70fdc310861b14e618ee36f86cf1ead140e22083f707f23d3c2268f530c76292420081d90ee23d6c2a7858707f20ff450f8a77056e15a44d385e90fb2207c28140d38bd2034a571c4591ec1292631d83f707f24b64428840093730fe41fe98fc92f30fe41fe85692b4600124a4c949014e1a8c4a785090b8e160c4a24949814e1a8c4a7859307f20fdc23c83f907fa15f43b5856912911a8e05387930c42184c35189790b82171435e893f0d4e139485549798d464b8246ec4cf21811b363b894b28d471b3435180a7127617146218a430c42186c46e88510dbe5df246ec6cd0d46029c49d85c51886290c389c6210c361c4a366c0a70c42186c28086cd127e17146218dab14b61c4e36f86cf1c851b363c985010c42184c35e86a7217e390442846a38d9a1c4c1fc8e39088e1a8c71f47138e2621441fc86a3094921461fd83fd0bea17dc2d347138d9a0fe422290a68d9b2d4c1fc83f70d99029e05383f907ee1a8c3899091089a4252389c0a7088a029c1fc86a308b24282351c4410c36184c1fc86a30e26429c349877103fa07643bb90a3214a420c380845b1e3608dc83282db05011c4e22286a38882186c30983f907ee427484886930ee207f40ec87772132426c84087010cca113c78c823120e6019418986a326ed1b3622590908d4720944418fda8c7718ec1fc83f70d463d3c2258f508d47114c2228f5e8c77116c4dc46379bd25ada084c5bd2a06573a053cda9014e04242168bcb14cd10b66d48bcb15c630d40848a4923162432084ccbd02110fb61e8818a821304240538dee82130fdc1fe924319a6388a069c3f907fa571a053cdf50b7a46bc7058dcf1b5237d41f683f71112222c91888091186378cb5b96171fae573c08380a50c6e1c44350884710a25fac46e890d2c861a8c05385d9133a034c38989d92c7e0afc4bc40d38c761f7c3ee81090d9a034c21684dc9c1736a4705888b1012230cb0b849d2b9d382e6fa85bd235d373e6fa85bd1b9e17cc2ea8e0a9b9f36a41fb888b1bc6373c5244e0b87f20ff42f985d70bb62934ae38a5a9bdf008400b800f003a37bc5274da99bea2d4c1ce85bd0042005c00783f7003a36a47058dcf111646bc5278917090a584c70ec0ad2945382e6d48e1d1bea2d4c7058a669b5338746fa8b5315c616f41fe8da91fae232c3f388652d6e041cbee91af14cd36a61fb909d1bea2d4c70e87111c46299c6d485bd2362222c40496b707f20fdc1fe815d0afa2984840876d0ad1388e2e394b29c3b37d45a985bd30ca37842ec85f31116202446196b70a5a3f5a6d4cdf50b7a164c2ea8da90be6222c40488c32d6e3f5c29683fb07ee17546fa85bd0b2636a42f9888b1186573c35088092c2e02942658dcf1c17382c5244da99bea2d4c1fb83fd1bc261945338da92965382e1ce85bd21ce5524353858f2a052d4e7058b5307ee))) (q (ReplayFast.packedGroup 6 0x11e431086130d82240424e8a57196e1ddcc909142893b24041fb83f908f651f413b86210c261b043e9800f07ee0074a999193019a12744cb8fc0996f188430986c114ae464a480c0e909de095a427c0e904ae213c2cc878b0c42184c35f957f2405213e2cf8cb70f1603a431086130d7e213c1c2837906fe1664351801707f60fdc00e890109965fbc06e850b2b5a5dac148822d07c124063c586210c261afc42786a314ae240293ac3c10db20354a5f524f800639542948e5e909f0de41bf884f0eee0f82427c3790b3e0dfc2cc884f0eea0f8a4cbc25f132d48ce001825b04ed480e310878b0c261b142778a571d5545861c291609b570eeca7a484f909e36aa79dc21503fe085c79d50cb800609b2795d0cb04123caa8f4ca5b12b202b449151e781d2095a8f0c3c70c2600840078625226e092413783872ce659d40e84a2d89c613a451651dda202082c86a51d9877e4a2a8d4c7c92465469624b84951f3937be19e93dc94af37bc4d586ab14ad465e8d9850891fb06640cd88fca31f0e84a5d5185a126634c8555161800609ba8acc3672a91452e1b3879aa29355bcacc514581d2095c2ed863b14e529b65368a92a26f000c1c2837904dd445e355949a8d47188430d86a30dbd425e310861307f60fdcbf784c50266173435f4a378b9652ca4a4c19f317d1c4e1d183e08d4703a412b80d38042005c2f683d501a61f3484b40d39f961c4c0d0840101a63f2c1ea85ed0042005c51b818b0e161f1435189490afa29f251bc4010bda1e342f789f90a1228dc30d83f9002e003c1fb9275169a11ea88ac35b2ab928de2be8a36a1bf324441f485190a2033a869c5b10b562512851c0a71239426627b9924a12f1c2c0c546a38bde1a8a446c86311191b2e38586caa107149443d5073b0fe222a832c0b11f412a262c9854494cf0f5414b4a1fa44e14724fcc5cf23b9278627888fc930754cc1d89686929f0ec401080932d82607248bc4e5090a525212bd06513c2260c50f8257129e0e8c1fb83fd29ae27e4162834320e6245c3e98a8930e6299c2e5853ca0e7260c50f8257129e5abc4c18a1f04ae253c1d1877325d941964c18a1f04ae253c756c3a31d593fc6001942e9fb71cbc3e995649f971e34b8f4fc983ca0d6c11e4fb9a41a23341b5965c9f071c547fd491781f6245a799c4e52a513ba628490aa9bc314248564a8dae16201a4dfc7c51ffd269e1648e7093070b0448b425784ae26fc4d38363054e260a0bbc25902ed269e12b89bf1dd20dc61d092ec84af095c54687cd06e1095e12b8371a9d6024c4d3836313060ac448b425784ae260c1b8835921c20acc4d3437184ae260c4fc8ec913c20d04162816b1bc2008400783f70fa62a242de94fd241a299c38881230a85095e3c48ec913c20e540b48de11e6627e416283bf06c61f4c8708a89134e16f444288c111960dc43f3825702ed3cce1e28613001e0d5c0f283e121c20dd40e983330ed608f2774c2a1134d3b961af83e09d930e7c756c35f25d93786764810f14ce37844a781071d59378648b810b03223782764c1571bc13ab61fb83fd30593a861d881829b9f0e7c6e74e718e5e0eac1834e6b85920f3cb0f4e2387ee0ff439d85c90a89382e2248f1e9beb434c1048f329bd30fdc1fe85c90a7d378e8f38172893b458424e8fc09b9f0b241a8830694c30e44b934a3f91162184abe4a3b85920d441e1833094630d840dd8308909f213c8ee46a3947e24ec3518a3a909f0fdc74c80031cc600e41fc8ea70c36005c1fe840101d214f495e8529108e28c453392b70afa298439089b90ad239dc42796ff0d224d8423e4dab87f60ff476785a698873c9c101907e984f6144918880694db029c4ac47a5aeaa1e92521c3cf2e8d283627785f2940f13e42f94979944a25e44f5c58314d925e61fc83f707fa1cd49fc96230a86164c4aa8107235a201c2be91bf14fa034c2b48a930e8225b62ed951e8e2703a450f8713144a1724483c58314251c4e0748a1f0e2615f450c471381d2164c50f8713141a1a9c31086130f261af41fc83f707fa034c2b489b90fb228ac3a089eb22d6176c1df87b111a6230c95c95cf0a5224dc2e58a1290a31dacb37471381d2287c2e789370d470654053442d846e0742074cdab01d10f963558f9c81d303a494880e9327e03a431086130d7a10b462185bf001e1a8c00e80c707ca141c23b878d10a21c4c486890711c64fa42008017003a0374067828d12f223b4058896d1dc925e6309862507ee45a439f91a892db188430d83f907ee3ee47db8fad005a309c10496848e271c4c49fc0f101da3b92389cf9d01d63c82216c3e50a0e11dc00780e90d460074063878d0802400c428893f1f421c4c2168a568e271a9c389493fa006003c00e80c71dd203b4801442d885a24fa389c0ad12a91a8e2e28c4281d3188430d86df07ca10044bc80e9147e2a4c23b86cf123a1a8c50380f10e2625b2503cdc710a11a8e86180f11f0503a635186210c26373c35e89790c361b7c1f28401140e003c00e85c50bee290c36791a50d4e28b423b8f832006031c0748fca948717dc5218a5b08ee1a9c7bf80f11245281e2f386a30c42184c6e786bd12f2186c36f83e508020fec1fe85fd0b4e37a46f18a4314b611dc3538dc501e2281a6f1c003070a1b3c760826f1bdd373e4bc86210c36) (q (ReplayFast.packedGroup 6 0xc2c3c8878f0b32168c32286290a8214b44eb41c392463b442cf837f0706168c0e18e990ca238a42b68553087a39dc19d83151a7a116422d8ebd24a63732328c1c312463b44328940f1d7919460018e631d3218fc01c89010f1e1e2c32c84590a9a4b1c9558ecf1c22227c17e80f9245613340af80430a42604447341c38ca219bc33a81c31d7919464918ed10006398c2cf85a3125e3af431986512b52227437389371c5215b4996843d1ced24de49b8dcd02c2393a49bc077287119464978ebd08c6117c6e68eb300da1942497c7910f1e1914969925a9247167c1bf9886923b494473b490d81f24f24ad84907801e06a43c8878f089a111475e8e990ce2191431449019d12058c72741d98ce61e3c3c687630a9210bc22681d91d79194687995a50ca23b2a47ec03d1e8523b60fe80031cc608540ff8dcd10b239da473ce991d8a000c73183850b4a0de42cc8de704ea132c12f970891c70dcc0bf485b89e246ba31dc5130a7905c608681708c4b003c139826f0132495a310c38106ee0c0a309c04d284a45a4a1544498cda078c34944079156216a200c401187215f461b44018b0615e461f43f7b1460fda1fec00f0c9a56ba1fcc02d080e020a1fbcd710af235da069c5831939029e0538f1f041241da053c22304163c5200bc0ad29a1003e8f380a711fa1004476800f11c624ec2c1894501a618844ac98f112aa0e441fb869109fe005a007c00f146e0fe416088ec87f3160c48640178bb623f42f988930fd223b41dd801707ba0d3c47343f787f20fdc23c84e131b5003e007871111da23f400b872f0e6a25e4c59971d0043232c43291b0801f1c443098021001e18941fe81292aae1cfa1fec63b01a623b447e83f907fa15f422489e5152629f41c5834b0bb60eec1ee883d237e547c3a092ea8893034c47688fd0b5e5c7446588cd10ca1fa453089010baa176c22489b913fd240647e8a0c91db23f40538017126e15f42c180d31432284c51597a50c7628dc2ed89cb144a1c441cb85af0f32232c43288ed0be523f600b98ce91db005c4f046a3a37e530a310c021001e37a45e5873b0245029e00b8621120e05ac010800f0c420494069801711fa029c47683bb071e16c4c2f91b11116224c40487e90d4523b62c18a728d47074c19e838f2f0e0d1c4ec89a713e9029e310801711fa029c4f54621802e23f405386210c760b0448e4621802e23f4053863b1449186e1c5861a8ab7156c768461b86960f7212bc75b222908d62f287ba83a70e3c6fe40e98b32167c2ff401d8d7a09c200bc2350d46005c476825701d214240e9401784ae0f1c3108613003a1af400b861b11e3164cb47461b846a095c31086130d7a005c4789003120203a43518fcb12461b44284918c802f005c1d0892e84af005c07482572366252411a80172366238c05389f9123908d6074825701a624044d580e90c42184c11a861b13625abc3e986bd131e3ba24d8c021001e0074063895914da47a43e9975f024a29cc0868f8e8c37005c8d989f914d908d64d88017236626ac1e38a07002e0e84351861b0fa6270c11a4a07802e53ac081823493f31f4c08149c384924384a6b83632d4126c636789ab01d21a8c6f049ab81d2067c12b499d8fa65aba11ac0e904ae13fcc788a6d0d9a08d24c7ca5b0d4e2a4a497d1e121c123d62ed963a8d9b0f047d4449d878a482a11ac92f16a6270a066c5db140d005e0748257002e08d4066975f21a5033600b86cd01d2095c4a48235074a0334444888b237e202447a89590bb658eca9b849c91eb08d435188ed8f92033a366c0e904ae005c4a482350b62033444588090a3a1b3447a88ed073205ccbc381071c462432366c0e904ae005c2d880cd1116202444491bf129208d4ab480d3136214744c785b10d9a2674a798e2306ce041c0b940cd81d2095c00b8949046a033427086a30be617542c1914512531f2486b4235802e033427080e904ae252411a80a7125217647c24235846a2554ab989aa929f0e943e993fc909f0d9ca7946cdaf0e0d9c1cc94f31361005e4a7800f002e1b3401083a30b9e05fc094825386be46e200bc94f0d9a213c4fc85cf074618840108017001e007412980dd02fe04a42f59395282e050a516ca2d21b6087c7984a2d842608547a4494f81d2142406646cd945a253c2e586cd002e003c04480cd01d20fe41fb96dc945b005c007894f011203342e580e907f20fdc049850b08fa1dd4a59498b988641ba4a7c3a325c5130e9408213042e07fc887449d91e2262cab4892e848f0f0412344498bb6175c54143fb874a613211ad0a311c5074e07482570d46248c3e99292819b033442781d313f2425a0e9c0cd0c42184c1fd83f70b26130c35f90970fa6253a066c0e904ae1274516849d0c36184c65b869306c60fdc52b95c122be074c13b80390c7e0fe48b78cb7001e007411a82311eda112402c946f1f7e03344dbc3a325d908d652b95c122860fdc8af81d304ee18fc0fe86a3231a0fe48b7912300ca08d499e882124ce51e47df933509a63f7a11ac23b03a71a8c52b95c1231a0fe48b783f722be32dc24e8613001e074c11a822b28fa0e7c8918f6d04fa112496b89b6996f188430986c1196e295e52b86f91f81295e24e861b0c26295ca8b86929f831a8c3779188996f1a8c4cbd18d0de6461a24ec3f707f2) (ReplayFast.packedGroup 6 0x15c03d823f042a068c1c2837f05223adc13e933d17ee257c410845b24ce225c747942d0d2a1b566ee91d71d69121e078807b000608fc72c8215275e3a742278ab883c31b54231805b0ee620a43b68487000614bc36a807b047e214c3d488a30fe207849d788d101e22ae20f0c07b00060e141bf878d05222fdc9d481e11cba0ab438bc0570e2d1b5624386d5275e52641c2837f275e0a446a188b180da4efa3a4c6f30df23b0422c95a51d251b561fc86d523561d64ad2844d2a4d1b56243852f00b6214c001859f06fe1dcc3b688290f52227c44e92670dce1b5473a8e611d4a6174a2582792d9e379236ac5a30b3e15a442987490da9214e0018217041639423a4c0030f52227c44e92670dce1d2472b8e6928964cac6ed94291be11d2695b80030a9e4d3439080511ca2507ca258dd48dab000c11f88b11b7e153c612448787f2138402d80030eda214c458925111ce36dc6e58dbf034618cc32c83f123561dcc98c8dc9113e2274380854f256e22cc44b87490e8e10bc1df805f0daa121ca5f48e7a4a2118c0b0805b10a622c43b688d1800638ac7258e390c6648ec9a095a89163000c10b82231b6d217632c92c690a708b40484829800618cc3178e5e8f5342f434286591ce9198623187a884ff09fc3308dec902b390c3798e3e8fe7085c0ff8e6c8ca3271432846e18b32168c9b546618b4a167c2cc85a304f649b22b9c0031b6e096c6e243f98a5e15cc1fc4651a4663aaa2b9c5730ca225cc75446518ae61bf466a4527800619442938e5a8ca3096c12c8dde8ae7156c3c8878b0c961afa2adc003070a0de413691d722c10fe629780030ae639647548e8f0c7e0fe412a855b1b86115c07982152baa205402b8e9d24a239b22adc38506f2000c13682551cb218fc01c855b1cda07fc95888130ca218b474e465189a24dc46f9462d807617c6036808a87f314bc2b98e8f1d52114c1fc4409870a0dfca3082910cfa47da1fcc52f0ae60fe40018e59042a370c0fe81ff1cda21647038e8f0b32168c29f852b056632121fcc52f0ae63a3c75484090be23aa40018e590dee37743c885990f161e342d1920f11a21b0cbeb959709223ae431685291b86308c079823f07f20a340298df28ae7102402d80030dfa09dc10b91ef1d1a000c13b87910f1615cc6e0845d0ca2095436197d709223abca05922b113e58e43b68eb08ca31174001827700721e443c595ef1152124440d86bd24d219249aa8eae8ae718b400183850b4a0de42cc878b0ae518b6a0f806712dd15ce26295ba8ab700ec89744098a5e1024297805b0ab61be437d8ea88ab7000c7558e5b1d6a085c22a8773001e3ad400187910f1e1954761855b0cae197431481a91cdd156e0018e5b00721532297c77700b5149e12e8dd2887b371c3778dc483c707fc10a8db883c318b46dc41c380060e141bc826f0b46167c2b48dc702da070c2278c8683b31b4c66c41c38006397412d8ec080b7000c731890103863a9c0ec8ebd00b623b470881e11d3218fc2228fe5108e4adc0f18e7700c61c820f1c90103863a9c0ec8ebd00b623b470880031cc6078474c863f088a3f9442392b7087a373429585a30b3214fc43f81e326c238a42ad8d82887b0cf491d80551da1078600781c31d4e076475e805b03fa2404322876f1da223b470880031cc61e443c7859f0b4615a42a781e1146618a43388e77040637340209147028e38a20f0c1d91d7a191402d88ed03863a9c48085990b46113c6e680412712109202dc1d91d7a070c75389010b3e168c02d876f00c615a40f0844f088a373474c8239064f01048a341e19c523b441bf8383089e241c6e68e77067608e418a8c0e80b7076475e81c31d4e240402d80638ede153c768405b83b23af40e18ea71202078402d8ecb0cc2018c42e882903c639dc032933c83c7167c2d1887f0ad5018e390842f1cee018c43f8e2880b7003c0f081d91d7a070c75389010006398c3c8878f0b3e1e2c2d1866b064e25ac61487750c523b3c31586451d32016c708843d10aa1c8473b887f10b2078c2b9443d807248ac933815f0e2a06da193c66b0f221e341178e770cd20194390885d10521b820f0c1d91d7a070c75389010006398c612822f047239dc6e6866900ca1c84015885d10521fcc90b81de83b3070c753859f0f1a168c22681d91d96078476885690a9e1b3c6c341e19202000c73181e1040a087473b93611b9907860ec8ecb03863a9c480844d0cb6000c73186330ed21a14767889f113a499c95b958d276a134c7088e291bee03e4194806f10a6050c73b854926c256c46e641d983863a9c226865b1202000c731878f0f1a076473b867703c20c9c9b087690ec637347678549043a56c49a088c483c3003c3c7879103863a9c0ec8e77259619dc0d4844d0d02240419e859f0f16168c76885690a9e36143bc87330e221c8c3278d0f1b063a64293852b241a384416288ed1a7a0d6c61241d9889a000c7318633040a01940ec8ed12b524d049a641d980ca000c7318205089a196c31990bd03c2227418792b703b1070e0018e63038610f475e8205123910f60e188ed1c22248c76889010006398c1bc85990f160e0c2d1866f0eea3b3c18582df087a3a642a2852f1a3e275c9fa86411d8a1c0431e900711621f8c35484fc887b003c70880031cc63b3c16f838306f2)))) (q (q (ReplayFast.packedGroup 6 0x37fc19692b70de1057e319821b28e60cc419c960b1d4610f401c86330f1e1e2c915926702be502caf881b70a420b5c39f86490d563a7a19cc6330f1e167c3c585a31b7e37243fd931905ae227c915926702be502caf885210e7e19243b28dc50ad2372c356854f1b090cc610d94730c660ce47518331087b227cad487651d490cc604a83311c050ce610d809528e618cc3c7878b0ff64c6416b889f2456057c29083311c1a1cfc32488388663167c1bf818b065b03e401e84cc84ff000c72981631c55077692881a4838706940b681c302da0694231844d08be49446df8e9b2b4a549a0e1d2510eb106960b686810166016c001838506f20e0c7e381a504820774330827f0662070c2318db71b9211646de864f10860cb421d83031b5e37146d6827505b2097c5f0433188c636ea13fc4631b71070e001838306f21c44182868104823f1c1bf84631b6e0b6c22681c31b7e3cb41988db106222ff20eec16d0d0202cc00181a504823f1c1bc85990f160e0c2d181dd060a300416e827f257614f42ad8be706720b6c0b28db68673000c729825b0dfa3a0473e8327896e523213fce8502ca37220eec16d0d0202cc00181a504823f1c13f8c13016605b47e3868100060694120838306fe016c3b28333181a0d1c0ee427f816625820eecdbb02c238c20dfc33f302d06960b686810166000c1bc837f1f8e08f40d2855b037e2f9c15b83e1182506fe1bf8383037e0cc40018681047a3f1c2cf85a303ba09fca4b856a84ff0ce413f41dd8d021dfc2d1859f0ada01042ad868100061e441bc878b0706210cbeb83030dc24d3c0ee83270a4e12e432843278f1a2f8c5f98bed17c21d1413e41a58166016c0b681bf00061a0411e8fc7064e1d9421e8759034a4ebc3a4443d8f1a30ac1bf8383066230342cf85a30ada389c612432781660dfc1c1816d037e0cc40018681047a3f1c1bc85990f16168c182853d064e303495d8e851ce60c447124327816605b4340875900da10f20dfc0030d0208f47e383790b320e0c2d1840d06060c9c29f848705ba300460187591e5a06fa243c003070a0de43c5878f0706103418185a30b320c9c29f873f0c9209bc30680692bae496c293875917cd10f687d877e84ff07740b19140840338c416d8e4483c33a8c16d8e7a837f0e0c1bf833300060de4182924f03c214a47428e73037e3b320f0c38306fe0ccc73c8e67037e3a5a0edc1db0d521a9c62f41db9a321aac63341c39b96000c6db8dbb06fe0e0c6dc8333037f0804ad0416d83c206fc3c7805b0166076c3b880030f220e141bc827f02da1914320826f0b46166429e80030f16070c21e84870a5e397c72a845b2575121e2d185990a7a1e2c7428487257514be297825b1d223b0c22d947e8a5f2f9c5f082db08b63a5221ec1c3000636ec6db85732b7a37220e1c0030aee36ec1098db682db1e3c3c8827f02da1874349416d801e1e3c3c8827f273a1dac3c593f50c5219c4297855b0812156c1c2837f0ce20a442d1859f0ad21e3c3c8827f0f1a10f40e193072866149c2bb8bf317be2fb4368816c8aef000c10a821f1ca5070e338838506fe0a4421e878f0f2209fc6288c2d0da6070a297c38506fe4e74148877100061e3496c81d91d063974763947f1d2509fe007988304fd121e73c845b1b75076e00183790706076a0dfc1e10166016c0018379070606fc0edc771060906fe02d80b303c206fc03494390ed601a43b884870b46166429e852f0aee076c74283db1c8915de9108e7883b714a4686844524c6076c73d452f8b46166429e837f06f20f84681837f06f20f8467f859f0b46498c2b485771a09121e3b882dd007a1dac7a1877106fe167c1c185a3066a15b492983f90b46167c2b6838306fe0cd41bc83e1000614bc2438e2b1c2a394487683db206234ca297c5a30b3e15b41c1837f066a38647328e87062a154c69982c11615121e2d1859f0ada0b6c7228e251ce63b341ed83110aa634ca16ec003090e394c72f82dd1bf5121e46382db05be37fa204c6410d7d0fe633882312e7909fe344939884fb000c73082d91c1d0786059805b1c2e0784001827d047a00f4035808a84fb07840018e591cfe084c2cf837f04fa3a3c13f83f918020b644be8e0687f3078400183790b3e0dfc1c1897d060509f60018e591cfe084c1bc838307f263dc13e43f98006396416d82d91d72210c703427f84fe111474e427f83c2000c72c8e7f04260de41bf838307f209fc16c8e07081a387c9288e3f07c239b4198914c87f301b40018379070620dc181427f8006396473f821304fa494413f87651d1e16642d18eb90a7a14a4601427f9cda39fc1bf83831d760cccad0427d800639642ad8be104b6096436a41e18d16370a0d1c099031902ce02d852f03c202cc74e81a31b86350c03380031cb20244a0f808b03fa08b46ee8009008239b412c8e8f0cd2019488e40b383c214bc02d81a31b8609f46f980b301ca38fa059c1e10a5e0fe402d81a31b8609f46f993af1d6e000c72c84e1070a0dfc92882910fe609fc736862d0cc64f1c41092670fea000c72c838506f21e2c6ee826d0062025c12c959d0dde520424280b30212315a13ec4091161068e0d1876d1d76494474e80031cb2085401593e72581068e73687730eda3ae475d87010cce068c2438e3e8347000c72c863d1cda) (q (ReplayFast.packedGroup 6 0x6740c889329887179ca4f86cb003e00340918a130f7629147ff4a83803e00340918a130c2a189c39f87bb0ae2109c28084248f77283c54189d68dc7188c30e86e28d97005400f85e70d951b8e3df86e30f752f8e31186150d7e069c4988be3124e06c48834c2d9392619c5044c279fb23c4c83b820320d1308e1e88bf6981b2024461944523a6418a549c33f15253006311861523660eb435e98b897ef0ab44da4bf38f9655525f3c2b913252f8e4a886a9124d2f2e15588bb11dd2d4e2df9530952747e4c0c469f8352003400a81a70d3e6162541ca69128220e45374a7d8f96299a539c61d002a49c2536c1a9035a0f3409f875b06751b8e1e986e294b7546c8e7861a94af16fc2fc4a45821a043c4984a378a0217e2519c5b3090a50c2515c8d929e528963e894e494331cb48e04a138fa2170cb174a0d872a064cc2f4a078ad215ac3a0812f2a0127fe2f4938e93eb0d0c1a389c893d70f1c1c349e5801a007c0d681a7060a0c0c39a812493c31e2c1d891f493b3140498649cd818a3e5a4e5c6a913c527164c6810b124d270e0858f8a9373097412c906a9363274c38a8a449357256c055892486370b1418d43fd8796092414a83ad070e0b3c16883fd016e02f401149a789ca538a4c7c52727d125f60f2927892f33b847698eed01d63e224b9c0af015a2dca4b7d0dd15a21a9c56c4331852a0cc4147496b9ed2222a3ffc7ff0be525868f28b2692bf29347a74959852a5f442934955847a130c4ad49498022001c0634945878e643249dc2c92a4124dea53873e925f1aecb2c492387a24c4248ecc272c25241e1e888288ffb121427387fd10c61f9407b84a109ae01ec1ff842908f924063e587dc825b04b43df48d187461714a4288d102fd23b60c6976f0859239e1b187128ebf146c09b856c8ebb1d7c3ae81e091a328043c8963687fb092414791f307fa09b2463c5e50f9e0f243df48b3871e378c0e948b19012230cc3548a18a8256cc29e48978bce221a446c48510f317cc446849e90730eec41bc193071616f4c2f48298bce4c44007818a8fc317942e187bf025a1f023eec5c52a991ea6104933c8e3301c438c4457805a115c02b959a8f230264021800e8eb306341b98180863b185c1aa82c90c32183418e474f8b86179c1d8817f290a5624988818b0132003a096c673245a1a5c09647498eaa5892393c24924160dcc137432f865e1a5c39386c48e53014caf5472380e610e2382c6970cea0782381c70524be1cfa205c5e308151bc61d295c48dc34a14a4f46dd808e5a34213864f0f55003e00791c28dab003c3f046a5801e5b22351c00f31791a2e00798988cf7003cc824663801e5a4a330c00f2ded195e00796b08ca3003cb654649801e1c8a314c00f2f8915de00797cc8ae7003cb33455b801e608a29dc00f2d4914be00794b68a4f003cb5f44cd801e1b72243c00f280910f60079714885b003cb154339801e4db2198c00f2b5d0cbe007960c863b003cb2042dd801e1d3a163c00f2b0d09fe007872884fb003c9234201801e53da0f6c00f25b907a600792ca825b003c09641e1801e18a2011c00f0045077692d8617091d070e034806703110696036902c834700fc216416da3962c4c0c88ba6816701042104001800205b405980030442085c7294001834a4944000415f840238aa02dc0031c550006007805b038606940d4816d0d0202cc00187910b4a1e3c2cf85990b46000499c865b02be068c0ee867b0c521c0c31582dd2632012c44e92b7276a10bc70a805f25ea03e4b5f8dea83bb003c2d185a50006167c2cc933902be06a43c8878f0f1a15a46128d870efe193c96586291cba07a4b0841a3834a00042d185a50006167c2cc933902be02cc0b6805b03861a041bc838303461d042b48d0f31ea1dfa0d1c00f034a00042d185a50006167c2cc933902be05b432d83f10166016c0e181a903aa1e443c783790f161e341c18e610cf618a4381862b0c960c1498c8e5b139a344c68a8d0f113a17842b5875b025e4bd467c978d077e317418e86a5058e1f720afc0030a92153c2a88e61065e3852000c00f016605b40d2805b038606a400187910f1e0de42cf878d0706168c319815f0c9e210c31483030cae19ec3428569113e499c0008c011a2a343c0db81ed006a33e43a28e0e8003003c0b68633016606940e1878f0f2206a402d815f0c9e18a432b8685114221e444e92b7113e499c3c5800307060de442183030e7e14842d1859f0cf615a4388878d034607749a6854f000230946c38d850b1222a40f485af31e6335c35188c083bb39ec16c8e02834709f4743415f801e05b405981a500b606a434087910f1e057c325853b0c51057e059816d0c6606940e1868102be3a0474f8ec30cb64c6416d889f113a499c95b877f036e4ed40008e21085e1524197415f801e02cc0b68633034a016c0e181a90b3e0dfc0af81e105ba196c98c804b113e227493392b7036a4ed40d18dd71c3201d497d41a385b605947128dc900ea022a0afc00307060de405983050386057c8b08c5c82bf070c3c586a91a25016e00781c3034a06a40b680b300b6167c1bf81dd04fe18cc0af8e791d16086c32d9319113e227493392b721e24ed40b28e011c3636f401e807501f2008ca2581a31bb1057e0af8e7b042e196c319960b26324b1c6dd889f113a) (ReplayFast.packedGroup 6 0x91c8fa839f07460f7c16c877506c61b2c18981b085b306a40d383630d9606c416c831386264ad216cc015001a0d8c04782d9034e23cc23a86031396150c5228a26848f06ac0d68247073e0e1a123c219035606b4123838685b3003400f8122848f0f7c1d1800d003e0d8c3658123138a0c4c7ff421982ee0f841c4839f074608644d4898d048e024c49381a9035a069c3eb87cd0ed6268c4d6833313220efc16c85db0b7a3034469888b0f660d0637685f2848f06a40d3895484330f84159817707120e7c1d180930d52278c4c2985912a205a40d481ad0fae1f343b58a85151e60ec2ed8219058a091c45d89c084331aa44fd415382ee0864204809307460e7c1b181530d960d040d8895a868306a40d389090eea3cec1a041b1803e003409181a7124a258c4bf810b0362180a0a9c93f138a069c0a9493f8e22003400f81a70d96048c49f898d05b24c8a49fc1a704b640220a9c25b20de054c79a460384b63fb2204c3e7043305dc0d581ad070e0f7c1d1839f0352069c10c87a5001a007c09187ba84330f7cc4189850d52256a0bbd1f5073e0e8c0bb840907be620c30186230c2a06a40d386bf043124264848df488130e7c365840901260d8c1cf83a3062506c60ca892482ef47d449f840907460e7c1c4817707be06c411c88f38d960c4e16c8313056625fa189c19517c6249216cc8f3124d06c68fa839f074624fc204838902ee0f7c16c83130362249c36588f3832a268a0d8c1a9001a007c0d386cb024623cc4bf894b0362042c800820b200923ce0ca892503620d060d481a723b90c4e1d1839f12621b2c0ca89dc85b347d41cf83a3127e0e241b18177835200340d681a70036024c06288df11e605dc47282d909860d0447b876b066505de48c95cf11961f9c2de88e911e6188c30a81a9035a069cc2c86bf0ee21e740bb82db0ed64344c1d8005062623da3ced0db04b23ec216cc79d05b224923cec6230c2a06a40d386bf21b607fc88842d985b2024a301c92505b32614ae788c1237e1b2c3e6897f130e176cb1d88bb12b905de88182d902ed102620486030c4618540d481ff0d7e41e2301c1a70c46185435f906a88130e8c1cf840912b626144b18925001a007c0d386cb12fe048c301810b1fda3fdc12c98950afa1e742e3954312f510261d1839f06c6003400d9859018a102249fd1f507460e7c006801f0036031449f8967024625d44d889ab124a270c4b149b18746003400d80c50c46185435f89b092eb007c00681230352069c15889c500fa3bcc0ff8ef492cf259c4ba44098c4610224b3c9670746003400d80c5073e188c11c84098812069c7ce9089012641ac4dc8771131a0b6c85d49b187460e7c006801f034e4b6c7ce8ff7137227124bac00d002a02224b3c36330b124fe8fa839f07461b2c006801b018a188c30a86bf01ea03b40d481a7127e3e9c7d68fbf03fe14242858491088211cc7db82b92bdd25960d581ad12830e841c346bb8d760ebcc5c4937878e0e948fa4909842a07fc79f48ab91560684ab348ab9296064c50d46cb82be006c2f383c70d9622ecb4747bb82ae05840b18ef68f4f0d8cb7f473f8bce529a362c15702c2052c77746038c2a189c39f898512ea258c4558f828a3f007c006815f0f4e0e8c091851f0fae284c31186150c4e179c49b94a70bfa170430186c50f7615c44eb8941021624223d3c15f035606b43d3859913d51e9e0af87d72c5d147e0af87d70a3e057c3eb83a1142606ac0d386010f4e62e425e826c8f4f188c30a81ab034e5ff435e827482bf057c3d388f892133fdc7fd871513621ab44cc47a78f4e057c4b247a792ce1e9c0af8a130c2a003400f86270246282439f8908944f042c4a0490991e6237c484810b1f0528264b3815f0b7e54c447988df1072247a501c1a9002a007c0d697ab0285259e0af8a1312311eee5098615001a189c39f84270ae229a23d3c15f0f4e1eec4b2c5c52a622f2a3ddc15f11f11e9e0af87a68d971f2c36547a791f2064c46f440b86f205fa0afca130c46185400d8c430f96179c0af840b033a31445108a270b8a27643c386bd141230b4c40848f0b721a9c46586cf0bc212147608ebf239a21f2205c00d002a022c621815f1426067462889c91442171498687bb03fa1e9c3e58a27067a1db43b9835b13ce04441628a1530e6283c2058a730c751eee501861d0c2a06a40d3869312ce43641b2857f14da28520afc5e718861f2c30e80150f7617ec0af800112ca141c92d8a830a2650fc6434a8398861f2c2f387bb0bf6620400681ab003e006c0948a8302fe0dcc65b49659886179c3e5800d0356005400f801b310225920afc5e718861f2c00681ab002a007c00d988102be25964b28143079a32de4ac968e92cb179c00a801b26a2062c1e880dc82bf1f2c3dd85e72af6057a3ddc615001a180c2df85c50f75057e3e586230352069c00d85fb0a02123c0af8cb70c76144c64387730ee2169c23690d9312e25947184cb7801a007c00d8129150647240bf83ad0191321e31d87650815057e2fd85010c2a06a400681a714e611cc23884270816309c289876d0eca169cc4b815f12c528260ce8a088f77007c006812314261854313873f0ae21eea621cc430a3f179c2e294a5001a007c313949f0bfe04a48e4851f02fe0de41d68c85a51a169a621cc4318a3))) (q (ReplayFast.packedGroup 6 0x6ac0d383a104da0294c5c86a117f224ac00dc2ad11bd005600689090356069c00a98b9236e0ebc1d6801b003f15ec47c401b8432006c154815f12aa069c48c8913126223da00dc15f12aa069c00d4015801a0054155857b11dd00763c59690803727044dd8931055e26ca00ac6a11212188c30a801b0dc6288400a86bc80371a8448481ab034e09b41d783ad074e288449989c90b7a573c46587e72981005605280c317f224ca006c015121200340d5801f034e006c00e816b02a605dc51083d910222334ae78fd70d421c4413891b7018e27240919865141e171c28f91c1143615f450a43d98b7a06ac0d39617298202948f189c882ef06a424e86630f1a62020a9c78b0cc6054a00ec6e31212188c30e81a9003a12744138662803b005448486230c2a06ac0d3897f1265005648481ab034e005419e83d9003a1b8c4aa83ad317209b435080a50186259c3cb88c910c61a8419e834f0d3e23944b885b92cc5007600a833d07ae05ac0a9801d0c4e259a00ec3d70696086200ac3d7130a05ac0a98985002a0dcc1da98b90d42100c4b34015930a05ac1eb81ab034e00744b385bd002a1a84ae788cb0fce585c052826d074e530410c4015835606a4148816b07ae057c0068015003e069c13891b7014a048c0bb82192c2e171c40888cd1fae1c4499187d923821ee43db818b1406050c3bb835b055e60fa00ec6230c2a069cbfe801c930b188c30a81ab034e1b8c4aa897f875a62e4136897b81861af24b2d6e5107d24de1e9838691ef0abc47b4931871e2a4a3cbc00d002a007c0d681a700361e5cb6187110b5e16e418286cb149d249636990c2902f00c440b92b0900716ec0ba47f39e5607fc10a8f368dc70cec0a9833b0dc623e44f083d1055623ba371c2c106761b8c61189e08dc70cec0a946bb8e5e207a331c3c512c915ee1608bf6848f0e54b094153801a006c0a982470d76031a0a9c1ab034e054c12383af04d9054e0d581a7074a09b40a9433b8f1624da199c4ff1f510c4e36884f731950bde2d891b085eb170c970421984322722157c21912aa29b415788390afa29fa157ca6d079a08644aa83d7035206b43aa83e7124a0ccc19d83b3067a04bc157883f10121472157c5b1071e069c1ee836b23f2200c085857d2332059c10a897a843305dc0af8955126227744f182190afa29b44ed421987ae271c10c83b70b620e3c4749817080605d4388883f0d42029440491ad020e0abc4e985c72fd6103c45889cf0af6276a157c38f21be605a0bbc955071e05dc0cd85b1055e29a44f1857514f21fccc2f42af83360abc4eb8313235a15d440489db107e298453689c6855f066cc3285b1141a0edc4f8857d14da29720bbc15f12aa0f5c54289dd14c622acc32415f855e0bd41eb815f13ca0dcc1d382f707ae1f2c0bb42f787ae0a5c0bb42f58cc61d041578955130a064c1eb815f06aa0cf4006801f130e049417a871105ee1dccb7089890dc62632331c955032625fc15789550cc62612371c5e30dc5198e1eb815f06aa0cf41c7800d003e261c09282f50e220bdc3b988e91da20ed48fa42f587ae057c0d681a706160dcc33183d702be0d8417a498787ae057c2de838f0b7e1cd48e088b1020e20fc4598a7d302e27f23f9c3bb076e2a3c3f989fa8c071c44301498587ae057c1b0898492ff0abc4aa83d702be0d843a9876912fe0bd44c2c2bd13090bd617a82bd130d0bd619e83bb1312074c42983a705ea20fcc8788c3110a26624bfc19312a9198e3e582968c4f0e9c4bf42af855e0f5431383d702be1e3430a861d035a198c123497d86a625f2157c3d702be0abc19e89e5074e0dcc0bbc1a9035605dcc40829092ff06b40d38975860a334c181496785822462157c3d702be255430e800d0c4e006c157876306aa27941d3819312ce26b44e680ab123d259e1eb815f13ca0e9c4aa81a712ce26a40d3895507ae057c4b389e5074e003400d89cd015624624b3c3bb071e16f44bf42af92aa064c1eb815f12ea0d8400f801512ce050c4aa82af074e26444fd8a79151e1d14bb8499187ae057c4c4899114fd26261dd8988932327f44c38131131a524403e891e931b06b40d38107021a0c2c39a8a6e855f0f5c0af896712aa0abc4c683bb071e0f7441e91bf2952264415a88f6931b26b415a891e93130e3c0d681a70b7a23a4b5488b2855f0f5c0af897506c2267c157897a92eb007c00a83d702be259c0a189e506e625d24bfc8e929c222ca4bac5e70315259e0d4835514060cda4b1c3a704e925762d7885a92b716bc8d849558582237a498c931033627724a8c9b91f3a252e12e825b1f2924fe52d836b30e5249e1629872924b06a40d683cf307524260a9824691e716bcb8e48e9af2a0f72429c38f2f1e5e223f9c3cd035206b409f939a8ddb178c2fc4603820e643a204c5db0f6505be055816e87cf1e341ea91f487bf219442d4313948a289c4eb42d98ba23a82123c24705820adc474424797ce23e210cc9f5138e0d2c4f341b18736439a0bbc17713120adc4da417785420aac4c94153878e054c1bc83e7048e0d8c0bb86cb02a61e2c31186150eee1afc10c81b112fe067c472424782a60de41f042198352069c42987f31cb106c60d481a71c824ad4715825b12b505de0a983791dc9054e0d581ad02a60e941c341538352069c0bb81530432) (q (ReplayFast.packedGroup 6 0x25c05a44e780ba069685b81a50cea038a24dd0a50cee125202ecffd00ba4294b008f25115e01dc0a2902880bb01747ea8ffd09ce42c4a198f9f005e126c9e0815b1e49126e24d907d28663e7c04b80e108e2191424884b7000a02d43fc881b09a643049ce81fd045606d4836449ba8663e7c23886450cd2015c83695e110920014248825d104607f424d44e780ba14da24dd39d092b134c8604457a14a134485840658dde001202ec05d20da0194188cf2503bf056c7fe4065809a08dc23a96ea80bb3ff402b907d00ba42c4238815b1e4a08c402096ea80bb3ff402b907d02b63c94118960124fe2374852405780ca429402b8f2500ba426cb0090b708d6015c7928065214a017484d960103bd0b6e31180e280bb017416d90b080bb01747ea80571e4a019485286f521825184237855685b701747ea80571e4a019485293cd03bf188c85b80e38de6430202ec0571e4a0194852806d00ba42c437e938d216d017602b8f2500ba3e7c032862d2149017602e863f00ae3c9403290a503fe0964a4080e1012e204c40b86e7092e4cf485886232181015e0ef909b08b60b6c85b81df213618fc015805700ca42940ff82191f3e038c7ea93cd216203cc47c84572baa4304248849504aa4d8c00240e381c60c4216dc1df2136019485286f909361bcc00282792b9a43020efc05700ca42940ff81df216e0b6c99e932b21823f54a30849388ca11ae37e90b085b700ac41086e724ce22dca2587a308823e7c8eb800483bf00ac02b8065214a07fc23382db08d63f5413d87290fde1fb493386e70f46077c002860523ae4b0c7cf446b80ca42949e69461216223e486042db80ca429416d8fd5279a118485842db80ca4294233866f00f607fc0d781d501c61184858943305b63e7c11d8259266209c4557431184f607fc31f83110f4657c4002825508d6126c24990b68937015c0ff845d098e1b9c45b4493a6c6430422d87a888d7124425e845721610c4640d87f108b61ca216dc065214a11ac337864524ca001c3bb850b086e5514212406585b601942278f2480cb0b6c03284452135019616d8065089642c2032c49305b61104334806503fe5694a1980051f3e06d440986e7267a077c86082790dca142c3e5961c85b7124c334806503fe06bc24d8f2505b642c423b831121365694a19800504e23e7c4a581b5159e204c37382ad03bd0c46249849b1e4a0b6c8588477085207fc18884e7211a08e4048449b892619a4032802b0e2e42c424d8f9f043203ac3a186390f5209e400293f721811c5e01584930cd201940ff84cf01e6430438b866b0fde1fb493386e70f46077c002827926b9126e015849303fe50cc84d863f09361fb440988470e521e8c958940b1faa001412a849111ed126e33480650dce4cf40ef93c7218209e47ea86e501325034037934a8927019485b8633117a124c79282191089124e85b88bd0de607fc7238e4905b642c442a944b1026206c37c86e7256e49a4002932b0e4256942ee909b2b8657fc24d8493134e1444a2d48bd889a42da42ad0b7089a21167cf866900ca07fc42a8f25116e1b9c45e84c71faa09e404c80dd00de211481448b7805618cc3f6881328c6020a42ac63303fe4f842acc6e726e24cac7ea42db85b6155e37e90b685b707fc2688fd500ce155c7cf803b26e2204c423943b213611d48eb9413000a08e431c87a304b6423401a81b31ffa0b6c42190c48aaf133c86086fd216e19ac0ff86fb000a432434b877125aa4314409942c89cf139c04a8ffc89cf19a4032832d104221549bb94150e410c4685281ff062208e41a2c56f0dd23092188d0290c7e07fc0ea8e471c92423419b88b70622208498b8b052456499c2ab85592bfe502c1a2947909ce28ca47cc0f30f531c5c96487a891ef4bf43619589019523be9da902891cf056c0a78ffd0f2240a2472c5132b25237e1d898cc85f70bec8d148bb8016001c0a148ab807e4e4a202c3eb0466101242cc5b90d4e245c3cd484db286606a413c5e90ea61f141e987be85a30f2c1c082d1066110f61aa843c8fd70f14473462d88da18b20b8c5b702e11f862278a4c8f93015c426411186860442376c5bf0dd91ea602b87a88f73172450c4797807a508a3afc5eb0ebd1d3e4f0874e8ecf0e84c03474983265e2231dc5bf0c751b8e1aa8e6a8d9708b442c44fd8c7e13f20cbc38f032d1a8e16f876682ef0df40bb469f800644b2331c7cb0e91068e32381a28c4f1accb30462388da43d230ec0031ca118560018db68af75dbcb5d431f87960c7a2bbc5e10fd5147e1ca91d2890f5a2cba0443d879615da1f3c1d528210f66c3c986886770ea435142f380065dd2157c5dd2dd10a5e1aa843c843300c4a3741ad8bda62220d5c00305e5066e1d7929882ef0e14243415fa4261cb494f84c10a7904b63e4812d1251054e3e294ae803f0f243e68296803716bc56185af318e16c45ad91b305722fc200ac7c70fc100363718015001a2424600801f003605dc495819111dd006e00d83e71175007e1d083a718021b2c455401b925626d40cd815f13750056484801504f20aac00f4015874262e435081ad0676300410c801b2b9e23048df82ad2986247a006c909001a005437186230c2a0e84c5c81ab034e09b44bd8152835b06ac0d6878d07920e1a0a9c15313820866156891882a7) (ReplayFast.packedGroup 6 0x5d8a029c0651e4a014c02cc02f044642da029c08f11461fc444e86e700a64294013909b00ca3c94016802f216e1ca47ea946123d6430433e878520f9014e013909b00ca3c94016802f216e0164830889f114648ac3f895e7010612449578052811f009c84d802f216e18c498c8685214a00bc85b865d011d0196071802f216e02d4852865b00ca41f4013909b029a08a4116906d211a02548308ffd113e227419692b711dd0536071802f216e02d4852865b004e426c1a2840d258e3ff2071c02f216e038c095c21720d9038e0fe80b500ca41f401790b7004e00fc110908d07d6451c36586e90a8615c42b78d82816b023c032c02f216e082c013909b005e42dc0328fd50c624cac373889d217901960328005005e42dc013909b00ae41b404690b1007e5bac1198507211a124425e8f9f0066579c915889f1ef90236017855680cb00bc05a40538a0e42c2017c02f20fa08940298f2500ca5064852803f011a00bc83e80272136038ca0d83eb1ffa43149eb8847256e1c84a1186e881c7014c792806528324234071856f02ba1e5c7fe40e3a11a038c0ae8ffc81c7423401780531e4a51f40d183a71c96054481495fd050a505a046c0531e4a009c84d8441088a4e84852406580a63c94017820f20f9014e0b2812a806f01bc029402f804e426c01782311e4a116c01b8ffd004e426c017822b20da18fc1188f25005a08bc84681fd03520194852805904323e7c0a687ef2456499ca05808d2be2038c248800504aa42c49b188dc829b009c84d802d0e52053422b40e3804e426c017822b20da18fc1188f2500ca429402c82191f3e00b4117908d03fa0234af8800504aa12f49b188f703ed0196013909b005e08c4792802d045e4234115906d03fa01943f7926727c6038a032c0371ffa009c84d802f04623c94016822f211a08ac83681fd03521ca40a68fd520524f343c890b10dee3e7a01bc02f04623c941178159211900be01b8f25005e3ff40ac8145211a21fc8144037804e426c0178ffd006e19c434f906d04223e7c0328fd5044e3f547cf90b1004e426c24b82592b3a1fdc4258453266d089e23b9331000a089c85286230dde4302113c0272136111491a406580d619c493f90c1044e42c423b933100c9089e267832e842301ac10884772bad08468588211044d0cbe9c690a4844f40a401781471ff9084601d802721361a7c836806b005e3ff443f908d28ee429422180272136084c04a412b825642320fbc4951fa900be017812b8eee4322071d0c50ee24322017c02f08763c92017c79700d607dc338973d07961a7c836803d211a06a4013909b066a0b3c011802f088211dc23790b1214a13447ea80991f3e084c37b402f807a4e5a013c0270096038c792802f216e11d4095939720f904ae0958027005e42dc0718f2508ea084420686e90ade40a402b906d2836423410383e6842300bc85b80e31e4a083e11b8224805f038c0178f24834b4c64852412b81c63c94b0081a481c7009c07190b7025641b4a0d843a8257083c07190b702ca423443f832e81c7009c0718441025641f420290a50cb6089ca0090c5042241b410e88c502ca053c44e908d20524adc03a83251219089e23580e3004e053c2739028842304ac113907c8257038c108840f09361fb437384c704f210ec013804b00ae41b417c91c723664cac095980327863f52108c49b0fe2228c10880e30882009ca0090c50c5e42f224dc49b0449139e07c804b081e12e425a93ce8937038c22087c91f3e009c21d82f92c1e00a2249d5dd0051115e81487911fa9089e0138653044e10ee0b2908c844f089c4b444058926038a112c05720d9038e071833d0d02009c421877e81c7038c0138843218a18bc846822520da069c0ef8233044e3c9483e8463217a0c4644e88a30dce1fc499587c91faa239c7cf4225a11a015c83e8225045a3c940138311065f053c81443118352012c07c8075064a050c01185eb062214d492885688623012c87486c7254d089602b907d044a3c94013804b029e40a4914944f00ea0c943069273084a17ac29a9172844b009c365820f80ae41f2071c02703fa038c84681df20da08741028f250d9641f20efc65312d1038e0fe82250436083c792906d115641f2047d25120f901761f5908c804f0c4402e90b7004e11cc235405381ba0614c6240278622014c83686531ffa51044248027080a0574846402780a641b4a20805d004e3f541888067009a14cc3bf8233011d014e0138fd500ba014c05a80051e4a015c83e90b701c64294228805928d21bcc7cf90c101321c62071c05720fa42dc071867d051a4d72029d0b7005f00a4ad2846a804f00bc0138f2508d211cc22b4027805e1104013906d00ae41f402e90b7042e3ff401a80530e5251a40ef87ef1f3e0014933864b09825a34454958d04aa431419780e283bf017405ac6f9216d00be013906d00ba42dc0178f2500a61be400291d71f3e51a405a86f308a2001c86090f3214900be02080b5005e3e7a05ac2170c66038404b8259102e1be424892ad000900be8eb80298df20012013cffd0ca6009c01780291f3e3c9427390a509a242c4239843a804f194c02681df1e4a02d4114806b004e126c7f840b583be3c94329805d216e41f499588210fea139c85284d1216211ccad28849087600142488f9f01c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188e2e283ad249213ee216817e85eb0e442dc86a4832f188c0cb82f5261a254a0cbc623032e13ea38cc4172b05065e17a84a10c46065c9878a5489f70bd448d419789f6065a38bc2c92e551c161dd86cba9e621b436546238c7e188a352c3ef07e613ec34fc6a72a0918fe16084a089a3103c26887112c9e64c43508c332545188e98688e102d24a4449085e7094218e42f0863e89431a7c4a284a112361a941f783f30e0a1384280862312091c16979869e8def1394a5f46a58d3e128435246d5914a1ab4253c8c910c6129a352c33511c11a7e25088fa8bcb1c443cd86a12c9d1286250869f25e6556451186d5126a179431c86a514151b56250930c8d3f1284979869f0942288c51486d5261a24d236ac5e10f0e05a42de84e710d61b2e2f083f107e61b3cc1e46a587de0fcc27d86228bff179c2e285fe8d3f0bd4250c4e10a021a7c352894507e20fcc5148a0b0f12178436784d510d61f9446b84a10b7624d43a783b529e5128643083ef07e6139c2508169014a484c49a46a587de0fc41f986a5144628a43658a0a8d4b0fd41f883f30d4a295452c83350f0e1784367893d09aa05a42de945a8d4b0fbc1f883f32c6e1a9406885bb015a128442f88672462204426b85e115220644b7846cb8b721a9c36785e1093e4c2426a46a5866a1b2c36789568d3f1404270869f0d4a12a436487cf0a0213841f883f30daa295419a96370f0e24f406881690b7a1364435880909ce17745259545148e0644b1346d589521b2427083ef07e20fcc36a85bb015a128442f923109b20344b1b46d589521b2427086cb87de0fc41f983352c6e254c06885b90d4e1364984849e8d4b1a7c1f783f107e6288c50585b90d4e127c42f923127d2034426b85dd14fa285a34fc5e507de0fc41f985c30f8e53c450597b507aa033c0cd89350d9226542dd86ab093e217c91891f109b1065e1f783f3032e16ec70e46858d9e13cca5f464987e20fcc47d86490cfb5fec33dc6cf299919a627d84a08ca70fd41f887450ab918fe1fa83f30c7d19462e08a368c93139427989048c7f24142dc86a72a1918e62e0924a8c5f24f4be489428c5316f42dc893c8c4b1a9cae746238d4e0422302c7112f9515ce3c383f507e621f4a8688d90dde1eca2adc87d145515662f594e88aaf0e7c966453b9b42369c5ed98651a5514de61786ab17d914ce255931524ed14be04a858d24e9149e2dc80cc89cf0fcc1fa87da89a70e74af144d18b8e5b847eb810711965d2c9c0414d8722597cb8e40e381c60532267c04330f60492263c5e70532062a24dc3c3261655740f283810e8261c414844998b5a033224bc3b12c5904b61e483a50b9a04b224ac35f2ebe049a249c5530a9e40e223ac9611a2111ae40f87d888af008c0918129016e59ea22ac0493055110e3e58234887b40e42a7903e85bf0b7c085810f176d0b7e5c5810d1a19015e16f805688771c04a014057ae4606da006c00d00ad00be006802e825b0034096442d801a1e42206c00d0e091016006875c87fb003448343e7801a20a200ac00d00290d1600683fc867700344c7431d801a0c7219cc00d11d90cd600688d086670034312400f801a003a197c00d0da90cb600686a4862300349fa42f3801a0cea16ec00d0cf50b6e0068650858f00343244299801a18a214bc00d08790a2e0068572851300342ad427f801a14ea13ec00d0a5d09860068526845f003414b422b801a0a62113c00d0859089600683388433003416e4211801a0b1a107c00d04fd081e006827c8403003410041e1801a0782011c00d00450186030935283f3164c0c541f7842a3d020e8c2091e6906a610382131e51069e3a9966e834b43f40d2912704063dca0d2c21d040a3cf20d1c72d2f9505368d28f9882574fa43ec40e3a30a469424c40b58bb6023204ac3c10665023e1e085af0665023627f8f84810713c48594079874e4fca032c3d100390176289933b323e15aa02cc0a70eee3c9c104907e80af172c13e91c080a74e2cc484033838a1982017c0db01b2008c314889a8053090c01f823c804f00bc85b8027213600a422e8f2508aa42c422382db214900b6c6a953a805300bc85b86f3218200a401780270066014c23e805720fa19dc03c924121363c940168059216e1a5cae695fb051a0a2c2f48fd50f7e1ca43f7922b26aa579c8628491274d015e013909b00b200bc85b8631217a00cc792802f216e015c83681a7062100ce02c8053005e42dc013909b00ca41f402b906d011a42c423690a5006623147be805d218900ce029808d216211b4852802f216e019483e865d00b2009c84d889d010615640198f9e80cb014c01790b700ca196c852846d08d5019602c8027213600bc85b863100ca1bcc37e90c12162188c0d28083804e426c01790b70c62227c91593b70a42227495b805900a611b4852854d1fca4ed48628ffd20520cb407c881d20d90196013909b005e42dc0198f9f007241b4114849280b30164792802f216e04ac0328005011e41f40358083218207f401790b71c96193401f947b03a23fc4b028261044219f484690a505e60c8c269967905123f52047c02f041642da041c1fd005e42dc72582230416085c1108f2520fa41b4846803f2c0a07e2032c1fd005e42dc013909b0446082c792907d00ca3e7c91a86ef1faa49fc860406580d6) (q (ReplayFast.packedGroup 6 0x156206fc10903aa25342e580df2446287206fc10903aa253408e811701be0eec1dc8a8b067626f206fc10903aa19ec52880df137a0424154891487df1a441b240df821207544a6811d022e0fbc1f8826107a25f94103867d14ea15fc51c840f0e322a2c9a3967f122a01dc7a78fdd01be3ed238cc1d50212253408e811704c20f44bf2867d14ea047c4ef865313ee0a640c3467d8bd608440c7467b821207544a684d7150e172c33d86ad101e269233dc1d50212135c54385b9021207544a6811f13be135c5438915033a259430d44d7821207544a683b12ebe054c50e8a8b077619ec08481d5097f5d7c50e872d103e0adc4d241d583aa15f44a384bf09ae255c00f8753126a0684317d66f0d920d06277834089af075426b88e0897f07542c189430afa251c2898587127216b42d784be89af07542be89470bd60fcc2789275125a0f443178889246247c426b462f833e07542c189430afa251c28985871272257424c84bf92a61cb431741d583aa12fc3fc8719108a226c33e48458b0615f452f467d8cfa160c50844e789ce20d627798ea8ff312fc3fc858314e11fe60ea84bf032e1c62398c0b9017e008a38cc58314d512fe0ea84bf0e322a443c685cb0b0e15f451e8a7b108e144c4ff87530bd206842d384ef062e59bc24586c90e62295238cc3b102a65d7c396929f14521a842c3857d0342290454097cb14b217643fb44bf83aa12fc38c47f787de0fcc2d684f710f112febaf84bf0342067c47d44bf8afa0ec494f872d2ebe1e2c2e588a30a2614f43fb85eb097d1fde33e8a0b09c61b3c398c5ad06811c6638c857d14f51c663818587147913e64579556862f172c09e8211040e1c620eac1d509f20c5c2b9c5830afa29c400f8a5e862f13e42c18a110d3e0c5a27cc7930ae6161c2be87f909f115ce3c985870afa13e42f683d506720eb42b98a17056e26822b9c5ed0e061d4c2898531835a15a227cca410e062a021b7c3910b5e3ee44794341908a46c219fc3ef07ea1c54a8d886f0a610c5e52391b30fed07560ea857d062e067c48743178bb616bc3c383f507e60c5c50b890f06820cfc91283ef1c6612e41b74341921e176c2d7878707ea0fcc525852711120d0443d431787ae176c3d685af0f260c5c08487d91c990dbe2788e3a86830fbc71983f11c6e161c2c18a3514be11942078e3b09f2292a19fc87b111225720a6c33f02990c5e1dd857283ab161c398858303aa067c48541d58b0655ec4f983bf0bd6161c51785db0b5e1e1c1f783f507e20fcc1a08a11078e062c097895b111221ec0ea8e371c6605942348db283ab0fbc1fa83f107e620c443d836f1c6e38bc719831708d20d8c0ea805912ed0d061df85db0b5e0e441a38a611b225654420886506811cc63c98731077e55ec38189ec8e6320d428985cb0bb616bc3c9878707ea0fcc398883d107e46fc43d88c30f620da43cc87410e22150408e85130bd6618c455958f04211cc6b28870313a222a450247038bd6594428985cb115e47040bf853f02fa1cc41b98379082e1c0c0c5809d042122be2f58513022e0474455958f0422008c2198558915717ac28985cb031206343ac821106fe4eca454c1a10c35228e33e8a168e0b1c1448a467b8cf6294244ec21130c5226e2f58a77078e484caab8873885a062a433c5d10a261cec08f854090ab563c3f84853ad9e4892425c7cd2d5d211e53d801f14451a7e27b869e908b222491883f107e6176426a48358bd61e8a414c51b026e04549d248238f16144c3969837253d208636c94c310da137a26bc3f107e6176426b44a787de0fcc25396c28dab0fbc1f986d4903b0f4413081868cfb13bc33e47f98bda1e8a3fbc2b713351fd62f6812c8fe3081c9bf47ef8fb203ea329c5df077e1d14098865306860b1441a47d5856a26923d1c3a3078e0ce23aec3b10ba21b7416c804b2802109c32588de8c530a64afe4197a696484caab842d27d1042631485210212065c3d1875d14691e8e2bc86288d970fd41f987890bbe21ea314c6290212065c39f875d145d18a608487a3142e065c2bf8a048ab75adc2de93ee82131b2c2f181090b8a17ec0cb850686db178443d41098f460db40848a7d145104262f186cb06da007c52c895702120ed45484109832e0424520436d8bc61b2c1b643b58b861f542fe436d8ab60db41da455b8b5218a42fe436d82d20db433d893c876b1b3c2f0878907e20fcc273855b10d60ed48f884de8c531e8c31487d5126a16ec50546298c52254c2dd8a548d97178c3d187ef11f655ec4f48a7d14520efc36547ef8b8255420d6d3e928c206b2301c8c310125adc3018fd68fdb21cc26f47db8e76207a3e4c0010b4d1ea63e881028f470b040cb88ff09d62fcc490867d8bc20fc41f9867c887310dc21c860d000e108a3c8c4230c751e1603b925a8ebb16142bf8a5e8e8719e48f54729875a492405b817f017a0ff2390c421083e1a96003917e8be301042f8469f87de0fcc34f467b87e20fcc27285e10cf653ca324c7cb019d156e3c483f507e617842ad41098d4e0fbc1f984f5021118feaa4970b118112860c98852832f065c28084e109420f5c1f783f30c7e241432489210d4a246c34fc3910b721a7a352c3d507de0fc41f985c30f8e066c067874f11d61b2447080b10d56128c42f92312cae1362324c5e10c91) (ReplayFast.packedGroup 6 0xfd456a830d0bae46c42778afb1116134c40488c30d425adcb0b8fd7020e0294388963f157e1f3415e8b18861b2a9c5a0839d063e17bc5a187d921ce2cbc1868ae9094e094c57d431f954e0f8c25f8b4102062cbc18f8b43019e066cb0e85c9166e58cc445880930362bec39c84cd0ab719cc9ae961a863f0f8c25f8b4102062cbc1d7878b318258cc44491bf2c762ba412492310d9e137ca9e89a716322c2c068831f0ecd12fe1f198c1154e12fc5a180cf0ab62ba412491b109de222c26988090d42585c05285d715f60e9cb6684cc8baf2a9cc6091b11116230c7eb87111012585c05296b7020e13bc26986a1073a439c59785ef30ca591459b455b8ab60aac58c455b87c612fcbff8b42897f2a9c1ce84bf21ce2cba25fd8c1061a2ba425f84df1631139e26986ef3195137e27786cf319512fea7583e2861b2a9c1ce830c87c70f8c58c83f1856e2b521f1cad507e62d041f883e30fea2d0a1f1c3f316820e94c6083c709de1b3c15991d907c62afc1ab8b0a87e32b541f88aa6894f2a9cc328b3731821474404888b0be6138426898e4861b630455383c129861b64469928b1012230c27084e91fae2c948ff830c880b46cc59743f596820fce354839b09de578a1f8cb2f019641921a0c249125d0cbe8399632861b134459b42f78a0213420eac2ab15d1054e33c830c8213101444e40df897e129c06f81090b6205a41fa83f302a617640ea82f715221e1c43d88892c62156c52c42f783aa1cb40848153097e17642738a2909be296415b881f135d07560a984bf03aa29c20a9c0df02a61d4cb3786c905ed054e0a9884502110bde25381090b620d020a9c5d707e2054c2738a230582246a0a9c2f709ce129c3e28153305e0cbc44c838913de282c0df89d487e3129c06f810907e20fcc27193e901a221a22ebc4a701be04242d8816907ea0fcc3c3839d0c5e1c14365869f0bae21ec40388891182585cb9485f28d3f139c084869f142d1c1608485d90ab7037c1ce8787094e04242d8816907ea0fcc43d855b100e222446081072c2e17cc7eb879b014a138438886a12a111b2e3c384a701be04242d8816907ea0fcc52585d710f622242f984ff120918be25380df021216c43a9862e85ef210443284a701be0bdc08445738bb2439a273c5730d96037c08485b102d21e1c2ec84a709cd15cebaf85728d970f5c25f8109152215f44234573897e15cc08446538c9e107a26fc4bf094e04243fb86ab0d4226bc1d7929e89af1cd4be544bf8212037c2d884a707ea0fccac29940894f037c0ca810886db1cd46e7430da48210fc039934685eb1d5c3a681e083ab160c084c10903aa2a2c17a8a650bc2135a17ac10906da28740ea8a8b094e2a1c06f85bd05ea29442e38193071e05a4186883d107e1b2c4588a74861b04240ea8a8b01be0db450e84a7150e20e44ef873503260e3c1dd8a6107ba137c4fb833d069e26941648981053a0c344de9635005e521c1278298894f042417a84bf14a10bd6084836d143a037c0c9838f03aa2a2c1dd85bb141a277c17a8a870f16129c1ee82b705560d1c4d289bd116a27da253c10906da07545458a1d01be16ec17a8a8703260e3c0b4883d107e1b2c4048a7502e6041c3dc42f582120754545836d143a0eec06f85bb141a277c35384a7014a0bd226fc10903aa2a2c06f836d143a20e44ef8193071e0eec53083dd13ee0cf41a782c913021cd4a7644d782120db450e80df03260e3c0ea8a8b0f1205a41fa83f30b6e4fbcbc3436d82120db453284df0212075454585e10f12037c0b483f507e616f426b887d11822364a9e888513ee26942aec3a129ad156e06f816907ea0fcc2ad44dfaebe2a1a1b6c10903aa2a2c3c480df02d20fd41f985b7122a06448f289df30360db440344d782120754545878901be05a41fa83f306d9075608484d714ea0754543934b025e17b41ea818d01a21f142ee83f507e20fccb0e80cf0e821b243f6855c89af04240ea8a87067f1f1453342f582120adc15582bd134a26f490c898083ab042448a810903aa0b0450e41d58212007c53a87cd019e5874364874101be16f43c3816907ea0fc41f985dd110207543f2812f2dae137a0eac0df0b7a1e1c0b483f507e20fcc43840df8212075406f86531439037e0ea8109129a0bd49098a8701be29941e393792446164c0c6818b01f215e453a801f1516041c2da810903aa253419f89df02361c6217ac10903aa037c53282f50e0a287426b87d5878e17ac4398a768e0b04240ea8653929a194c54381970e0a2a2a329c1d502121f5448a42f58212075406f8a65129a555c54385b505ea29442e7963d13be043c19f42f583aa04244a69557150e029406f8a6505ea269448a8653143a1f5608481d501be29940ce91e513be1b561a5893e8ca704240ea894d016e02f419684d78af229d217ac5b50da9037e08481d5122a04240ea894d0b96037c9de8a1d0212075426b8a870ca60bd4528465381be0754084894d2d561f520bcc5df1b21037e0ea8109129a0fc406f81790ca64fa4545417982f210b4113807300ce1fe40a5814f1e351fe681181611e0d194e08481d5129a037c0bc811f13be047408b84d7150e19ec53a865313ee1c64aba873108ae2454528966513491c662f0810907e20fcc0688261104226f233dc179023a22ac216822700e6))) (q (ReplayFast.packedGroup 6 0x44dc1378045070e06bc1619199069a0d0c61f8d4f005e521a0f9c08f02ea0ab467540f78a2a21b4a61408f83e6023c07b884b02ea067c2f685af2f3a1f347a692a1019e1d4436d828b09e2044c11382e504a60afc5ab85d9181e462c26986a10ca9089e3e684f1078e1764702819f0b5e02342f98b6d143e318a07bc175011e07cc16a84f10746067c3f580f72fce46cc2848eeb066e036c1134337866e3c7207bc08f02ea07cc16a819f07ea13c404787eb074605d40cf81f30b5e0f1cb57871329ae1dcc1af87772ec203dc1b643f58c5e328a07bc19f0bb61ffc07b436d8a121b0c85482772156085c29b40f7874648942e7888f014a02e40bf80f70f46081c972859b01b62074ba2992909723baa07bc12901f24e5406880f7066f01f420042d589fe0b541d0819f066e067c900888b0bc90cde1298249074216bc1e38bd71722176c36791b1072e439caf191d911122f0c3508ba1237e47cc89b835923f602ec06083870e820a6416783f5066d0b562eb819f0b5e0f1c5b68ca309fe462c2ed85e50b06323c269888b192e1a8440488c30a3a585cb5b8fd718c602940838711073e0d7c1b697eb060e31bc20e8381059647643648958811f07cc16a808e81ab05d40cf85d909e20a7c06a895d1112462c36984d324621a8426d848309990b564258175033e1f3406785ed1e9a1d44bce92a10f1a0c64339964323160b5232acc2f180a61941628343186e4664163841b035e195216ac3c72bb64d7434e869b099a0e84131d6c704c6501c16a4673855a2dfa266c175033e323c4ae888b1012585cb1380a5248a325a047c1f302ea133433987052366023c1568cee811f067c2ed808f195a337438cc39721cd1c1627f819f0b5e1c145eb8d27143e1792382c5db0be6222c40486cd16fe1474656467382ea067c2d7852f0c5f1764046452f89fe14ba2ebc19f011a176cb218bd6899b13c41af83c70e260d7c1cf819f099a175c2f2888b1012230ca739617298a573a2f2c19f12b9175e0cf85af2c8614be65186cd18a513360cf85af16fe02545eb41f3899a07cc2f687cd1e9a4a84067875102a61b6c14581130b0e366c6c282c7082a1e9c23e85432cfe151a18cc7cd296907ce26687cd2d5e33b4bce8d510bda3d343a0817517aa07cc692851d06860b1440388310632310415c82e5194107cebce90f91aa233b40ba835f03e60b94620807d2e9259fcbf9808927724d1a0f9c1f302e913360ba819f1b4a129c67684cd0fd60afc62044cd89fe36942ed819f17aa16c42f9888b101214741298d24894f13c429744058bca1e621fac1ef004507ce676829f19410756aa781f300ea4e520cdc5c5290a05fc02183f082eb075458c819b02ea064c55385c50c5e075426643f1879a131c04c931083ab075456a819b0fae024c1b1840483ab066c1e383a12995066e59f819b03a906eeaab842d2425066e0cd83c903762a9c1d194d886bb0f248d441bb82ea065459f419b967e05d40cd81a11631066e0dd8ae9167e0d7456a819b0fd610121aecb432a722d040cd91b3165e16b41e2871323662cbc1d1835f29ae2bec58586a7072e6104a9e419b83362a9a0ddcb3f037607560ea8b1884b31b6427194c883ab06840ba41bb968609e459f819b154e1b4447a88d311ae230c4538259168216bc3848ad523662cbc35384f72a921e5415386ff072e1c4455f868115f60d740dd81d525ee1dfa12ccb3f0336267455341d587860d5c389419b832a05d200ac3af002905d612c8b1903aa0fc40ba85c3033505d60ea825916320fc45a083f5154e129c0ba8ad4894f096426643f583aa175c1f841d583aa17845a1430d874e06ec164897484b3075412c8945061909665a083f1066a2a9c1fa8b430f9e12a42538ad50d5209645fc44a7894e0fc21fac5e103a90fc60ea830d8bb22cfa0cdc7c703360fc20eac30d167e0fd44a28b190ce62a9c3a783d103a919ce1868b3f07ea251458c83f1061a2cfc1fa894516320aac57483d10492007416183af1eba541c3e894af15f61c4459b834b2435175e19a8b1926964fa431183f087eb0c3459f83f5154e0cd458c85c50bae18be56a83ad249205fc05e80b707fa07522ebc30d167e0fd4553833509990fd65a0830d167e0fd458c82b715aa175c5a1817585562ba412483d50b7a179c33187cb16161efc3e083b7068e1d2c506840302ea0a2c57d86a1014a071c4b145d7856e2b541dd94f3057a234cc2d8abf15f606ec8fc43f5861a2cfc1fa84a7a31e129c57484bf8fae53aa253cb430d9e09e437287d721850fd61868b3f16822b543548bf907ea2d0c3e784a904b342fcbcf825920dd0fd644288c1237e58ec8fd953d15d21d042538b0a861b12fc1fa830d0bae2b54339862e8d9709247b894870d921a7e06889a68ce72c642f787ad09be16ac2d68b37165e040c87b881e86570cac1f1c0ff07c518be0cb8b428baf12fc266c2b7163112fe186899d07e9129e8de840585662afa1fac30d16820fd458c839107e6439c2028ad487eb0fd45a185ed168216bc3c3830d0bde1e8c59b83f3236213bc56a8889111646cc43088c3165e142424286a71c76127c84192b887eb2d041f98ad50b5e0c348d98b2f2c620c7e44491bf109e439a186c31f061a1f14186831f31822d0c26f87d316310f8e03a8142861b0c7cc608aa71682) (q (ReplayFast.packedGroup 6 0xb3c00e4767875a165428d880f02fe02f4094470f80da1c3a134d1b3019e17bc27f87670e3a17ac2e895572426562405b83c90422062c0c486e501ba1fe4039807128a21cbc38f98c30d6e1ac413481e131ae1d5c3bb867e8ecf1f64b41472b86fa5dbc0f643c98bd60f440c6818b026e0982067c5eb2af6033c1d691b307920f44124818d031603640dd8211017a5db40bd880f0092166413a8387291651b21e4c0cf079217ac1e3818b026e29dc3b3872b0e2509661e082588f8317ac1e3818b026e29dc3b3c3c72ede0eb406e96cf0012115c9bc472b8bd60f1c0c581372ede5db40f696cf24464de42cc93748793067c06781a107911c761d685cb101e12fe33d817e87930eb42f583c9163e0f5419c98ae879312fc0688ae12af62c0c1de91b30f5a0f2225fd57b160617ac0c68189097e0df458b870704225624bb68b1d0bae2bca383c0b70146165c40745d78686249a2adc0d107910bce05b82f2897f58a445543c995c22c7c12c8b14819f17ac2f780cf07a206348ad80d121c20cf400f86f104a6067cabd85eb032a2a745568aab153617641df91c5058a10a4c398a070a262a92067c0cf25f261da0fbc2a715c105c60fb90d4819f067c0ca8a99054e2a52066c22b05da0f1c1fd80cf2ebe05d42f787ff0206175c3f683c9019a1d9c12984950a12405c15f8406819b17bc2eb87c1097e20843fb80cd0d9a222c672880902e10f260ba87ed0e39033e3ff965305da0f243ff822b074a1e2c38285ed2c3a033c950872b0ab61a7413144bf8e0e175c3e084bf015a20866c986cd19b91ffe11587d305d91fe6009800702511fde2c18d9c8fdb08ac4ce82ec8f7f1b3ca5f42ed85da284c115479587a21d3a3a5c3e3051d1cae39582248bcb032c2f28fa08e7302f401147298f8a033cb0e98350dad1c163e2872b019e1b5cb0e42ed82ea0bb438246d78e960a2a365c0d9040d0bb60ba82ed02ea0b040ba86d70f2a08ac3df87391af605d4abc86d70e5208ac3ca83411ace126444491bf2462359ca9e86cb1a651f1e1aa919e8e7305d427f87950e7208aa3e0c5b10b5a2f0a3dfc4f10f162eb42d887bf1af61b3c42d91d9111634cc40488b50a3a34123dfc24907a200742f6934b110e03fcc1781428f4f1adc35881e08f2b067c0ce8d768ea316b436647398f8a040cb41470585721c12394c2c1057e306238ec2bf16ad149e0cc96f1244e149a382c2c118f51b5e15682c1199519ce2e085f50a021f22332c2490742487c136864d12d2602c2a1465586e65b3a305c5af0be621d445244bf897e2f5a2f2c5e5015e02b45b645e5991e02ac5e145d789fe5c3225fcbd3012a2dfa115c175011e08ac16082b9055a35e465084bf19d914de0a1848701f24a3a297c5e11b21037e38e88ad01bd14963c7927c8a2b171439444e7874e09ca06fc0df0c15127e1258298845708ac06a42e5875a066a06ac0d5093e0b92266c6a72eed038e0719184893f127c04781750322179c3eb94b5293e049c7ff810b021a346a24fc08f02ea0ae45b684bf0ce605d217bc9a70d0a21ac1b38c9085cb023c0ba80d5175a0fd46b381910bce0b941e881f318f6225c0c5849f1af60bdc2f383d1031604bc98880d9112e06442de8d5d000201fc19b8d0502165304a48881106860d344668d331832573c26386a13095127e3c683371a0a61943e5949f1add0bde17b8d6f2c4e61944038d05237e08bca9e8d3287eb06448c5431b8d4e16e4b31885f10c646fc464915929e50356047831b02ea0cd449185e707a2062c31180d486d30ea40cd431b811e0cd417240d5857231ea047c175011e0354176c2c11aed035606a822b858205d206ac22701aa023c11542d5877a0c6a115c175033e176427882e505aa31ec124895d1112222c8df8861118613346bd822b1a0a0e5c1fa422b8bb216bc3c3822b1ace1a9c87384852afa1e5424f8369014a21ecb3685251add08ae1e8878d2dc609241d6969500f20e1c2f680c32d56173cb26956d05da5d5c1308275091612249a386b90cae01d411544cd84921764a79836707eb578c87386a12cb2359a1b6c6d70f5e199426a42e582ea0ab466542d5833e18ba06ac08f044e05d494b82d50f1a17b41ea934b2ede035417282c103e6257463d888b101214746828337adc622d40a142e585822eb206ac08f02ea089c16a929705ca0cdc1fa817501aa55cc629433782ea07cc1b68c7a85cb2eb41558b7e85ab16bc94b87d90bae393c26683d1066e0b9416a85e51116224c40487e90a3a298427388b509be349a273c4df1aa50b961728b6c866f13c42eb85af175a31ecabc8d7b073a0cdc367851d23b2341445a8d32899b175c2d7852f05ca13341548cef0bb613fc27344cd9af6025466543f5a7d24d2c1ea85ed02ea5a3c04f968b00f2257444588090a3a0aa4656436da7d24d2c1ea85ed02ea5a3c04f968b12ba222c404851d00f2341219bc5af1012204444588cd0a4e17cc6b398a30b0e13842028d5c85cb16bc5d68bd705522dfc278895d3196224c15d86c90fd22d5c5308f7117410b5663d8ca310722574631888911260aec8df87e917da25b4530874112fa31ba113c08f02ea0b046bc41f38322590a047c08f1b4605d40f9822717a61fac15f8c3e844f0f1c2de839d0322590c8f28c9f1a460e8412494c1102223343cd86a123e6) (ReplayFast.packedGroup 6 0x14140518a9b3182243c438c0cf2361141643880cf116213a443a88710582028c06785d90bde152c5d8850512ba0e5c44588c30f321c44be590e7175121d6067887110ea22c62d88a1f10b521d606780a3058221c45d585ab10b6222444591bf1186546c5d8957b067e2e64a9e8bb290e30b0427880a3171216c406785d90be6222c40484e90bde21c443a854b1a1121d643396f11a0121c61608d030582033c0518b8909e216c42ec85f31112222c40491bf10e2342cabd953d19ed21c65c4833f2c4e3422433d7cb19a65f7a2a5c33f075e144ca57886710e1147e1db8a0c8a0b16a42f59885311e144cbe5888110fa152c16344e98146033c2f78875318224245898af3153e13a42ec85f311162024c0d8b17320e041c4618395120a2c7428f879911621c442e385430a0a212413b490989de028c43a80cf12122434485490f911620240c191ac921b2424c6085d9143e17ca485d8c1019e17642f98889111646fc40498bb235a242c19f97fb1601242e08380a53182033c2ec85f31116230c57f971d2d861c4435081830a264e8c2a1884904e12426c608a9b0bb217cc44987e9037e6422482c5130b920ebc39687b9253e207ca4748d18b5e16c45d848bd8916084444ed86310fb1d5c43e488d8bb6615243ac4f10bde142c2f580a3019e223443a90b2911b0b04c8140658492019242ec85d167921d628985310fb2219c1d788708a631d4c29848678fb243dc2e488a090bb2ab4580986516911d9e1c8838f155511761d7876d0ee6241c2b687ab0a321e9a228c45108ba111c705445da142117478d4451a12242542288f1888d71d4c3b2846a8e2f0dcc13644bb8976169a233c3af0d0e1dc43d387aa88ab21d405d8022830757b4552810b15f1045e3c68249126d028e0518117030507b6bdc88ef08f5060e0f68455014617a43a9818330a50fa62ec89a685e30d1c58241ed81461d4cb37813d10de04dc1ea81970bd21e341d685ef07d21c5c446919703da19d493b84670c120bc4174877e83db46cc0f6471788aa614a1f4c86f07d111560518455022f27fc3a985e90a2615a403b85cb2f4a58a41d686bd022e115a35ec3ad02fd115605180cf0bde11543e2810301071424041469b81163c72237d0931fe6217485441838ada060c3b3445581461d4c2f4966f08aa11bc437813d21e6219a237c69b0add115605183ad269621bc0bd80a30ea659bc2f483d50bde4d2c4468675232e04f4437875f0f1a0eb48d981ed280249dc02593cb0efe0ba430441ed8ea61d7cb3783d50f1a07b4348868d08de1c5c30f94510d7a115413841ed890200f40f6812926ea0e1c178877e911b21bc433c9050ad11c5e240868d115e103412682728d3759bca30934687df1a6c050848e84d30904a24847c81470eb406782692366028c2e883ef166a16b438b85130e5a4a7c29e86a109ee0ffc2ec888c8e2f09a447f83ef84d246cc05183ef0e2e219c2ed80cf09be16b457b884787161b3c1a58d908e2f0fbc13491b33156033c26f43ef84d246cc58a85db019e58cc44491bf246254f4581975301a21b3c4d342f5aa7a2c0a051c71d04d2028cc2942f386aa1c5a051c70304d2028c47f418589c62cb2051d57b014609a4c5783bb05ea033c2f7818505e61f641c88847107e230c47987110ef20fbc3be484787ba0cf43c0869115690bce13498af0776176c2f582f52366622c1d687410f62234c46196c30d4206240c6886f284d061605185eb075a17bc179875f12161d9c037886f030a15a4407817b0b32211c12483870fb2515444e42f3814609a4c5783bb0bb60bd48d9988b075a1d043d888d311865b0c350876705e621bc09b817b04e2012409442f38bd60eb40c5856b06fa0f440398273280e1ce2051c26905ea62bc8d9988b019e17bc45e82f3014522f641485eb04d20bd4c5791b331160eb406785ef05e65db4395890b04c221bc0c2880f02f616643ec803726ea2422179c3bb0bb61d0417987b085eb160c59d42f38bb6236443285f311a6230c37d96c2830715bc483843305e6203a051c0a303060df4383976d0421060e051886f0ebe17ac1d682f5030616542cb856911a222f2051c75f0bd60eb40c7856f2ad6241c1be84330e72060c05182da921715bc48380730e72203a484c2f10ef9241e2ca9190920b165440748ff8b062cf2359c6b90d66078243ac875004523ee1dd861a91f360acc05847c91ef092413648ef884e5124322864b25dd23b68df91fa91cf238447348eb80065d3a473c5db2512216a470c3bb11bb0f0465a48d1a8a210c4468873303c20934bae48d1838a0eb418583812eb922f609e821103da028a17ad451105204f443788bd027e0eb408d82db03da028c2d2848d26ea0e1cb0488d105ea044c3ec878291a34dec3bf88af24c521be05b886e917b1744c6186b10d6e0bd4a2887a70e5e1e2c16c811b05b607b4051937526f619bc3bf404f837a013a45bd277007a11f2457c6870d1a0782454c5190ad921c6c318871253d228e0ee85a6908f1fe4a038846913b1df43bc986106c92206ac8862690fb144c16382f510f3106cc94487583da4cfa439c43103c121c635b86b105e921be05e821090db165c0514831849220c2434d25128c2482a427c03d05b1211e9dc8128908b0d6c11d4831875a5cb20dfc38b037d1ce605b87389043)))) (q (q (ReplayFast.packedGroup 6 0x144c29f84e7011515be95688430f5514fe020803d0a7d139e034806d29d112ee25c8270893b006400594070cf910363c786b3226d028601080a12f7d0b1ebe58627058d06e6a07856881430084050850d01b206e487082738bd60f141298249003e0e841ac83630eda07b42b4818b065a014c060849d243e0a14903840c837314340508021019e139c12480db01b217bc28490e107420d8c3bb832d12223b5cbd8826c8143143422b97b92f32143401083c70742033c0dc83e12f72501c00f86e5078e17ac1d0835906be1ddc19696cf0e560284c12881503da12ec13941b98a1a5ee40dc85ef0a124b7cc124531a64a3bc40ae8f168a1b29dc01044fd8c1a4ffa273c02109ce0f141298457074213f41f094d70eda140e12485eb03da21a42b444fda5e2294c33b90e106b21db4a2796fa841b07d48428f1d041a41d2273c5ef0a16139c22b80910042609406080bb0659139e22b80cf09fa008484c85ef0a1a115c04887d30372007c06783590eee07d485480a71e3a118c27344fd812217bc28690991e3a059484244e796a2308461585271851133e854909320ea469c7e9446b932e117637786f92311115e97c802084173b8c1058ed886e33ce41058f6a837306e4010835f06e10f661368969050b09cc326826c828307bc0a0935a83db168c3868386838b16bc2d68ce0837f092c38341b980420e842f583c703165dbc437813726f2115c02488f70f8200820a6c397072a2ec2051c2c50216465201bc46308b23d42012c51327f100860128021037222640e280a3019e00dc54f8b1d029a219c133414d953e0e742b98b14806f06e40a68036837300940dc955f038a008405180cf037e630458f84ef0d9e47641798b02837f00dc0dc81bf0041025666480951ae906e606781c5004a299c37290c30b0633243688d748107462c6c04037819e00942f78082804b009401b80210bde053442685d2804b00940dc41c7aa7e2c0a0dcc1c5315d00960e38037004217bc3ec87930f161aec39785ef0a1213fc01080cf215e13fc16b82550bd60f44b97818d2ede0f2406c8033004a09dc31e81b9103222b42c18606838f00dc1e9878d0f5a092401080cf04aa1524a2892870ea60a2c0e3873303da1a34b6f80272d8a17bc27f850904ee42bc85493750e0219647f987470d461f8c45c41ed804200dc943945105161ccc0e38249074e033c2f784f10a1609dc0f686b904dd07b63a982d704aa0f6401390af21261c0427e8819115a401a0a6c871004100de2f78021029a1aec3ec85e90f1a11ac01b414d838a028c067814d31822a7c5708b1509ee1b3458f87c5163a0e742b9414d838a17bc01081ed0ba6028cc4f80cf2af605343a088e73201053601085ef03da1f6439780cf09fe174c1428509215e17aca2880270e02133c2b7814d08621172267c0210e5e033c0e284ff0bde1424857844101460e9c16b84cf2f724a9c4778ff30fbe424a267c6e52af617ac0c68fd306f611bc1b0858303ea41ec664446f8e5e11bc738446788f2010423f4285838a640a0f6c285004217bc27387530f1a00841d380a30bde14240f64285838a00842f784e73205071614281c485df0e9c8ed428580420bbc0dfc249074e06fa0e2c531050a0bbc05182c13182008406785ef0fb21e4c35d872f08ce142427790af05ae033c12a83c9004a071447f8277111a18f43808503037111bebfa92a6850b0084a2882ef250e0a2c0e380cf0ea6009c12483a7014617bc9f483c9109a0a34b9f826f04da1ae432586412d02133c2778c2708dd07a60f4828484cf17bc277826687df0aac55842ef85de0fbc01086bb058217bc3ec80cf0dca430c313945110e2614c45786f321710bbe01087530bd21e3401bc3a727d20f549a5966f006e5b3c1c083a704da09cc17382ef27ee1dfa2e9c4670fb10fbe29883ef0ea61d0405182c13182008406785ef09ce13bc44688fe87df0fbc298c0cf0a0b17bc28484ef21650fbe01085ef07de139e2f5850509ce1f621f7c53101460b04c608021074e033c2f7850909de38f40f684df11fd07b62f593e9269659bc19f806f2f720fbc2e988ef0b4e15840f68b4d08f114c62f58021058214c4c2985130f4e1cd42b492630ef114c62f585ef30a6144c28285310fb119b633c866d08fd0f6620f864f07b10536483814c8e7b1cf443c47a78a2615a403b933a88cf514444c97ed120a17243dc87a708ce04843ab843124f614242b78361284611fa438c5eb0e6a144cbe593a30b8e64a444880010a72220445e484d87a217ac289878d27d25b8c13085310a97105cac54505a8a2144cbf689050f4e10c48b944e78bd6144c1d3878d13fe1d4c9f483d52cde15a433a80372d9e4d741c084e689d3137c67141bf87920714810414d88ce1dfa010c0a3019e13a428298c100422bcc54f884d162e46c44458809320e041cbef8b1515e6041c58b85d9072a1ee48738b1c8043008443a80a30a0a630450f8870804321d42ec84e90042144c05185053182033c2f7854b2b262aac54e814d037e1c4442097cb10ca58c455148758a0a028c54d838f0bb213a401080cf0bde152c57f886721ce2bda010c875019e028c28280211162222c44988090fd2606c0df957b161122c60518505019e63048d84021b182033c552802109be2ab2010d8c1067e2aac010951a90eb) (q (ReplayFast.packedGroup 6 0xcbe305832f15551e3e54b8ad915b6176c2694761ade21c1a3aeca9729822b2224dc35709351d5e024823e89ef1b3c27b4751b1da2c723a3ca9d015e2d8a38cc60b0e32316a383d4c12b32319a27bc0d107d1071691889a6836306c45b140218042007c0e242598e0e23020e2c1c504b213dc0cf8ae489ef09640e2819f05420d1212cc1c504b213dc0cf8aee89ef09640e2802114ee0344abd85eb09ee06543a387a30bb61b3c4d387e511ae54f42c18cba8e8f531c5bb4259804207143a382590bd61e8c0cf88fe8e8f07143a3802084b329dc06882588e8f29dc06881950e8e09641508b728e8f0f1c1d083e106c609641538b5c8dc306540cf8a98863f2b645658ac90bae2b4a154c58316d5071615486e10042071418f46cd8d9a623a379d4c118bd1b8601085ef09de142400f86f289b72ed4590957319050716154802109b61b84c5a975f03891b8627786cf23b21b8226dc5db00420f0436c87b311ae1f9435c858d14ee034427784da8dc355ec65c46cdaebe627a18fc01f19c50aa6271831f05720aa2067c5ad019d0aa6366801b0dc2008400f82a8863f1b3400d86e100422b1c62b801f18b2176c18f84988d9b1b8401087510d9a0a7c069c01f003632a48c585eb16e61e8c06946cd8ea2006c00f86cc85530aa4576470d91121c1e91883e88de71b9436990ac841f083cb5c46e1929e008236ec973155a02c456d46cd85422b6a1c6c38d0722324a139c4f104e50c8e1d683228adf012c2b744cd8b72133204ec2c10139117637d845c8a631eec29840a3872a028a17fc2ff11d50fce2ec83f281ab1e4c06a45578786155a263c3cd098d1ab60d088fa829b0e2c0a640cd803603322f8c4690be119ee03397628ccb0924a434621879625f218ec3cb0639174e1df8a068ab70e3c474454d8b7e1b82031c77700c5143622c854c89d307fc82d434580362b42189c3470ab50086277802085532b1c57285d315dd033e30588a50d5a163ca4a4095b0ae35ac6c08bb118fe176c8a4402d81622b32010c02d0a1a025415480cf0042338c67081c50776176c2f988930fd2186c5308cab05e632e2010c5d9004218842f985af0625033e154802d0a1a02542748ce1038a17642f988930fd2298465c80cf0b06336a189c29d19250aa6016850d012a008418982a90689174e2ed860a868b16b42ec963111261fa41a283910c16298462c8c4d0776223430d83dd079a04fc3a08def18950d1667a85d30776186c1798cb08627008404a850d005a13a42d685d92c62222444992310fd20d142e9860b0625174e62b8cc1071a5c9a274c2ab0a190c4e5308c4c805b00b427442a98b5a0c4c14e82a915b513a619f850d012a174c1558b7b0b6213a2310c889053a46fca618c948ba70cfc28680950b5a1764b18888b101222248df82ab0ba646b43a481070f725fec67445d3aff62e122adc38f302d1436010809d2b71037e38080de868b17acb8d97530d920d12246c10d1a050b1e108818a812b068404a987714ce067cabd847911ba156c1634479833e2c7a20ac211031100b604a92130762174438f94af003600b21a2c0d1068902562e9819f09e2025204ec2ad0572313a04ac01b0582025404e82b908290256160809501a2006c3e281a730ae1b2442d888924620d1422bc2b918ed10562538c4e858f17ac00d818d06e60b1c2e588ab00125a62163c1a1315d09ce2718b14825706341be886d0eb10276c6c8cd0812b006c04a85ef0a1213bc1394095803656e42f793e90fb204ac22b82c70ba20ec43c585eb0a12006c04a97f12ec60324348809d0b4e144c36e84790ac2062204ac5ef27d21f6409584570ba20ec43c585eb0a12006c16c93010a1a60c41608691010a025423c929f082a081c29c848d0d8114362f7850902564c0423482c1012a144c87b853c812b62dc2c1809488af17bc3ec801b2b7217bc284801b12f2115c310875c88af4874c18412b8bde142400d84ef04e6006c09583b108ae04ac2f785090036174c4bc850d0c4319ec3dc45d3803656e2286d9030b0e4742282c13d21e5140e0758f1688af1744ac481812fe2022a163c03b109d04ae2f7812a84e761dc0658f9b2b7262b405580ad058231da11ec23d048600fc04540a18eda15b200dc021003653ac010801b04a60282067c13f0ec2618a050c0210742535c050802100360f141d085ef21c20f2453b83630eda1dcc3bb80090a061994139850912210286010801b04a655ec010801b078a09241d081ed21c217ac010801b078a028406783630eee221c0c5805331c607d62e980a683b300fc01e86212e7d006e286801b08ae00841d080cf003e07d437281d90a0a1034163467f824e3ffa0fad4d503e90836c7f82768037115c33f80cf0142115c010801f0a1a07643e9801b0dca1034163820d14ee4eec02c440d88621a1c20641d98dca17bc04884ef0a1642b478e81d9089e118c22d909f21524da4849401b95622b1400d86b989de1b32286c02108ae02841d080cf31c6535c0fa850d27760164976467faaf607d2106c02108ae033c2f7850909de29dcabd93bb04191966b56945f0f4910363ab867e87b3088c104912a86475aac06183d883e309240f8840d0645189e05687fd10190d162ec94e283df294c0f783448c0f07bc52945d3af624ad22b9c78d186914fe320982889cf) (ReplayFast.packedGroup 6 0xde45e80370eb922f6229845f08c23d4a45ccf2102b63fda458cfe7029e3bc2456cf6b089a3d7a452c04b0845226644c815d02ca3bfa44cd00d02b63d2a449d2a70315223645d931e9103001c09147378d6e1cdc46f48798b7628323c7c5c90f1d10562f58414838b17840e2487599e6355c0eb8c4690e35b64a9e486d8a262282430c7df03c10aa62e682a890b317ac411484f84a2233a1bdc37b06630e041668330909b0e44c22479f8f3e5e8a3e1c48509ca524a1e7c3cf0f85211e27294fe9083012c00748278bba5172410c5130b7e179c443892301b20f2410397030fe120662f3934b07aa198c53e91088def121436786f6902b0e4442c42c78bd60b1a3fec3bf0aed1f8e79988631192573a3efc3cb03ca0d6c10c8fe08f8f16fc2a047c1afea63423a8c751086d1eceb7e951e8f1f0ebc3d597ed30011d86bad98008ebb457422d8f6a8ea31c8c383471984920f2c410470d997a257a383c67524a20a4a1b3c36712391bce1d683388dbb0eb408b46cd872218fa360d10926951a665e386a916d119de2be808e80af18f402b461b8c362e340878bc08c37042c0868d168c131d54b378a430cee0b241e7878d0c11182e2ed88468bcb1f4ca5a45ada3fa1c221a2cb07015631b217fc3a7079a0d5416495112fea0c14b6396ed05fe08641a245578e6a1e0a2a5c09d2b711496930802289ef15f411544e38772186a24fc3ad093d0b5609882d489b7092c03c968a89472a94acc8ad2893f0f542f68338893747e46b94499849e5e2a1f4c2b715b50e3641882610cc9034e1d3824921965cba00ec2c9079a007412583a72d8e034a1a2c49f28110cbe8df88f485eb0ae464042738afa0bb212cc831005e199212bc57d019907262be81748283050400b81858afa1fb20a0c57d002e05d40cf81750ffe03342f241398746535a069c3550e5e5bb4bfa821905324f72010d5892606555a00bc017004209640d0801b01a617a441392870ea60e3436484ef2af609cc1a383b7302e210443291af0b1a363c09c85132a2904e61c683dd107a21049188865235e162c26a40d3803609640698017027205041d885d10f16144c39687b9253e14f4acb86c10d3217ac29c4139802e096409c81418b060b045964139802e096409c814107760edc6a44141802e096409c80d32f4a050400d838d03420f744208865030a36644ae8b34830b09640d0801701a65e940a0801b071a0f7441f88c3107a46fc01085db12da1ecc3a086c9030a1c444798b33056a324a09cc01b01a600840e483b10ba204e41e5849724265a64c6a824f2a761494289929f2b2e0cc20e4c01b04b2025400b80210bde1b0c3ec825709de14248c982bd12de0ad45f4414186960bd209cc75b07960ea41aa831d059251443e3814126b2078409c82972f5a07240118305049e0bfa139cb07056a31b212cc095002e006c22b8b14830b17ac1e885cb23821d7c3d3811d001a0984ac040d384e6005c0698aa300360ad45b440d3802e006c13980d32af6061412c833f07d1096612c8b34830b008400b827301a60f24197801b0b620eec0698a0d0bb617cc2c1858709b60d1415a8af70a9606121a2c85b068909ce04a85ef0036032c00b80d317522c5463b80ab04e653421f4c5b12362224c15b87e91926298463643e5876e1282197c88b112620243f491ad02ba074a17ac34719f5025604a8017033e0bd42f587a30b062cb217ac095002e034a0d8c4ff2ae1025600f80210036005c04a8b35192a06c444d83f31b3106c65e481f32a72366204ac0210036005c2f781b10746226c27785090fd60254bf38f1d00fa0ae45f441b189de06c2154c7d30e3d06c62ed82a90d9a17cc4458809111246fc00d81b1011a55c45e394d32a7a2e720d8c1b105e654f463642a98d9a0d1455183990be63e144458b3310125d7cbc38b2c84b355cc64a41b18de62da2069c195033e2a8a00bc0170042006c00f833f250e1b2406981a1033e4fa43a880d104b1034e00b8021250e1b249f480d10bb21c34b19405d858606bc8cc4017802e017415b801b05822b6a02ec0170b5a068426f401789c617ac01083d1002e0634068957b0792067c0ca801b0bde142402e95890d8625bc8c987d90fd60e8cbf381611ed9017654e94c71559005e27785ad00ba005c0d880d3015e1aac51f91ae84af04fc12b40d3913616b458f85db0be622248df923101a60bd20d8c89b00362b346408499111246fc91880d32a7a31aa069c4f72ea5005e00d85ef0196034c00b80af29a1005e069801b019601742f781b1002e2d92069c05d0b5a008406981b1222e2a7a0d8d5390041034e3c5801b159a2b6c2ed85f31112222c8df88090eba034ca9e8aca81a75d4c09f80cf8aae0a0c51d405d803617bc361971100ba025400d80cf190231fc2ed87192f4a160c63c40cf8bd616b4bc180d301a2216c44492310d9e0fa204ac01b0d8617bc4b78ee880bb006c36180cb019e017405783e480bb006c067805d012a2d942938c8080bb006c2d6802101a61264445880910c2017415481b116e21c1c05685832cfa128c64d810707fe4a0a0d8c499111246fc2ed801b0a4e54f40d842a9893222248df801b0d4e54f4639405d8932222c4048889237e176c00d85eb0b5a04fc1ac82f309364d6c3b0805d0551033e4b7878f065e176c36e80cf1691))) (q (ReplayFast.packedGroup 6 0x5f6c13f80cf02a61f642f693e914860a341e7415386aa0b241d5871b08de58d2067c35505920f441cf9359052e373cbfa8305254e000c0678186814f0b5c04780a70f1a17b4adf93e92696221c107815306c21ddc33e81f50b59054e16b808f014e07ecadf82cb02a61a44347885105165144c7d4153814e56fc16b808f03f60b2c16b808f03f64fa406c85ed110e09f49a583d10fea054c3a5833b001e1984184830704520ddc14887b705a60a2a0a9c2d7011e17b413e934b0fea1e34443820f27d20c64122824303820a341e4966f02a60894252965485970b5c047878d269617b4443820f27d20f4433e85ad09862144b8286db059620a404442cb8f4a196488288af28a222ea107c3d100360cda0fdc7330e4a1d9437040a7814e17bc16b808f20361f642e698c30d6a1abc39783ab06c207ec3b586890dbe0784b5382cd041e09fc3e08e7083f717bc16b808f20361f642e698c30e5e0d840fd874b079215f43ff41fb8d6a0eac3c5836107a2136c1218187066201d413f846e814f0b5c04783d10bde0b2c1af87730eee1db43ec881f0b9a630c17881870316036c2ce85eb04fe1ffc05397b72f32024402084c508da1ba2053c3d1031617ac2f784a503f6029c20042f186be1734c6186b50d5e0eac40f82f1081a5e643cb8041099e15c415e8b17056231e2267c583157a2fac15a8c16881b0b5c04782f101b60d7c1e884a5099e48a4afd82910702103445d92732a6a0c2a206d451081a0782267d251014e63e2252c5ef2d7a142c25291d132050bc616b808f07a217bc0c683310bd622ecbf9839b2a6a5af4185850b09de543c9398075099d0b2e16b808f07a217bc8dc87d90756173435d98c30f3e1abc35a8381059a078416586710cd60a42165c5ef05ae023c8dc87d90e5e0f442e698c30d760eac3cf86b50662036c165826110520e0435782cd03c249641784829af625cd2178c5ef05ae023c8dc87d90e5e5f04414850b09de1294c12908505e22c4a414c5ef05ae023c8dc87d90b9a5af4c6147f586c25c3cb25803d254d1d8e3678d748e970704b9a45ad8b0616b2035c06b01110e6e91e839b052515ce1c0874a8213144c2e3857309120422370c28b2cdd19f614697072d3519de245867c8b5b30ec1f98bea89b7036c06c83d1048a090c14181c10cad0e6e1479207240a19d40bb415380ee054a1a8c3d1105255b413097e50cf90aa6308860d0ec50a6ec498308849b1a4412242418b5a2ab20cccb832ebe2df2096c5af09bd040e0468c4c816b2bbc62c808d19e9023e0a08241011e2b7427f819f016a32cc2ed810319623e1462591b30afa0662081c241011e02d465985db15ba13fc26d899d0fa62dd40819571189502d6120808f15ba067c26d85ed025a32c44258b75049a590c625408f89b609043fa8141055217bc04780b5158e006c33b40b585522bb42d78aef0e120e6c46088cb237e1f9c05a86e1153205cc2be829b020e22f40ba40b5873e02541a887ed29522b7a047cead033e0aa412b819f0bde15f404782f3016a16c446e885a816b2e145af80b517052376444888b237e2024abb8c592a7a31323fac31909b51c4e57683f3158d136e389827286a30d4413f429b8b062b9a0ccc01b019a06645c84263815a02ac62f424189b60a6c120424d874217b4bf192a10f9a3d342f683d50f1a59dc1268262893b23ac5ca42418482136c46e849d15e6007c0e4449d89b62374120849d121617bc0a0857d0fe923ae0468b608feb23ac3fa833f1a0923ae047801f18b62e24b218d08893b212c579829f18b50fee98187f92ec9090626d824105370a1c4858256850f46cc0a0424191ba136c47d8241078e0fec484424189b6237447d824106c62422120c4db0536050446e88fb078e24344898287121e090404384db0bde1272120c2410a62049c207847d03f648f409f8856850f0a6c26d890d1226050414388eb0a6200fcab096470b062452475d1c7024e0c04a359928850f471c48585ef09de142c475988d007e0a1c04598e9026512762c1857d122a023c24e81232fbd2456630829f15f1244e26d8691121f161c475429b89b6237447d890f06c60a6a487c8dd09b626dc47d46298c522416bac939485370a6c482490d89b6242614d8908921706540cf8a9a92132acc14f8be085370a6c1528ac891d72bd44758d14920b2acc4758c0891f70ab4579415382a64fb4b3748f598d6590c69b46b98b0635ca26dc4db06321ae2261cf47098659fcbd844db8d7217b41ea934b2d1e1c4c26d854a8e27006c2a546b98d72237447a85e50e2523d60a087130d76152a389c71311f624140a088eb163a23d446988c323661c24566490591d62a7a47dc713176613dcbd299008e270e7c0a087130e3e13da389c71309ee006c47585ac8e270d7c1e38713055a2ab204ac71f01290d461e383512ee655d2475c19f094d16b65558a970b5a23d23eacaab0e122a5a38fc5cf277a1f540c046b991ba23ac2d8819502821ae4150871e91d73b240ca88ea8e3f173435d871f0fa6320247bc73505fd042620e841b021123ce2d584de91df16c4ca14135826a4f6a475c5ef0fb21b94492424b84964cfa474c73511cf145c08c93a291bf25745ee48dd83420b0415582b704ae2b1a467c2c105562bb245ec7352f851d762e6871e8417082c10482231f55) (q (ReplayFast.packedGroup 6 0x15f417184e3107a20fc91888090a3a2f5c5ee85eb0f1649bc2ec84830912144c0a084ef0da61354214887d0ad10b8e084808f029a2eca157c267021205045a483b10afa084c0ba4267821223fa112c51d065e201a0f6c109099e2e12084c1ed044a0684084835d033e2bca0f6c059021207b4133825705821512133c10906ba07b468485ef15e613fc0a085d912ba0fcc444888b18b648c440488c3019a099c5c484d32c2e3f5cb5b86a1014a1c44083848d27d24914bf580d10906103c1578cfe84cf04241ae81ed1a1205041f991b318b507b60f68729028107b6084808e829b23bc28e41098282042416b835d30ee05341a583d526964fa413385b10afa042c28e8a0d05da0334405836b0b06069c19f957b07664ba441782e3052a07b4388830884cf04241ae93e926960f540a6987702820b5c3c683230e5215f417680cd034e55ec09b83b325d207b41c3945504ce0c262e388a084cf160c133414d82120d74c3b814106461ca4468830902120d740a083230e5205349a5987705ae2a7c2778bb10bb20fcc2c195e316ca2eac35085c705120afc5a7984b06760404450432382120d74c3b83178afa03342a543098afa147406688091116216c1754287855a2de2139c2ad198d092e12580992a31042613981a104e60b0418b82870bda09cc1ae878d02820d2c184857d05da144c937848b02110c2615b8308862f09cc1608287032e0ac413943098b062b4a139c35d061209cc2f4801707aa065c9a593e92ede55ec18b81370e620c8c28988548647067c58b85d716050c5e0cf8b1c86131e342f682730ea6069c00b830924de27fc245937b062e1412184c19704e6006c1ae82eb25ce0c24191835d032e159a139c35d04e5159e15c8c7e86df023463c41098bd21e3493781093262490c083871106dd15162778ac90bb23e1457f435d86ba007c27b4533b08e31da27cd93124890d4615682b9057e2f7a0e0c1c106a105f6990948902f9136e1e39466891b123426bc10b021e2eaa267c08f19d2619467a43bd91c233441de8d38898717242a0856f0a7911ee039847a896b1b14458438187021d82252c5b52a15128e27c870286630d6c19840958746025224ec6110fbd11be2f386f28627064c189445587461c7a209c08f195d092e05d824a881b0b5c0474401896a14ca1f1c8b702510db62f0836c80af171c4114035806a015a1efc6d317090f66c5482768757023468f439f8bb606c21a8c74717390d1624e8a9a866f0fcc5a4433187a61d54b804323aa360f7c46543099ae60fcc63c42f1a9e62e5a144c2f1051259ba183cb8b15ea55dc62e42f185121602175cacd07e62c7216ec2ab15dd0b4e827855122e106660cc8b78859b0ae45b042cb974a5d7c5cc42b1856e2b62154c2b118910a56160829485372b4c15b8b16852f55cc64e4295856e2b4a145c80910690a0e1608a9684f32e5ca548b8684cf0adc5b5422580b208940a098772ca20b5c04785ef06a206841fb4251aa7a34ba127c19f032a2ab2121c3bf0ded08a60468bce842f128c59641c1815a0d120c3c57d0fed04d615e82b31599016616b808f00b204d40e0818683571a9c7994187802e08bc1d382490e6a0f440c380d901b6085c0d5826d045258a416e4229a5be048445d80470316166c544421781b6036410b96290d15085e1d382493192569c10b4187845e061c1b08176830f005c1178735030d070616b808f026a016400d83d10e6a08bc0e08249042e0d8411088e704c1085e1d3824907a2061c06c80db04c2195c9ed80032e41061e12483d1030e08842b994ec8383171c20e8121246e151445d976682a71c3465e87e115c504d60a080592ca2085c02c873505ae023c1e885ef044a04d41aa836111ce224440e826104865a2c0c68221018a166c2ce82510e7a1afc9224135842e016439a82d7011e0f442f7822902a60b2409a97db103a098419d80230fb2093c0e0828f1f4a1df20a9c5ef00b208a42e382170e6a0b5c047815306ee099c0e087d911ce0cea133c22104c2145c08c829a82a70b5c04780590bde08a4121821702a607043ec88e90675070613386910aad054e39a83d12f9e2074130833b0ae607043ec96b502a61dea121c73507a217ac26b88e70002098433b926e84531cd4448422585ae094c047421782820164baf83ab04e6084e2e4885883eb15cc1c341778492088202cc059028104ce92c93b0814f087c111908680b3029c3ae805905e613da067d359052d016606780a704ce016422083611c9e0b5c04783d104f2095412491d52dc6006c0d5937505d641bc7ff90c70d46204c40d86e724d24f5c84e841304c2207422a97f300ee0f8c4c590a728e241fa02cc0a705ae023c13380cf06c252d43ae83d1044a16b40fa82730d1a1a1c1b083d10bd651441e4818b082621fc457805902ee5a8434b867b08ee04ca0fac0db07a242e40fa8217050606ac83740cf814e52d416b808f0426099c139869107a217ac1e4818b010e033a112c18d0bd609ca109c2d7011e029c72782250eba084a112c3d104920e9c8ea96e30442036406d826100664082110c3d12f7a061a109d08f0b5a0884109821f217241bca3e8f26841f092419141fb87b23de20e0c2a92d6a0e0416697130529054e32196b4819f104c23e85670f01029e16b808f0bde029c11782c906aa) (ReplayFast.packedGroup 6 0x1fb4460957b038d02563c9809509ed023602c810908f1005e02c819f016a2aac05a80172a72023408486e5081a02ec2c1819881770164368975f0fa6049c0ab901e802f005c05ac21301a9023602c819f02122d24556899d163d00ce12483a701a600cc136405980b20232047d1370175023612b8103025a03340a685270bb616bc047808d016a13fcb2185f309a6317c44586a11012230cb5b96171fae041c05287112fd6103c2c38306829b03343c9808d04ae1512096c1030bb603343c9808d016a095c1a24103819a023405a810916022e5cb21825718d1033604680cd025a176c0818aff0362095c6334103811e5d7c081412d811a04240818185011d040e066808f011a0534081839f04ae04b20a6c1091a5a05042c3857d1a2a068c693412d8582316a081c5b1011a137c57940cd811e023405a8b952ebe02d40468b8905822a6a047c08d011e04b42ed814d0f2616bc066858315f2057c1d584ff02063182066c14d0f2604b42ed808d016a2e3c0668344829b04b42ed808d029a160c57c81b104ae31820afcaf90582340a0a6c08d016a2e5409685db011a02d45c785ab153613fc2f98889237e053400d8b61056a2e24a9e94d3170d0536084808d016a050409685db171e16ac54d84ff0be622248df808f172209e40a6815f0599053604680b502122e241dd82f0819b15d4066412d821202342c18d20820725ac2f9408d811a05342ed8102811b05040a685db025a08a41cb82970afa033411580b50b06061c1548587011a2d9a154c5af2f961c44278923f0f31061e05a8186852f04b40a68141045202d42be80cd07e62a5a114c0b50afa160c2c380cd04562f3c5de8b712fbe5f2c08387110726144c15b959305960b141a1882b2a79053609680b5021205040a6822930ca0aa42be80cd04560a5c433957319150aa60968141029a08a405a810910ba15f42c3822b10ce2caa114c109169215f4184414d828202d408498a5155a2f742be85870b5e0e5c1158bbf2f961c44c5088de825b04b4114860b029908a60a685db055208a4396857d019a0bb40a097cb0b0e31d40d88b12855302d400bc57d002d08a62f783f70036160c58b81b118f1005e5d680170b06161c1b58baa829b053405a8109314a05042be858717ae068c5df41f1874207c487041c98a3e2c420afc3a502bd061e1148b6a81770f2c12483a1243e0e1c06080bb059e0984303802282bf0924c379058825b0e94a9b808e80af0ec402b40b5830e057c02c80b5025a2b2205ac2b7016904b60af8059039202d40a0808f068204b457f41c982be01640848b01030f0b0405ac18702be01640a080b50bb607242be8587019a1fb404a8c5b19fe0234be5872d1a1107260af805904262bca0c3c1c90582061a0e4c18702be01640848b0111e62be20c3c15f00b215f42c187ed012a340a0c2d75f1a59057e0e482a9030a07240af854905820c8a0afc18502be061c0e482a9ae661ab20c3c1870392006c2c18294830f04240c341c98392084e2be80950fd907b6bef92092f9507260e48397016a160c2d787930bb605040f6857d0b0e0334115836f0a2613c42f98889111646fc46195930f32181412841ed83921e4c2be80cd05d5072605a85db01aa07b40e482131a6e13fc2be8343058a1fb428986cf2a7a476446b85eb0b1a1f94145c4d50852174a109c14107620a2c10987ec8517023c0a08341016a044411241c981aa0a2c066858303910a2e0f680d5016a050404781111a6e0d04112c2b918d507b606a81ed0afa03343f6856702bf0ec428981410b9e057a0f6c0d500b2050404781ed019a1fb42b3975301b604fc2e785ef0eb6564c9c1875f2ad6146439882d924ee5be426286b50d5e21cc28541ed81aa1ae40478141068215d40e4c2b918f103562be98af055e050205ac1c9016a15f404a80d4839302d40848b1f0afa03343178c80816b02d40e484f10212050404781ed23661fac1548ca883db05043e98982839302d40848141011e36041a082f4816b04240e48b1e811f07b42ed808f016a040e2d8828b0a3902d60f68103016a0c5c11284ef17061b3c1f985af23b22d7c2ae8b7683db040c05a831702120504112808f05ae15f46778b8503da33d426d810b0b8e144c133d6e10e222282081c94f062d02d61338317012a1fb404780b5022205041e388530baa46cc11282e3066e040c09c8316866f0ae462b42e384ce05048d982250e2502d618b810902820f1c42985d52366089405a8267862e050404782d72ebe0b8a112c267094e0cfc11282670782023c2be86d9019a10244698809118614743ea975f066d0cfe11281c9828211540e442258282099c2ed808f06ba15f411294c3067e236446d88650fd21ab42778bad0be623442c3836b83462e9a19fd4c311b61fa419f435d8282099c1e0808f0db2102446c88db10ca1fa4356858323620cbc2d7857d055f2c7415787ec867f160c3568baa866f160c552432f85562c5a14bc109052e2f42133c2ad04ce1e4c2be832382120cdc0668ada86130334ab98ca885c70f1c2e783a3244a4ef444783fa855f0ec41094267855a023c0a682e304ce0abc084975f17b90b8e157808f05ae049c184810b02120b8a184c2af011e0b5c093810917a2043c171c6e50da63fe2157c267021226745a44267821205040478267055e))))) (q (q (q (ReplayFast.packedGroup 6 0x264982817a81870e8c05a845514ee030cb4b85952d5e26dc05a8455078e17ac0c587a3113655ec19a83a308221b0c1b1835f0eee5d8402981a5081e0fec1e985d706b9030e05a83c70bd6062c22a833510de1424c12403b807a00ec9bc40b5816a04e43f683350292030c2f985ef0e8a1b643da857911aa15cc419965105aa138a061c149016a1fb409c8335018607d42d640c38292030c09c87ed066a0a7c26281110af213bcb28836a82930cd41e380b502720524b45968f0bda030c17182b905e1052605a81390fda0f1c19a939503164d2c2c9922325fe24140388149136e07e42ba813106c607ba0fcc335016a030c0a4813903f216b414f84c483f307e43f6814901860cd4088857906d6594414f84ee86d70a7c22841f98fda4d2c05a833505d607d608884132ca215e429341ef8c5e0dac03e8f0282934d2c33840c3a36602d409c83c7074607e406189050291030e1d183c7027207e405a80c3085a07d2061c3a3078e04e40fc83352f064fa42c993bd01f2030c33840b582720f1c1d18655049207e405e80b703de207439c8261016919c609c83350fda18a4b28865883f306040fc85932edd19564db835f0ca919662bc85728cab26dc09c87ed066a212c1b186290caa0afc1b546558caa13bc159840e8cab044415c84c48c5317cc271811105e1133615085ee82930cd41e3818b0a120e8c9ca85932d2e488c9a586e50c82501c06185af09ca42b47b781492099096619b86a70b5d07e60bd818124e607e20fac0b7078e23c49de41ef878e0e8c0f79783031603fc00783870b324ef20f7c3c70746164c2cf92612779030e06180b7078e02f416383a30e725dbc2c9859f0bda4ef428484f304b2133412480db03de07d440e44cd878e0b1c37286410c5203c47b7425981860f1c39c8509016e02f416383d704b203449ca8eeb2aea5d1212cc0c309e6142412c83c72ede3f4c2f680db0dca19048564259818613cc30580a501f6136c27b8485099a1814184927504860c8c2c08259057e0fca266c4cd1076619a1c6c719071911ae8d9915a85c30b1408582e0884f012c213445d88ba11ac37a86fd2335190e86782091e5d005e00b97d28c83005cc27462f802e21d229dc0170a7511d600b84748823005c2084611802e5c92305c01723c9181e00b96888c0b005c91c45f3802e2c322f7c01715d5176e00b8c548bb3005c67845d5802e36522e6c01717b116c600b8b1a8b5f005c5984589802e16222d6c017197d16ae00b8ba28b3b005c67e4587802e351a2c1c0171a7d160600b8d348afb005c6aa4575802e355a2b9c017167115be00b8d8c8a8b005c6a5453f802e35c2293c01719cd147e00b8d9e8a3b005c6d04519802e327a282c01717a5140e00b8d7689ff005c6be44f7802e35a2278c0171abd13be00b8c6489c7005c57e44df802e347226dc0171a0d134e00b8d28899f005c69544c7802e2b5a262c01718e1129e00b8ca488f3005c63e4451802e3262207c017180d103600b8bfa8813005c5f743fb802e30421f9c01718350f4e00b8c448783005c5b743b3802e2eba1d5c01717b50e9600b8bba873f005c5e24399802e2e4a1c9c01717990dbe00b8aa886d7005c623435d802e30e21a2c01716b10d0600b8c30867f005c5604337802e2d12199c01719bd0cc600b8b808647005c6664317802e3622184c0171afd0c1e00b8d9685eb005c6d342f1802e2d1a175c01719e50b8e00b8ca685b3005c6c542cf802e2c9a166c017191105be1cc816e85971f44a4f42a9873a0e5c54d429d80ce5a72132c0d90531038e071866503ca0d6c348825b805200ba071c2650552141c7b882cd04b60b2c29f8423053a0dd40f283cb30761dac1388237002e038cc12860116610b361328f71053a0dd416684fd06624952166c66504923dc413282a90a0e0b2c138884907960b34bc2808a859b518422880e3304a2c82165cf7104ca06f413881e520ce19041ad8028855309947b886650552096c13881bd005d0aa61328f71053a0eb41d086651f9206f48ad80d9098d099612c866503ca0aa41328845055f0264c2442a99ee219940f2824901322524c3e92df30920ccc0de90670c8208fa14ec24929ba47ca14bc5bb09ca121426a85550b2109e62f393112b1e0f9a12dc64120cd095e2e187d10bf1093e55a83491605071e34681c7103108a6156822884830afc5a74229857e2fd20e3c7cb038e084e1e99464838f1b5caad41b18a063e5a0d1c373284d06863ce825b04ba3e8a0cfc48528b6269a0ccc5c52c7906563e78600830f01cc9f64185802e1fba0afc01718ca3294a8d8c98829b005c63e97d91af9050600b96a28213042400b9792825b005c63e97d51635042600b8b1b15ae0a745754103802e2bf45a28b0d094a2ce202cc01700b22baa07dc01701f5035600b97d918f90336bb4879881774d440c583732d2d02562e285e7251e19540bf408d802e35fc00b9791002e46cc07b8d6880b30aac58d401b802e03ec58d401780b2068400b819500b1005e00b808d012a02ec02c801b04a6242a00dc0590212093c02c819f072e1e4c277857d0456006cabd8a77152e2a7406886a90ff902ee02c819f153201640cf81090f26090400d84f6812b0234c3b8058811b005c04a808c816b01d4529408d80b205048d9819f002e0234566857d0e12) (q (ReplayFast.packedGroup 6 0x2ca459083912a92233490a91d10fd2038c1ee834703ad13e65098102899b0f5c0b68103242a14548e84291864a0a4220ed1b323a10fde3e280fa85bf041ca5582de879f1cd433843b98b2a64621d2ca9b015e2e32131c2632bb10dbe77385531da90c9e0578bc101563232127c24f156d0bbe1a48cf684ef402c13b910d03fe101a16ac34d15e5005e00b86a3073107a634e81e884b30e9412c8a1317790ace3e8872d2dce1534c8983270c01096612c8ba7074a0acc5dc857905a90ace12c8ba7074a55ec0eb82b305ab1cfc5db42b384b22e9c1d285d729722e2a12cc2c11541075e0eb8d2f04b22c1401d8191173509660eb8d2f0b0609644a28d4084b3075c697825900762e6a12cc1d71a5e160ca5c873f19f2619469d41d785822c120eac42322161082081c2c1059d01e603a97bb1f4a1ef4aa3401d803a17cc159836f00f216c48ad838f076e0d1c08193e902820bfc3c685b104921c1406c833704b220dc20184e30d425cbc1778660820716c48da82f080f300742f983c700f2138c129835f0bde0c6417886d12376075419f834903ae1b94889407985660e841e3801d00f217b400f87cd295a1b0203cc36f003a17cc0858343058a0b5c1e382f1077e253c19b85bd0222040c90681750e2217ac53b85130316034445086f70b8e16ba00ec2b306de0f3c2d88079003a60bc27182f107760b5443c85ae85ff0aac2f74079866e0f3c2d882b306de456c17f82f127d2182403c84e30bde0ee441b42ff9072138c17f87110e6a5b840868572879f1574159c3cf05660cdca6981ba8567131c26683cf098e0acc1fb93e90d9e0bc2159c4c7079e0fdc354836f0b7a0acc2d893e92d860bc446085e11b550acebce82f10bc2221446091bf0f5e1d041599619067d0fde3c9836f00f20bc444288c1237e5fec8fd85b10e820acc8de833e879f0dbc26385f303760f3c049836305660cfa1e7c7cd0fa60bc4aa08336837706ec2d8432b856e16c216ac9f90d7661b42d884e3051215ca12cc5b10f26096420142978b8a4a3c0bf941f00ce4c4a144c5b7141905069a5806f27d10086ac485eb115600840c4412d828204b2123c03b073101e6bce80ff2af608ac2f680d10b620cdc2ee83cf0d920b542d7807903770adc2634079849201e407f836f09c60cdc23598652696042c2b982650c6e0a24060841d0d4213e207fc2c1003703fc06a87930c0a006a07fc0ff0d2e11e406a806503761aec40f986d28aa55ec1fb41bb861213dc12382970d2e11e406a806504920f442e8880f037621bc195828e89ff04442c0429789ee0c2407f80d5048e562440e42478b620ecc14b92970c16091c26d429782d21b3c2f087890b62201c40891bf246254f43d798510b020a5c06897530a0503fe34b847901aa1e2c1e887192dc6160426d80ff0bda17ac18481110a0503fe1e8869708f20354c3a806481ab1a5c23c80d5076616c40c285cb0dba17b49a58887101e03fc39c40d58b6205ac06a8339a52e182a06ac5b109fe1a5c23c818507ea13dc0b584f309b60354080828902164d2c31b86a1057e0fccc25931f2c8e142c7f940d587a216c494b83392af6140c2bc853f01f606142f686f301a90ce635a85b1067217b40c2433987a20ce41d687098d2e11e2334c4850cd1172e2d887090e1a172c2e7814d0e2716c435a82ad057e0ae419183f301c611e20a6c14d2eda0ab41e483228e1b4a5c305870c8e13140c2d8870909fd1c361d984ff231604042e384f68e1315e429f85cb0b8e0ecc94b918b09ed1c1e383939e873704cc1cd46aba4b2496a34cc6ab0d311c0ea4f81268c3b0a3c427829283a31874104861482e305c40ff81d08db71b6c3c846f595c2064c54c46e1962e064c5524533815e14cc0558ba889af123426b8b888db718ec025990e8db30ab41608cc88daf507ca1b46c58b8a188cb4c46b9868e0d2c2ce46b589b613fc29f85d70b011abec3286ad8bae16aa351c10d09bd02be05680af050512ceb28915a854735940568baa840f181c2d885ef05460cfa080c4db076614fcc3284fe81ab0f542f6976f26964fa406c87f1040e18142f6878d01aa0a24398810109651a5e15c85b08c5f16e4317468fa076053c7a2468d84ee6384c048f388887110c230845f08963d82221c8ad08c6113c8b641c7838e603c22146879e46053c813467da04e0544845467782c6052c81e46558caa309a249c493227d109e2a7855120a90c2ea24830b0c96109a338c77d08921e0a32ac15702c23bd477d82051de512d636284b502b6051c780462f8d4e1f8a312c6cf0da6338a2cbc6cf0da633422c9c59726dd1156483932688230eec3d9440fab22577a1e0c5130a3604a21d1c2993086008a1b5c4ef05c6146408884c486cf144c975435d8b2a4b8219ac5791ab90cb66b08d590c4a2e9a181c3bb0f7d0b5616a89a684ff5dbc13f42838782179c1418b65076a2dc418194a70fae2dac2fe85790bae16545b6959316c50c0e1818b6129720f02181c28316c90b56b35886a853f1f3426741f98f9a03ea0facfef1e2e6014c0a41ef8fa603ea0bdc60d2f8d05261b386f6827325bcaa585af0d56131a061c38300060c0a05ac343058a536a01dc03b016a29dc06884552af60cd42d780c3003e0bc2061c2430be500ee1e380b50bd61e8cbb78a770746030cbb5803b065a) (ReplayFast.packedGroup 6 0xabc280941e863b165c0ce826e85ff2abc15b8ab685e303e43eb82ff05e21e5c1b1803b302a155cbd042f185e20c74195c47d025e1404a00431d8fae10fc3c0835f00761cfc09342f18fae1e0c1ac835f05e10bfe94a835906be1dd4178c03b024e22342df886c85bf1b3c1ef42cf8d9e2cf203fc07f004d0b362768026858712bc93742b381e23baa09dc13b31390a862988151085a3c02131c26307490a7e289937b0b4d09be36786d315dd099694d974484b305840a58f0e83df05940f7425184a2051c0ad8f0884a33fa40a78ef8806f00dc2408026843313d401341f983f242ac37e90b483f31be437d90a883df054478441e980062124a2084ab24dd075e215802683770ae415f840880bb44dc137805d070d06360dd81d70aba06320ddc18d03760644305859d077e07e426741d78322182c277818d01f6590c3e984d28377064430581bb09a607bc0c641bb8322182c0dd82ad082506ee0c8860b031a06ec1d080fb2402234ca79829e83770644305964309dd06360c8860b0582136a0b6c3d124b21aac3a891eb2e75054e085810d18c103160c6818b0af60314216840a818b5a2c45d80c4827703cc0758fae825f11fc221802682571c0401a410989b6140c27f83088207054c01340ff833a006a067c0590bca0ab407f860b01370674191405980b2007409783a9019e4fcc3718a4300ea040c16d85ed013e026c0954103825e007402c8355019e1d541d493f305925444bd6872503d259ba067c2f1025e007402c95b70ae6040c2d882c9075206ec19b85b502121c44b8e88c1237e530c2f783cb019d0426178810302da04bc02c8355003a5ea4084812f00b20d5400e83a905920c1400184990d1604ec49d41bb85e205b4263812f00b20d54164801d0752174439798c3060a5fdc32682a10bde0c741e5935910c105b6097805906aa0b2400e83a902da0cdc2e892130e5e5c5cc61416d825e007402c91b30b5e08bc2f785e1020621342d840598206007409780590f1a16c41ea82b7098e0aac15e85ef067e5b8c418833a80b3007401d82f10b625ccc02c83370b620e442f981bb14c211ac31f85ae80b317cc0b681d7003a174409798c305e20cac26383bf025e1cbc40f85af0d6e1e2c37b80d100b20decb9741d7803a3f6c097416d803a5ecc097c12f020616c4271801d06960e2c0b682f10776075c1ee82bd08d60aac19f85ef10620f240ba8629071a038a0ebc16d05e2040cb9985b082db040c2d882ff0206086417681d70ae6007409783ad0b62138c1a58117058661cc0b68336843319640ebc12f020616c4271834b0716075c1788219066e5fec36788d30a5e230c23598670b5d08660eb812f0206007410c86290e3a0bb210cc12f003a0eb494f86b130da16bc39b81d705e2040c2d883bb04321bdc15e80d1067e0aacb0c85ee83af007424f812e83a7029440a416dab120f22097c4c70656040e01d801c804f040c1668b1302060b34013816d03a6096427c918b1ac1009e08182cd1ab213c42e080272a62358a066c511104d009e16681031626033463a802705bd033616681030999009e166810303a609642f08001004e33fc0668711059e1e240b483a7116a094446988c3025e356419684c30b761214a58412f82060b340138cff00020f44b7180cd0e2213c4167889104c24c42013c2cd02060acc0b682cd0206009c0eb83351aba17840b682cd02062c4c27881d304b2590c36784f318ea179c1e698210216201c4058637237e48c440286a129e647ec908812f069a304c0c5931130960992097c103059a13c41e685e70a9e1374068818f0cca04bcbcb8c1283af17840e982590b7a03343888103059a13c416785bf16261e240b48d592c2a5bc4242880d10221644431850f2a2619a2013c335059e040c16681d7077e074c12c8d5d0e8a05b401385e10f5a13c43d888d32bee51149f8876d2ea105b60e982cd02d9033608182cd019a0ace6b08103059a13c415982ce819b0b340e9816d059a040c19a8d5d0bbe074c12c85bd073a2c4c7eb80cd2c92230446581d718ea46fc3f38103059a074c12c98212c7633fc1178cc4866b0b3c08182cd09e2074c12c85132b2605b430188d304a10b3e16681031ab60cd416784f9859a040c50984f0859f0b340e9816d059d0b7e1568cc4859f074c12c82cd020635841ce8d5b2f0e201c8df986519fe0bcc12842cd83a6096416682df059d11d62e0962e85bf0b3439f82df128a08ac0e98259032215e459142df859a074c12c957b03ae11d44a287d729721cfca5282df0b5217040c88b2116462ca457a839d0d4e02d223ac2cd03a60964167c191059d0b3623a82cd0fae074c39f82df0cfd11d6a5c82cc862f02b4a6f42d9b0fa4492166c2cf03a6096407d8475021607bc18b96b72c86201c16687cd237e0b642ae953d03ad074e01d81d2899b0ae458941d382062c4c0e982b9236631d20e9c1d3020600ec27841d383a61f5c08184cd198a0ab40818b12899b040c6ac84cd09f2358229fc513275513e60818b130a2a599463a44cd8fa2074e28385fe82070b0408181d317e62caa20ec19b06a70d9478b430d86a60c320e9c2bd03a60b0455c41d3877613e420e82592a4a133408181d30582474419e97fb0a7e1ea4594453f91a60eec266985b2dde2bd220ec41d09f313e416083bb099a))) (q (ReplayFast.packedGroup 6 0x1ec1b283a7001e09b417380d2801f003c08b80630a02131c266824900f60d9433d806f01320e9c25a82f905d20bf402191b7018e0b6cb288073061609ac23e82ed0ede1ba2037c09908120e9c12486c500de5b5400f83d109fa4954b50407b822e003c03184cd098e140403d80e501b60364019867b01ce4b7a072c063099a1454263407b8576045c0078063098e0954266851501b6036428080e501e201ec07940f181ce06c2072d799018e06c2031c00f025a03940a8806281cb11ac284406380c6184407297991e2e01f41f940e58676018c09682550c22003c08b800701ca03c47cb81b101d603ce23b84732f6207d4843908103ce418a078c67b01cf010c29840e5800e0eb405e976b0361018e10381770259003e0078207025a0924110800f040e04b4124806306ca0544073975d22b5018e072867b00c5039e072867b001e04b4103836502a203c407a83d104c23704b7140e5801e1844096820701ca5e6409d96d302a1039612486110012001c1e797b1006609b41b283ad22b61e82007c1172522003cc0280e505da5d1407380892ec6002407993bb07a2131c124803302660d9415d8467087a0fe49f8920a81e7003c07397631f0d03be16985530a9e411a073c00f00ce131c0bb84cc81cb045c948800f098e1334077824901ca1804073806906ba36a2073c11701125d8cbd8854703b2119c13682bb0ee20fe410683ad01ce09da077c249271610cc21897632f6209b4138837324aa482a072c5e3001e0d9426384cd04925cfc044942300da54b41dc856a801f045c072800f0bc6018c1b284c7099a0e9c12493290c020d74c1280ef0eee0dec488849281df1db43b786510bf200dcbbc85c508324b7c142406381ca039c1e58531085a6092007c0e5022e0bb40078365099a131c0378063023e03bc079836f0af2046424c411f8cda1dbc9d8812e80c7045c007836505da039494884cd049201bc12882e907a25cbc1cd8e9b00c604ba037c06f0642179c28a80d3028618e4c3e400f81ca039c1e5968b1176003c298411989c2039404c811701ea039c0a88365098e133412482a105f2047c0908119236e4b7c01184c108f50a8639a85bf2c42150c28b83b9082e1ddcae9802282a30cec1b240e781ce03d415982bb0542131c0ec80892f3201a40a88fcc85430acc07980f509c20394150982485670acc07a84e10f42039c07a867b1fa10ace07980f51e2d045e1d2849909ea045c1b284b30675045e08b807f056602441a58f1689eb16fc08b844b264e0bb208bc1170a0d0d4e15f8c14822f0acc048811700fe04b4235833b06a50d2e07880f51e89045e26384cd04920acc04885e709e2036406d811701820d2a278c3d12f7a063a08bc4cd098e0acc04880d901b6045c1a5c03306ca06c407880ed1db5045e2668261022e131c1e885e70b8212bc25e913723bd045e26384cd04920acc04880e501b20f4406d816d079e045c1a5801f05da0b340eb9138822f03041b283a70cc2045c1a5c34b025d0f3e09d803306c90d2ea4e981f24150ace16082b3057e0e9460b42b3857e0b0460582bb08120acc308833d012214c4083811f169e0644b5b8807237e0f3c3e5953d183d0d2622582ec85770bbc15d834a85df0bbc605834317fd0bbe1a682ee856734dc1a48c1c81cb0acc77580e501ea3bb2159c07b05650c5e350831689db3d5c2298f7489d7114c78c44e3898e09c430984cc89bb3b742138ede89b33c6c2138f1888f30ae41608478854b2d3c1528b7889a70b045ff44cf857e0fca266c2c103ed13261608323855a0c8a263c2bf05720b045f244c38d9e307a24fc7cb0425127668182bb1805126616082bf182d124e04c83c901b912362f1926e89030ee46d4447f81ba01bc500446380c20c549b3443d887a15442494247831a091a230d4c30a4d117e2f3805888b7116c85084272129116e2228453212109ae2f1856b2a5a16542fe42298b7e09aa0fbc22903ee2ada106c5430a264e8c9e041ff841a103c0d3911903fe438a1f9c2c107e5110622093b688b311042c4442f888210ba013c45b004d114e22c802681030204013444f89d6009a226c461004d112e2bf8026888f113c0134445889a009a221c44b004d10ae2238026884f1114013441388c6009a207c45f004d0e8e3418026865b109c19641398d4204e213cc3cd0745096612c8686823b047413c438182d612320d5c5b903550b861ca82e086eb0dd41c043bd99860ef2205c61f0939030e1bc80c288133d74067434b86960d1c5fe43df8b8a4a3c01e91c887bb4d3cc85803686731914452429f8026220213fc2ed2ebe08aa133c2ed29e208aa00fca7d003d069e2298026829b13742c784d8803f007c06ac2c100b1007e02c83f7029a007c13380d50e2646cc15c847881ab016400f83f70b9617a43a9878d0a260a7c0d380d5081d099e00f83b300b24a5c0a684db0216099c09389bf0201099e00f814d09b60ecc0858059252e17a43a9933b0a2603ec3e286050b96099a0a6ca7d003e05342f4833907aa09fa0a6ca7d019e007c02c83390c1606740a643cb83de1a3a0dcd33b0a2606e219cc33900b10e962c28026871b1ffc176955304550e2e07d805886f701bcab1433f8e9a22a219dc60b00b10cde12483a1078a0e1a19ac5c104e244c4264432da092154c8bc42af80ce) (q (ReplayFast.packedGroup 6 0x19e33b867c808b00ec1108045236600ec2e7806702fe223ca4280b907fa60c2033c0452366179c2e783732ede062c03380bf25c1019e9898045236600ec03380d93061019e02283a9270e0dcc2f3818b01f20804bb7931301ba01bc280837700ce00ec35580a706ca198c148949d0205029e02285cf0bce46cc03383b106e6062c1d4938701f2080403785012ede0ddc98980dd0d56034c01d817d018a029a069c17b2662040a062c063026e068456682bd155d029e2f3976f0d5607ba037c0450b9e4b82022c04500de034c19d406f808a066408a83690752521401d8067014e01bc06285150e7207d49a8954f001e046c78b90710412081a0fac51500ce00ec2168075001e046c7e8907104f62ac41048f1682372ad412740c5808a066408d83a9290a00ec0fa406f808a066408d83a9290a00ec03781f4814f011401d930d00ce066408d83a9290a07d40cc82f905d20bf408d81152ca20ea4a4285c50bce1ce439591b70616141c2fe877708fa0a7403b9350808b00ec03180c5041a00ec1138059008a2adc05381f50a2a0fba0fad83125fa248a053c03b041a03141138059008a2adc05e82b7155d01162e285e7014a00ec10a821f0446029c05e80452efe07d483440a7843e08541f88365014e60ac8314227841a00ec02c8067044e0eb4172841d156a0bba113c05900ce083401d98310f2a1b0c4b78f20818b00ec90982272492179c03380c50175089e01d822180c60162109c5c506fe0de41f3817e841b01bc06980bb00ce179c01d98310f2a031209bc3db05aa2ada062c5c5098e05f406281f5026d031606281378d8625bc51682fe818b0d9419286c312de069417f40bb8b8a179c05d40bf8b8a179c05f8731095e0fc407c813711c60312100d2770a6a04720cbc4ab009614e4c53406780ce01a43cb9763251d019e2f393510316019c1b9976a81a7034c0ce805881a700ec384806f80760eb48d9820100b2034c0ce820d013601bc01d819727d24d2c2e584fa841b01640ce803b003508061d6803b0a2a066c0078201040f0fbc55b4201807614540fbc2bd03ed07d63bb85fc8203040407941f3832206745d441d18cd61a4ca4e92a9022607420f7c4d9004e111c84841ed83da3d642138f6683db111c013915683cf199c23141e583ca3d44223914e83cb009c2138f5e83c7157ca6741d98bee1f220e8c23504264df2099c8a50a72004630681330022496a0e2c52d202906c68178f0b040640d20bbd155088e3d5a0b3c167088a104c7b140538bc64e2c0298da882cf3dcc223917482a7054c7aa84531ee5054e013841322c505460a88f63084e3d520a8c027088e454a09dc76b0ad104ce307841b091d04b634c828282432f3c085811f9a3e04345ca411982a60a0a08bc4451e3504262758f1e81ab035400d84c900b10406085818c81e7007406a83b2803b0164079825302021e4c00e4101878a1bc42e6401d80b200743e685cd0756040415c8282820303d42d583bf07320e5c162824901ca0d0c08885050bd6144c2f094f30ba6234c0b6882d118607b4aa4839e81f71f3400e40f580b203d415f834481eb0164bce80fb00f603ce156833080f70d5c1e181e5237a18743b5825a80cb039407d80e7032203fc032807f021601eca488167100246fc160860501e501ee07d85c702621ffc8e0853d053e012c07a406581fe064408580e500ca0d0c2be96e103e6462c31b94450e2213142c386a111a6171cc25807b0a26470443388a1053e0b34045850b03dd01ee2be81f3098a03ec03d87cd0aea0cf4115971921c216b207fc0fb01fe1f4c03d40ff83220394baf83f701fe0b0408440ff8e5a172428987b9053e228429e804b01ea03ec2798509210a4094a96814f0be23c7207ad7cb0a1613cc03f869a81cf06341cc40e581ca039c07f80f501e20e4a07fc0f1073103d607886ad0b9903c60c8805881cf039c1cc818d00b1039e07280e701e21abc2be85cd072a15e4bc38227100e007c8df80f3aa7a0bd2078c51f0726151426f9821100e46fc02c80fb0f9a54f429d40e7a2b6040435c80e70a3e0e4c2a284df076e20da073c0e70b3a0f941cc40e78daa15f42e683b70511039602c80fb0fa6456c093801700b213cc7f9850900b203ec3e9807b1fde1dcc40f847881b7078c0e8401d807603ec00e402f895614e2014c35b0cca102c0f2802f309600a434486b281a701640ce915b101e484c2e5406f80de13da03dc6b90b020d0c26d406f81ee0c22032c343069a0fea031c2bf099e01bc2668063001e0b042638515169e019460e96271022233406980db074e01ea06dc249079a0e1ca77913681a70b2403dd86517fd019628a8b4f0f16170c03283af116a2ffcc0d880d10c601ec1ba87aa80f709243c588b520b20c5c60a406f857e1334031800f079a01bc1f982c1182e30743c5874f169e131c1248065040222d43c79059183e134c35b8c15072a0b44b0980d1100e130c0e2406f87e61334031800f00de239417684c70a2a08bc1608b4f17fe0e742de918b29820d4c40888cd08961404202406f801e198c2668c17187a0ad45f58515045e2d5441c849c80c7003c031860730620b940ce81910549018e07f819d032201bc263400f80c6131c266800f033a0644037c5150481003e03184cd098e092400785e709e1003e26684c70492) (ReplayFast.packedGroup 6 0x5c30a859f0b4a168c0ec8075064a1db49398dcb0ad21c0423282811b79016e00c81610057005c06280cf05ae167c2d285a30b3217f40ec8db500b6034c0a782fd1c263914015821d040638fc43f8e2c8057016c31e802b036e206c9339269113e4d5471a847108ca38fc4628e388033005c2d285a30b3e16642fe867300060e143c580b90032031406782d9024e4eac13a80a71b6a03ac6e840a78322058405340c582ae056c6da4019802e02e42d285a30b3e16642fe867300060e1400c80c504da005c1bf82af262103163c586c3018a076c0968191021637e2062ce4102ae382200cc01706fe006205cc0170b4a168c2cf85990bfa19cc05c80c50a621dcc06785410305033e6fc81611b5d031600183850b3e16643c585a305b2049c9d5827512de37140b08e408173005c2cf85990bfa16942d181d906fe11b423980b9018a0066c0a803d00320f9a062c0170b3e16642fe85a31bf2380c0b18dff0eda15a4707854f0ffd02e608396db0305029e3c5812d0d86371204dc73900ad023600b83ad29f101be19686fd01dd019616682190029016623e810280af492400b403b82c240aa010c515002d007603680692a59006e0b887770fe6087c0d4401780b2035400e860b0716006c3ff803b01e6040407382b9055a03ec00b80e506d6019406b83a1053e008431b982123161a844059137105e015c1708111035e5e3417540578742161c2d683c700ad019600e803b0202006c30580e701f603cc1c587ff01ca035c01096e10c6e462c38886f900ca0d0c0539647089501967f787771fe9015e90f82490496010c292402185ea044400b857c803b064406280f28037007c00e819d032203cc01d808d0036026a00ec01d058202e200ec60b004217ac00b801f07161f4c1e3803b003a0404072851300ae01bc2ba82f52dc2462c38883072f920192037c51307161f4ca9e94c323f615f42d687412dc2462c12485690f4e1c4405397c90d55015e00b860b007603942898247003a0e54080838b0fa617ac00f88d311ae20243f2982102e60bd42be858d0b1613cc3678343058a0a2a010c017003e0e2c01087d300760074080818d0322015c08d816f05ea21c42be405785c6129c26288713041008603780cf002e035c2f580212aae484cac484970926015c3fc40d781fe03ca069c1651c6102d615c8b168153113422181a71e9d017e1ce95491192229c43188c1246246fc35387870b7605a424284e50d9e178431791fb06da530c4d394ff10f61bfc26a80a90856155402f80d7265e10ba051c0590e7e028c05a80d315e22c2402c87d7002a037c58794a12f7e2b2a06fc94500b1034e05a816b024e060c02c87d729aa534c1d081390d86407205ad4b900b1028e05180d300b20054b1b873f01a2090c59e40a380b258dc06894b9128a034c00a85bb02d202d457f8b490f12178436789a7033e21ac4168523014502d60b5810d00b258dc06880150b760aa435380b504862c02069c0d3003e15e40ba40d38632016406987d7061e12a4b1b924d1402007c0b581271176024c1b19423157a007c2548187118e0654298876f0a0e23e432a40d396a6016200ac0590bce005458a80d3160e55ec0ba94a70af22cb2069c0d315ee005458a8059128a2ccc2f394a70bae2cb2069c059002a52e458a401580b200545098b32802b034c57b8015166a016407a8839160e2a8c172811481a701640698aa32ca20ea40cc8b2d290a010c2bc817507920aac57240d381a6064c00a8b350f26037c1a3834f160e2aec1868114802b016400a80f081bf2ccc2de883907760e3c4818059080622cc250855b0c6a041c5968711321e08ac2ef817908221a5432f80de81eb005459a80591072175c5518111165a17140ba851301ea0dcc25f948481eb17142379311023a5acc947401587aa01641db8137056e2b4400a8b3303260d1c18984a1107e2cb430180f504cd04de02c8aa326964fa43118115856e2b4207ac0590af22d4c59640f18cc62c1a058cb33155602c456c40d388122cca053c0170b0d01ee1248869051d017631981b2802f005c2f697e301a9005e06a805d002e5d7c1ac83cd00f5023e01480e280f701641f083a1014d017606980d5002e5d7c01d80f50b7a01ec02c918b11ee091c08086370d42017404782ad05d5023e06a807b002e239413f805901a65d7c01d80f5231623dc1239821100e46fc2de81010c6e1a8402e808f06b2177cb1d81153096190412587af05321d04078411580b20afc206408f86665c64183405d874200ec07a83cd0492023c02e80e3069a0d0203dc0d5022a0e2c03d81bb00b1045606a803b01ea034c08a811bac86016208ac5db05c6005c47285190bbe035401d80f50b7a034cb1d833b11a613bc40494c081e307ac13c40d381a603c407940d380b2031601d819d0171005e00b80d48173006c1914017802e016401d819101e9029e15c84a6802f00ec07a979d07161f4c05c813f06b24d6c00b975301a20cec29d8059048e0e54c329787100e204436785e1237e48c446682b9134e58ec15f815f0baa176401483d2802f0cec00b80590a3e462cb2196b70ade114440381f1237e029a05cc33b2f3a00ec1c587d30a76005c07a8059045615e428f918b2c8618dcb5b856f08a21a84403808f237e5c6429340a788c21472037c01f0309)))) (q (q (ReplayFast.packedGroup 6 0x122424581e1086a008a002c0fd088e03f40308005089a45ba002c06102ce00140308150800b018407e80050ed6111c8c0400581fa01842238e9f01020014421941b017e033c3be400581fa111c0308005006a04ac3bb877502fd04ae80a81592279020607e844700c2001401a90eb02660854095808131bd04ce2238e9f017e033c8c0412b8a424054099812b22f904ce74f80ef24bd00d622386452882629c875804b006a45f4040c771230100d680a81c50e0200d40fe8081273a071c167917a81fb01840b380fd0eee3dfa07ed92d1e9102fe0cb8338814f012c07e91c931a10186030800907fe054a030c66f23d6503c0854009801202fc0a380a724a204cc0d291270412494489380c3089a461c25581e3000a0184a41838d0aa6414a030c66701e6169c2b09053062a01844128883028a10ec80c8843233906960998009017e051cc859263000e629c13284ab020104ce05f91630cde503c821990b0a92029c928911b0012030c0a381130abe0014099869303fa079c38091670ee245aa099c64728ea4394380820303cd044e079833f091255ac08981e0801302fc0a380a70012141c226915e801310e4079813303aa0024003925b03ba183420f925f043d051e75a8e910c8a0c42053c0bf1eaa3dcc322866f014e57d421140a78c8a3714c859263000e109413284ab014d02fe2098f551b8a103c7b681a51ef6210c77e80bf018612ac0f18005055203cc2d38561028e3c3205fc64f0ca6108c00480070872077405f41a5881e3db46e281a5000a15940f18679299e04cc92d800703a9078e06184ab03c506962078f6d1b8a1a0438082a1018612ac9288f3d0552152407981e90b4e06942b0828d1e190aa61c694830aa63c32150cdc50d02212479887210a4249440d280351dfa10e40798133826643a214cc22b129e0bb2148c40f089a3dda146c70103cd091e0788024848b493414681870dc908fe0a986ef22ca009c7ba4229847e09141ad924c80f7494403d41ed8e2a07b20bbc2a1084e05da08dc0f30236144c0ec400b8e1e507c0058246842307cc00a41e585320a4209dc6f5032206745bc40a98a0e02a407384fd273e04ea054c0e709fa0794298948d0a0e00dc054876b086e503c10841e58eee141c0978037055261e2084c1090826009c84a41178826045a008c1e50872000428980f301e2169c0088423114a001c11441e5a19a107c05984210c1a57d4097413b8896079407982af0276069a159c0f305650abe07982af025e02cc159c0f109cd0abe05390cc83cb1ffc06f40a981520792154c10108720f72152c25b0a0d0a860bb80271ec90a7e2a78f6485330a642139134853310a42158298852f010c06b41af8202046c2898507095606ba148c291227504ee06f81f102750a462299132834f069c2078290834f0a5c22181a722a10a5e14b915c853b0a74213845320250a768088445201d0a662229132852f109c8b64291888a114c8a7422981e208a400488a2851f030c8f6428b89ca13cc00a428581e60a12144c51304cd0a16078853e8503059c37c86ef04f745dc2238f74817f03cc92f4017817e005a0e8c1d1002d07660ec801680a7014c00b40bb8176005a13cc537002d095e12b801684d709ac00b42778902005a13acda9002d08a6114801684cf4fac00b4265891a005a12dc475002d095623f801684a7127c00b425185ca005a127c2f1002d092e1958016848f0f7c00b424184ca005a11ac335002d08be9178016844f1f1c00b42218ca2005a0eac1d5002d087e36d8016843b1c0c00b4219852e005a109d291002d084622a8016841b295c00b42078e7e005a100cb53002d071e0e3801683eb192400b41f186ba005a0f5c593002d076e512801683770b2c00b4095812a005a0dbc901002d06ce4108016835f19cc00b41a99426005a0d0c8bf002d067e1f880168337066c00b4199876a005a0cac603002d063631c8016830f198c00b4185918e005a0c0c7dd002d05fe2a6801682fb225c00b41799246005a0b8c9d9002d05be524801681d303a400b41658c76005a0afd90f002d056e500801682ab055400b414fa262005a0a5d913002d04e6b1b8016826f4c9c00b412da90a005a08ed4a5002d046eaa28016822b527c00b410da9f6005a085d351002d0416947801682074c3400b4101a652005a07fd31d002d03ee970801681eb4bcc00b40f38bc6005a078c5bf002d03be2f3801681d7140400b40e78fa2005a072c7cb002d037e300801681af17f400b40d58bf6005a069c5f7002d033e2fa80168197171400b40c58b86005a061c5c1002d02e6340815308261bac27640b7871e14ba053c0170bc61bb43b581b880bb008c16382110209010e3eb8016806354c400b402b82ae22e200cc0170b3e16642fe85a50b4619cc01580192d2e0dfc988402b802e166400c817f0302010c05b82128033167c1bf8019005600c4061803d1126000c1c187350609016e096819112dd00c600b859f0b4a168c2cc85fd03b200ac239801900060e0c1b0980531360bf429e97a08057005c00c82d70b3e16642fe80c5019e00ac02d93ad02960bf46d88dc900621ddc6e14031802e18542d1803103fa08146dc8075064a014c9394031802e185431e859f0b4a168c0ec8673014e36e432e9737113e499c02e81b704aa00c40658dac814f) (q (ReplayFast.packedGroup 6 0x1c02681270186138400f85f1006a18b4265848300d6034405089510ae232741818c7881430e943708295012f06445d5406b8e0e152a005c03d06c600e407383610a0e1db43b98001001a001c026812701e6002c050404d82f647ac0bc854a8017141c25a85f10c5a5be2003c03d06c2141c01c876d0ee6000400686c70016001c0398414801700e4000850701e600f400791b306c21db43b9800d01ce0d6c1b1803b24b605ec00580a10a361cc4b7c400b8016141c8d980e724b605ec002800101e6003c08490f30186138400f856103b2120c257875901a2013418f86a9163a0c0c08f404d80fe067427683a50ec5003606180f30a26618c3d3828f001a228201ec03d009a1db402180910076000c283806b0212020455b82b703260aac5578a95041e2ac2035c50701a6024425c84ab00d603cc2b69863014e12d2035c0f30ac20762001c0f302fa000c283404d81e6086401d8091002100f604880f3007605fc283801080771ddc15280de807301342834023810e0214011402b80563bf201ac2330121009e31580271f8a46847f19101012e097c0708816804f11141d18fbd223e43bc8c081b50dd6204c8c186e72bd24df2012ce29028a414401a80eb0072415c012904b0cde4994a0c990b000e3c44079811324de009cc539044804b0514828803501d600942238f10804b00e482b814520a200d40758491004a08e411b8231208240cc81b8427208a50cc0208f931f6613a47e74039828a414401a80eb08a611142099045209617c47884035828a414401a9057017200ec788847308da411482586310cb602fc8198039007a4174294850d02a6086c102854f208240dc9b0905e807b051482880b900763c442399045017e40cc01c803520ae11b48258631007a3fac295815d2082054c2a7876920bd00f605f903301720514828803b1e2211b48258473208a00d482b803d026601ac81b820501b504ce01d8f11007a02fc81980b9028a4144236904b08e6411401a905703fa036e01c865b0c624aac3fd889f05ae48ac11d84410a4215e43f68126817f00ec78880bf20ba0fac06d40bf817e3fac0ab902a817f00ec78880bf0466036e8208163205502fe01a814520a202e401d8f110e2211b4c0280bf07c60be43c140bf828a414401d8f11017211cc388814a817305142839050806b0514828820300763c42007c4b9025a04141d4802f08010026225829880070afc001845f0319000e004800f03fa0afc001803508920e9422582ed06ce0af458b400f801200040018035025e016425b84b90036003c25582650691006e02c81fd0035003e02c812f029e09c2004c00f01860024021811c8013002401a81fd089207440c2844b074a08ac3f6827f081205540938d9d0eea1b3c44c4009806a000c061812f00b203ac25b800900f7112c1c6404d8186047201ac1fd0266009607580908037138c09a400f81d603d2001c1c70006003c3918138801f000c004c0f301860a5a001c0350036000c92881fd2ce23d1a001c1fd006a00240fb87510006003c0fb824902d9003e0e686a50395000e0fb8003018607f41aa82e7004a5cbc00783a5053500d600d800924a200d49a794cf29064364026822b0fda0bb424a84b4809b02fc0d8855308a6104c7ad403583fa024401a86750c2e03cc026801b0012030c14b925100f6039c0fd407ba4a207fc0fb80b90e4e01ec12484bd0e2d02e635f80b9047d00d602681ad003649449cf91eb03c200d4372869d02d901360d6801b24a218349cf91eb240a00d614981f7008607ea00dd25103fa506433786930c8e006a004c1fd26d20022009c0c3026d00260fe824524a2036c00484b70962192c009804d3016073ca2087db0d66099433c8223290608ac0a88208802749440fe824504b50026009845d006a07f412292511e8e50f4004814f009a073c17d81df0346089c0af859b0e46520c0c74009806a50f425581fd048a0ffc004925101b6030c138820b04ba078c3a880f30b4e15841f641e383fa0d441538ac6806b49440fe824501b6183432791eb052611740f181f700861de2009c0130c1e49ac33a801f0dbd004e8798007002649ac079925103fa091406d8425006a49ba0fbc1fd03ed0826890820906e1088e207822306e10916036824484b71a3479d86fd0c850916234960284835fe49c8423b878209d2101c4770a0d06c60d885531eee44a410190fe81ef333c6c08d6b01ee2c7210fc28b0433030c06a42158086096a0f3c46525d507765cc8d3707ea34c208bc1171e3e111c85041d582b64d2c1f6831c838f03bc0c641c585da0664115415982b22a92058c219007a23f47d9810a815702c40e280af01562f1a0e2c0b1015e324a0d2c0ef1f66022c0c48013048100661bc8018832f503c9e6810a806f032c92e4011806e0044097417f8186035a0bec6190f0a0cfa0b3c0870ead056658b8b3b167a20e457c402d805a2a7a0a9c45910ee110205fc0bf082606c20a8c44d0522103c2a98f0a828f0a242ac88fd00b1051627080de8267030c07d40c98d7a0324082412b82fa050a090c0f90092008a08fcd81033a2d2208cc1d1048a08ea087c18903160f44bdc4047808e012c08240938086024a07ec0cf0d520462067c11f05ae043c09040bf9e0a114c7854081833a06440228b4e80c305e4138854a806b) (ReplayFast.packedGroup 6 0x64c2dd880310f20c4c0558aff107a20fc39a91bf101205cc083815f146205d456194a902622d24072961d004a015403c97f303f500160278b3b07ae06dc5a4800b2ca22bfc08882ed0e3a0a14251896f05660012027c00b002a013c3a48811119a59a4404883f056e0c4c15e8ad9161e2b0c07188ce809f002c00a804f155659a446091bf00a62a742eb82b715360a0c15e82ab152a2a640e9921880a7061c026404f836e013c2908051019603ec270800b002a141c24282b706062b64068805704a206fc05e84150021014600586cd0029013e15b82ab15b60084577404daff62ab2014d7fb167900260a380088017016c0d4800b00a62d24028802902e20134556402981de013c000800b1692014c03583d102f2221c06c805d2366092415e8aad00ca2b142de8b0100520722035c00b05ba013a032c3a70e6a224432b405d809e002c1f4401781de0fb40bc80d9110e030c06a80170fe10146005804f00a201bc55640518326013a005c05300d60194005804f07ae000402880d102f20aac09d400b81de030c06a80d7009e0f5c00080130162002c02c876b06ce0172005d1b3001606cc2a5406580d600040328103002601b60588109032e07ba032c06b00ca014c02780012ff61b3c15b805111a6236c06887e900da0e4415e852f009e0aac530807105062a5454e808f153101c6404815d2d6d01b60bc88ce80d703bc07f805280a3113c1dd83d700d60144176848304c9019607781bb00a703bc032957b00e2014c8d9818d009e0adc1d28ad280a703bc0c6804f07ae014c030c3a50035014e027806d00c20d1c029406181de0634027806d074a0182038c1db00c901b60d4804f00ca01b4027806fa3660fa2036cb3d155a064c3a4885d10120bcc41f8313162101ae0eb97fb0d9e235c3f2814c80cb071c02e4053951a014a030caa5059e02da027c1c7009e01762258174809f55ec013804f163e016e061803080a72a745849627161d013e013804e80a3113c3df404f809e2c5c0e383a4809f03bc581805105da071c00083bf0202013c93781af0a26138413384830916122425686cf297e21f444e80d10f4e04840304051838e112a027c0ef05860402026c0eb09a1010e065931a807b0394385403b8236040201cc0191c7900de00c80e8806b06445cc402d8a6600b400a402b81c20c6a013c0ef00860684049833d000e0d641b1835f0442009c07a813902b60f1c103894f2ede006410e968b11765fcc1908255018e00ac19b803b04c602ac01a8327094a070201ac0ef0086024c0038221004e068410381c5014615e4552402781de010c0d0809306be00dc09380070442009c01c819929d61b0c01a403b8d863e2c02d8f8c807303bc01380430342024c1af8037000e08841b183590306186c20380392e72037c06b819929d611dc2ca86c3015e508407e80531f863eb41028fa6807300dc013802b81de024c1af80430342060c003822106c6101c03e8127033253ac36180fd0055009e07780430342024c1af8037024e001c110836306b204e40ad80f5078e253c00c968f2776027c01381830c36101c067807d0d4e00aca4586c3301a2502013c0ef01260d8c09c93bb078e5b3c003801f0dca010c0d0835f006e049c1108039004e09bc80f402782c21b947fc8f8b004e189201cc6e51dfe3bc4137819105bd00de0778093000e010c1068037267615643b4846502c900de077851300860834078809306be001c0d0824f11420a243b481e6806b3ffc02d901c804f02b403e82ad169500767c885511f75006e370819d012d004607780450d2200441f68189021e02eca03809500ae1ce4094808500e601c41b0826880231a4406588bb2d164c6c06484872bfa03e498187392f4e0d8403a8268801b2c245cf8d4d07ea3512003c00d01be00ec003800d025e02441b1801105da069c020808b00d21db403740118076001c006812f034e01040458069003a09da006c00700760034048836306c2112c1d282ed0566009c008801a804f0034048836308960bb4159822d03fa00d4003803b0082569405984b91f66022c212849100a20074013401188960bb415983a5002200dc05a8c790042090426b829c806f0acc14a82c10042076c0ac401b8db20cbc5734011803e0d22006c01106920034003803b003e1b9408b831d04f611142098f64801b141c0068043000e00ec02c80c3096e047403d400d82f2141c01d8007001a0d2402c84b701e607a41148280801b001c01d8059097212dc30980070076016425c84b7006e003400d4037800e00ec02c84b9096e016413884e305fd004e077800e80230854283400d896e12ea003c00700171c8ca41810a800f00ec079803d06c20d6c003800b001a17c4159803500da07c4a0f822f272200dc12b80df283e022c05480650dae07e41ec831f03220a0a006c007007600440038012801707ac003c03d06c2141c01c876d0ee600040068007024e002c026806b0b42122c25684af2ad601dc050804f00b9028636b870e80d700f401c876d00020d842838773001a001c09380f300d61c3c0ec8561021d01ae07981d90ac212d2026c507096e12e425582348017001c01e85070072000406180f300161584026943f06c2141c3b68773000200341b1803b01420422026c03d06c600e407383610a0e1db43b98001001a))) (q (q (ReplayFast.packedGroup 6 0x5dc372811902f1006e002802700c5003e07780050352009c00e800f008a02440449805031a043c01e819d032207cc00f8bb2801f001400181a9004e006c007819d0322040c1098bb31752007e0128bb0803703bc00e80270186063406b80b101164e44020801b0ee2150c030401d81de070a00dc00d00d2022c020816303c9003e07780050352009c2838087010a0034007801b003a032c02187590fe2036404e401d800a06440ce81f317625994141401b800a00340c8819d0352009c02b81f31762009414386a7176605e41309219040203940fa80f909ae5bfca8e901c801f00140068191033a009c00783c9050e21bc04e400f833e121c0a195fd011a61f2003c00b000e000c013800f003601140b781b706b60d84348876d003a1b9418e809501f20f8c25182ed2e8a058414f8f80803b03bc022818d004205e4443827901b21d7c1e48023008e016200dc00501de000c0078007031a06440ce81a9004e007c0f98bb10eda0ca401282872cca045401b803517660f444438283003600f42eb96e31711003e00280ef000e06340ce8027021e0624952818b07da09ac0ea940706e60df417682592f32008c119809904da0074096802c800703bc0028027000606240c583ed00e603741b98099025a06740c88286800700140778077087e000c003818d005206a4013819d003e032c022810302de06dc1ad869100321dcc00a800f004205e413c80d10ac2169c2418005033a001436794bf077e0892007c4650032011403b809510ae03e4939809b02ce003a001c1a9001a10fc03b8003003e011408192650a0e1dfc23687bb01f2026c180824c803f00140c8819d004e2ec40f98287004a094c5d9400381de001401380770186063406a92512906498c001823d0101003607792a503aa019a005c00d0015003e07780cb02ca15846428042801b007c06580310352009c007800d000a00ac07b80210acd00ae0028025057231dc010804e804b001436785e1090a00ac17b401f819600c40d48027001e003400ac0051b0235b4b3282ad19020084668400f81de032c06a8029007205c4007806c8017009400680ef004e007c0d4803b001635b40c6802900720134019834901de0634159933b03720052019c3a51ae9007e00280270062080400f934b0282030c17680330af20a8a01dc0271766080400f8bab0af20bb2019c0e5007a61f47d04025800a009416080ef000a00a40d480270066063401d803f07ea013e1398004807f03bc002839d031a009c03186910bc206a40bc80d1007e115c124808f1a620efca9e857711a61a8440496d53042340201fc0050b7a189cb784033800a009c03187ad000e00cc928804f0d9e1b940338077007d013e077925107da221c01fd40f047900ce002802700c606a422582ed2af600cc01f8567000a590ca9e88d310120654b138c78807f23d40024033800a55ec3d68029007206a40138033077e0ef469b824907920774a91804d30960e9c1b386a1070218da019c00500fe001c3d681a9004e00cc36786e5112a019c79188d3027a0acc045803f074a126a019c0ef000a00a401c81a9004e05e444382490792034406c81bd2f3620248fc803b0d0a013406095230b1a0d9c0198389019e05ca026c0ef0186035c0c6876b009a1d0cc6e404d81de030c06a818d022e116c25580410b4e3ecc0d28563031100ee00286cf0bc21eb407b8d6b02f203440a44025800a0b04012402981de138410f4025800a03bc0d4802705720a1c031828302f2023c0688b9904860efc5d48685031a120c1a4803b074a2eaa00ac0ef01860354000811702121584a1f40118196030c108400d85820012005c083000b009c002801105da0094077800500522bcc00685e100220bb4005801530ce0e5c4609845237e2b84a9e83ed027e2c0a014c005001a002c00a8029162e16cc0268b1d0d4e017c54f83a9025a02940d5885f10c646fc464914b29e5013600881db05d900a6077800500220bb4006800b002a144cb288101153e141c2dd805f163a5fb439d86a102ca0ffc23288470ad2217c3a088ec802300140d48b1d00522a7c06580ef01aa002c283800d0d9e00140d48b1d00522a7c00580150b721a9c2ef854900221e6cc2288c115c248c434f8178802300140d48b1d00160e241cb819b15e659440084029801a002c02f8014804b076c58e400d800a009c58f80e5021a06041008005004e2a7c58e8787003e07d43648175000a2c5c00580150b7605a414584852cae0332002c0ef000a031407380d6800b002c00a80052cd223048df804f009a003455281b7005100360058015000a59a446687e911961f9c027816b03260c4c0128055001a085c15e830d157901360058015000a59a446488630b721a9c028804d032618dc083800b002a1cd43e18542809b0144b28800b002a0014b3488c1237e0804026405180a2002c00a80052cd223048df805515365fec0294055801600540029669119a1fa415b8313057a0aac5648af11566038c56e405180160054002966911961f9c028802500a60804556405381de03c40058015036e205415580a515de1d6408288870d9500960c99820800b00145878025155609441584025800a2c3c0c38b490776013c59d800b002a21e415b8aff11ee2b62002c04f1676002c00a830f076e0d1c00287671556) (ReplayFast.packedGroup 2 0x3bc0c8819d000606a4013811f1766040c0b78015003206348d980130a96016413e80170ee2342c0f68d748013050401e4001800a03bc0c88027035206745d8800f003600343dd80f900061eb401286cf042200440c680d701aa000400e8125024600bc0048177048e1dac372862102550076025804900b2)) (q (ReplayFast.packedGroup 1 0x40818019000a0c7437280130d22092c3bf92f5304d004e0818507002605da002c005001a1eec0bc80d9085a210402c869100fe03b426e4011800a) (ReplayFast.packedGroup 0 0x58007001e000c013800d0f7603e400d80090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40985 : (runProg 6 (evenMask 217) (s40985,get4 s40985 0) p40985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h64 h72 h79 h80 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7202,(R u1 Z3 1)⟩,⟨Z991,Z4513,Z991,Z991⟩,⟨Z1723,Z5342,Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u108 108),Z6196,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z160,Z3738,(R Z7434 u80 80),Z160⟩,⟨Z1167,Z4691,Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z5463,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,Z6516,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u72 72),(R Z7556 u64 64),(R u65 Z447 65)⟩,⟨Z1353,(R Z4837 u72 72),Z1353,Z1353⟩,⟨Z2067,Z5599,Z2067,Z2067⟩,⟨(R u49 Z2895 49),(R Z6764 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4295,(R Z7790 u64 64),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5110,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2253 44),Z5752,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6879,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z7296 u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z1007 24),Z4546,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1760,Z5373,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R Z7455 u80 80),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4758 u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨Z2734,Z6588,Z2734,Z2734⟩⟩,⟨⟨Z505,(R Z4047 u72 72),Z7606,Z505⟩,⟨Z1389,(R Z4859 u72 72),Z1389,Z1389⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨(R u124 Z2973 124),(R Z6788 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z796 12),Z4347,(R Z7836 u64 64),(R u12 Z796 12)⟩,⟨(R u93 Z1528 93),Z5132,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R (R Z6945 u64 64) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R Z7352 u64 64),(R u65 Z65 65)⟩,⟨Z1039,Z4587,Z1039,Z1039⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z6332 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3873,(R Z7484 u80 80),Z292⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4794 u72 72),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1969,Z5530,Z1969,Z1969⟩,⟨(R Z2783 u120 120),Z6676,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z558,Z4162,(R Z7704 u64 64),Z558⟩,⟨Z1415,(R Z4892 u72 72),Z1415,Z1415⟩,⟨(R Z2185 u108 108),Z5670,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,(R Z6817 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z923,Z4414,Z923,Z923⟩,⟨(R u29 Z1568 29),Z5158,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6000,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R Z7015 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R Z7398 u80 80),(R u1 Z102 1)⟩,⟨Z1128,Z4652,Z1128,Z1128⟩,⟨(R u44 Z1836 44),Z5436,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 Z356 24),(R Z3979 u72 72),Z7523,(R u24 Z356 24)⟩,⟨Z1328,(R Z4815 u72 72),Z1328,Z1328⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨(R Z2835 u120 120),Z6723,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4260,(R Z7747 u64 64),(R u44 (R u12 Z583 12) 44)⟩,⟨(R u124 Z1454 124),Z5089,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2230,Z5715,Z2230,Z2230⟩,⟨Z3044,Z6850,Z3044,Z3044⟩⟩,⟨⟨Z960,Z4452,Z960,Z960⟩,⟨(R (R Z1653 u80 80) u88 88),Z5314,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6088,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3327,(R Z7151 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z7214 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z995 24),Z4518,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1735,Z5351,Z1735,Z1735⟩,⟨(R u49 Z2496 49),Z6216,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3758,(R Z7439 u80 80),(R (R Z188 u72 72) u76 76)⟩,⟨Z1191,Z4704,Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z5468,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2663 124),(R Z6532 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z465,(R Z4022 u72 72),(R Z7563 u64 64),Z465⟩,⟨Z1357,(R Z4842 u72 72),Z1357,Z1357⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5606,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6771,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4314,Z7804,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨(R (R u44 Z2263 44) u60 60),Z5781,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6893,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7305 u80 80),(R u1 Z37 1)⟩,⟨Z1018,Z4551,Z1018,Z1018⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6292 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3830,(R Z7462 u80 80),Z256⟩,⟨(R u24 Z1209 24),(R Z4763 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1950,Z5508,Z1950,Z1950⟩,⟨(R u56 Z2749 56),Z6608,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z509 u76 76),Z4132,Z7621,(R Z509 u76 76)⟩,⟨Z1396,(R Z4866 u72 72),Z1396,Z1396⟩,⟨(R u44 Z2150 44),Z5645,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2979,Z6793,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,(R Z7847 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5139,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z5890,Z2329,Z2329⟩,⟨Z3208,(R Z6958 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7364,(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R Z6343 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3877,(R (R Z7488 u64 64) u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R Z4800 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5535,Z1974,Z1974⟩,⟨Z2787,Z6696,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z570 12),Z4168,(R Z7726 u64 64),(R u12 Z570 12)⟩,⟨(R u12 Z1421 12),(R Z4903 u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2189,Z5679,Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z6834,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z929,Z4426,Z929,Z929⟩,⟨(R u93 Z1583 93),Z5164,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),Z6020,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3294,(R Z7030 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z7405 u80 80),(R u65 Z116 65)⟩,⟨Z1140,Z4666,Z1140,Z1140⟩,⟨Z1848,Z5442,Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z364,(R Z3990 u72 72),Z7531,Z364⟩,⟨Z1336,(R Z4820 u72 72),Z1336,Z1336⟩,⟨(R u39 Z2035 39),Z5571,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2839 u103 103),(R Z6730 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4272,Z7761,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),Z5093,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2236 u108 108),Z5720,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3082 124),(R Z6855 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z969,Z4471,Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),Z5318,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2420 109),Z6108,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z7180,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7251,(R u65 Z24 65)⟩,⟨Z999,Z4527,Z999,Z999⟩,⟨Z1750,Z5358,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z6232 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3763,(R Z7444 u80 80),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1196 u88 88),Z4731,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R u124 Z2674 124),Z6552,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z476,(R Z4028 u72 72),Z7583,Z476⟩,⟨Z1368,(R Z4848 u72 72),Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5612,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z6778 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z788 12),Z4322,Z7810,(R u12 Z788 12)⟩,⟨(R u29 Z1504 29),Z5121,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z5802,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6928,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7318,(R u1 Z41 1)⟩,⟨Z1025,Z4564,Z1025,Z1025⟩,⟨Z1799,Z5385,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z6308 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3849,(R Z7466 u80 80),Z267⟩,⟨(R u24 Z1213 24),(R Z4785 u72 72),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1956,Z5519,Z1956,Z1956⟩,⟨Z2769,Z6624,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z522 12),Z4138,(R Z7631 u64 64),(R u12 Z522 12)⟩,⟨Z1407,(R Z4871 u72 72),Z1407,Z1407⟩,⟨Z2161,Z5654,Z2161,Z2161⟩,⟨(R u124 Z2986 124),Z6801,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z894,Z4368,Z894,Z894⟩,⟨(R u93 Z1536 93),Z5146,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z5968,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),Z6987,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7376 u64 64),Z88⟩,⟨(R u93 Z1083 93),Z4603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5421,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3881,Z7496,Z300⟩,⟨(R u93 Z1293 93),(R Z4804 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),Z5541,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2796 56),(R Z6712 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4182,Z7735,(R u44 (R u12 Z575 12) 44)⟩,⟨Z1440,Z5078,Z1440,Z1440⟩,⟨(R u44 Z2198 44),Z5696,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3030 124),Z6840,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z933,Z4431,Z933,Z933⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5177,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2365 109),(R Z6044 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),(R Z7071 u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7412 u80 80),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z4671,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z370 24),(R Z3996 u72 72),Z7540,(R u24 Z370 24)⟩,⟨Z1343,(R Z4826 u72 72),Z1343,Z1343⟩,⟨(R u39 Z2039 39),Z5579,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u56 Z2846 56),(R Z6749 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z693,Z4278,Z7774,Z693⟩,⟨(R u29 Z1483 29),Z5100,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2240 u108 108),Z5733,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),(R Z6862 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z980,Z4486,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5325,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u44 Z2453 44),Z6136,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3357,(R Z7192 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,Z7278,(R u65 Z28 65)⟩,⟨Z1003,Z4532,Z1003,Z1003⟩,⟨Z1754,Z5367,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6252,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R Z7450 u80 80),(R u65 Z221 65)⟩,⟨Z1200,(R Z4754 u72 72),Z1200,Z1200⟩,⟨Z1940,Z5489,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,(R Z4042 u72 72),Z7591,Z495⟩,⟨Z1382,(R Z4853 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z5623,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2968 u60 60),(R Z6783 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z792,Z4342,(R Z7817 u64 64),Z792⟩,⟨(R u29 Z1508 29),Z5127,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z5816,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),(R Z6936 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7344,(R u1 Z45 1)⟩,⟨Z1035,Z4571,Z1035,Z1035⟩,⟨(R Z1813 u103 103),Z5398,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6316 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3857,(R (R Z7478 u64 64) u80 80),Z282⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4789 u72 72),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1963,Z5523,Z1963,Z1963⟩,⟨Z2779,Z6664,Z2779,Z2779⟩⟩,⟨⟨Z554,Z4151,Z7697,Z554⟩,⟨Z1411,(R Z4884 u72 72),Z1411,Z1411⟩,⟨Z2180,Z5662,Z2180,Z2180⟩,⟨Z2990,Z6810,Z2990,Z2990⟩⟩,⟨⟨Z908,Z4396,Z908,Z908⟩,⟨(R u29 Z1555 29),Z5151,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5980,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,Z7004,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7390,(R u1 Z92 1)⟩,⟨(R u24 Z1107 24),Z4619,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1832 44),Z5430,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2577 49),Z6380,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3885,Z7516,(R u79 Z340 79)⟩,⟨Z1321,(R Z4811 u72 72),Z1321,Z1321⟩,⟨(R u39 Z2000 39),Z5550,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u39 Z2807 39),Z6718,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z579 12),Z4188,Z7739,(R u12 Z579 12)⟩,⟨(R u124 Z1446 124),Z5083,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2207,Z5708,Z2207,Z2207⟩,⟨(R u124 Z3034 124),Z6845,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z945,Z4444,Z945,Z945⟩,⟨(R u24 Z1617 24),Z5185,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6064,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3314 u120 120),(R Z7094 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R Z7418 u80 80),(R u65 Z130 65)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨(R Z1865 u108 108),Z5457,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2615 113),Z6496,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4006 u72 72),Z7544,(R u65 Z434 65)⟩,⟨Z1347,(R Z4831 u72 72),Z1347,Z1347⟩,⟨Z2045,Z5588,Z2045,Z2045⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6756,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z714,Z4288,Z7785,Z714⟩,⟨(R u93 Z1488 93),Z5104,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5741,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6873 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z986,Z4496,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5331,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u108 108),(R Z6176 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3378,(R Z7198 u80 80),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3433,Z7207,(R u1 Z11 1)⟩,⟨Z992,Z4514,Z992,Z992⟩,⟨Z1730,Z5345,Z1730,Z1730⟩,⟨(R (R Z2487 u80 80) u108 108),Z6200,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z164,Z3739,(R Z7435 u80 80),Z164⟩,⟨Z1186,Z4692,Z1186,Z1186⟩,⟨Z1871,Z5464,Z1871,Z1871⟩,⟨(R u56 Z2634 56),Z6520,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4013 u72 72),Z7558,(R u65 Z452 65)⟩,⟨Z1354,(R Z4838 u72 72),Z1354,Z1354⟩,⟨(R (R Z2077 u103 103) u120 120),Z5601,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),Z6766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z722 u77 77),Z4296,(R Z7793 u64 64),(R Z722 u77 77)⟩,⟨(R u93 Z1495 93),Z5113,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5768,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6880 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R Z7298 u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z1008 24),Z4547,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1761,Z5375,Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3799,(R Z7458 u80 80),(R Z244 u77 77)⟩,⟨(R u24 Z1206 24),(R Z4759 u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1947,Z5498,Z1947,Z1947⟩,⟨(R u56 Z2736 56),Z6592,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4048 u72 72),Z7607,(R Z506 u76 76)⟩,⟨Z1391,(R Z4861 u72 72),Z1391,Z1391⟩,⟨(R u44 Z2139 44),Z5638,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z2975 124),(R Z6789 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,Z7844,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5133,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),Z5855,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,Z6948,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7357,(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),Z4588,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1819,Z5407,Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R Z6336 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3874,(R (R Z7485 u64 64) u80 80),Z293⟩,⟨Z1254,(R Z4797 u72 72),Z1254,Z1254⟩,⟨Z1971,Z5531,Z1971,Z1971⟩,⟨(R Z2784 u120 120),Z6680,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4163,Z7707,(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),(R Z4893 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2186 u108 108),Z5671,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3012,Z6830,Z3012,Z3012⟩⟩,⟨⟨Z924,Z4416,Z924,Z924⟩,⟨(R u93 Z1580 93),Z5159,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7022,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R Z7400 u80 80),(R u1 Z103 1)⟩,⟨Z1131,Z4654,Z1131,Z1131⟩,⟨(R u44 Z1838 44),Z5437,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2588 49),(R Z6400 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z359 24),(R Z3980 u72 72),Z7525,(R u24 Z359 24)⟩,⟨Z1330,(R Z4816 u72 72),Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z5558,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6725,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),Z4262,Z7754,(R u44 (R u12 Z584 12) 44)⟩,⟨(R u124 Z1457 124),Z5090,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2231,Z5716,Z2231,Z2231⟩,⟨Z3051,Z6851,Z3051,Z3051⟩⟩,⟨⟨Z962,Z4462,Z962,Z962⟩,⟨(R Z1654 u88 88),Z5315,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2409 109),Z6092,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,(R Z7162 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7240,(R u65 Z21 65)⟩,⟨(R u24 Z996 24),Z4519,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1736,Z5352,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6220,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3759,(R Z7440 u80 80),(R (R Z189 u72 72) u76 76)⟩,⟨Z1192,Z4707,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5472,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,Z6536,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z471 12),(R Z4023 u72 72),(R Z7565 u64 64),(R u12 Z471 12)⟩,⟨Z1358,(R Z4843 u72 72),Z1358,Z1358⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5607,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z6773,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4316,(R Z7807 u64 64),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1501 29),Z5117,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z5782,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6902 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R (R Z7306 u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z1019,Z4552,Z1019,Z1019⟩,⟨(R u39 Z1770 39),Z5381,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,(R Z6296 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z261,Z3843,(R Z7463 u80 80),Z261⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4766 u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1951,Z5512,Z1951,Z1951⟩,⟨(R u56 Z2750 56),Z6612,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z510,Z4134,(R Z7622 u64 64),Z510⟩,⟨Z1400,(R Z4867 u72 72),Z1400,Z1400⟩,⟨(R u44 Z2151 44),Z5646,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2983 124),Z6795,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4364,(R Z7850 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5141,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R Z5894 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z6965,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7369 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1823 44),Z5418,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2554 113),(R Z6344 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3878,Z7490,(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4801 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5536,Z1975,Z1975⟩,⟨(R u56 Z2792 56),(R Z6700 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4170,(R Z7729 u64 64),(R u44 (R u12 Z572 12) 44)⟩,⟨(R u12 Z1425 12),Z5074,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2191 44),Z5688,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3026 124),Z6835,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z930,Z4428,Z930,Z930⟩,⟨(R u93 Z1590 93),Z5172,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z6024,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3296 124),(R Z7033 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7406 u80 80),(R u65 Z117 65)⟩,⟨Z1141,Z4667,Z1141,Z1141⟩,⟨Z1850,Z5443,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6420,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z3991 u72 72),Z7534,(R u24 Z365 24)⟩,⟨Z1337,(R Z4821 u72 72),Z1337,Z1337⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5572,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2841 56),(R Z6733 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z671,Z4274,(R Z7762 u64 64),Z671⟩,⟨(R u29 Z1473 29),Z5095,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2237 u108 108),Z5723,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3083 124),Z6857,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z970,Z4472,Z970,Z970⟩,⟨(R (R Z1658 u80 80) u88 88),Z5320,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6116,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3341,(R Z7187 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7259,(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),Z4528,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1751,Z5363,Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R Z6236 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3764,(R Z7445 u80 80),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1197 u88 88),Z4732,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1931,Z5479,Z1931,Z1931⟩,⟨(R Z2677 u120 120),Z6556,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z478,(R Z4030 u72 72),Z7584,Z478⟩,⟨Z1369,(R Z4849 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z5615,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,(R Z6779 u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z789 12),Z4326,(R Z7811 u64 64),(R u12 Z789 12)⟩,⟨(R u29 Z1505 29),Z5122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z5806,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z6931 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7319 u64 64),(R u1 Z42 1)⟩,⟨Z1029,Z4566,Z1029,Z1029⟩,⟨Z1800,Z5388,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z6309 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z3850,(R (R Z7467 u64 64) u80 80),Z268⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4786 u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1957,Z5520,Z1957,Z1957⟩,⟨Z2770,(R Z6628 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z528,Z4146,Z7688,Z528⟩,⟨Z1408,(R Z4874 u72 72),Z1408,Z1408⟩,⟨Z2170,Z5657,Z2170,Z2170⟩,⟨(R u124 Z2987 124),Z6803,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z905,Z4374,Z905,Z905⟩,⟨Z1552,Z5147,Z1552,Z1552⟩,⟨(R u45 Z2334 45),(R Z5969 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),(R Z6991 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,Z7383,(R u1 Z89 1)⟩,⟨Z1091,Z4604,Z1091,Z1091⟩,⟨(R u44 Z1829 44),Z5425,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2558 113),Z6360,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3882,Z7498,(R u39 Z307 39)⟩,⟨(R u93 Z1299 93),(R Z4806 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1996 39),Z5542,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6713,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z576 12),Z4183,Z7736,(R u12 Z576 12)⟩,⟨Z1441,Z5079,Z1441,Z1441⟩,⟨(R u44 Z2199 44),Z5697,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3031 124),Z6842,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z934,Z4434,Z934,Z934⟩,⟨(R u93 Z1594 93),Z5178,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2381,Z6048,Z2381,Z2381⟩,⟨(R u124 Z3303 124),(R Z7074 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R Z7413 u80 80),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z4672,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1857,Z5452,Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3998 u72 72),Z7541,(R u24 Z372 24)⟩,⟨Z1344,(R Z4827 u72 72),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5580,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6750,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z694,Z4280,(R Z7775 u64 64),Z694⟩,⟨(R u93 Z1484 93),Z5101,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨(R u124 Z3091 124),Z6869,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z983,Z4487,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5326,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2459 u64 64),Z6148,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3359,(R Z7194 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z7285,(R u65 Z29 65)⟩,⟨Z1004,Z4534,Z1004,Z1004⟩,⟨Z1755,Z5368,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6256,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z7451 u80 80),(R u65 Z226 65)⟩,⟨(R u24 Z1202 24),(R Z4755 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1942,Z5492,Z1942,Z1942⟩,⟨(R u113 Z2719 113),Z6572,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,(R Z4043 u72 72),Z7592,Z502⟩,⟨Z1383,(R Z4854 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5632,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2969 u60 60),(R Z6784 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z793,Z4343,Z7833,Z793⟩,⟨(R u29 Z1509 29),Z5128,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z5841,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R Z6938 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7345,(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z4572,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1814 u103 103),Z5401,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6317 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3861,(R Z7480 u80 80),Z283⟩,⟨(R u24 Z1218 24),(R Z4790 u72 72),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1964,Z5525,Z1964,Z1964⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z555 79),Z4152,Z7699,(R u79 Z555 79)⟩,⟨Z1412,(R Z4887 u72 72),Z1412,Z1412⟩,⟨Z2182,Z5665,Z2182,Z2182⟩,⟨Z2991,Z6812,Z2991,Z2991⟩⟩,⟨⟨Z920,Z4402,Z920,Z920⟩,⟨(R u29 Z1557 29),Z5152,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z5988,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,Z7005,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R Z7391 u64 64),(R u1 Z99 1)⟩,⟨(R u24 Z1108 24),Z4620,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z1833 44),Z5432,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,Z7517,(R u79 Z343 79)⟩,⟨Z1322,(R Z4812 u72 72),Z1322,Z1322⟩,⟨(R u39 Z2001 39),Z5552,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2828,Z6720,Z2828,Z2828⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4254,(R Z7740 u64 64),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u124 Z1448 124),Z5086,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2209,Z5710,Z2209,Z2209⟩,⟨(R u124 Z3035 124),Z6846,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z957,Z4446,Z957,Z957⟩,⟨(R u24 Z1623 24),Z5186,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u45 Z2385 45),Z6068,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R Z7127 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7419 u80 80),Z141⟩,⟨(R u24 Z1154 24),Z4687,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1866 u108 108),Z5458,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2616 113),Z6500,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4007 u72 72),(R Z7545 u64 64),(R u65 Z440 65)⟩,⟨Z1348,(R Z4832 u72 72),Z1348,Z1348⟩,⟨(R u56 Z2046 56),Z5589,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6758,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4290,Z7787,(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5106,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2247 44),Z5742,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3100 124),Z6875,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z988,Z4506,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5335,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6180,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3385,(R Z7199 u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z7209,(R u1 Z18 1)⟩,⟨Z993,Z4515,Z993,Z993⟩,⟨Z1733,Z5346,Z1733,Z1733⟩,⟨(R u49 Z2490 49),Z6204,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3741,(R Z7436 u80 80),Z177⟩,⟨Z1187,Z4702,Z1187,Z1187⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5466,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2652 u60 60),Z6524,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4015 u72 72),Z7559,(R Z455 u77 77)⟩,⟨Z1355,(R Z4839 u72 72),Z1355,Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),Z5602,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z6769,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z767 79),Z4306,(R Z7795 u64 64),(R u79 Z767 79)⟩,⟨(R u93 Z1497 93),Z5114,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5777,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3105,(R Z6882 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R Z7299 u80 80),Z35⟩,⟨Z1009,Z4548,Z1009,Z1009⟩,⟨Z1762,Z5376,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3823,(R Z7459 u80 80),Z247⟩,⟨(R u24 Z1207 24),(R Z4761 u72 72),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨Z2743,Z6596,Z2743,Z2743⟩⟩,⟨⟨(R Z507 u76 76),Z4126,(R Z7611 u64 64),(R Z507 u76 76)⟩,⟨Z1394,(R Z4862 u72 72),Z1394,Z1394⟩,⟨Z2144,Z5641,Z2144,Z2144⟩,⟨(R u124 Z2976 124),(R Z6791 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4351,(R Z7845 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5136,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),Z5862,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,Z6951,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z7361 u64 64),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),Z4594,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1820 44),Z5410,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2551 113),(R Z6340 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3875,(R Z7486 u80 80),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4798 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5532,Z1972,Z1972⟩,⟨Z2785,(R Z6688 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z567 12),Z4164,(R Z7711 u64 64),(R u12 Z567 12)⟩,⟨Z1418,(R Z4896 u72 72),Z1418,Z1418⟩,⟨Z2187,Z5673,Z2187,Z2187⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨Z926,Z4420,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5160,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6012,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3291 124),(R Z7026 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R Z7402 u80 80),(R u1 Z104 1)⟩,⟨Z1138,Z4655,Z1138,Z1138⟩,⟨Z1845,Z5438,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6408,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z361 24),(R Z3986 u72 72),Z7526,(R u24 Z361 24)⟩,⟨Z1332,(R Z4817 u72 72),Z1332,Z1332⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5566,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6726,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4266,Z7755,(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1460 u76 76),Z5091,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2232,Z5718,Z2232,Z2232⟩,⟨(R u124 Z3079 124),Z6852,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z967,Z4464,Z967,Z967⟩,⟨(R Z1655 u80 80),Z5316,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2411 109),Z6096,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7244,(R u65 Z22 65)⟩,⟨Z997,Z4520,Z997,Z997⟩,⟨Z1737,Z5353,Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3761,(R Z7442 u80 80),(R Z190 u72 72)⟩,⟨Z1193,Z4708,Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z5474,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2668 124),Z6540,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4024 u72 72),Z7580,(R u12 Z472 12)⟩,⟨Z1359,(R Z4844 u72 72),Z1359,Z1359⟩,⟨(R (R Z2082 u72 72) u120 120),Z5610,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2939 113),Z6774,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4318,Z7808,(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1502 29),Z5118,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),Z5797,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6912,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7312,(R u1 Z39 1)⟩,⟨Z1023,Z4556,Z1023,Z1023⟩,⟨(R u39 Z1784 39),Z5383,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2523 49),(R Z6300 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z3847,(R Z7464 u80 80),Z262⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4767 u72 72),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1953,Z5515,Z1953,Z1953⟩,⟨Z2754,Z6616,Z2754,Z2754⟩⟩,⟨⟨(R Z511 u76 76),Z4135,Z7625,(R Z511 u76 76)⟩,⟨Z1402,(R Z4869 u72 72),Z1402,Z1402⟩,⟨(R u44 Z2152 44),Z5652,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2984 124),Z6798,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5142,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z5956,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z6966,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7373,(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z4600,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1826 44),Z5419,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2555 113),(R (R Z6345 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3879,Z7493,Z298⟩,⟨(R u93 Z1287 93),(R Z4802 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5537,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6704,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u12 Z573 12),Z4171,(R Z7731 u64 64),(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),Z5075,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u44 Z2194 44),Z5691,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3028 124),(R Z6838 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z931,Z4429,Z931,Z931⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5173,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2363 109),(R Z6028 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3297 124),(R Z7053 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7409 u80 80),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z4668,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1851,Z5445,Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z367 24),(R Z3992 u72 72),Z7537,(R u24 Z367 24)⟩,⟨Z1341,(R Z4824 u72 72),Z1341,Z1341⟩,⟨(R u39 Z2037 39),Z5575,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u56 Z2843 56),Z6740,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z682,Z4276,Z7770,Z682⟩,⟨(R u29 Z1475 29),Z5096,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2238 u108 108),Z5724,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3085 124),Z6858,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z971,Z4475,Z971,Z971⟩,⟨Z1659,Z5321,Z1659,Z1659⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6120,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3351,(R Z7188 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7260,(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),Z4530,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1752,Z5364,Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z6240,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3765,(R Z7447 u80 80),Z194⟩,⟨(R Z1198 u88 88),(R Z4752 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z5480,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6560,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R Z4031 u72 72),(R Z7587 u64 64),Z491⟩,⟨Z1380,(R Z4850 u72 72),Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z5616,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R Z6780 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z790 12),Z4327,(R Z7814 u64 64),(R u12 Z790 12)⟩,⟨(R u29 Z1506 29),Z5125,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z5809,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R Z6932 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z7326,(R u1 Z43 1)⟩,⟨Z1030,Z4567,Z1030,Z1030⟩,⟨Z1811,Z5389,Z1811,Z1811⟩,⟨(R u49 Z2527 49),(R Z6312 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z270,Z3854,(R Z7474 u80 80),Z270⟩,⟨(R u24 Z1215 24),(R Z4787 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1961,Z5521,Z1961,Z1961⟩,⟨Z2777,Z6656,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z550 79),Z4147,Z7691,(R u79 Z550 79)⟩,⟨Z1409,(R Z4875 u72 72),Z1409,Z1409⟩,⟨Z2171,Z5658,Z2171,Z2171⟩,⟨(R u124 Z2988 124),(R Z6805 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z906,Z4378,Z906,Z906⟩,⟨Z1553,Z5148,Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z5972 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z6992,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,Z7386,(R u1 Z90 1)⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨Z1830,Z5426,Z1830,Z1830⟩,⟨Z2574,Z6364,Z2574,Z2574⟩⟩,⟨⟨(R u39 Z310 39),Z3883,(R Z7500 u64 64),(R u39 Z310 39)⟩,⟨Z1304,(R Z4807 u72 72),Z1304,Z1304⟩,⟨(R u39 Z1998 39),Z5544,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2801 39),Z6715,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u12 Z577 12),Z4184,Z7737,(R u12 Z577 12)⟩,⟨(R u124 Z1443 124),Z5081,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2203,Z5700,Z2203,Z2203⟩,⟨(R u124 Z3032 124),Z6843,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z936,Z4435,Z936,Z936⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5181,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2382,Z6052,Z2382,Z2382⟩,⟨Z3306,(R Z7080 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z7415 u80 80),(R u65 Z128 65)⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨Z1860,Z5454,Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4000 u72 72),Z7542,(R u24 Z373 24)⟩,⟨Z1345,(R Z4828 u72 72),Z1345,Z1345⟩,⟨(R u56 Z2042 56),Z5586,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6751,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z695,Z4286,Z7782,Z695⟩,⟨(R u93 Z1485 93),Z5102,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2243 44),Z5737,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3093 124),Z6870,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z984,Z4488,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5329,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2469,Z6156,Z2469,Z2469⟩,⟨Z3373,(R Z7196 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R Z7286 u64 64),(R u65 Z30 65)⟩,⟨Z1005,Z4535,Z1005,Z1005⟩,⟨Z1756,Z5371,Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6264,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R (R Z7452 u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R u24 Z1203 24),(R Z4756 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6580,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,(R Z4044 u72 72),(R Z7596 u64 64),Z503⟩,⟨Z1386,(R Z4857 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2128 109),Z5633,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),(R Z6785 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z794 12),Z4344,Z7834,(R u12 Z794 12)⟩,⟨(R u29 Z1510 29),Z5129,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z5842,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R Z6941 u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7349,(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z4583,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1815,Z5402,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z6320 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3866,(R Z7481 u80 80),Z290⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4792 u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨(R Z2781 u120 120),(R Z6672 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4155,Z7700,(R u79 Z556 79)⟩,⟨Z1413,(R Z4888 u72 72),Z1413,Z1413⟩,⟨(R Z2183 u108 108),Z5666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,Z6813,Z2992,Z2992⟩⟩,⟨⟨Z921,Z4403,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5155,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z5992,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3259,(R Z7008 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R Z7396 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),Z4650,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6388,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3946,(R Z7521 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1323,(R Z4813 u72 72),Z1323,Z1323⟩,⟨(R u39 Z2002 39),Z5553,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2831,Z6721,Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4258,Z7742,(R u44 (R u12 Z581 12) 44)⟩,⟨Z1450,Z5087,Z1450,Z1450⟩,⟨Z2215,Z5711,Z2215,Z2215⟩,⟨Z3037,(R Z6847 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z958,Z4450,Z958,Z958⟩,⟨(R Z1629 u64 64),Z5192,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6080,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3735,(R Z7421 u80 80),(R u12 Z158 12)⟩,⟨(R u24 Z1155 24),Z4688,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1868 u108 108),Z5459,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),Z6504,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u72 72),Z7552,(R u65 Z441 65)⟩,⟨Z1349,(R Z4833 u72 72),Z1349,Z1349⟩,⟨(R u56 Z2047 56),Z5593,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6759,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4292,Z7788,(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5108,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5745,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6876,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z989,Z4510,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5340,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6184,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3395,(R Z7200 u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7210,(R u65 Z19 65)⟩,⟨(R u24 Z994 24),Z4516,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1734,Z5347,Z1734,Z1734⟩,⟨(R u49 Z2492 49),Z6212,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z183,Z3756,(R Z7438 u80 80),Z183⟩,⟨Z1190,Z4703,Z1190,Z1190⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5467,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2662 124),Z6528,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,(R Z4016 u72 72),(R Z7560 u64 64),Z459⟩,⟨Z1356,(R Z4840 u72 72),Z1356,Z1356⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5603,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6770,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4310,Z7803,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5115,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5778,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6886 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z7303 u80 80),(R u1 Z36 1)⟩,⟨Z1017,Z4550,Z1017,Z1017⟩,⟨Z1763,Z5377,Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z249,Z3829,(R (R Z7460 u64 64) u80 80),Z249⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4762 u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1949,Z5502,Z1949,Z1949⟩,⟨(R u56 Z2748 56),(R Z6600 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z508 u76 76),Z4130,Z7618,(R Z508 u76 76)⟩,⟨Z1395,(R Z4863 u72 72),Z1395,Z1395⟩,⟨(R u44 Z2147 44),Z5642,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2978,(R (R Z6792 u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,Z7846,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5138,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5868,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3207,Z6954,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7362,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4595,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5411,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6341 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3876,(R (R Z7487 u64 64) u80 80),(R Z295 u72 72)⟩,⟨(R u29 Z1267 29),(R Z4799 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,Z5533,Z1973,Z1973⟩,⟨(R Z2786 u120 120),Z6692,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4167,Z7725,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1419 12),(R Z4897 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2188 u108 108),Z5675,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3020 u60 60),Z6833,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z927,Z4422,Z927,Z927⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5163,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2360 109),Z6016,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3293,Z7029,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R Z7403 u80 80),(R u65 Z115 65)⟩,⟨Z1139,Z4656,Z1139,Z1139⟩,⟨Z1847,Z5441,Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z363 24),(R Z3988 u72 72),(R Z7530 u64 64),(R u24 Z363 24)⟩,⟨Z1335,(R Z4819 u72 72),Z1335,Z1335⟩,⟨(R u39 Z2034 39),Z5567,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6729,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z586 12),Z4270,Z7760,(R u12 Z586 12)⟩,⟨(R u29 Z1468 29),Z5092,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z5719,Z2235,Z2235⟩,⟨(R u124 Z3080 124),Z6853,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z968,Z4470,Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),Z5317,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6100 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3337,(R Z7173 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7248,(R u65 Z23 65)⟩,⟨Z998,Z4526,Z998,Z998⟩,⟨Z1749,Z5357,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6228,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3762,(R (R Z7443 u64 64) u80 80),(R Z191 u76 76)⟩,⟨(R Z1195 u88 88),Z4730,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1920 u103 103),Z5475,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2669 124),Z6548,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4027 u72 72),Z7582,(R u12 Z475 12)⟩,⟨Z1360,(R Z4847 u72 72),Z1360,Z1360⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨Z2942,Z6775,Z2942,Z2942⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4320,Z7809,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1503 29),Z5120,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z5800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6916 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7314,(R u1 Z40 1)⟩,⟨Z1024,Z4563,Z1024,Z1024⟩,⟨Z1789,Z5384,Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R Z6305 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3848,(R Z7465 u80 80),Z263⟩,⟨(R u24 Z1212 24),(R Z4784 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1954,Z5516,Z1954,Z1954⟩,⟨Z2768,Z6620,Z2768,Z2768⟩⟩,⟨⟨Z512,Z4136,(R Z7626 u64 64),Z512⟩,⟨Z1406,(R Z4870 u72 72),Z1406,Z1406⟩,⟨Z2156,Z5653,Z2156,Z2156⟩,⟨(R u124 Z2985 124),Z6800,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z883,Z4367,Z883,Z883⟩,⟨(R u93 Z1535 93),Z5143,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z5964,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z6984,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7375,Z87⟩,⟨(R u93 Z1082 93),Z4602,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1827 44),Z5420,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2556 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3880,Z7495,(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4803 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z5540,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6708 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4172,Z7733,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u12 Z1430 12),Z5077,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u44 Z2197 44),Z5693,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3029 124),Z6839,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z932,Z4430,Z932,Z932⟩,⟨(R u93 Z1592 93),Z5176,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6036,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3300,(R Z7067 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R (R Z7410 u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z4670,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,Z5448,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z3994 u72 72),(R Z7538 u64 64),(R u24 Z369 24)⟩,⟨Z1342,(R Z4825 u72 72),Z1342,Z1342⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5576,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6748,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z692,Z4277,Z7771,Z692⟩,⟨(R u29 Z1478 29),Z5097,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2239 u108 108),Z5732,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),Z6859,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z979,Z4479,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6132,Z2435,Z2435⟩,⟨Z3352,(R Z7191 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7271 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z1002 24),Z4531,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1753,Z5366,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z6244,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z7448 u80 80),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R Z4753 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z5488,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,(R Z4032 u72 72),Z7588,Z492⟩,⟨Z1381,(R Z4852 u72 72),Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z5618,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2967 u60 60),(R Z6782 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z791,Z4336,(R Z7816 u64 64),Z791⟩,⟨(R u29 Z1507 29),Z5126,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5810,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),(R Z6935 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7331 u64 64),(R u1 Z44 1)⟩,⟨Z1031,Z4568,Z1031,Z1031⟩,⟨(R Z1812 u103 103),Z5397,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R Z6313 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3855,(R Z7477 u80 80),Z281⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4788 u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1962,Z5522,Z1962,Z1962⟩,⟨Z2778,Z6660,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z551 79),Z4148,(R Z7696 u64 64),(R u79 Z551 79)⟩,⟨Z1410,(R Z4883 u72 72),Z1410,Z1410⟩,⟨Z2179,Z5661,Z2179,Z2179⟩,⟨Z2989,Z6807,Z2989,Z2989⟩⟩,⟨⟨Z907,Z4384,Z907,Z907⟩,⟨(R u29 Z1554 29),Z5150,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5976,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,Z6996,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7387 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1098 24),Z4616,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1831,Z5429,Z1831,Z1831⟩,⟨Z2575,Z6368,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u15 15),Z3884,Z7514,(R Z321 u15 15)⟩,⟨Z1307,(R Z4808 u72 72),Z1307,Z1307⟩,⟨(R u39 Z1999 39),Z5545,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2804 39),(R Z6716 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4187,Z7738,(R u44 (R u12 Z578 12) 44)⟩,⟨Z1444,Z5082,Z1444,Z1444⟩,⟨Z2204,Z5701,Z2204,Z2204⟩,⟨(R u124 Z3033 124),Z6844,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z941,Z4442,Z941,Z941⟩,⟨Z1606,Z5182,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6060,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3309 124),Z7087,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R Z7417 u80 80),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z4676,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,Z5455,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6448 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z375,(R Z4002 u72 72),Z7543,Z375⟩,⟨Z1346,(R Z4829 u72 72),Z1346,Z1346⟩,⟨(R u56 Z2044 56),Z5587,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2852 56),Z6753,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z696,Z4287,Z7783,Z696⟩,⟨(R u93 Z1486 93),Z5103,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2244 44),Z5738,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3096 124),Z6872,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z985,Z4495,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5330,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,(R Z6168 u64 64),Z2475,Z2475⟩,⟨Z3375,(R Z7197 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7289 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),Z4536,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1759,Z5372,Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7453 u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1204 24),(R Z4757 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨Z2731,Z6584,Z2731,Z2731⟩⟩,⟨⟨Z504,(R Z4046 u72 72),(R Z7604 u64 64),Z504⟩,⟨Z1388,(R Z4858 u72 72),Z1388,Z1388⟩,⟨Z2133,Z5636,Z2133,Z2133⟩,⟨(R Z2972 u60 60),(R Z6787 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z795 12),Z4346,Z7835,(R u12 Z795 12)⟩,⟨(R u93 Z1527 93),Z5131,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z5845,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R Z6944 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7351,(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z4584,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1817 u103 103),Z5403,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6328 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3868,(R (R Z7482 u64 64) u80 80),Z291⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z4793 u72 72),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨(R Z2782 u120 120),Z6673,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u79 Z557 79),Z4156,Z7703,(R u79 Z557 79)⟩,⟨Z1414,(R Z4889 u72 72),Z1414,Z1414⟩,⟨(R Z2184 u108 108),Z5667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,Z6815,Z2997,Z2997⟩⟩,⟨⟨Z922,Z4404,Z922,Z922⟩,⟨(R u29 Z1566 29),Z5156,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z5996,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,Z7011,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,(R Z7397 u64 64),(R u1 Z101 1)⟩,⟨Z1114,Z4651,Z1114,Z1114⟩,⟨(R u44 Z1835 44),Z5434,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2586 49),Z6392,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,(R Z3978 u72 72),Z7522,Z354⟩,⟨Z1327,(R Z4814 u72 72),Z1327,Z1327⟩,⟨(R u39 Z2003 39),Z5554,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6722,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z582 12),Z4259,Z7743,(R u12 Z582 12)⟩,⟨(R u124 Z1452 124),Z5088,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2229,Z5712,Z2229,Z2229⟩,⟨Z3042,Z6848,Z3042,Z3042⟩⟩,⟨⟨Z959,Z4451,Z959,Z959⟩,⟨Z1645,Z5313,Z1645,Z1645⟩,⟨(R u45 Z2394 45),Z6084,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3737,(R (R Z7422 u64 64) u80 80),(R u12 Z159 12)⟩,⟨(R u24 Z1158 24),Z4690,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1869 u108 108),Z5462,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2626,Z6512,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),(R Z4011 u72 72),Z7555,(R u65 Z446 65)⟩,⟨Z1350,(R Z4836 u72 72),Z1350,Z1350⟩,⟨(R u56 Z2050 56),Z5598,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6760,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4294,Z7789,(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z5109,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5746,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6877 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u24 Z990 24),Z4512,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6192,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3399,(R (R Z7201 u64 64) u80 80),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40985 ok40985)
