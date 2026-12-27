import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s34362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 7674584203072756809742) (lf 57349)) (node (lf 1351817) (lf 963880277192015907) (lf 1351817) (lf 1351817)) (node (lf 5436416069) (lf 6715425586424339398702) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 9372026976508780085344) (lf 16577781927) (lf 16577781927))) (node (node (lf 13355901063) (lf 3440961) (lf 7231952421693516349462) (lf 13355901063)) (node (lf 1433773) (lf 1135030264486920288) (lf 1433773) (lf 1433773)) (node (lf 62128917192777) (lf 900818886352961588) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 1130533258775068692) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023080250851340) (lf 3277173) (lf 9076689898154307928120) (lf 1225023080250851340)) (node (lf 9076653869361651826838) (lf 13422362640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 16644489270) (lf 6510272597) (lf 6510272597)) (node (lf 136905641320629) (lf 936857584546742342) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1117009266424315934) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 9371900862525073948744) (lf 1843421) (lf 1843421)) (node (lf 2089211) (lf 8707754990291166740488) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335431) (lf 3440925) (lf 7305793436785970806798) (lf 1335431)) (node (lf 11745452171) (lf 136353133649996) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 954858784151830574) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 1130504670667014152) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 3342667) (lf 8781587010278994346006) (lf 1006739467)) (node (lf 31339638579237) (lf 783720896249823248) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 112162266251316) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 1130537656955863062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3556941829) (lf 3383707) (lf 9003074065242245660740) (lf 3556941829)) (node (lf 516157) (lf 16912449552) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1144050657008795702) (lf 1810587) (lf 1810587)) (node (lf 9150688575524852891828) (lf 1130533264412213352) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1835166) (lf 819754099167117364) (lf 1835166) (lf 1835166)) (node (lf 1614019) (lf 7379508371979579588652) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9371900864724097204300) (lf 1892515) (lf 1892515)) (node (lf 69826975227967) (lf 8781289767206029213708) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 9076870019049658892302) (lf 4630683653)) (node (lf 11611234469) (lf 16107724912) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921869) (lf 9371864819434403758126) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 1130493675819008012) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 3473761) (lf 8560181053094384680996) (lf 42334217707533)) (node (lf 134702859460757) (lf 11677319184) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 8265105214304626065460) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194349) (lf 1130504672680280102) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777031044682629126) (lf 286736) (lf 9076861048134287851600) (lf 10256777031044682629126)) (node (lf 2056371) (lf 1116987276191432734) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 15033172032) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672231) (lf 7305541231908302716936) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15369347237) (lf 954863187500105782) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 1008900880973955116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 138552693194836) (lf 7852564517) (lf 7852564517)) (node (lf 17114734817) (lf 7674728317161321299980) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 6125057705276382412822) (lf 4764803079)) (node (lf 34637770711055) (lf 136353670258772) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 8855446057362144362542) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1130494775464869902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81604190059559036492267526) (lf 3195245) (lf 9076680881059448520742) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 900819985864507408) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 7527172402059630149686) (lf 7986667543) (lf 7986667543)) (node (lf 7986896947) (lf 1130531062167699512) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 10603724830) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1135030259721961536) (lf 6510338079) (lf 6510338079)) (node (lf 9150697582724241866934) (lf 8707601867903835865096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745419399) (lf 117658683621440) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789314) (lf 131952938975276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 139654889193596) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 7674512145478718750734) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 7231871352502177021966) (lf 155655)) (node (lf 1908921) (lf 136352864952392) (lf 1908921) (lf 1908921)) (node (lf 4899512329) (lf 8855247898978539700270) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 1144050660901109872) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1188959098322862084) (lf 3547567) (lf 7674728322658879438870) (lf 1188959098322862084)) (node (lf 16107552940) (lf 138555109433468) (lf 16107552940) (lf 16107552940)) (node (lf 12396716473473078755400) (lf 1008905279020466228) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574827) (lf 1130493676490096662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 3342711) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 171527639580724) (lf 1135017065582231568) (lf 171527639580724) (lf 171527639580724)) (node (lf 189122443133012) (lf 8855392018564662329398) (lf 189122443133012) (lf 189122443133012)) (node (lf 139104933028069) (lf 1062958374113345606) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156136825651220) (lf 1144008874291871788) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114325151) (lf 8855446048566051340318) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 9298239987019668127816) (lf 827459) (lf 827459)) (node (lf 14020088513050675347516) (lf 8707800026287440527368) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3359007) (lf 9076680867865308987406) (lf 1597579)) (node (lf 1417261) (lf 1144026468625399884) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1135002771931004974) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803273) (lf 1130512367248523272) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3424599) (lf 9003074039953478221846) (lf 9597722763)) (node (lf 31339638464533) (lf 918828887084204048) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1117004869854134324) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 1130511269615927332) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295408787) (lf 3539327) (lf 8781587036667273412678) (lf 14295408787)) (node (lf 11585104751533025017898) (lf 1135023662652096528) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 1008916274136809536) (lf 1826971) (lf 1826971)) (node (lf 69826975260759) (lf 1071986464089030764) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1116991675177533484) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1117015866581188684) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 7674512144379207122956) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 8559964871516177481748) (lf 13221568645)) (node (lf 12684992677) (lf 2031811) (lf 12684992677) (lf 12684992677)) (node (lf 51132727140365) (lf 131953073193006) (lf 51132727140365) (lf 51132727140365)) (node (lf 15772246187) (lf 936833944040112140) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 3162467) (lf 8781587017975575740452) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 1135002771930857488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 9298167918430513791028) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974511) (lf 936839992360697894) (lf 1974511) (lf 1974511))) (node (node (lf 10671546515) (lf 116559171977232) (lf 9003083094431732973676) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 9297942726354516951070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 17046683712) (lf 761933) (lf 761933)) (node (lf 136905775440055) (lf 6789041405042750504968) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229502117) (lf 136351656992822) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 16644751446) (lf 15638241477) (lf 15638241477)) (node (lf 16712081633) (lf 8560226075896518934540) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 2617434119) (lf 3178809) (lf 7674584207470803320854) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 9298239972726016966702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 1130531059349127182) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 3342701) (lf 8781541983078813581350) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 1080963973643681808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 9298059833138968330294) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 1130537659237564472) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 13087522846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 109961766567966) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 139654620758080) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554793) (lf 8707610875103090622472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059360903) (lf 123151745310784) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 8265096202707324796972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1117015867118059604) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 6789077437138304417806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 8707610878401625505806) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 13691805772) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551800392) (lf 698134917183275016) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1188989885118226436) (lf 3162439) (lf 9002893895968383074326) (lf 1188989885118226436)) (node (lf 12282405043) (lf 1144052856904466556) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1144013269854847028) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291503) (lf 1130511268676403222) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 3375485) (lf 9076689904751377694788) (lf 14161191059)) (node (lf 136901614297269) (lf 136353132675088) (lf 136901614297269) (lf 136901614297269)) (node (lf 761939) (lf 8855446061760190873654) (lf 761939) (lf 761939)) (node (lf 136905641205941) (lf 1130538759688732742) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1288063580368977934) (lf 918829992434565166) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 1135043456143425566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 117661435084876) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 8707908112678497615880) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 872488965) (lf 3522847) (lf 8781541969884674048014) (lf 872488965)) (node (lf 33538124849165) (lf 14362001443) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9298059828740921819182) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 1130531058946473992) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3342681) (lf 7674593222366639472676) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 136350984929296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933397) (lf 131953475846196) (lf 5704933397) (lf 5704933397)) (node (lf 62129856946281) (lf 936838890701586468) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670933) (lf 116559171977283) (lf 9003056051943247773766) (lf 14295670933)) (node (lf 1548443) (lf 1144046255204073488) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 13690830912) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386390102) (lf 1108015261108060268) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 100067101294636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 9372026965513663807564) (lf 7315726437) (lf 7315726437)) (node (lf 17114718431) (lf 7674521151578461880332) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 7674593213570546450452) (lf 11074183301)) (node (lf 15906349229) (lf 17046986878) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947084) (lf 8265096203806836424750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 1130533258238197772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112161729912970) (lf 3342691) (lf 9076861023945032040484) (lf 112161729912970)) (node (lf 1499191) (lf 918833285130780688) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1135043457619820596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1974509) (lf 1130533259983028262) (lf 1974509) (lf 1974509))) (node (node (lf 12282224791) (lf 117660831105040) (lf 12282224791) (lf 12282224791)) (node (lf 532541) (lf 8855247890182446678046) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 1135023662652096576) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 7674512142180183867400) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724199943) (lf 109962102112320) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687883271) (lf 112161729380396) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676901) (lf 16644833376) (lf 15906676901) (lf 15906676901)) (node (lf 139654621692128) (lf 9003056020057410568204) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 7231871356900223533078) (lf 9597689991)) (node (lf 16040452263) (lf 1135024762163740739) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 819754092523339828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 1130493676355878932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95668115988618) (lf 3309935) (lf 8781587019075087368230) (lf 95668115988618)) (node (lf 135801968418967) (lf 112155286831120) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 8855355989767643299894) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056519836713138) (lf 936856485035114564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237129) (lf 1144003926154002462) (lf 1237129) (lf 1237129)) (node (lf 8523358271) (lf 9298077834343338311710) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 9298077857433082495048) (lf 17114587295) (lf 17114587295)) (node (lf 16712114409) (lf 9076626821371245559816) (lf 16712114409) (lf 16712114409))) (node (node (lf 11208532105) (lf 138546787147840) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 8855401020266358947884) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 9372026969911710318676) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 8559964868217642598414) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 7305739393590442262542) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1008918477656555596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 9371765740242601426990) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1130484879457419272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1122437) (lf 3342663) (lf 8781541974282720559126) (lf 1122437)) (node (lf 16308953267) (lf 10603446288) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 8855337974269622157364) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192090799) (lf 1130531059885998102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 9002947964452679057476) (lf 7748434236364146507923)) (node (lf 1515701) (lf 14362001424) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 1117024661197946934) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 1130533262801600592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 954858784151855150) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 138552156323916) (lf 1876131) (lf 1876131)) (node (lf 16980484285) (lf 6051171644292049518604) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 8781587005880947834894) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 15033720928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772246155) (lf 8265060175009817395246) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 1130537656016338952) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 3539291) (lf 9076626836764408348708) (lf 1140957195)) (node (lf 134702322573461) (lf 819750793317302288) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852433429) (lf 8265096207105371308084) (lf 7852433429) (lf 7852433429)) (node (lf 1657386792662171728) (lf 1130533259848810532) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650327059) (lf 98966985670672) (lf 8781695128555888640080) (lf 30238650327059)) (node (lf 1564827) (lf 7527046288075924013086) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 136353132675136) (lf 6510321749) (lf 6510321749)) (node (lf 113039213249465437307715638) (lf 1130538762373087342) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10773348927599370608674) (lf 1144013272338382900) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377215173) (lf 9297978762848117375020) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 117661971955796) (lf 7852630117) (lf 7852630117)) (node (lf 17114833137) (lf 8781388846397831544844) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1105927) (lf 3408175) (lf 8560226080294565445652) (lf 1105927)) (node (lf 8707709974640019669132) (lf 963886881576763476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 9371900848231422787630) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 1130485979371716622) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25839664226315) (lf 3260777) (lf 7674728331454972461094) (lf 25839664226315)) (node (lf 65424767508519) (lf 136351521865744) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667603) (lf 12214337590) (lf 7986667603) (lf 7986667603)) (node (lf 16175145169) (lf 1130511270958104632) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429905047) (lf 138549404860432) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 7527091324072197799966) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471756) (lf 136353803845696) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 135805189939383) (lf 7674521149379438624776) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10847144912193109418018) (lf 548928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 9371864818334892130348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 138554572243056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 6051198666989325418510) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 8707610882799672016918) (lf 10134610055)) (node (lf 131403384971407) (lf 1080987068958376032) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 8855256909476329340980) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 1130512368053829652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 3457393) (lf 9076861025044543668262) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 16643522576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 116560447045686) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329169461) (lf 1062957274601717828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515657) (lf 918828892922937388) (lf 1515657) (lf 1515657)) (node (lf 4228243487) (lf 131951999451166) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 131954818023496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056315) (lf 8707745983091911983112) (lf 2056315) (lf 2056315))) (node (node (lf 1908903) (lf 13422362691) (lf 1908903) (lf 1908903)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 9372026971011221946454) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 6125057700878335901710) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 8560027918612425900046) (lf 90117)) (node (lf 1908901) (lf 963880284506996808) (lf 1908901) (lf 1908901)) (node (lf 57729796874309) (lf 98967723868206) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1135043460572610656) (lf 15503777959) (lf 15503777959))) (node (node (lf 13356032135) (lf 3473729) (lf 7674674279463350894614) (lf 13356032135)) (node (lf 16174669997) (lf 1144037459110920227) (lf 16174669997) (lf 16174669997)) (node (lf 53331750363153) (lf 918833285130879028) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 1130534358286712852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023080250851336) (lf 3162487) (lf 8707800052675719594040) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 954873077803057168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 138550679928886) (lf 6510272585) (lf 6510272585)) (node (lf 139104664576213) (lf 1130517868967493702) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 4093812749) (lf 1008913530458210348) (lf 4093812749) (lf 4093812749)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 1843409) (lf 1117010368754532424) (lf 1843409) (lf 1843409)) (node (lf 2056435) (lf 9002902895471056437256) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597575) (lf 3473693) (lf 7674728318260832927758) (lf 1597575)) (node (lf 15772016811) (lf 1135019264605519939) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 963865983540789294) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 882790748243132424) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885787659) (lf 3457357) (lf 9076734915458884042774) (lf 2885787659)) (node (lf 31339638579221) (lf 810742494416699408) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 7822338320538517733428) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 1130538756467507222) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704687637) (lf 3408255) (lf 9076861041537218084932) (lf 5704687637)) (node (lf 499755) (lf 17046683664) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 918844280247222336) (lf 1827027) (lf 1827027)) (node (lf 9298262528114529304756) (lf 1130534363923857512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1335331) (lf 98966985769012) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 7527082324569524437036) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 8265105227498765598796) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529086) (lf 9002650696090946486284) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 11611234445) (lf 2031651) (lf 11611234445) (lf 11611234445)) (node (lf 59928551710733) (lf 116559910174766) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 1130494775330652172) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167751181) (lf 3490145) (lf 8707755005684329529380) (lf 5167751181)) (node (lf 134702322458773) (lf 954858784151683088) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9371909858729212428340) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194345) (lf 1130511269750145062) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777044239291965458) (lf 1335312) (lf 9003074085033454960744) (lf 10256777044239291965458)) (node (lf 1400987) (lf 9297933719155262193694) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 16107044928) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672215) (lf 7674476113383164837896) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12148056197) (lf 954863182198366262) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 136350985093164) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 139652204838996) (lf 6778560549) (lf 6778560549)) (node (lf 16980582641) (lf 8560172032700990390284) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 6789140491931134230550) (lf 1543626759)) (node (lf 61026049777679) (lf 136353670520916) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1117015864567922734) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1130504671069667342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961376916589078724614) (lf 3244397) (lf 7674737338654227218470) (lf 9961376916589078724614)) (node (lf 93694038668630720082395158) (lf 918834384642424848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 7822320307239519846454) (lf 65426781003799) (lf 65426781003799)) (node (lf 7718199347) (lf 1062950677531951160) (lf 7718199347) (lf 7718199347))) (node (node (lf 118208171532423) (lf 89620801388574) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 954849988058808350) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1144037459110920256) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957162926262) (lf 7231871349203642138632) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15503581351) (lf 117653516083264) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 16644407340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 8265105231896812109908) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 8559955861018387841038) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 7305658328797149446158) (lf 286727)) (node (lf 1908873) (lf 1135017068199903304) (lf 1908873) (lf 1908873)) (node (lf 57729259970569) (lf 9297969756748374245422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800420) (lf 9372081028500401651824) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9740205138888510980100) (lf 3195205) (lf 8560172038198548529174) (lf 9740205138888510980100)) (node (lf 1466419) (lf 139654621061246) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1080962874132135988) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574823) (lf 747682760361295894) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570207763) (lf 3449251) (lf 7674737355146901635140) (lf 5570207763)) (node (lf 171528109367350) (lf 1144024264971190288) (lf 171528109367350) (lf 171528109367350)) (node (lf 189121772027976) (lf 9298113876334496874550) (lf 189121772027976) (lf 189121772027976)) (node (lf 139104933028053) (lf 1130533262130511942) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 156136825651212) (lf 819750800632234030) (lf 156136825651212) (lf 156136825651212)) (node (lf 1144019320927797406) (lf 9298167906335885885470) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 827427) (lf 1144050658216755272) (lf 827427) (lf 827427)) (node (lf 14020088513050675216444) (lf 8781587002582412951560) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3408159) (lf 7674737325460087685134) (lf 1335443)) (node (lf 24741897609229) (lf 14228414548) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 109962840309806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712081641) (lf 936833943771676680) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476770955) (lf 3178841) (lf 9076861016248450646038) (lf 11476770955)) (node (lf 64325255864357) (lf 11543085072) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 9371864822732938641460) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788341934) (lf 891802896575283236) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283283) (lf 10939293712) (lf 9002947965552190685254) (lf 117110136283283)) (node (lf 1564861) (lf 1144030862041055248) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 136352864206912) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 1130534364192292972) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 9298167931624653324364) (lf 1990819) (lf 1990819)) (node (lf 17114783983) (lf 8559955859918876213260) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 7305649324896429572116) (lf 10000375941)) (node (lf 11611185293) (lf 16912769148) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 16644423726) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1130517865075179532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94567463469188) (lf 3195235) (lf 9002947946860493013028) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 1144009971319816208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 9371954894725486215220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194321) (lf 1130517866820010022) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159251) (lf 116561319460880) (lf 9076870070726705397868) (lf 12282159251)) (node (lf 1548349) (lf 9371729702649489375262) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 1008922871206674496) (lf 1024093) (lf 1024093)) (node (lf 136905775308983) (lf 7674485120582419595272) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229436549) (lf 136351656206390) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 138552827412566) (lf 15638241445) (lf 15638241445)) (node (lf 139654890193136) (lf 8707800028486463782924) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 4764917767) (lf 3211577) (lf 8560027923010472411158) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 136353804476502) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 9372026949020989390894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 1062934733740933134) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206178758790) (lf 3162479) (lf 9076689888258703278118) (lf 783713206178758790)) (node (lf 135802102669479) (lf 136351656099856) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9371846809433940754486) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 1130538758749208632) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 954852741804097566) (lf 1237141) (lf 1237141)) (node (lf 4362592311) (lf 112160789856286) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1144052852273938496) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554745) (lf 7231952413996934955016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127005875364007) (lf 123158389325888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 8855392013067104190508) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 9298167936022699835476) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 7231799294908138962958) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 8781397854696597929998) (lf 1106053)) (node (lf 3020251147) (lf 954875284275494988) (lf 3020251147) (lf 3020251147)) (node (lf 7047028745) (lf 8855256906177794457646) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551784008) (lf 1130480481410842632) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1122439) (lf 3211591) (lf 7674737329858134196246) (lf 1122439)) (node (lf 12148170899) (lf 774706000279355408) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 109963242962996) (lf 123159329734856) (lf 123159329734856)) (node (lf 110621361578709332567834670) (lf 1130512368188047382) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013723795) (lf 3391869) (lf 8560226106682844512324) (lf 12013723795)) (node (lf 1515703) (lf 1135019264605519888) (lf 1515703) (lf 1515703)) (node (lf 1007709) (lf 1117015865104793654) (lf 1007709) (lf 1007709)) (node (lf 136905641074869) (lf 1044949473161969744) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1288081174635470870) (lf 11678277678) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028284) (lf 9372080983420424912926) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 123158993305676) (lf 1925349) (lf 1925349)) (node (lf 16980549853) (lf 8781713103371979554824) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 9076689875064563744782) (lf 1409359877)) (node (lf 59927477723173) (lf 14362632278) (lf 59927477723173) (lf 59927477723173)) (node (lf 12175328511995280900106) (lf 9371846805035894243374) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 1062934733338279944) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3359067) (lf 7305739405685070168100) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 1135001672419213328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 16644472884) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946257) (lf 1130517866685792292) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 16644333635) (lf 9076843028238220197958) (lf 117110136283269)) (node (lf 2056381) (lf 138555109113872) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 954875276826345536) (lf 1663131) (lf 1663131)) (node (lf 13798732086116386390070) (lf 1108015258960576620) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1466531) (lf 136351522775092) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 7822239236948668891180) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1135043459230433356) (lf 7852597349) (lf 7852597349)) (node (lf 17114718399) (lf 7305649320498383061004) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 7674674278363839266836) (lf 13221666949)) (node (lf 15906218125) (lf 17046683715) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082885) (lf 8855392014166615818286) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930661) (lf 1130537656284774412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112161729912964) (lf 3178857) (lf 7674674288259443916838) (lf 112161729912964)) (node (lf 31339772796967) (lf 12080021520) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 9372080995515052818484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177937) (lf 1130534359494672422) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429708439) (lf 123156241842192) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 1116991674238009374) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1144030862041055296) (lf 14832804045) (lf 14832804045)) (node (lf 140204310323415) (lf 8707529810309797806088) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 112161125400640) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504451858498) (lf 8265060173910305767468) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547845) (lf 138553498501216) (lf 16443547845) (lf 16443547845)) (node (lf 138555110064352) (lf 9003074034455920082956) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 7305658333195195957270) (lf 10134560903)) (node (lf 12819226767) (lf 1144031964036055126) (lf 12819226767) (lf 12819226767)) (node (lf 1712209) (lf 7379517383576880857140) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1130494775867523092) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 3342703) (lf 9002947947960004640806) (lf 95668115988614)) (node (lf 135802505322663) (lf 524304) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 1117004869988352054) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157))) (node (node (lf 1515671) (lf 810742501865848876) (lf 1515671) (lf 1515671)) (node (lf 4228309039) (lf 9371864810638310735902) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 9371864833728054919240) (lf 1843297) (lf 1843297)) (node (lf 16712114361) (lf 7305793433487435923464) (lf 16712114361) (lf 16712114361))) (node (node (lf 15637733541) (lf 139648916504640) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 9371909854331165917228) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1144050659022061652) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 8707538820807587446798) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 7674674275065304383502) (lf 1597573)) (node (lf 11745468587) (lf 1008918479804039244) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 900815587818078254) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016103) (lf 1130485978969063432) (lf 16712016103) (lf 16712016103))) (node (node (lf 13490004101) (lf 3162443) (lf 9076689879462610255894) (lf 13490004101)) (node (lf 16308920467) (lf 136350045290512) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 1117002670830846004) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 1062934734277804054) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 3506557) (lf 9076734940747651481668) (lf 1220629)) (node (lf 16711622837) (lf 15033171984) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 9298239977124063477814) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 1130534362313244752) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14966579343) (lf 1008913530592428078) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 8855220876281263800364) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 139651667968076) (lf 1925351) (lf 1925351)) (node (lf 16980353213) (lf 6789041407241773760524) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 9002947934765865107470) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 15033172035) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 8855355985369596788782) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960523) (lf 1130538755527983112) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957189) (lf 3318163) (lf 7305793448880598712356) (lf 1140957189)) (node (lf 134702591025301) (lf 95661806960656) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 8855392017465150701620) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 1130534359360454692) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836371475) (lf 100066497314832) (lf 9003056057440805912656) (lf 47830836371475)) (node (lf 2056383) (lf 94568603549726) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1144026463994478656) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 1130538762775740532) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10773348923200854310916) (lf 900819991971561526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 900814488306450476) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 123159530176596) (lf 7315693637) (lf 7315693637)) (node (lf 17114833121) (lf 7674593209172499939340) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 9002947938064399990804) (lf 1006706695)) (node (lf 1433647) (lf 1008922875703066708) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 8265105211006091182126) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 738668412469018638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204103) (lf 3309929) (lf 8560172046994641551398) (lf 17043571204103)) (node (lf 65424767508503) (lf 1135006070465789968) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151127) (lf 954863182198341686) (lf 5839151127) (lf 5839151127)) (node (lf 1974481) (lf 1130512370469748792) (lf 1974481) (lf 1974481))) (node (node (lf 100615985488019) (lf 138546787147792) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 9297978755151535980574) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 1144031961552699456) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363734) (lf 8707538817509052563464) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10847144907794593103878) (lf 1597504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 116559775957036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 139654083887216) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 6124985643284297842702) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8781397859094644441110) (lf 11208351879)) (node (lf 131403384938639) (lf 1135030259721961507) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1116992775226048564) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 1130517865612050452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361898505) (lf 3482023) (lf 7305793459875714990136) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 138546787123216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 117659958689846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936101522781798452) (lf 1130533261996294212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101165137297544) (lf 11544059948) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341871) (lf 16644292638) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 16644636744) (lf 15101321425) (lf 15101321425)) (node (lf 1024123) (lf 9002893888271801679880) (lf 1024123) (lf 1024123))) (node (node (lf 15637880999) (lf 13423370312) (lf 15637880999) (lf 15637880999)) (node (lf 7047028807) (lf 1117024660526858284) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 1144050659156279382) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 6789140487533087719438) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 9076536752677232869390) (lf 155653)) (node (lf 15637880997) (lf 1008916278633300040) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 7822230230848925761582) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 9372081019704308629600) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1122313) (lf 3506497) (lf 8560117995003019984918) (lf 1122313)) (node (lf 1974447) (lf 1144037459110920259) (lf 1974447) (lf 1974447)) (node (lf 62127843385361) (lf 12080119860) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 1130537656821645332) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1225023080250834952) (lf 3252619) (lf 9002947957855609290808) (lf 1225023080250834952)) (node (lf 1515577) (lf 1080973869248479248) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 139650191573046) (lf 6510256201) (lf 6510256201)) (node (lf 139104664576181) (lf 1044943975603830854) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6241296397) (lf 1080958479508570156) (lf 6241296397) (lf 6241296397)) (node (lf 12819226783) (lf 9298122870339612098590) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 9298122893429356281928) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 9076689871766028861448) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3490077) (lf 8560172033800502018062) (lf 1204363)) (node (lf 15771984011) (lf 1144026463994478627) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 1008901980485582894) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 1130511267736879112) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033271307) (lf 3244369) (lf 8707908120375079010326) (lf 5033271307)) (node (lf 29140480991253) (lf 94562295316496) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 8265060178308352278580) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 1130494776941264932) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 8560226107782356140102) (lf 10182981059645083369476)) (node (lf 516139) (lf 1080980466318344208) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 13422362688) (lf 1827019) (lf 1827019)) (node (lf 9298276040562678857908) (lf 1130537662458789992) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 303139) (lf 900818892459933748) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9371909871923351961676) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 5534689831825006821388) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 6124994653782087483412) (lf 9463472261)) (node (lf 15906218155) (lf 2031779) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 117659421818926) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1130504670935449612) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 8560226089090658467876) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 1080959575597105168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 8855446060660679245876) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 891803996086911014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044238822162438) (lf 548880) (lf 9076861061328427384936) (lf 10256777044238822162438)) (node (lf 2056363) (lf 9371720695450234617886) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 2031680) (lf 761941) (lf 761941)) (node (lf 140204444672183) (lf 8559919828922833928200) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15369412773) (lf 1008913531129298998) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 1135001672419377196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 123159664394326) (lf 15906709733) (lf 15906709733)) (node (lf 16980582625) (lf 7674737324360576057356) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 7231862349700968775702) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 1135023665269669972) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1130512367651176462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448974183116652550) (lf 3260781) (lf 8560181054193896308774) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 12214255632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 7896107283534492270646) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1130533261190987832) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 963857187447767070) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1135039055815114816) (lf 6376054815) (lf 6376054815)) (node (lf 9372058511608756486326) (lf 7305658325498614562824) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282290311) (lf 123151745286179) (lf 12282290311) (lf 12282290311)) (node (lf 1035937878814244998) (lf 138550008840236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 9371909876321398472788) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 6051207674188580175886) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3408145) (lf 7674593210272011567118) (lf 548871)) (node (lf 1044936279761125512) (lf 1135017065582231619) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047094345) (lf 9371756733043346669614) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960349040712) (lf 1144052860461236348) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1188989884648439812) (lf 3293509) (lf 8707745990788493377558) (lf 1188989884648439812)) (node (lf 3691421747) (lf 139654621323390) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 136351521964084) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 1130494776001740822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 3187075) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 12416639157) (lf 13690830864) (lf 12416639157) (lf 12416639157)) (node (lf 189122443133000) (lf 9371900852629469298742) (lf 189122443133000) (lf 189122443133000)) (node (lf 139104933028021) (lf 1130534361642156102) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1279072875734794252) (lf 95668450885678) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1441187619047702584) (lf 9298239963929923944478) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 9372081006510169096264) (lf 843843) (lf 843843)) (node (lf 14020088513050138345532) (lf 9002947931467330224136) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 8560181040999756775438) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 14227767363) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249747592) (lf 8265042160611307880494) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175145161) (lf 1130517864806744072) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624254603) (lf 3211609) (lf 6789149506826970382372) (lf 13624254603)) (node (lf 64325255864341) (lf 954857684640038928) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 116560312827956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1130512369127571492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12147925125) (lf 98966985793588) (lf 9076734941847163109446) (lf 12147925125)) (node (lf 1548467) (lf 136355548889104) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1135017065582231616) (lf 2056403) (lf 2056403)) (node (lf 69826975162455) (lf 1099008061853302892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351843) (lf 963869287243235380) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 9371756731943835041836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 9371954907919625748556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17114783967) (lf 9076464693983683182604) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 15906218149) (lf 16912449603) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 138550143057966) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130531059214909452) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 3260771) (lf 9076734923155465437220) (lf 112159649513604)) (node (lf 9002857884217955877012) (lf 98960341893136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 9298239976024551850036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175177961) (lf 1130531060959739942) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429642899) (lf 117658683621392) (lf 9076897092324469669996) (lf 14429642899)) (node (lf 4362575925) (lf 7527082316872943042590) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1080980466318344256) (lf 15101305045) (lf 15101305045)) (node (lf 140204310421719) (lf 8707502788712033533960) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1117002670293975084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 139652339056726) (lf 16443613413) (lf 16443613413)) (node (lf 139654890193120) (lf 9002947933666353479692) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 8707601875600417259542) (lf 4765048839)) (node (lf 11745452175) (lf 136353804738646) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132620) (lf 1144050656471924782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 1130538755930636302) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86871016292486) (lf 3211631) (lf 8560226090190170095654) (lf 86871016292486)) (node (lf 135802102669463) (lf 1135007169977434128) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7822338321638029361206) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 891820488761327684) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 136350381883422) (lf 10134659209) (lf 10134659209)) (node (lf 4362592303) (lf 8855355976573503766558) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 112163608428616) (lf 17114587351) (lf 17114587351)) (node (lf 16712130793) (lf 7305739390291907379208) (lf 16712130793) (lf 16712130793))) (node (node (lf 8486322024707295297670) (lf 131952334995520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9371900847131911159852) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 9371954912317672259668) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 7305586271203111387150) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 9076545759876487626766) (lf 1138821)) (node (lf 7181017131) (lf 963882476215304259) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614661) (lf 1116992774823395374) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 698136016694919176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004103) (lf 3260743) (lf 8560181045397803286550) (lf 13490004103)) (node (lf 16308936883) (lf 86865713807376) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 7896107282434980642868) (lf 131955422757064) (lf 131955422757064)) (node (lf 13503521126143666995246) (lf 936833944711200790) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161207443) (lf 3416479) (lf 8707800059272789360708) (lf 14161207443)) (node (lf 16711622839) (lf 1144026463994478608) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 9298167919530025418806) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 1130531063778312272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081174635470862) (lf 11677491246) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028280) (lf 6641611587432091074604) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 131955086458956) (lf 1990885) (lf 1990885)) (node (lf 16980549821) (lf 9003074032256896827400) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 8560226076996030562318) (lf 2483101701)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 112161863598126) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1130533257969762312) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7674674287159932289060) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 1144008871808172048) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433477) (lf 138550545711156) (lf 7852433477) (lf 7852433477)) (node (lf 62129856913489) (lf 1130531060825522212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 89620801110032) (lf 9076861042636729712710) (lf 954862087049461892)) (node (lf 1564851) (lf 139654620758032) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1008918473160097856) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086116386258998) (lf 1130538762238869612) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1351717) (lf 136351521988660) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1144050658485190732) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 7674584201973245181964) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 7674728321559367811092) (lf 13221798021)) (node (lf 103915460010125) (lf 17047249022) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 1117009267498057774) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1130538755796418572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3211625) (lf 9002839861568947552294) (lf 1171471)) (node (lf 34638441930775) (lf 954862082686615568) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653250196) (lf 900819985864589366) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175145169) (lf 1130537658029604902) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159239) (lf 123158389325840) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 9371756724247253647390) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1008923970718318656) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323383) (lf 6124994647185017716744) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 56628003266567) (lf 524323) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027664485213765386246) (lf 8855355984270085161004) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 139653010145376) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 9076861010750892507148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 7674593214670058078230) (lf 11208302727)) (node (lf 16040583343) (lf 1144031966183538774) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 100067638165556) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 1130504671472320532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 3375473) (lf 9076734924254977064998) (lf 783713206178758790)) (node (lf 135802505322647) (lf 116553870213136) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 9298077847537477845046) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1044942876092203076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220745) (lf 819749701120606252) (lf 1220745) (lf 1220745)) (node (lf 4228309023) (lf 116558836432926) (lf 4228309023) (lf 4228309023)) (node (lf 6510338129) (lf 117661166649416) (lf 6510338129) (lf 6510338129)) (node (lf 16712016057) (lf 7674728314962298044424) (lf 16712016057) (lf 16712016057))) (node (node (lf 1515687) (lf 918844286085726280) (lf 1515687) (lf 1515687)) (node (lf 5436416071) (lf 8855446056262632734764) (lf 5436416071) (lf 5436416071)) (node (lf 15638257863) (lf 9372081013107238862932) (lf 15638257863) (lf 15638257863)) (node (lf 3358983) (lf 8781325797102559870990) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 8560117990604973473806) (lf 1138823)) (node (lf 11611234443) (lf 1080976071694614604) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 918829986595995694) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1130493675550572552) (lf 15638257865) (lf 15638257865))) (node (node (lf 1646729) (lf 3244363) (lf 8560226081394077073430) (lf 1646729)) (node (lf 8929043885775664726162) (lf 1134993975837704208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 9298059832039456702516) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 1130533258909286422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3556941843) (lf 3539325) (lf 8707908145663846449220) (lf 3556941843)) (node (lf 16711622837) (lf 16107044880) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 9372026953419035902006) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 1130538760359821392) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140077751713934) (lf 1135002774548742190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8265096220299510841420) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 7674485122781442850828) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 9076734911060837531662) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 15033983072) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 1117004869451481134) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 698136016963354636) (lf 7449960491) (lf 7449960491))) (node (node (lf 3020038157) (lf 3375457) (lf 7674728330355460833316) (lf 3020038157)) (node (lf 103915996881045) (lf 900815587817930768) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 1117009267900710964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1130537657895387172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371463) (lf 10939269136) (lf 9076843033735778336848) (lf 47830836371463)) (node (lf 1466539) (lf 8264916051025648255006) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 14227767360) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 5460866824533992112136) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10773348927598900822020) (lf 12215148598) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 918828887084367916) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 131955623329876) (lf 7315693605) (lf 7315693605)) (node (lf 17114800369) (lf 7674674273965792755724) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 8707908119275567382548) (lf 1543577607)) (node (lf 25841409253391) (lf 1008922877850550356) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 8855401021365870575662) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 1130493675953225742) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25839664226311) (lf 3342697) (lf 8707745999584586399782) (lf 25839664226311)) (node (lf 65424633258023) (lf 1144013269854748688) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667591) (lf 1008906378532094006) (lf 7986667591) (lf 7986667591)) (node (lf 1990771) (lf 936849885817864248) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 139648916504592) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 9371765731446508404766) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1080987063388209216) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363702) (lf 6789140484234552836104) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10847144912192639614982) (lf 116559171977280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497927) (lf 117659287601196) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 16913465468) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 7231790287708884205582) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 9002758787979561713686) (lf 13355835527)) (node (lf 131404458745999) (lf 1135030262339436640) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 9297978767246163886132) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 1130531059751780372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361882121) (lf 3178869) (lf 7674728341350577111096) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 139646432968720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 123157516910646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724904574675183108148) (lf 1130537660042870852) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 954857689941966892) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 138549069316126) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 138551887888456) (lf 1843423) (lf 1843423)) (node (lf 1040507) (lf 7674737322161552801800) (lf 1040507) (lf 1040507))) (node (node (lf 15637733513) (lf 954873083104755784) (lf 15637733513) (lf 15637733513)) (node (lf 4899528713) (lf 1144050656337707052) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 1117024664016519264) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 7231862345302922264590) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 6789149494732342476814) (lf 548869)) (node (lf 1515657) (lf 1080973872671359048) (lf 1515657) (lf 1515657)) (node (lf 7047028805) (lf 8264952088618760306734) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1135043461646352496) (lf 1908841) (lf 1908841))) (node (node (lf 40133315338247) (lf 3522881) (lf 7305793441184017317910) (lf 40133315338247)) (node (lf 1974445) (lf 1144046257687216240) (lf 1974445) (lf 1974445)) (node (lf 62128917192721) (lf 954862082686713908) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 1130538756333289492) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3277175) (lf 9076734934150581715000) (lf 1204243)) (node (lf 35737953558581) (lf 136352864206864) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634376) (lf 8265096208204882935862) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 134706483601589) (lf 1130531063107223622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156134677839884) (lf 1135001675037114412) (lf 156134677839884) (lf 156134677839884)) (node (lf 17114325167) (lf 9371909846634584522782) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 9298167929425630068808) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 8560226073697495678984) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3522845) (lf 8781532962685419290638) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1144026466477916236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 1080959575597252654) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 891797947497889800) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 3424597) (lf 9076843001849941131286) (lf 5033287691)) (node (lf 64324987412501) (lf 900814488306286608) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 8855355988668131672116) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 1130504672546062372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12147925139) (lf 3506559) (lf 8707800060372300988486) (lf 12147925139)) (node (lf 417835) (lf 136353669611536) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 954873077803057216) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 1130538761970434152) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 918833290969448500) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 8855446073854818779212) (lf 1925283) (lf 1925283)) (node (lf 14093884496544365527102) (lf 7231790286609372577804) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 7674521155976508391444) (lf 11074084997)) (node (lf 95119232770189) (lf 2031683) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 123156980039726) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1130512367516958732) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 3539297) (lf 8707800041680603316260) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 136351119163408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 1117015864970575924) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194345) (lf 1130512369261789222) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777044239291965446) (lf 1597456) (lf 9003083092232709718120) (lf 10256777044239291965446)) (node (lf 2056347) (lf 8264925058224903012382) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 16912449600) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440087) (lf 8707493781512778776584) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99517413499013) (lf 1080963977066709046) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1144008871808335916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 131955757547606) (lf 16443580645) (lf 16443580645)) (node (lf 16980517089) (lf 8560181039900245147660) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 7305649325995941199894) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 1144030866671910996) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 9371954891426951331886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 936833944174329870) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 3309933) (lf 8707755006783841157158) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 954863182198259728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1117002670965063734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 1130534360702631992) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 10603749406) (lf 118209782145159) (lf 118209782145159)) (node (lf 138551150149804) (lf 1144001175226941470) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523603999) (lf 138555109113920) (lf 8523603999) (lf 8523603999)) (node (lf 16712130805) (lf 7674593206973476683784) (lf 16712130805) (lf 16712130805))) (node (node (lf 15503646887) (lf 123156241842240) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 139649520484396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 8855446078252865290324) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 6124994650483552600078) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3457297) (lf 8560036925811680657422) (lf 548875)) (node (lf 1400875) (lf 13691543628) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 7896026214343152943150) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 129752774959212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1188989885118226438) (lf 3342661) (lf 8781532967083465801750) (lf 1188989885118226438)) (node (lf 92487031301390908245950482) (lf 1144052854756982908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132506252353741) (lf 1135006070465888308) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324271) (lf 1130504671606538262) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013707411) (lf 3219847) (lf 9002902928456405270596) (lf 12013707411)) (node (lf 12416639157) (lf 1080976068271767568) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 9371909859828724056118) (lf 778333) (lf 778333)) (node (lf 136905641205973) (lf 1130537660177088582) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302559) (lf 900815587817930787) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 9372026940224896368670) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 116561923440716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852565098911132447113276) (lf 9076734907762302648328) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3490079) (lf 8707754993589701623822) (lf 1089541)) (node (lf 59926403964941) (lf 14228676692) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249731208) (lf 8855337970971087274030) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016073) (lf 1044920334828765192) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476787339) (lf 3277145) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 64324987297813) (lf 1080958476085461008) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 123157382692916) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 936838892849070116) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 100066497421366) (lf 8781695123058330501190) (lf 14295408773)) (node (lf 1548459) (lf 1135039055815114768) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1144024264971190336) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1130537662727225452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 9298239989218691383372) (lf 1876069) (lf 1876069)) (node (lf 17114783935) (lf 6051207673089068548108) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 6789149498030877360148) (lf 13221601413)) (node (lf 12684992653) (lf 16913031292) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 139649654702126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 1062934733606715404) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891447050372) (lf 3309923) (lf 9003056033251550101540) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 900818886352863248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 9372026952319524274228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175177961) (lf 1062940781927301158) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546503) (lf 117653516083216) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 98966650126366) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 136353669611584) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 9002650693891923230728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368103) (lf 1144014371850010678) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 131956428636256) (lf 15906676933) (lf 15906676933)) (node (lf 139654890127584) (lf 9076734909961325903884) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 79187223900077411688054791) (lf 3309881) (lf 8781388851895389683734) (lf 79187223900077411688054791)) (node (lf 11745419407) (lf 1135024764781297750) (lf 11745419407) (lf 11745419407)) (node (lf 8707854107422429315212) (lf 9372080992216517935150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130485979774369812) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95667109314694) (lf 3285391) (lf 8707800042780114944038) (lf 95667109314694)) (node (lf 135801968418983) (lf 109955995140112) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 8265060179407863906358) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 1130512371275055172) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416376981) (lf 1134996726899245086) (lf 12416376981) (lf 12416376981)) (node (lf 4362592287) (lf 1117004868377739294) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 8855355999663247949896) (lf 14967038111) (lf 14967038111)) (node (lf 16712130745) (lf 7674674271766769500168) (lf 16712130745) (lf 16712130745))) (node (node (lf 1368229) (lf 16644333632) (lf 1368229) (lf 1368229)) (node (lf 4899528773) (lf 8265105209906579554348) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 1117024663211212884) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 7674521152677973508110) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 7231952417295469838350) (lf 1204357)) (node (lf 7181033515) (lf 963882483530252364) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 9297978763947629002798) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 1130481580922486792) (lf 16175145191) (lf 16175145191))) (node (node (lf 13490004103) (lf 3293511) (lf 8707754997987748134934) (lf 13490004103)) (node (lf 12282388627) (lf 918821190502694928) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 8265042163909842763828) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735787) (lf 1130517865746268182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161436819) (lf 3441021) (lf 8781587035567761784900) (lf 14161436819)) (node (lf 16711622839) (lf 14227767312) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844770111562) (lf 9371954895824997842998) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461493) (lf 1062963871671484496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 954858789453594670) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 783720897457799212) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 16644669516) (lf 1876163) (lf 1876163)) (node (lf 16980484317) (lf 9076861008551869251592) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 8707800029585975410702) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 14362894422) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 1130534357481406472) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3490139) (lf 8560118002699601379364) (lf 1155085)) (node (lf 134702322573477) (lf 810743593928343568) (lf 134702322573477) (lf 134702322573477)) (node (lf 5704818709) (lf 139650057355316) (lf 5704818709) (lf 5704818709)) (node (lf 62129722695761) (lf 1062939682415673380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 94560953065488) (lf 8707908152260916215888) (lf 1237015)) (node (lf 1564843) (lf 1144052852273938448) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1080976068271767616) (lf 1810525) (lf 1810525)) (node (lf 13798700558169410289718) (lf 1130537662861443182) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773132750418740527108) (lf 1135006073083625524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 1116992774689177644) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 9372081008709192351820) (lf 7047258149) (lf 7047258149)) (node (lf 17114833145) (lf 8560027917512914272268) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 7674737328758622568468) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 963886879429279828) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9298113871936450363438) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 1130484879860072462) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204107) (lf 3228009) (lf 7305793449980110340134) (lf 17043571204107)) (node (lf 31339772698647) (lf 1080962874132037648) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 918834384642506806) (lf 1761367) (lf 1761367)) (node (lf 1974505) (lf 1130538757541249062) (lf 1974505) (lf 1974505))) (node (node (lf 14429642887) (lf 16644595728) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 819741997895434270) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 1080981565829988416) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 7305586267904576503816) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10846928735012479320070) (lf 1335360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 1117004869317263404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 16644964464) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 9003083041655174840332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 8560036930209727168534) (lf 13355786375)) (node (lf 16040452239) (lf 1080987066810892384) (lf 16040452239) (lf 16040452239)) (node (lf 62127843418185) (lf 8264961099116549947444) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 1130511268542185492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9346855575561) (lf 3408241) (lf 8707908129171172032550) (lf 9346855575561)) (node (lf 135801968320663) (lf 131948912050192) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 9371864823832450269238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329300533) (lf 1130531062973005892) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1515669) (lf 94568939257900) (lf 1515669) (lf 1515669)) (node (lf 8523341879) (lf 117658348077086) (lf 8523341879) (lf 8523341879)) (node (lf 6510321745) (lf 123158724870216) (lf 6510321745) (lf 6510321745)) (node (lf 1121531563521933496) (lf 8560172030501967134728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368201) (lf 13423108168) (lf 1368201) (lf 1368201)) (node (lf 57729796874311) (lf 1117015864433705004) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 9298167937122211463254) (lf 15638257831) (lf 15638257831)) (node (lf 3490055) (lf 9076473702282449567758) (lf 3490055) (lf 3490055))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 9076626824669780443150) (lf 1204359)) (node (lf 15772000427) (lf 1080976068271767619) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 11677466670) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1130494775062216712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3293515) (lf 8707800033984021921814) (lf 1138699)) (node (lf 1482805) (lf 1144001175226662928) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 9371846808334429126708) (lf 5839151123) (lf 5839151123)) (node (lf 140203773485231) (lf 1130534358420930582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704425491) (lf 3359103) (lf 9003056050843736145988) (lf 5704425491)) (node (lf 2039993) (lf 2031632) (lf 2039993) (lf 2039993)) (node (lf 2056413) (lf 1135043457754038326) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 1062977065811017832) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1843359) (lf 1144009973803499566) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 810742495222071340) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1117009269511323724) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 8559928838321111941132) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9076861011850404134926) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 16107462768) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162635) (lf 9298077843139431333934) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 1130484879725854732) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 3408225) (lf 7674737337554715590692) (lf 5167521805)) (node (lf 134702859460773) (lf 918829986595848208) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 9371900851529957670964) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194349) (lf 1130538757407031332) (lf 16175194349) (lf 16175194349))) (node (node (lf 47832447049751) (lf 112155286855696) (lf 9003074071839315427408) (lf 47832447049751)) (node (lf 1466523) (lf 8855211861385427648542) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 14362001472) (lf 794717) (lf 794717)) (node (lf 136905775538359) (lf 6789032397843495747592) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12148121765) (lf 12214362166) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 11543248940) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 16644735060) (lf 7852564549) (lf 7852564549)) (node (lf 17114800353) (lf 7305793435686459179020) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 9076861015148939018260) (lf 2617319431)) (node (lf 61026049810471) (lf 1080980471888609364) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960662733) (lf 9371909855430677545006) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873101) (lf 747682759824424974) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603766799) (lf 3178861) (lf 8781532975879558823974) (lf 25840603766799)) (node (lf 65425170161703) (lf 100059853537296) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839052823) (lf 136351656181814) (lf 5839052823) (lf 5839052823)) (node (lf 7986913395) (lf 1130517868027969592) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 810737553727979550) (lf 118209782145171) (lf 118209782145171)) (node (lf 1024061) (lf 918821190502973470) (lf 1024061) (lf 1024061)) (node (lf 8523620447) (lf 136354475016256) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968232630) (lf 7674584199774221926408) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12282355879) (lf 116553870237760) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044231) (lf 123156845821996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 17047683198) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 7305577264003856629774) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 9076545764274534137878) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1135030259721961539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 9371765743541136310324) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1062934734143586324) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1224988445433233416) (lf 3228021) (lf 7674737348549831868472) (lf 1224988445433233416)) (node (lf 9076626847213796245654) (lf 918844280247222288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 131953610063926) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641320661) (lf 1130538759554515012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 954870334929666092) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 139648580960286) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 139651399532616) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 8560181037701221892104) (lf 2072827) (lf 2072827))) (node (node (lf 1515685) (lf 954873085252239432) (lf 1515685) (lf 1515685)) (node (lf 57729259986953) (lf 9372080991117006307372) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 9298240000213807661152) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 7305649321597894688782) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p34362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c27884f509d643d429a9011202643bc46490dba1da105c8f050138b9e11841e65011895e130c40982ad21e5117e12d808700be016c22f9009082a021c02f805b00b247b48f1900f0bf617fc809901511924044814c45b0da6125222fc25b07460b4402c819704ee03b48f291ed234a0054012816909e213d4275845f082a478c2c883c908b6116429a8ed31d9a3b5c4648ed088bf437c76190db21c214d4464857f21ba1b4c22f8496a04b10548124ffd81fa021c02d800b000205ac0b98ffd04de3f8480d827103f207bc81c9035200217748fd4813801200044095027921a23aa7fec0590c061f9402d826f03f23ff48d59024a02f13ac29a4ffd8c06021c3f281ef04de09c40b9816b00b63f761d18059001600048f183e9082a13d47ee9027202e3ff481485e523f716dc15491f98c1e06f48fad1f711a946ae20a91e2a03b175c02a83c891931794006800b0b621ac431a860f11a61f5c46488eb0b1e1cac349488d91762232456c05f00ba016407e907523da41dc1d18087096e41048d584d720f617ec1f447e5a03a0b4407e805d00be018402c87e5115a424c8df9074915b03f4043805f00c201640b588ad21c606bc0f685fd0bee07bc89491f5224922b607e808700be016c02c91bf201a41440cb80eb004a05a426b90408fcb4074168808700ba017c0308059115a1f9483981af03da17f42fb81ef2132425441e90668fcb0b4480e88ad00ba017c02d8059237e3f9c07780b1004a0054078819f23da41dc1d480b7010a1f940bb91b920f617ec36586a70512125c31f820d08de06fc2a981348fcb016416891bf00ba017c8f690770b6a021c042800d001600040bd9045096e0ec444687e5107602f40dd91f383fe4182456c16b115a47bc8f94813824a204c28551f7921e20d28fad1ab107a12dc82551f3810e017c030805b00b2402c7ef81af03da12dc2fe85f7206246ac81648ad80b246fc1d1808700be016c02c800d000247b48f78fdb201e12dc2da91ab0762404c44585fb0fb60fa445691f189ae142a8f7c19701e146e6043805d00be46ac8dc883d096a1134830907d20f206b402885d1049a0b0c0e651ed883647862fa91e2a3bf043c1a4483d8bba16d400580012372183c06088dd03761fa63f4883c816b060405a51dda02612dc8d5c00d000216d42ee91dca03b407407e808700ba017c030805b23d205ac8d591df205609bc87151df80b2003400091e30bb6180c2fa905121da12dc2da91dd8c1e469c1d851ab875203f4043805f010a016421784290bea0e8c1f484d703f24144820c4b7017e46aa80ed1e10b0647b27f1c0bf04e241048ef901d23ba3f8a820d1d9237241028f6c285092d479e47788aea3cb02c40764cbd855a32f28f0c3a901fa017402f806100b6021402c91e123ce47a40cb815323ca40ac8f5c3a307c547a67f7826f20e947960cb815323ca40328f3c19f23ce0a1424c51e7887a0ea4043805d00be018402d808500b2479c8f48fe720e609dc20d907b237241da8f4c38502fa09bc0ce856f23c9479e1d4808700be018402d808500b2065c0a991e520160e8c20d83e9201e176c8d451e583c607e48e2842aa3c302f48f051e387460f928f0c0fd016e06842a783a9010e017c030805b010a01648f08469074a10dc076902b201a180c1f281f9085d478624582811795474e1d191d2a3bf09bc0f781f92005477615491b0a3b700940b451d98bbe46a28ebc26f1fd547563c081ed0bfa18043da51d38c060f928e8c1af03d9473e1408bbea39b04a4097802ca397168c38e51c98aa613328e3c5ff238b0e8c1f451c3915215e28e0c3a30c060fa28dfc1af0c0607b28dec88b121e21aa8ddc54f091611a2403c905100d46e62ee91a8902b23bc40a48e3920a238a8dbc6e50e35207e2a784689027207c40951b5921e222a8d9d18f117d214e48a88529153244c45f47ed8fda22a28d8c00d001600042e183af037a46be44688bb107546b6317842ea357003400083ad0a16222c40fc90f11591fae3f5881f031146a600680010b6a0ebc30791a79116243c46a51a582fa060407649178c7e19f247ac8f50d712186430890b122d468e2f98630a34316443ae519f8b3a168c351491f8b22164c35148f9904a246a47ac91f124223d23f7c7ef11f1461e1ad9186a33b4594488519b8606466619e827ea32f06c40d98348a32b10dc29a51938efe0d9433c879ca2f71dec8bd517d86d645f28c8c87f231f245440f4811a2fe0e3a3f8c7f11021463643f885f922a217a8c5c3a5074e14d28c4c11b0de6133a8c3c54b0cae1e328c2c2912307086c1b08348a303152c0c4517f922621fa8bec28d05cd45ee2a5878aa2f3174c1e5517790661aae486883e8d531aa42cd86aa81e303c400e80f2910f0e3c3f9c7f3110d45d63eb88c90b1d216e47d885aa2e70e1c3e548579242215a8b8c4a1099d45be0e1820c91ef1ae43c688f712272454489516d80e203b28b5c36f072645a60ca916790fa20a64908828905f249c462882ea2cb248448f516391a6243446451618726457e48f892110f945761b6915b86a20e4c05e8885031620963f88824a2b302f40c5915782020e5e40f891510190e561ca8bd7017e2ac21cac0bd01862c42190c39706420e528aac53f06a206228a9c56106de064a8a8c43508cd453e6eb847b1b2d) (ReplayFast.packedGroup 6 0x1f5e36d849889e7017c43684c700ba01648f69077010a3fc2139c05f098e21b402e805900b63f9c8f690770bba021c12d827309e622b441e9071082a40a48f190790bfe18d435885b11fc241fc30986df11a641f43eb88eb0d261e7c36d85831fe71dcc3e8483d80ba017c043883d23e522b602f805d00b247b483b83010bfe478c20a9071237222b482244f3898e21b4279845f80be017402c91ed20ee117c04381ff20c220f48388415063e339a7f8c17b082a46e483844f380b221b402e805f098e47b414284f320e210547f5c583093113ce02e805f20ee02148dc817a898f131c30183a310da021c02e805b00b213cc8df81f920163fd47f886cb1fc60fa48f186a70eae105431f8ff71fd63fcc22691d8a01721b4263805900b6017427980ef016202bc012801501e6066c0cc860323c610541d183e9234a07d40f791bf010e02140bd8fdf0eae3f8c74f906f2016423a7f1c6cb0d5113ce13782711fe9131e27981ef03f221b4043805d00b6002c00084c71fe23f942ee85b70c1e23543ed8835037608a411a82890da63fca263c0590c0607d40f781f910da021c02e91e3082a131c8409085107a418a263c05909e603bc05880af004a0054079819b0332180c8f1841507460fa48d281f503de07e48df886d08be021c02e84c720d63a648458fe32092402e012801500b2180c1d183e903ea067c7ef82ef09d20d2429a900b0262154c2aa8497050e0d9a805c025002a04d414f8363236210f42ac44c790da021c02e8085033e05ec7ef84e920164194748853523f20a7c1558135098e4242805c5dd235220f421e844d21c241b27efc2fd09f60a44250813489e709bc0ef886d010e017402d84f303f207bc7f8883d1fc93f6e161813490db03f402f806100b601644368fdf20563f6c8714fdf90da017c030805b1fbe439c80544c3897e130c29a500d8ae606827efc86d00c2016c02c81af201a3f7c81882710bfa07e40f6902d05ee40cc2ef806100b607e48168087001600040f78fff0b6e183c46a87db106a06ec114823505121b4c8174fdf90da3f7c806c0591fb7065c13780f29d931cdc2c3860e9cbf0094076486d90da03f4043805f00b6397c806817302d641447648fdaa01f154c2364fdb832e434c1d1805923de0fa4076827304ee16442d085ff0bea005401290f121da05a48fd82fb21620a4414081cc9d9305cc869816b20a2135c82090d909d613c426b81971d963b241d1805923de03b48f2826d04ee0054013853521e2404480990ef0c96436c1d191fb1fc242c436e85d70b5a0f6c1e54e5f90da016c02f90e702d63f6c8748e5ea0131c4c3bb4e5f80b6017c72f8e610746021c02c91ed21be0fa480790090bf64772874c86d00b6017c873816b1fb6397c730808700b2135c82090df2011439e0cb90e58b060682464c35307250afe2e9805504920afc0e6486d90da180c464486ba3ee21aa7f0c5dd001a002c31a86b10b62163c8b1861090db21b407e808700b601648df826f04e207e40f781f5203640e481a900102d647ec7f0502586c60d940e647e18fc222bc285486d90da4092843c229051140963018059237e23261d1805911913f761d188c982b20fa2436c60303ea07bc0fc8271119221b4043805b02d601648f18fdd2049232630183a300b223241f44fe38b86003400084b705520ec48de8308919313d4436805923da23240ac91be9193021c02d88c88f6b1e043da48c983ea05ac7f1486d84de47ba3f2c8ef10d9117e16880fd010e017402f806100b6016400580010fca117c46490931fda421c839826f035e07b42c8859b0bb617dc0f7909520ce16dc30788d50fb620d40dd8229046a47fc84b48c985a2017402f805b00b2232483a91e9237d23261d182d100ba017c02d805909e641c47458fe71d1a10541f18ffd23c616442fd85ff20f641fc8149079119203cc077819b002a02c4900502189420f2a464c05f00ba01648f69077010e096c46444f380ba016c02c8603237e46ac8eb445f85a203f4043805f00c2016c02c845f09e640ac871826f035e07b42fe85f703de07d40b59129224a42fc87f91fb20ad13ce22f805f00c2016c810900b23de017c030845f20421f9427990d69d8b0e840d68055005913ce02f806100b6402c13b90e904b6065c168808700b203b401281691d8a15ec27990eb2406439c46490e50db2108424c520388b6438636984969d8b0b4402c805f00c2016c805819701da00940b4801523ca09dc874825b07423b1c76280872406439490284ed094243ac46490e121cd481629a857f0341480e1d084210b923ff4900c3cb23fb128429a502188be1f94168808700c2016c02c800b000206bc8fe81ed0b22166c2ed85f723de408481681ef1ffe16dc30788d50fb620d40dd8229046a40bc8ffc45b0da619fa8fec45f04de016c030827120623f7e030805b02d605cc7ef9019010e018402d81f903de40b47ff91fb855247e600580010bba16dc8fc50e18b9e116c1e6445f8fca0b4407e805f00b6016422f91bf21c247bc80650e185a246fc8f790091cc2397c86fc4150746478c1f185910b3613c42758ffd0a6a114c21d801507913ff62bf84590925117e7fe825b0fca03f4043805f00b605ac0b9845f21b2403482890d3032e09dc8788ecb1d920e8c168805901da479400a802502d2)) (q (ReplayFast.packedGroup 6 0x4132940d18f105549fe1118348a4fb17d41d183e70ec2105c37290bd24e6432a93dd0bd082e0f92758c3a302b20f9a39ac2d100ba023c3fd88010ffe1fe4487887b1176243444588b1121221bc40b830b06120a7c1d79279219a1384285850d028e14e42b0836f1d621dc486586df0e6e1cd42f284c6a4f317d41d1874b24ef1da41f390cb082e42f4939c03724810ebe02e8305010a49d485e8399006e0ec41d78763095e12dc22690cd209a3ed4270804b24e6051293ac1370bea0e8c20b83e709ae05ec285814500a612bc939c10702691d8e01b83b1248212bc86585c70ec549c620b90bca4df069c2f682e103b9499693290c4a4db069c2f781dca4d7069c16b926983ba49a441f5099a1320f62934c90d0ff2023a933c89724a2076a932d0bf03f242c4030808f24c7200443d8899211d17ae1cd85eb09ba0f62929c05302f546f602c92531ebe01dc0398075217e41a48de83fb0736137c92583d8a4a7104c929522da45a212292dc2d7055a21a490c5253a18e01649298083010242c483485e324b64134930c03324bf023492ec80110f62374307525ba4b205dc85a52598bc60b5c90c90712499494e92990bf0bc2016492bd23b011949563fc808ca4a742fc019904d0bc20e6c02c920311a6243444883d909be05ac834424f849e090c1a452519176211a067c253019e10f423290bd006e0eba927c013003a16c486385b504a642f423280cea49b16c4307524ba48e183a924c3d7248f402c4695245806605ac82652438cfa168c38d5241873216fc91fc4b5076148f60fc842ca477200443d889907ad0f561cd889507a941061d18419208113fe14f872089fb13f429184fea3a7020c8e95239894213ea91bc6e50ba616b291ac175209948ce25b83b0a2f30e848bc523180ba0514002808ca45f0b8490c522d90f62374305522b806a00c47da52298bd613941ec5227a4060184912c8db24470234910c8bb0ffd0c062ff807707cd0bfe17f83350601487e02291b0a43b018c05080109fc306947f0521b8e360a543425219834e484a421c1a705b2077483886109017210c482880aa42f069c0ed9215a0f20232909c5e300d20772908c6e50ed61d82907c3a307c148360d3810905ae0774905c14524132114903c8ef10310b3e03e83e485970b3c19682caa40b20bc0c9472582a615bc27d471f8e3e323c1ae8b9e8e3f0d4c1a6834f17551a1639285950e3d1a0634285930d0103063bd8547018223ac32d823d1232215647d8854a407178430752018bae07328ffc4c10a6947ee05480caa3f31b9438e51f38dca174c38e51ed86fe0be28f4c5ab005947762e784650d09476643d88dca3af173c48b51bd8bc2178c87141bb834a00ec11a81baa37302a407551b18152033a8d5c7810efe1f323b1c6e50e411d7e3af859d0ec546a60d791638c0207b2878c0ef043a02a412c50eb874215342a783cca1d324a443cc329111221e2485c92510cf242c43350e78bf21eac3ae50e18eba1d6c17b84f8a1bf02a406650db83020332850c4a30de1427e05480eca13706c410e802ca1334124047506f80c241ba84bc2d903b9424601085aca11f17bc1ebc39b07ad422e04f80eea1030e6c03683d8a0ff20e4480c8ef120141f61488348a0f706bc2fe85aca0f31aac3fc5077811620d641a890f0ff541c635588d2a0df0e6c1eb905181164126448890d0ff1397e00f8e5ea08b10441fb8e289d0b3ba41548e84914f242c45348f78ef623da820c049079540ce2d687830dd614d2818c053079540be0088833121a1f52814c32910fa2484438502186a20e42809c399075d3e9e01d80431f4d40461cd83d2a01724344484ffd8a4214cc2344ff5834a06ea3c4c77b0f113fb63c18fec9fe30e642da8403075d3fb637385349fc30aa42db803f03793a5e2da84070c1d21a6184883f121a21a2069c1530ade0672068c0d1002a034a74ac553076611a2464c36d11913a2e38a87030b5923ae1ae865b0f1923861a9853d0aba22b62bc886d8726230c4628884907b1dfc2aa870b0f391f6e25c81888d5b014c1e346338ff613ce00887db0fb109ce0408272898f15e43d3845fa2ca22f2139c3a309ea17fc1f4419b870e1ed2079c5c90789021e2db81ba801721b402e80f300c2017c839805b1fda09bc0fc9095010e426407e90931fc6002c2ef87ab2135021e436805d01e6018402f907303f242542ee800b90da0174079806100be41cc02d8fed04de07e484a80fd2126021c005800103de419c2db860f11aa1f6c41a81bb045208d414486d3212d03ce43680fd010e017402f805b010a01641d182731fde41d48f48603237e07e40f781f520d2117c07980ef07d2478c00a802501623fbc0cd81992142427421785b71d2e3a541d1817b1fbe1d5c27486a90d5a14d435786c10b2618cc2628613213e0f3446a8235087a1f6c470865c88bf42742ee85b70016000430788d50fb620d40dd8229046a427c368828884e721b4043805d00be016c02c84c71fce47b483b827320f617ec13b86cb1fc6478c35384150c7e41c483c844d23b21eac83f427380be131c436805d00b2016c7f391ed20ee3a3474583a304e603cc077819903360054058845f115a20f483884151ffa478c1f185350b22408222fc86d098e117c02c886d00ba017c02d84c71fce09cc07984f3033e) (q (ReplayFast.packedGroup 6 0x42c42f790b500e641a416b839b00b2051293cc4df24f14a9e85a90bf00b24a9c03f8079029e055c0aa90b1250643343b690b51ebe400494190cd0be61d84372816b219617bc85a904d059600cc1568b53242e037c83752b18b461a9a93cc39b24f14abe1b182c4a54f42fc83490b50736016426f81f9216249e62f792a703fb0b5c936408fa18a023c7af92af011e3d7c8628179217e49e485a806b03f94abe1d185f5083e0f92956d0970dbe3ac639b8eb1109113563a582fe89a3134428d84d4a50701b4941414589be0f6444a88ef103205140849234a5571d2c27e52a987420f2a953d25107b14a1e2c986a6a3b714ac29284f683fb0e6c0fe90b1034e17bc16b91db03b949ee8dc9000a4f305c483451db909221ec44c876389be0f621eac90d102d023e862808f04120f522c5d1db01d50f5685a927907aa49ec2fa83a30ec6162c2c281f92162017c04687ff1176211c84b81dd219a4a1c3b483e72196105c2df90bca543138439b527987aa49ec3b192791f6a002c0fc808d21621ffc45d8847254a425c83492a1219949e6953906924f2016c95452798ec60f5495390692542433493d808d0ffe22ec423909724f14aa64379000a54349ec2fa83a30b16161427a83e7082e42f42df90cb0dca1d8416882f72162017c95052a78ec60f5493d805d011a1ffc45d884724f24a962c5858525330b5c0ee52898742013c94443d587aa42fa941c5eb24a2425a931c0612063498c04647638ec640c4941527983f242c284bc1a7212d40c63b186250c5e186c0fc90b1034e017c93c90bf07460f9c943927b011a1fec40087ff121e21ec45d888b1162211c0ee85ed219a1da481890caa50f0b6416b9287219949e60fc90b100be1d8c3b690cd24f24a6442452a38c6a197294dc10902891d8e3b1805d00b6002c834900110de3ed23b1c1f921624a6c85f8763219a49ec90a92798bda069c93c52a1a42a077293dc5f5074649ea94fc59f0b4200b294dc0610ec643340fc90b1253a41a4922876300c24a6c046529d87360b84914926d24a3494444b529ba19a200494cc87b113248fa437c197213d1d8e0fc90b1041242d41ea90bf10de1d8a1eac209216a07e4858805f24c60f5294bc05f01194a56445890f25271fec046528988ca0f22437c3a30be63acc757802f006e48ac85e85c9082e0f9c1e484e909de118e23184570a691d8e02f808d0ff61ffc48788bb1116211c437928900be069c2f981dd061216342f4829f21921d8c36390bd24eb172493a527b806e49ea948c4e90a694a3e0bb808d006641321eac05f011a00141ea924520d10f5602f82d709be051440c88ef07a94a3612d80ee875f179c1eb408fa18a023c1d7526982de4132047c58b0b0a023c94690cd03f242c4941805f05b249a2946c76d011d49f639d85aca47f01842f5408f8b16161491f90cd03f242c402f808f0ffe22ec423927983ba0b6493c523f8b0a48fc2c581f92162017c04787fb0ffe243c45d888b108e0774168820924fa42d427a926b20d14a2e17782f3069148fe85f80610b0a48ec0484eb190f62422465c90f1196163a481c90d12050aee26482bb0e411cd605480ee8487012c055824301950ebe86283af0e6a3ac491f92838eea42d291fceb10b8a02443fd88010ffe243c43d88bb111622c442381f92162069c02f903121961da484b90cca06317d48188417217a0e6401b923ea0630e8c1f391f1095e40c2758ceb124f3082485a4eb19d62433404887ff1176211c0fc90b124e3069c02f90978bda425a048c08f00020242758c5f5074649c4858805f011e1fec3ff890f1176222c423886f24f242d4758927aa4f34a2402f81a70bea171418481dd053e16342f48763219242f435e9275882e18c2938d28324e2000402e809120d21fec27a82f7121e222c93e52718bea171404787fb1002243c43d888b116249c493e84d70a161b342578631082e42f401b924124ca432a938c08f0ff2243440b87ff117621bc400887b11621fec487888b060a021416882f720d20c2414f9275217a0e643b15099873200dc1d847358e6a4264858523d8c7e1a9a84cd0bf0bde01841cd9271216a48f4019904d2132137c93b5271a17e17bc030926b20d2491491ec5ef20dd1cd6862923d217e0184047880110f622642f58734a47b43142fb83af0b8a021491e86cd0c61499637287910e350ebe86290c724ca07e4858805f075e42d404787750ff6243c445927123c2105c85e8399006e0ec425b8eb1209a4334170927782de41a2758c3991d6149c602f81a70ff61ffc48788bb1116211c0ee858d0bda43348f08417217a3ac601b83b1248212dc3b190cb057641321d7c05f0bea0e8c04787fb0ffe243c45d888b108e0ebc75882d705b241a486684f524ed3ac60d381dd139717b439ac76d21990ebe39a805f011e1fec487888b0ffe22ec423886f075e41a44e582d9219a13d493e49cb80be069c0ee89cb0612339c2f6829f082e43343b190bc875f017c04787fb121e222c3ff88bb0ff2243440b886f100221ec45882d706120a7c1d7473580be023c3fd890f11161ffc45d884710de069c2fa82d10e6a077418490690b1a17b414f90cd24f23ac43b19270a5130b4416b927d250f13d48345285834e07740eb85e904b6432436187ab0d514a0e0fd90b4a06312d425c90bd2062) (ReplayFast.packedGroup 6 0x224603b91e28e670104399488b8bf6478a41fc5cf2511206e1bf9184902f065c07547ff90f62122129c00502ea094a3ecc43708d91cc62fc924e879741c430642eb82f2001215dc56d0335094e85f808f07f641342f0839b000a094c83484df07b2224448688ab0a1612bc25c84b7219642f42e983a1009202741e5425382e200120f6c0411d2e469c399416fa12e033e838860e813f491c30640059ebe023c2098004800f020c8f140059ebe206c858805f03da027c8269277013e41347af81ed103642c404785e3257242f4002860f0c2249342d986af218e432c129922b011a1ffc45d8847245e43343b582ba800b027c826808f1ebe05bc40d90b10bc64ae485e8053034e135c46a88d311b6243c48688bb1116205c41f87ff03b60234048825b000e001491580cf0281027e7af816f03da0bac40d90b1011e178c26b9245100221ec45888dd12124a9c286860f0c22432c2b985870d5e027c83484f5219a1cc43cf8ff2813f3d7c0b782eb103642c404785e3257242f4922880110f6237430786110d5e135c45892a72196493486382531f6a069c3ff88bb108e076c12d85890ff2243440b87fb121e1f6401981090022050490e809f031e400403e80ea903707d40f64733873216d491942ed806e02320f6c16f09ae3d7c04782eb05da016402f805d00b642c48349001035e180c27a826f219a07b416881651d9221ec4008091001646e47da42ed85da05ac175808f0c0e1ccc041820c8e6705bc04790b505d63d7c834881b219a1ccc2ff84e909de0bb41d18eb31d5e22bc90885850bba178c30990c921621abc13881ed0e961d5c35286470c8a4a2c29a879b0f95484604792b9256642f2457cf5f20d205bc26b88d311b2236c48688ef1176205c45787ff0a1a02342b98005028248360c781a08e67023c30383e9835e0832176d0b505d63d7c047816f09ae413492288010ffe21ec45d88b111ba242442392a70a1a432c2b9817b09ea13c404090cd0bbe425c764860f249a184485882d10b0e431c35781af0c0607b4399819b0f221f3a175cf5f011e05bc26b8607217e10b41cd85e100c20f6495c8897112242f445d890d11b61fe4307924d011a16bc8639289245505be95a82eb02de4ad47af81f52162017c1758f5f05da4334826920d217e02041d1808f0bbe4ad492292b9100242f443d88dd0c1e493430885af0b66431c35790cb07d20f8c2ce859b0f221dcc33d83b30e35094e3c88252a41b01842f5904924890bb617592b524d24ad417582ed1ebe023c90690bf0bfe48440fa90cb216216cc2f1805f24c14836030923b24890bae83492b5241a42c47af805d05d64a3a95dd19107190bae04785e310021ffc43d88bb11ba211c307922f0b664334865808f05d642c42f188010ffe21ec45d8899108e486416892110bfe42fc3b1c39b0ec50bae30082eb24214ae601b92251d2d1cce0d782710c7e07b435282d10f3e1cca95bcfed0a6a0454256425384a6477295ac08f0c0e4834106481b89c2206a906d1d9241904460888534a3ff13148ff52b380a6023c307924d0b5e16cc86390cb0dca132491b83cd0cc61d9c38d520d9ebe42fc03092b320d2483491dc08f0bc248ea959d0bf011e181c21692ad89be35d240dc2db10363b262ef8ec8a533069c13181da87630e641d85291834e077293dc1a70bc64a62067c0cf031e037c93d5267834e0ebc1319266a49f1eac3ad51bd81ee022a8b1c07f035e0bdc8b140cf9ebe023c00e924f019e46f2932c5cd24c93b2646e89091d91206e43d8801103648c2942c5b324054916019808ca41b4914046520b80fa471215dc6e50ba60aea320c6410a69476604191c0a18b20048ec860c939741e4044487189de4a42047d0c50412023a367c3a30d9d0f961d1808109ea0f9a1f0c069241907ee2a984ce811f21c486285f5011e0fac1d181fb00ee0f920fdc9cb216242d443883a3011e0fac8628f5f00be482c009808120d20b5c0fd90cd0bda13842049235241a42f4865904d0b9213241e541fba416008400981fb1ebe431443885f50746023c1f58eb31d5e102485e85c907960f242a983e109d213bc39e8535086a16b21f0c8710746431404783eb07c11b3e1f583e483f73d7c04790c503f6172420490bc83f742d47af88712416020483489cb21620b5c03e900100be069c86285f5011e0fac31886af0d8e1b3c86490c70bd2098c31a81fb03b948d602f85ed2559482e438808f07d6478486249cba18a21c42fa83a3011e0fac04183e4898f157c26348f3855a21a616c8869212d2026486880889cb0b84272920b24d921c685f808f218a0ff41058f5e9033483491a41fb8d2a212443d88f2828b24844388328811f431404781450412020c858807d200201dc7af808120d201640098023003a42d40fd89cb10310f862fa83e0a4eb18942d6481985ae069c2fa81dd107e211448688ef0ff220640469231006e135c85e841707c107ee85890b520d20b5c0fd85ed0bd2433486486c724d642f401b808d0ffe22ec4239284a4d717d493a41fb85ae069c2fa926b03ba03dc41f8fb5121a1fe40468037217a172420b8631050e032a0a2c08f218a05140bc81faa54f12e428541fba18a023c0a2817303f642c40a2805920d23d7c85f85ef0736137c1ec8891121a1fe494741fb83f6051685f92a700ea)))) (q (q (ReplayFast.packedGroup 6 0x47ac22c84530ad2405a908c81510711cce399820b228943362f1888d83ee43e2399c1f7040e080486890f92212433482f8fe11076223439950cd82da42ac034842385ae248220ec045015210748a0921103ee081c10090f921a2178c86691230806108a866c40d0b6e178c88480710c1a235446988d923ee43343f28fe1226a417c20c91d5229a05b4155830905ae42aa909c24b019510760548071243a452c2ee80450402107486892132246117486f5213880e108e02185b70c1a23548da91f720263fd421e8229243d1076054807103ee43e42f1922707d610742119135224643344699212a44f1abc7f5521d84ee03ba90bc20121a248262db860e883b01c420e92092281484e2da860ea42301c4904c6b52296480613b8734a3a3178c0ed447180be4912235c46b0a3a11c2398c7ab0e610eb602083aca19b17bc03686ab251a076a863c501164d430e13d85fd23a14306016815b01d542be1c082fca02317849244ff99ff240423b1c06b0ec541b642a884ca0d70a44162506781be3112832c2992039418611185aca09713241e650438b3619ea802c0ab044d400e2438dc69fe311147f843ad896e0eb27ffc38306913fe68f388949fcb463c8aa4fd989be2c627d7c5fb23893e66034927a9d5f226c40e4e5b85c2138440c40a5813a02926bac54d099928062a78466924316d40ee489382560462418c5b30c1d00f601e90c68d8717241e445778bc617bc86040a5841607dc0bc91bf124202940b881750aee418c95690b28aef15dc6ba86c309be42ba361c2d7219a4304825925921863aba2bbd067208641ac83085e3200207b4805906511a620fc926906c8aeb1b0c31844b18aa60b56266852b08d102960b88faf1fca3e644908005014a400c8d392ad1ffd02967f28e5b1ff23ffc1cd806b09be178450083d91126225490391e70a1a15d42bb817502f23f647fd810900724a6c0a084f305aa142c0528195096220c428b4ff99fca01dc1808915200a3fe417084e119ca360c18b82fe9f670f241e385d3099d3ebe8df892102e23ebc00246138c2616143084faf9aea3ecc90084df1f5d3ece7d9920181f22c028eac4c922f146fe03b91eaa34f01dc487519b82ea133a8c2c571033924861058005230a01dc4905193886e02d2755ceab1d5a14d28c3c37f2335461600291eb124145f63f18846a2f7111c80950c3907e430a8acc5e107ad43862da860ca19b4004865d25120d143262e28630a18f111c7f850b5a16a400285fc5cf07911cc68cf8730a17b039440581daa16b22643ff81daa16320540084921881a0fd486049158c060f9a487c5f507cd1f6e29f87da921b462c95b49098c024382421c5e31085241e02f9216920b0ffc91348fb86b645620b7c5e302dd179e2f3926690d3017c43444e580da1392479c06d24f103061ae80c091df06bc8ea48eb87422422468c3fb2509233e16c9234919b017c47948c580d24a92461c3a1246d22ee036929c91730e6c91441fd80da07f2043c1a5010d22de3bd88ea8f1f1dec3c741b9834a06e20dbc1a5036d06f60d281bc875b0e641d648b5860e45f20ebc1a703ad0f661cd83d883b7069c0ed41d9834e07623d1c77d0f451ea63be87a88f4b1df43d248b38ef6461a3c5c77b0f151e363bd878c8f4f1df43d34733880e1cca444c76724c920c64448830904f22244134877918a21da3efc8c50fbd21ee46288c28feb21ec3fa47e790f61f9a400c87b1001213e45d884e8fc722ec3f148979176225a451c8fb1145203e47d880e90eb245443a484b922a212a44dc921113501be490806e90c72484431428f91de0a3a452c8ef120d21ce48288728fef24143fb48a1920a2292402c90f10092176486885c8fab24343ea458f91a2163a44fc8cf0b1d2276466858e8a2f22e428b489b9166145a43bc8b70a2d21d645a8516886722842194873913a10ca42ec89b0865213e44f8432865321dc194484d90ea0ca2425c87306510a3e42e828e8433213410c47f7909608623fac84f043101be3fa806e8fbf1fdc03740118fbe00423eec7dd00211f563ea80108fc71f8c00847e78fce0042850c7910b9a490a847c5fb241d0ebe03383aea0d301b4936430187460c02826c3fd247d0b3e1d182cea04b06b4900501d8f0642820ddc5bd03754006036908e9f4f00fc7d340d382fa034a356c3a10d590afe0d682be9fe706b481240f3874203ca08cc17f02311bc63c186f0844f06c4113443b874a10ea0e6c1ad03990f1e1d083c6879b0e841e6464b8f0a192a1f3c3a307cd0a760d9829c895b0e9c256419d82fa06723cec77f0f393ed61af917a87930e841e443c587420f121f2c5ff07c93d7e04191be9d930e8480e4eb38aae464a757d0af2176178c0f6490988ba0f2246ec27b0d5122be0b281df01e10f4e2f0839b24960f4a047c4a109ed00160028171011d22ae0a4802c83db101c0f648498fa21c2c3e741dd8bc6069c06781dc85730ae41a4408f800a07dc04742eb8832478a047c2eb011d18263588608903301a40d3929b2412484a1f1c5ff23c5094e1d184d707c5023e0029069216201a4129808f0bc642d442483eb10320e8c4578004909341a412983a3000a023c85a88ab2162069c2f182d72426212443d88b111ba3a5c30790bd0b5e106482084af0a1622be26b84e106024332455c1f70009) (ReplayFast.packedGroup 6 0x42ac20d9288a56f1b2c0014459a0be10747cb800721f200cc81f805b000603ec044922111b6116435786c7228a178c208860c88b310747cb840f256a442400390f9083a3e5c82f8033207e016c07d80890ff21aac3fd91f7256e451495e825b03ae402c8da9001226a43a4891841715de080c1838458a57b0a2410182291fea434295bc41d1f2e417c019800721f240fc02d80fb0112488446d85e30822183a95ac41d1f2e417c019800721f240fc02d8209228a178c20984710ff61fe491091f70d56236c8e8825b23821834357828903fe08a404390d0a38316dc8e052ad8bae4ab2959c6e905394a963f28308a47f10740488f96a297175c02a83cc8c8f191c1134007800e07e48a24007800617f481f841d1f2e452c91f83eb07fe001c89a523f883a3e5c02d92a4a42343448dec0350119452e94e80030bfa16dc405913501061b3c00186c9000609c420e8f970bfa16dc01a87fb23ee06f414f81f5221249648a6880b226a020c3fe91e7102f000c8e286a70d52135c2d185930a1612bc39087b70e45202e91088db083a3e5c1ff92028283168c2c987208007205c8a2914b1016050486885b70bba183c40580031faa10747cb88db2442497c20e8f9700063f5440592108c2300c402d91bc82830504855841d1f2e452c0f790f900be202c0018fd5247e40fc30887f90d56205c8a291d104b647ba308c80b00063f5420e8f970c22497e00580908c23202c20e8f970006497c7ea4141901610747cb80031faa00c402e808d1016452c40b91450bba488446d814122821ad430851c183fe43420a0c7f920161aac8e090d1083a3e5c02e880b2296205c8a285dd0ec644d40a092b52246105495952b5a442236c8a58817228a177474b52b38ffa479c2eb8055255212bc40582530a154ab602a92a8a54f402c3b1525f80620232908c0312449431601885dd01fa1ad4862808aa383205c8a285b7083a3e5c02e880b00063f54018914b0bba497a405c817228a1cd620e84131f2d050640b91452296020c03e90f901ca40fa001c817228a10747cb84130005010690881bc800710747cb800300b640fc02f90f900b209bc39a4003902e451402090d10b6e000c8a585dd083a497c7cb410784b60a22020c003083a3e5c020903f00b60234020880b207d010602681ad0006010489a83a3102e451420e8f97015201f40168107213e063c8e0808d0ff21aac1ea92a709ae05740a090aaa38310747cb805d00be42ac87c815d23814a9e03e80ef238a096c30192a6901710747cb805b102e45148a587f90d5607bc87c80e584c64742001c041226a205c8a2914b083a3e5c000802f000600d401b90d12246175c92b9141255a4a3481f81ef21f2098c072880b23a14ab620e8f9701f64a3481f5257882a23aa020c41d1f2e01848a58817228a177492b802f009e0134025912321a2417c2da8041244a1832020c41d1f2e018402092212489010640b91450d5e16d4423883b0082021c8848229051207d412d92a7a3a243e292bc41d1f2e01848a59257207e179c1d790f911322004952c08d083a3e5c01a929d83de4342947c4c911a2453292bc41d1f2e495c01a90d1251b092c8fd409f8bba1ad404f5257902e451420e8f9700c2452c2ee92568843172421088eaa4f3014c8ea48eb809e23aa936c5c9245549661559278a4ab171c3b88630939710740448f96902f452c20e8f9724b2205c7ea803103f243e42f4925524da40fc07b82631396076a944c08123c149b620e8f97246644d491a840f228149568a581f921f217a41049109083a3e5c40b8fd50062496491f903f24da4952942c5c3202549b635581db245249b291ac5f5246948fe2f4803101ee48fa93cc5c1037949de2e1917aa4db096c934d1ef2155499e09882c8a4cb10d4325526185220bf2435c86b0611496620e8f9700be07e487c5211a4220492927d0490ec5205e8a581f921f217a420e8f9700be080c86882092212205c92781db2452096c13190ab207e494603c8734a49f10747cb8035108e488404683eb219b1024891804f2199205e20e8f972282103c8a581f921f217a420e8f9700be080c8688035041244248a09243207e02a4927808d0ff21aac91490ab00f2205a843d087036d493e20e8f9704b6241a925c25b2169492620e840f1f2d490e2f4805f01f648fe131808b247741e40ed5237a24610742048f96a46b106c1675233883a0ff47cb522b882e0f22401c7d51006031204fc09f07ad010602082a9037948a603482d7252147d602183f1037a47d490152278a3213ea90fc59123c548760a68118a42f010c2e190e90552223c3f481bca1d312dc1d850cd8b9223aa80bc4df07ea0f622bac5f10ae9223687487a2883b107444647e18ec6137c399c7e11129107620e817520be082c1038201228a442486885e31fc247d490b4459837a434220ec3eb083a40fc032817520be082c8a283fb0bc644d403b8207040244248688fe110661aac0ed82631116452a20ec20b228a10748918407083a1ccc891441d813a012410090d10416451420e8fd5007616dc103910903ee43e422c905f23aa05b48a690ab055601a40de917724f5116610391090416451403881f721f2080486885b7219a3cd479882a91fc220e48fb87e511aa0c2490b860b05ae10341fd86af2156450489a84950932)) (q (ReplayFast.packedGroup 6 0x91e16884d7109908ae00180e30be2001c20e8f9700b2017402f8061215643e489a827b1fba3d7a071c41d1f2e08ac86880e300be2162071c22b21a2038c89a9145000617ec003807d0d9e10747cb824720be00cc11887f90d5609dc0ff81ef221243e493d926884ab043c14e4247a28a038c89a80030bf6001c03e86cf083a3e5c1239123006e16d404687fb0ffa48848da91e711b649048a6822b21a20b0c8a280030bf6001c03e86cf0c1e184c2f186af21f209ec40b42478006001c03e85fb0456434402891450d9e10747cb8f351e62091c7ea80310d8a1ff48f3827d229610f412a85e310b109f6001800700fa17ec8e284d70d9e12bc2854255883a3e5c7988f350006001c11590d100a201f41238fd5006245142fd86cf0d8a488446d87fb100a141c20a914101fa175c418914d05860734114827721160312071c22b21a2451420e8f97079e202c0178037006600c4891905f1faa175c071928f2552452c22e842c81c745142f0841d1f2e0ffc40580311faa095412d80070152236c077807901c642aa12ac007083a3e5c40580311faa02a401b9123074200cc82f802f228a0ffc2f0822b21a206b4001825507b2225444c92070ffe20048e890f900f6214401682d1021a48c48554255883a3e5c40580311faa00cc82f8037224600bc11590d1000e000c79a8f31048e01e426f90aa848f02a42eb83a1035a00b40878127039a0954123834904fa03ba42cc1ef21f1202e20e8f97228a0ffc11887f9201617843b1880a90a301ec861480ba28a178420e8f9707fe08c43fc900b07b2135c35580072156202c87c906923a20b4412d884d832e162e03c858a901708ac94e4231883a02347cb422ba28a001c06a80030d0e10747cb8f33006a08ac89a806107fe08c403d90f9011a16262db80350ff61fe48fb86ab010e06f48e88355042209a2118d145045644d41188fd5083a3e5c1ff80350d8a16dc4054231800e4804001422b800e000c03e8589000617ec003807d0d9e10747cb8035045620ec91086c48457000c00385fb00fa1b3c20e8f97006a08ac87c82310ffa1b1692f808c8463001c001807d21860b4413b85fb238a135c20e8f97115e03c490390ab031e01740a3422ba28a10747cb8035010e08ac11882290b6e06f4001800704ee03543438f330bc609a435588d30c1a1ae6357828884d3178c02f91d125220a341b982688b1348047ea426990962164134450780fa222a262c037252a4902224c19702d11106805900081c7225c3b1400781c605dc003441b84b63f8a0dbc5e31d2d001e8848441083a3e5c81f805b036e448c01b841b01161fe435587fb23ee001c87c8003089242ac16b927b118a075c8a2825b0d8e4af2224c16b01c5106e81f841d1f2e03ec8a08583000610747cb903f01f6450436580e3088206dc8918037000e43e402d808d0ff21aac0bb816b221242ac479927b226a451420d8498888306dc91b42618b6e00d42f1805b0ff61fe48fb86ab010e06f48e89291051a0d5412e826108430514428823c836f06dc7ea903f083a3e5c22091450842450407d92490891110622081b71faa10747cb903f00b6104c22480fb22821174068824b2421112691f8441800e43e420e8f97207e016c3fc86ab098a45142f18441252247042249108898b1ff48f387f9201606dc7ea80e300a6001c87c80030be2172421091412492400489a8417255212bc8f8920e8883488446d800721f210747cb85e30826183a0dbc0e300a6001c87c903f083a3e5c0db91450bc611048ea914d0b66104c92e86108883001c87c841d1f2e06dc8a285e3207e0fac30887f90d56016c94884490882442222cc59d2561112600390f901c60b5c0b590aa888305dc07141b7883a3e5c0db913507fa40fc07b8031000e43e402d9051200106de2e480e3000617c40298417255213040db852523c2483c04084fa836f038c2e48053082e4aa4262922b000617c405b8f351e6211b48ff86c5241e15a424c41838066102487440e3a0be10747cb92b52212001c87c8033207e016c22c85850b121ae48a080fb01121fec3fc91f70d56076c948825b04ba0984169810b051208a407181b721a1042e364800281c710747cb905f0066001c87c903f00b603ec04487fd23ce1fe440487fb100a069c799822904963f5405080c509e610f422384410892060c085811f224621e4764851707d6038c2b285610a0d1ae622c85890b0a417c20e8f97256a442400390f90066069c81f805b1e664adc35c808d120e1fec3fc825b04ba09848fb86ab05124a4411482d3036e434412581bf1faa028407b84f3030604740a28acd0e6b21f41c941b7855206da35cd05f256e10747cb92b5221200cc81f8735228a272c3fd87f9040647dc35590d1257e0aa412d908688b3417c20e8f97006640fc02d90cd228a1164209808c88b3001c87c90cd228a178c22c914120be4adc20e8f97256a442481f805b00061a1c79987fb0ff248848fb86ab11b63f848e8927b2522434412d825d04c242ac169828904963f540c1884d0fde4b0489a83ff0d721832960c0030bf60204367860ea19b11648a0905f256e10747cb92b5221200cc81f89cb0ff61fe48fb86ab257a096c95f49cb883a3e5c02d89cb011a03dc1f590cd1fa94afe00390f9083a3e5c81f805b03b6075c2f782d7226a) (q (ReplayFast.packedGroup 6 0x14a478f4e7f82fe06040d780830059223e20b85748c230114066458d88e6148429984671df2111c73580e11d6e00f472780f521b608a40228e3301f6101402d85c3008641dc7fa4447888e469403d8ecf1e1217bc03691a500e238cc1fc817d249603c2223c03d1c9e11cc07a818102fa01f414080ea81eb14cc290818101a2032c071c04f08cd038601e8e4f009a0604909403d81c239ac2c6803d01ea3b3a01ec447007a080c78f403d81c638cc07e803100be022c3fd91b5088e038473584730a66148405b846d02fe0604303803d1df23b14764858980fa10b2223c0e31c6600c407e80e11c1e3adc2238f1f082216dc3088ecf00be43142c4808a8c23038473580f584de03d2223c4470a5307e476744479d6e111c77c858d068602dc19882590a5116360718585881e38ca294c0e31c66017c01880fd01c239ac23985330a4202dc236808b0ff21aac8058aa702fa105c78485ef20d2405c1ec81db05a23a6c26b825b0b15111e0718e33006203f42029277111e07e44008ecf00be022a071c0e11cd606040be916c81c3038471980f90a5214bc071807700e63c2474d84f91fb104e61fb8f1e81c7038471980f908e614cc29080b708da038c05b834302fe0cc40c092c51d8a283c12c80c312f5038e77c8447161903860718ee301c200c40bf840f03de07e43088eb71e3e1fec2db91b523ee06f493b92591fc20a7c77c8f2d1cfe014c264813481c707d4070c40f0c2241e405080f900b63b3c09c8e9b034e00c430887fb0ff248848da91f72016038446d90011e12161494892190b1a3c7c2798109041239fc77180e304063ada071c4730a66148405b846d24ee496477c80e300a648aa2c2c2d703a63b8c1048f1f03fe482475b41399d9e00c402d840f0c221fec3fc91b52016400478485850d564a4416881388b0b16142f185ed1e3e3cc41f2841722f63be209cc7f92016016c0bf817d20023c24040816909ea000c84b81389013098c2f490bc827305cc77140e1834e202435581db03ae03842c681390fa94b462b381949e6b16c430640f5830205f403d80f49ccf152c1af878c9c7b152c3c64e158a963cd2708ce151c2203dc07c8e2a9c23384407d8e489c2b385471e80fd1ccd4b3e0be81a0a59b209c48e878ca1cb05f487250b1a1620492965c74309ed4b2626f822a9e0b4b242038f04a5933bb41fd8ef49e0b0fbc78252c7862e05643a582fca58b05fc0c083a1009200b2553caff01862a9a961c15902f5472e8e5867ca5830ff42048eeca3ab01448ea495192a214044a54aa181862a82362c0310d894afe03083d8a0f718fc83d52bd87420e8c21552b78bbe183a8f4c17f030216a48f452b580c2023294fc17f03024a7a958c59b0d051fa63f4858ea53b11342059012a537017494d528f86de0e42399c4dd0e6617aa93dc0c3031549a6098925f863205ea92ec505160d19a632f86690b5949261d383a309f148fe2e785cd099548de29e8f34910315bc3a5816509f50b8e1b582e30722219c44052338f0a191429a5211891a0edc217416382ba058c0165151891a19b42ab84a10766185426591511d1548062af877d0a7e21d28f8c4a1099947561619108a3830e841d284668e0b1c1438b85aca35f10bc21485f52389469e29f9140a29b14fc8a09145a36615e230ac61507b6109a11fc52b0a4a13ea11dc23f064608ea8a0c35b017a062a89ac3890fa1448e8898f8707e64492884c5d5039943e60ef82fea1171d5c84550e999360c1c67350d1a2be1e92866c85704c9430e10880c0a15712a408c508b82b20bf2828c37d0ace1e9a43cc11b10f106361ad818d0df2209c48e9050a10f151c3c650738dd612b282fc6ed04a9414632d85470f1d22de2a388b6902f1be440b456b8ad61ed20f4c1e923d941263f1889ea07f1bcc7da4fe386e21e927eec3590df21e2a7eac68d0f4d3e5e14882c89ecb14942364f578b9e4aa27aac727026e0bfa79ac38f1e6745fc3c649cb899e242e295846c91eb242c3d248c58262133a40bc359102e1e2a457c5d30791228e2528118912f06fc1634895894213e243cc6f3059121ae08d82ca90c31a3447a87a690b317fc907481790c20aca405c4a10995150639787a4889f202c227418d86aa150406181230319202e4518822900b17fc44847fd887614d2228c9191146114227fc4cb083f014c85f441d8b9a1c742d1867a848f02048f542318462091c036806b1ea9091e1188f6500d23d5a118c05d00be0184839422b80be0ff42f7808d20920f62102c41f234d042e92c82ab10d5038e2e385c92241001e0219259235e4902001c0e3000608248844003800e08143fe800309fe08ac07185f1083a3e5c04687fb23ee49648a6810b24a9001e001800709fe141c9199134840b000c00384ff0a0e44d420e8f9707fa038c8688205221210747cb8003000e13fc283913503e643e42f787fd045608c448387f904b61aac805824689ff0fac115841d1f2e13fc04687fd81c610747cb803504064342367c5ef03b513fe3fc900b0d56038c27f8417226a0fac1158007000607e413b820921f244242f7824783fa41a41ec8247215513fe071862d0c5e189c1f580030be2001c20e8f97224600dc13b82090406442486885c30d4e168c36787fb236a47dc1d89259037a12bc27f914c8d9f08ac118427d84b6) (ReplayFast.packedGroup 6 0x31841b68211119242bc13347b38f661eac3c08dfd0c5e0d4c988839310fe244c3bb86f30e261e2c2a18dba9bfb0d8414882fd05f601fc0df88970c5e0b143808dfd02da4af26fec5fd035e3b3c2d6821f0692096402580968f1306fc165412b82561f4a3a0cdfd246e2fda1a1c6ab03b104ae3c48dd5195e4c6c99a812b0341078619e832f06864182095c7410eda1d9c15d812b070e071499181e1238a027421592f708594c8e19e832f058d29e6073802c82571cec3a08281264629e4095532b82d60b22095c7410eda0aec1c3809d257a3bb409582230d0207848e2931d885a116c21541e181d2078413f412b9dda088c3a0876d0ece0aec932864b265614ac28e931d0256133a991cbf5266229dc11184352646192a99ad2f103411e263c487d2a64b0a5437847899baa32bc98d87ab0f12188c99247899baa32bc98d87ab0d3e1a841409335266e4ccc1a986f30e02260432b878914f224742d687f3138a260e1b58392930326044c185aca66f3cb40d053358d3e1a8453b87010f564cce317877694f348dc4c04a7794ee29e42d653319b4e03045fa532f81aa040a996c78d25bf4b7c48e42bb8e860aea98ec38725e21db43a087431dda192c21c8497263a00b40749326a657125c97d931d07994ca6149802ca64f15c40a7819ca64b1c443bb53238c9a4b32990c55307664b4c26552cd86ba152c9669272a1630d742a3865b0f1a246c41290b0a63f02c40548468a5db1d54976531da5f6004c02491c508591fc63f88884a6370c646575319886a10dc11353178f02066c29a85ff0dd613a43b04521844209fa07ac5210a6603d42365061a32e41841a4531186da4c4298ad19106414c4e1078258a6230dac608530f82e63b8a986c29506914c2e06f81949b3b3be46ce53098b2a16443b05307a4320b3241bc8e3106d4c161a49197043e16b2981c07f11dd1626878858900e243c2980c04f07994bfe37585aca5fb01c477152fb885e109c03b91c4a5f30ecc23352f7876a125a97ac0af044d4bce9398bf4a5e315c41c487b4a5df1a842d6527ba4f62322976c74f0b594bae10f926490230dac40852e99f6a046c37984d0a5cf15940ca52e5872221fc971d18f1df14b8634f926481830d4c45b80c1123a0c9496fc7f307254b761c08348a5b7087c32552d9860a0c8296bc13f25ab15940c952d38a56119a843c655210d4ad61d9929f82621342942c36b24fb0e4c93dc87f231e49ca93bcbf924e7152c8a0526b8522054417e524b8766134291bc8b30a9623e48a0522b9192319a911c5ad0e9207ac17d5219867a0962909c2b504b1482608d9180847706d411d47498e7e1d242d651f585160b22857c85710f91a6e14890ae8d331a6434d85ac90c30dec43050c588224312707c0550195131e3be84c687ef0fdc707480980ca202209cc6d102713cd62f18f34a3a30d4c91b51c387fa4ad204fc3f7013d46162e191f49243101c4904fd586f63f52304c5dd0c1145ee2d992b69c671704719488f8b92223a845c3832115225e1b0889688e3104c23840e580be0392147c1ab051d08660d482188feb06a43fa47f783521fda439c39d10e510ce1ce8432909f0e74427485d873a2172872c35b216141ee2b3907a8a830ddc2a04f0186be3c027eec04325091b3e03686ce9cff150c7ee48b9881249ca035c06b1171095e2e882569cd7174c7354915874639fa041c0831229409602a9024a17b0df441491650ace41ec0c98727026e13ea85ac53b08f615e2858c54924f542462a48391232249ea83dc37d0f4921e61af854b231e244c0c488791f6941de1b181310e320b22837c1df23d915062b18540a0970d3c1c650178a8a45027edc567105245940c982db0f493be62a48ef89fb317fc27483e69e631c4c2674f2d87020a440a8830f05fa1d143e94f29814200e48584f1f88be1e9278bc5190a46231638988c49e1305441c082f89e03152c0c54ef9817e062a776c74124f93b8e1c4918484af013412b81cc88c3115423085349d9f173483d4eb7806e16d4482419983320e1c0784e9b80be4742735c053209518262d886089c9f17ec3514e33855e06f2707c06d013d27de00991e291330ecc21743cb8796076a067c0cf03b520ee16b81dc8d8f1b1c78084011dd91b1e1f783f51de1179e0b884fa888f01b4223458d80da179a2c2c0430b863fd2011c023212114a6911883a888f17bc85a4207882a081a130d1c30f19081e22d8ec882731e443e540e18eae0c0a04bc17f030216942d3802c80eb13247ed40418b820abc020403d807a439478b403d82fe060401e8e4f0b1a0e8402780e104c23c2404b8075005a27dc105813880eb038403a820b1e3d01d607080731d3601d476782611e120fdc47982071dc5025e070858d088e025c962444787d6111c73582611e12019c070858d084a3c7c2f083d711321ffc0be81af1286259476780df03b509862c6803d1c9e013c070841900ee4a7c8f140e1807a393c2c6804f0742111c73580e11d6e383c719803501f6016c2948e7f1d9e3be477185850116490c3fd87f904c23ca48fb86ab1e3e1b1c92c909724d63cb43b48f309df338cc207858d074200f4727804f0a5239fc7678e33088e39ac02d80fb01c23adc01a8e0f011609841048f1e8a5338cc78483f9088e39ac07d80e11d6e00d483785e10bde))))) (q (q (q (ReplayFast.packedGroup 6 0x206c3c1885a9397154c4e54d93a0fe1bf203fc571071201fa59ec3530f1508ee3ab87b480f70d4403d837104760c1418e902110fe463c6c98b3c97a73be48a08bd29b274d4c6c9807b04760c1418e879f0fa2155c1b8902110fe463c1b1866d0f3a1c6483b423b9b260d4403d837126a60e4c43f8dd10e1a08ec5ef5077a0ee45045ef4df783e205ea6c9d3531bee1c34759807b06a20dc46c950778a8a37a26fbc07b050e1e7c3e847eb8fd621fa5c5c35119dd1e8e9a087a291df0d44972485b8522206c1bf87852445197e32f9264905b1c4c09882ca84cf405c6f5426586c24864162407b9ba24d4c03d87b717f20d3c1b1870d063a02f411d887f04ca345c14882c9058e4c9c0da882310aa08dc192839284cb0c7438687b717f208ec43f834f130508ee05e834f06c6463c42988ef264e08ea03dcdd104ca4d4c3db807b25e620b41338d16905b1c347598dad0a6f0d448668ef886471a840cd42659ba20c7403d853705220994386836320ee0b2408d87b718ce37b41a8836d0a8a4a1c0c442659c0a31941c1908b0e8a0db46fb82fd05f605440e78b8b01be49ec416882910b621f41328323072514de9888dd126a61c341b1935918ce4d6c5fc8211017a0d441c9915d10fe14dc429879d0c9a08f29adc3510e1a3acc9a48daca6b34d4c9abc7b71ba14d5638881c505954d4e03d8dd2a6a314ac27c534f86a20db49a4d2871df14d0e2b2916a85cb1c9c172533783860b2a993c11b026206240c38545017a2fa2455c571264e3b8c8c588aa9e5b02dc12c48ef8aae1554796423b8f3a0b2c326823a80ff23bc03f92f0a61702fc8ab4d93872621fc8c78d92a5e71e043bf8e04a5cf077c784509186a24242942c12d05893cb61a88d9d1df2405c5e94da986a23be25c4c54503152cf677c8da880f70c6459e8353257a1e1c9428b3d00f64b9c9798b891e5a380691b8e00971348dc5c452f386a60dbc9a752e7a66e2fe295ec371269d4a1603d8353250a2cf45ef5285a50a344691b8d10a4fb055c1ee84fca4ef04dc17c4bf78a3614ac237407b80f62cf41b8935080f701ec5fb829103be3c240d04bf7967a0d4c5fb8d17219a49da904c13105264d2a5fbcb3d0f7a4af45fb50cd86d64a1a857c1711dc606827b2c1b3265130b61b592ba97df1e3447c8f00973314647b24b3d850201ea133d2cf103501ee133828900f60d4c1b8839310fe266e489903f231e2e6203dc07b1ba9099e03d935904ce0d4c6168371072621fc8c7935506e20d4c1c9887d10522fd443f918f167a0d4c1b8839310fa459414883811e1205440e781af05fa1c9c30087a50f46156c2b18687033a03548668bef0ea2266a616cc67119221fc8c7927684cf1abc03d8353185a319c1b88266985b30b49ac4dbb8f0a087c1a44c6186c2072438882c6985b0db41b0829118c12fd62b3930a8fe31fc408147f58c521dda3d9c14f1155099e1c9854b06c208a443f9343231e244c7808ef91f6a1e3405185b90fe901ee133807b185a0a44845835317ea1ecc1c9887f231e4d5c6dd92f297eb0a44784815126be073c771868701aa09ae5fa826b1b7530b69a9807b985a01ec14887b306c231861a9935b072530b60d08571071230b406a819d02d64c441a99209072530b61c4857104ce42bc03f868726221e1c14f879f02560d4c93e8c61185a12141c98883101e1fbc08186bb010a181c9735323a50e4602857c3890ae21e1c97888ef0fa61db43b390aea4fb49f4464811b06a64c8c43f527d9192482643f8913207e1e22857c1bf041a05d41654b99a4121e22133d35d0d0e099c0d082911e1205440e78ee301aa311c135c36d04d642bc4644267a6220a1c9ae868706a633f4133927d1731215e43f839284cf0d4c3bd934917be20748c7821110ae051443f826705a60e329b1c1c926c31c44165535da6b24d74148908b26be1ecc1a9839310fe4d5c8c79354a6af21f443f8829231e4d5a9afc29125e23c240a887550e9e073c0d78ee301aa311c4cdc35306da4334464887d10fe152c42b918f122621e4971826503121e2c3c6832f17a6046c379864d24ca0b2c0e2899aa6bb4d6403d81a0a6b721e443f407b86c20a4403d5359850e4d4a9abcb3d24f649cc5f74b3da4e62cf29aad27317314d4e988935186a64d3e1c9887f269b463c9a4534b8292228a9a4d27317bd4d1e9888392a68b0e34474d16703251fd631c87f511d219729a1c87f10fa1dec43c828b02894d06193825f05c94cfe1bc819497832f0491b8d5ca67b05fc1499182a677152c1af8dfd031129e60748a78a673071c09682caa5cf06fc106527b81be0de4973407b87061e040be8f0902a20d24771821d00f603ba6fec8f91f6904ae6ea812b1bfa49ea99ac85510454cc606a8ee29b273be46c94cef9df233ba61ccef918714c8e8c79180933726042d6821113354c6e3688258a19b0db44648211219a21f293dc2870f7a318e631927b17ed4bde38d82c8a57b0d4c9428d12a50f46441c950618aa64be239ac8290e693b3e1d9846a9bfb0a14095c12b0fa52d1e04e813702f51ece1b6836f168d04ae095931b195e37543d98289266a1d143d787ad0eda06fc04e820d034223be8b188ef00f63b8a3d9c12b0f6621462c892868f673754657931b02561ecc144407f90a223bc03f819c9b7748dc5cc4bf597ea) (ReplayFast.packedGroup 6 0xcf414b923903f207bc0fb817b0eee04d43c8804b04b10b8e689807b05c63314660835122c24082171cd13069a0e4c43e887f22ca463c77c8be905c621247598da72042368a171cde72042378a151c35f124624a4150cbb5110d099e07f82870f9d03fe07f8bde84274f2c43e40ff83421d04836826700f6350415087b90f6e32bc5e080bd0fda0d6c190887f231e45040c38513023a048467e836b051a0a8c0d4821307363b8c06a810101fe373c1f58a3b0c66017c02e82e287370a34190887d10c6096c09b8153029e22d417187270bda4bc435091c50736065c987901900ca076c279884087370e6c36742a1a0da0a8414287d0864f15bc91c42a180f632bc83687411a82099c3e1831f017a0d6c433839310fe463c0c3811b22821444441880f070a37f41938cfd060e24940bd8137032e054c17181cf05423752492c085013a373c082486786d60dc468b4741834241b4142906d04ce35049ab874090cb02740bd47ed86b62034407918f10a6220c0c3839306420aa49e647418fa20c541ad8dd506e20e4c43e887f22ca463c8a0850f1fc61c9c3a047a987fa17bc48344e7890a34a2173c3eb09310a863be835b20da0a841b882a3041e09fc343839306e221f443f9165231e4dd48a042a18efa02f41ad825b13ca27a466e8d55051a0ddc397856310ca0b9c17482a1041e084c13f86870f52248c492918f0fda061c273811d02421b3a150c0bd0541219643288671bfa249410792bd0f5113ce51d84f2a57b1a1c13f522b84ee0544771504b8dca1d725fcc1eb230d0a8e05e82a284770e0c11d42a397f221fc82582a185420a8a8c6c5f50b5941b68368bdea2fb0db41c9887d10fe45948c78fd50a1e062a836cc4700f632bc14482670f72344c6a082111bfa21fc9c44dfd817a463c5fc85132281374e00980ee854702f41ad9141030e144c1514d5f87024dca151c2a9054641b411b42a186aa0a82689c36d06f6358a631cdfd18220ddc6334bf986b6463c429884b030e0a9411b46cf80da45f43674bd38de645c2133c1a104ce374a3a0c15121f1099e3a0826697830c1c68947418e82357c1428c628e831ef43a04bb586be46323a0d34d0e812e9e14b906e8e8321fc142835f1a824e04915426b84ee0a22133c741174e09ac95e835f0a961dec03d836702fa2fe43c0838917822ed41b58321051a21f443f8817028a463c4898267041e46045e98fb50aa60d2408d86f3099e4f4e25284a305394af65e083071769191e13c864684d70e0418a815117f215c43a28ee30f6a43e417f80d517821a1c0e7826a97f30d7c5fc92bd17810a8640e8823028a215419382a1046d4f4608e81210fcd472e2e691caa79f05d421753cd864a08da9e5c82925a12e9e03d8ba7246e3312767c48d1d9d4f269cd852b1d2917663b687671dda0efc2ec53c78e1e1bfc9774047808e05ea9e2c6390fed4f0e1578fb497d30d5c2a281230311099e5f48d4b274e099a9e0d265021f1cec776829d077e043c26848178a96048c40b53bfa6da23e484352d786ea4b5a9dec5910e39413e157904ea31b463c4899181055a3ed2158c38d231a0ac29ddc5c70e394de69bc838ca7731c3c2d6478f816e152c1af878f1e014ede013801901994ed61d383a109953ef67de8f6f01ee406a11cc34f04714bbe34f92ee8bfb17f435152e786324b9a9d9c2c900a20b1a942c1c325093f6e7ed881ca763159c1be8192a75f0d8c38c85550f394b461be92d0a75b05d49d5c201059504ce1e0813323914ea62a9846f0a56134a6e7cdcf090a35da9d3d191209514862cf85f90a4200b29d2c3db08594e8e1b5838c90d71bcc43553a18e4e1fd2700c5cb0b8e0b2a5fcce0117f14e7e2d1859b0ec14e76250939b876647229ccc5cd0cf94e5e2b687b4a72b01c484f53938ba219f293fc78524fd4e4625085530766132a0b0c59b0cf9056e0b0815b00594b9e14892e6a61b1e0c986538f8096013416551fd8aa647f2323c0af0c8d4e362548534a717457c9c4c34f072537461c08dd0a70f457c2a05385858a175416452dd85224b7298cd31906914e0e0428102a66b155c336879c847b4cd411e5337825a4cda9c0c3710725074e0e981d120911e8e1b9916510c61e8c0a2537f8ade06729bec15126f71d1417e4267a4e6099a9bcd17f1f6911162228fdca6ef154c23353758a1e1e9a9b9c56f02ca0672993c5ff0eb937f61b9837b1a2d18ce319808c9a2337f49394bb59a222ed23c7c8270f1d4bd605e93268d2f4bd41a4465f8d2e197a7a4c0fd1e9122362b8918a8be317c44465371872e04125c4c35117114dbe354860482ab05540f4536d86be3be29b5c2c5207f4dac413891d207d4dae08d900786be46027f3d00705b63f9a9b4c4a70e7a1c0499247f78fee1f729b3d36504ee4c3a9b2d2f10ede1f4a9afc3f11ef94d7614882f8a5fb01cc97e50cd816e43325f7c35f0a962fba3c7c91d0f1d1eb63b087ad11294d6e38d82c6911b17cc3da42d385a622329acc11b05894d4e2f9875ca68312b429a53279e020e5c07f52058aca0df42a0813f24094bce1bc882ea5cb0ad41a4488d86e60b6412e888ca44748f487850cd904a3c0283fc62f041901ee03d8d4093370d7c4cd5077890a361a417c68d17ea20bc82850218ac63f526e8c74b02ca0bf242dc54708961e3240dc29118c2)) (q (ReplayFast.packedGroup 6 0x361e29f88fa9ac7013c9544d6186a2062a6aec35327013556956846a9a974e3c8d84cfd895233f26a0c15926b923d62e492a885d323d41744d35a2ce4e22694cd3b017e2bf268bc371180d34566fd85011be5344e1b187050f39341e2ab846685270a4c1a0829526810fa60d683e891270a4c4494cfd85264872677c591256133761b783929997307477c8aba81d7005400980ea99930d849824cc5894e1d3427d4a09941214145304cc18b9e0f1265cc5cf260132be1b79168994b4bb43da4c898f020a447ff4c7780d220ea633c19702f531962e9871a98c701748624c5b82a613e2628d19726520d22623c87b0af130e692e8b26984b15842bc4c118b3a164438d4bf5835a06cc5fa407180f201c40bd4c0786a64b7c59e4bf58b5616649ad4bdf9a9e14146954bd385921b949c292f697830d3c1a98ab28fe31fc41904ba7803e004c09a4b8b8dfe4ee2542d0e523224e224f5c17d13d60672541d19d0f192a0682f834894ff12a445a4a7b8b8a245a4f5c113069127a618d935482270bc408949e7802a374a4f2c015002603b24e2d18b25fe14d2494c5d30e45246621584988227044c45ac6ed053922ae2aa84ca90c7052c5d3485f8e26499a2ecc37b17e904662548119068214d2273c5ff2065139618a906e8653244c84340ff86ca0d2203fc0ff050201fa133c1df041f0c4c784414383f614ac1b9407f80fe068206ecbb5105503669e1918080ff01ec65780ff050e050c06e80ff06ca1f4c18f885f00fe0cbc1a58229049209441079311072621fc441918f12260ca440787ef09ce4bc4343826718ca37fc06c8d1484cf050c978834b1e0246047da811b023a1bcc15790ad2172099c7718ffb02e203dc7ae426781fe0d941a5819720c6139417090b319de099c925850689cf0c7c3b6820d010a02740b88ee301aa373c081420f80fe1f4c18f8c2513ca27a44f589e71ac2357466e84e70a22352c2ec92f10d0e22d47809181017202ec4e28919101e1fbc4318771041a05c4998820e8bb31eac93285d890bf0cac196937c89cf35846ae87ed1a690dce2a9846f125211b2194c307176a3452159ceb30cf21eac3a992eb1d150ac6058843a81bb050c9ab80dc848b009400f80ee841f021404e84e7020504ae3a1923881bb03740d0410f8e8a1ed206ec0ff050e050c3cf807b150603746648c07191231dc662835f06e604ac3f68393192e329443f8883090a463c48987ef23023ed437987d3021e4bc434386bb0c0e0c7c3bb410f9362043c25c8cb881bb050c541807f01fe0a1c114807b06ae083c5408c651ac237fc68a8373072621fc441918f0fde2fa477c8deb1b561f4c08792f10d0e0c7c06cc0d90eee181c31790770d75036618f835706e60e4c44187ef101e21fc42f8307051a29fc53d86f30ee20ac415981b5023a04841068085013a361c24286bb0206021c06c80dd205d043e1c4878102fa465c2b88767021e0d246dd824504821762087c5530f024f4c08784350a69083e07f814315060d5c143807b0ef614443e9831f06524bc434388b51df23c048c080b7017202ec4559311072621f443f89131c7a3ed432686f3054e0514107825904061dda455d2f10d0e0c7c3bd835700fe0e243c0817d232e30944f289e91aba352c66e8d3506e60a342a989c5122224640a287ef041e218c1a492b3004a005c00f80ef1155271608e83571c7a3ed4329864f0de61bd415682af03a61ddc10190ac916b208c8c788270fde21fc48e8fb50de64d1c431c31f1aba1ddc303862f09ce1aea194c31f0a220d5c143807b0e4e1eac3b383291df23c048c080b7023627145429311051a1dec1ab839310fa21fc4318145122622d41078e3d026e19340bd820104b12a161c4878102fa465c4f58d4b150a34d24e2c3890f0205f48cb807b138a341c6778a8589a207ec1df93d31b763bb2194c51106ae463c413882510fe24745428e3d051a1934194934718490ca63bd83890f0205f48cb807b11920dcc4f58d5d1a960ca43f6820f1a6a4f041a44a859822232466e4a83828603fc14387d30e8a4bc418a81511dc60bfc0f281e703de488a494c3b3093124968f984ce910f173423748678eae48e23f6c35f277d1e8e37784a90539050e0a1828101fd12ae25586f08e830a6c1a446cf85461e9a289c025002e0332133cd151cfe341a0a3c3510725050e0d082670a261f42004c1470012050a279c1510aae05f42b784a124721d6429a84351d150e6e1a8934884cf03fc03d839b18c6099c6038c67182230941a88307072221f443f9165231e244c2a08c3917d2316c628855305c63194172c70b1d650b8e8c08fb502362f4a133c39b18c603fc03d82671a2e332c5418d63150a0d441468307071a21f443f8863231e244c77c8dad09e638143bd854b1e0246040a280b90176047410b831f0f9e3ed43c6862b05c9099e1cd8c6301fe350413387c305c615bc3e1807b02a632bc1a8839310fe463c43e877d17d21d045c58d9d051a0c1c36792388e830d441b2877d0cf23acc41e86f31a0e379c158828d22fa06d40a280b726251b3e39387a28a270a1c07f42b1851a0c1c158451197d223e473f42e58b721bcc37a81d305ca1dda1cdc39b1ba913ce1a883650cf220f46f6839323222fa21cdcc4701fe099c1b2831500f60a1c6a082e30ade05946e8874b09aa) (q (ReplayFast.packedGroup 6 0x7347928591119e135c90742538026014473e825307c102261018ecd24e2211c9108845240e0b6439393490c0a00261018ecd00be1e04143824b0502393401886c501120fac07b8e6926de03c403e818f23d6135c004406b83fa08c40358587056a22ec76885b10d62104c1ea48bb8b0e0ad42ef823100be49c442386ab2442234c9d78869053e22ec1768efa91770ad4812824b1ca2104c36245878bbe08c435782870b0e184c305841108160ffc2d882070c0a1b6c77946058c0a4092103cecb1d863b1c1038ed08b0f234c46c88db0d561f9491092711d1a017416d830905da0a7c8128ec280d707f4118858700d61b24769406b80d620c602f84131085181614f88688b0f01ac15a86050b62161c76846058bbe182c46986ab07aa49c44188ed287ab177c30583d500be05ba1eac8db2442234c1ea8e8d05b61384918406b8bbe1abc15a85871da23a3476985b11062183c469900b00d61812418c3ff0c0b108c76342b58f0a1dfc15a458780be425c35588d3108e48842ef8869053e104c0b7808d0d8a49342d7802f039a09341258e5088471e143c08e4e8463080c1008e311c3e386c1188423061638dc2fd8e2907f622ea211d22f0d56234c42288a505b2178c305858725410c2e3c2877f0d5e1ac471a82b5849a4e4a118d22f0d56234c2f182010f0a1e0c3c081ad269238942da82b50c1638a435783a30b5a174471a86b10d4638da0fec203040207f41188e311c3e386c71d85e31f3217fc355934911a63a5c712423187461e1429883470a4e147c0d682311d9a3a3476b805d0bfe139c9a485d51d863b5421182ec8463017c11885db0bfe3c9c7518f99108e1aac91088d308261812176c40b05d908c602f83a30f0a1e0c0d693490b5a16bc2ea82311062178c02f883b0c1e3a44750830b11a920c61188ef7098a3c92211c7fb061746d445c42318826102477b41fd84060d0419d82f904020c2c9a4935b0462303c0fe8e311c3e108c71241fd981e07f44184c0f8f061e0474c8ea31d263a449a3876509ae0f6492382b483fb0b5c60781fd1f323c1a607c7830f0221144239207244248c404684d7006e1d9477f48319d9a3b1c75b8ec28617080411882030bb60c2c7668e1f1d1a3b1c1ff924f07fe1b140468e430066092c73991d51daa20c4479d2a711a50c2e2ed82010462080c18585f91e4e38ec7518f1107fe3e6442386ab2442234c302c6c5011a20c472a80331e76092c8ea8e868617176c100823104060d0419d82f90f02181418582d71c363a6474983ff181e1d7c80888f2981f149c29684f88617149c29684f90bb64a4435588d3108a1f942c8820304021e143bf87810ebe4df4185825b05020a1433e8c0f271e38c471b8e35275f16c4358860a981f176c1008c0f1c62493471a4c0f8b22176c4838c0f06114df62ed82011e0e4df441887671e1d4df62098e2886171e043af85db25221aac4698847244221143f292070b22080c10088f306161abc143937d271e0fec718538f84020ffc1849341053e40929bec2010c2638c4184808d181f0a7c01781cc91e7386c74c83ff10621d9c750430b86160fac479430b8f021dfc607937d1c6e3c8c1ff9231061633a48688ceaa6fb1e049be84df1a1d4df63468cfe981f137c607537585b20b8474753739d823a3c76d88bb1dd54d6e9ad8e2507fa3bba9adc3ef081238a29abc407081a3bca9aac3fb080e3bba9a6c5ff09ea1d929a5cedb00da3b029a4c7850f0606b41d085d70b594d1e2f085e31d8d4d067838ef707e638c28bbd1770b094cfe2e99280a66f11ec32a8260961f4cdc597865b161d4cde32c865716250ad62da83f12405095615a8254a663178c30753298ed247e2991c6b30c6a08d432e43cb8bc60f2a989c68d098d4c461b78561115932961bf8ca4a61f21fc983d18f12261f6c7da518386c2460c6dd86a689df13bc42c458b98ce162a982c43508d94c0601a808aa10317bc84052ff8556446297bc005220a43ee15790529edb43ec2048f6ca5c3046c1b892df86a64c8a96ed28722a943461b8856321a2357295ed18f200d249e2af89271fc54aee2a684ca8a3b14ac28e84caa56715a444a4d6f9ade2c1423a8b0e9adf120c23e8d6e9bc7157c6f152b18aa6132a57fc481090e2bfa940c54d22e148fe1b081bf260d190691f867b0f0a1902933d0072502064a109c2130641497618287769e670d4c32b8f332711488e3868c46a43b17d490751c38cc649928cec6730e2a1e728c0c357031145f63f9832082731dcc09c5167806a470a5abc35116ad218e1898862a18b0c6499b50c182524d2a83bc22325c138ce01f8e3289570a6c255506d806a001282fc0792181098629e8260a0670eec449802c9fff0d447ff4c1986e20db41b58c18a05f0b1c810d279058940661ad818a9b4f05649554b5786b6369a501cb570a822d9a4ffd019140614044ff482d863a20b280cc5030a0a29627ffd2bb031533f60938cfc9ac717246b14f1f8ba60f32776c0df267d38f600e80130195381630185ac9bff013c1e44cb988ca32e26fec2250c9537b62af88ac9bd70d444564de78a5614742674c4786c61e72493cc47124d378e78f85789bab157c7f14dd3866a0cac1634dcf8abe0dc44564dad86e2131a6d5d38f21bd369e1af8bc4912712944494da382fa4b726cec66f275d) (ReplayFast.packedGroup 6 0x56c72f416f89ae0ff4115858d005e00c4734928d1c99041e03582031d9a022419d834105f63c9c16c8d0081cb43a4695409fa1964202048c06b0402080c718406d8f0a1e0c1d1918c80d70224004820106760d04048806b1c3e38942f185b500da38a404f800100ca385c13982fb1c760b6407293310c160fac18585071c6d03961008e3b0b6a178c3c1877f11aa234c8da86ab1206076412d884d09ae1cdc36f840703da38e41d88e190baa07f204fc20100da38a42f187830f0206dc46986ab212e4a4471d82d1269901b60db83f100da4042035c09100d63adc1ff85e1013e0394309409f87fe0184808406b8122022400481ad00d63b0c02f809f24e21aac46984130bc6210c072d24d0d5e0ad477d409f9dde1e0c3c08eff013e13d42ff83e50b5e1d941f582d103b901ae04480090b6a102c035816f01ca46d446a860f26624d1c1398ed681cb0224035840b0b6a039491088db2662041a072c08900d60394083416f881616d42ef860f11aa234c8da86ab24e2041e45c8ed480d7102c2da80370f0a1e0c3bf85d5020e177c30788d511a6236c8da86ab244242648099271095e10f439181c3037e1a0c768806b011a390c02d91b11cc1041e2ea840b0b6a1e142988783068e149c28f81ad02de0e8c2d684e70bb6183c46d9221020d07f625782c30e4505be20585b5006e3b1c99888db244207f2083ced701cb017c176409f8f0a14c41a385270a3e3bfc77783a309cd0246044809101ca041c0b783ff013e094c018827d0b6216cc7978231252d09f60188904820f05bc264810684a7094c9a4877f0b6216cc7298f2f04961194677425381120244072816f013e0ffc2119330840f04c4956409f87fe01849a482070062390c125902523aa3b542d988d111a6402c8268ed70bf23b4c1d7809f1cc23b2c22e8d4a840f081c482824d0b66475476a416f87fe01840b78e73006649141038231a4420ad446d86af0c2505be1ff8061079e4d243038201046210b481883ff006605bc73d883f25063a0474385b10bf20fdc741423187fe4d2402a8231006605bc125845d250646c47438e570bf21634741423187fe498a083c3ff079e4d242ed85d700aa181c10087830efe0f349568723085a12340df82c308ba116c0b78207020e241a103ced10b6224120b7c031006638fa072c091040202240048e1f00da08049a485db07f64a0c71d85f91c6e0c2c2c686131c2e234c355900b20d2076c13e83d880eb015403a4091a692175c1d0820101121e1429883470a4e0cec28f8341035a024470f8e2909ce17ec17d8e3b1c6e0b641858cff2692176c10082870da2409471a829f275e4a9446c4091812203941ea8f0a81cb0244044816f0bae0e843c28531068e149c28f81ad09ce0f54768883100050246044816f001203949a485fb0a4e175c0d683a10a3e1e14298834709ce02042d885db0462081c30588db0826488436280911c86495c76580fb10de3982118c5b12692176c76b8f3900be104c92683cb11b6098c9108e6d0d8a094c72a40e58b6202240b793490bb63b1c1038f110bf23c3411888d311b61aac91080e51cca104c3628e4704a7092c0548e0e8463104c79a4207a45a49c20b7d3490d5e0ad41038ec71e16017c2d886b11e1a17e40b78f10840f4d242eb83a10f0a14c41a385270a3e06b427385fb040e3ce43588002840f4d242fd82071e563b4c2d8805f02df104c0b742078bae0ea435886b5040e3c649389257108e3944910803103fb104c94b4089801208047108ec101123b649a481fd1db617d42fd8ee11dce08c49a485fb1dce17d4770808100aa0e840d6841b11a6236c355922101ca398c20984711cea043401680a904a5106e9a485f51dc2104c20d41fd83fa080c77041fd81123b649a482011c423b0402f83ff03fa106c211c44111a5106e79a8ee507ab1b4415a42538d8a39120fec5db0f021abc15a8ee50d621adc7738edf249a234c355841b03b502260448edb04063b841008eb71c4102263c28783035a0e8c0448ee10b964632044cec1035a00241008e2100be022477585ed0746102c0fe85fb1dce0f5487082318d5e1ac415a8ee483fb16d42f682011c4200dc1cc805f034e1e143c18781035a16b42e885d51dca3ba40fe86df11aa234c46591b50d5618d47f881db1dce3b7c12d86cb0d4902261d187850a621e0c1a385270a3e1e041f284f50bfe139c1f587650eb616bc31282d103ba3b82004c201040600247108ec11dc23a3c02f85e301123bac118825325723b621eac05f11b648841764253840238841018ee10462178c3c28531068e149c28f81ad0742175c2738edb11e6149c0d683a10a3e1e1429883470bae139c76d82011c42080c77082310bc623447748253049a493477242538a4e06b41d0851f0f0a14c41a385d709ce3b6c8ea8e7500664b22118c40b07fe3b6476d85ff2691022610080091c423b0402f8e8f04063b8491788470d5648844698089082645ec77491d5248a39d20fec5b50816183a044c20300123b841008e21050e093477284130b623b04747922f0d56234c39385e326e6183421186b11dcd01ae01885b12539002610182010f0a1e0c0d681fd0e4e08c40358ecd1d32017c16c85ed24e2211442392072442022477b8037011a0fac9a083a310d20a7c12983d5038200242d643d5a212)))) (q (q (ReplayFast.packedGroup 6 0x6c2208401079e1034105910c88830f3c1d183a12216101c10591248847006c1e783a107ea0fbc1fd820b22250f3e1e783a30742108a205c40b26bd108e2118f7307ea3dd2211c40107de3df21e7c409079d0b9e2249006805300a41738a5d084611bc50d442385ce0d7c2d2859f0b2e16a421188b7210e26041438a7688470b9c48d882526da255220dc30f1a810b9e23980290836108c45f918f1e0202dc4898e670c9a401c08d83a11f6a1bcc9d4894b24e625fc14382e70035108e00d854b0af2140c2ad855f08de298c52c845d14cd106e00d83eb09250fc6227936c87ab06a40d5884a8053006c2828a3c8037110451e858108860fc400d802913f6106c066842307aa284c4a584b3017e12447248e4b0afa462a259c94b0fda297a237c3a1074e472481f84b288bb0e8c1d392ca884711042118a3c88830f542a5846f09ce117422183a1117e463c4898441200e3c047da8e67023602dc379864d275228ba273c44309ce22fc8c789131e02113473344e787aa152c237c5790ab615842ae83a3074e162a22ec3d50a9611bc51085790ab61172237c443074222fc220858c88bb0e8c1d385790aba157c50b92cb1451110e52483d509ce152c1d0844308de117445f85bf1479113e05f844e88df16ec237844314920f54273835f0a962974509858f0af222fc8c78ef9129516ee237844314920f5427389fb0a960e9c2dd8fb51236209443d900702364e6c52e85bf8b1e15e22ddc46f0de628bc259c553276911be2218a4907aa152c2dd858f0af222fc8c78913200e12e47da444387aa152c3bd83a5074214642ad85bb0af222f445f918f1226401c7808fb51cce02dc326846f0b7e12cc44d8443142116fe1d283a10ab60f542a585190b7615e445f89131cce19348c78f01016e11bc22e8a13017e252a2ddc3d509ce28f22c7c3a3074e15742af8a37259629522c6c45d1425162e4b48c5b146d139e2c183a11de63bc425a441b8916106a1eac9fb08e60e8c1d084270dae0f52238c3710721106e2a7841a87ab11cc238858b0836153c273851107aa29722c5ca11128e1fb452044e792aa01ec4d844b58afa16048c5447188e60e841d18427096a139c314847107aa161e2c5858714d1162e2808a5f0b0f121c4a844e7896a11cc25d8a6307aa288423e89568977140453644b588e60e841d18429096a106c28c8171249112d6508847d128d11c6508847b148111768c7891325d2401a22dc56f18b5112647c8e668883463c489900709763ed2211c3a1074e1534211903f0999108e1d083a72575106e1d283a1238211a43268411816e2fba1f8c4b5096e4cea1eac3a507420e9c2a984cb26ee11a4379864d0f1d0f3e1d183a1081e0ff488543b18a564dda1d7c5910b3619fa045c05b01f6104404543ad80ba46f21aec5b70c190d1e1ae86570a7a1e32185c7670b9a1e448fc42f7899a22bc26742ed80860ec215ac5ff118509f63b18e8e84a7149c29684f71c3e38ec71482d909ba3392126c35f1c2908c627c875e836f1b6c0db422b84ee1aa2033c06722b107f626e88130e65070e365816e83831cac46541b78efe1e040c1c5830f9d05be3c287810bf904366bf868d1af1041e0838e29081e3c0a083c3fd07ea38b2062d0451c5a0ffc7814091881a0fd47834089811210041f78f0281133bbc1fa8ef2801f23f447f9175100e003c0624079a7a2163a035c7850f0217ec36586a280a31e143c183a31c0900260f78008809b1e0c3c0860105ee1d92004c1ff001100de3c18781264d00ce2068e2c806301f4077400980120224035809104063b3408380331e4e00dc02a803100a2013473e40319e4e49c442392210a62147c143824d049639340188079255a3b2423687810eee160c424407987d64a5a01bc0331dee00dc7939271108e488402f8409011901468ea8776809b23344348f25053e4422019c52702de06b428f87850a620d1c0268ef70742139c78383fd009a3bdc9a485f91e46149c0b781ad0a3e1e1429883470742139c78387470e920804019858d1cd201e40868448806716347348e7d00661ea412d858a809b05bc10083a9006e014402692970ff646d40e08f210b7606dc0c191d51cf907063c2877f049a1a0c8ea843d075a39f2026c2010752014401b816f0f0a14c428f877f009a3c8412682b50d821a0c14286d31e463c54234924324a239a2028c3eb07ca4d02026cf250b7e05bc1998341036e4cac3268f25075214c428f852d039a01440268e7d09a6393423782ad0976113465141b7806e017c1258e4d089a4a54809416f80be08043c187810b22175c77b8037036e3c1c9a085ef02de4a44168876509ae08aa0dbcef700be1e143c1878107ca13d41f5876505a205bc94881d70bd2096c79186c90d4905be01b9214820f080c048806b011200243c287830f0206b40b793491dee0e6408383a30b5a16bc2e885d503823c8479281b709ea1d6a0dbcecd034e0cec3bf834105f63c9c2f682d924e21b7c3ff8d1f176e19442c74107840601ac0b793491d9a08047839341020e027e3c187810eb61d7426b82d1013d05be048806b04063b3402f80090f02176c2cf8591020e17fc2fc8f071e4605bc3af82d12522211c91081b71c9a0ff436241b79e463c1c10081b71cd216341f583f9268223ac78a41b7809a06b403c80a9005a) (ReplayFast.packedGroup 6 0x46446ae40298db6060a006c1b700121e04071800d0b6e16c422381391d71003601481f50412033c01980e30382003402f82d10012021c99888d311b6402c910803b237a3afa01dc05f00121e043b7803b0ebe135c84091bd1d59021e07181f50412033c01980290382003404388d52661021e0e8808b01c607d410480cf006600a40e0800d0bc6069c8fb80871195074601989f8811707d410480cf0066038c01481c1001a0b7416f85e3060a1de43bf87810dbe1cac3078d8b1b1a234c3b986ab1e6e34bc74d825f06a640a41c7408783ea0824067803301c600a40e0800d05ba0b7c18287790efe1e040438d8d1a5e0d4c1c7887d01162f3c1408c33042e0512045c2150289021e2f180090ef2183c46988db0d56488474d868f042e3c6c75d8035037a021c045835504d1003616880090efe1e047528ecb1da606942db80350d6a07642ee835d001a018446a88d71d8e47dc450803b010e3b5c11481d1119618d476886d10d021f3c21e8573091107463c086df0e563b543b98d8a838300a40718033041207d4067800903823aec76985b700be07720e0c02901c600cc004877f0f0217741e5805f03a24a440e086ab000a3afc46986b50ede3cd43e586d11d710f2e0718029006607d476581d900ba05cc74641d980123a9401a85dd0d6a48941ae41d18bba00243c0805f25221aac469917b0382001475e86b502723cd475c41c18b6e0772014c01b02f2038c019820903ea033c18280090ef238b470f8e371c3a069c2f186b50b6e0d741fb88d511a638a48da91f70d56409c2d28e1700fa00a405b80a9079600340008069037a021c70d835504520f9471d81c103b2097c0e8825b23720a240b286d107ce38d42d0844520be013c71241d18ef21e046758cd50f421a3c1c788cb10fa1b840a241c186aa00340d381d105be0a3421081c10d25108631e863508410f2e0048e1d0bc60d7446a91f7005201f446986ab0b6e0f2c948825b05a200ec8dc8e3b245e065c70d403b8ede00da014c0091c3a1e14298851f0efe384c01d81bb010e38d411486d1005219f22d2c26300ca0f2a071c2090ffe1dfc3c080e304570c7c3e540e384123c540fa80cf1e46002475a8ecd006600d49218e690a62147c3688f21050e038c726846d01fa112c11a8aa881c714c428f91fb01c60342019c2090065033e3bf87810d921f2c3b9876f02f208ac0674447801216dc2d98ebc819f1e0406781070d52096c2d288071c52111c70f40cf80121e143c085fb0d4a096c01985a5100e38ec70e8e171c3e177c2db8065019d201e40385b7006a20c446988130d563a6c7654831a662183c2ef8ed69027234c46d86ab24423a6c0458e60900f00247528ebd1d7e3a6c838917a8b4b002475a8f151d9a3c9c73485ed00ca38c407d85a4806700cc78a840f0fff05e4718403382f2104c01940c5818a3c5471883f91e0d1b6628f852d1f651b2e2068eca8b4b48ec98045979b9a31143468dc6821b043461544bb8f061e049a9444f8b221d6a04fc5f3013d0e9e1b783510a7e0e8e943818a8743121c4564089867a0cbc16240298d02173c234401b81120684365801b149e276c01485730b4a006c1d1837106a20e8408d92dc87472a442278a8c8053276c0cf8a3d0a7e0e8c2cb86d9074e0dc425d8029118e1fcc0a3444986e2051a1d3ca3d14ea140453343a387460e9c2b88c5b033e28f422484ba8faf181c92e46059fca22fa2d2ca3d0c0a169422485550fa51e3e3a586b68f130d4423842e9851a0ba239bc55f1fa91cce24386fb86f64c4a2c5c55f0b1512ee25d8a628db3157c2ae8a748da714fc2bc46cb811228f2363ca8320a11b161b781468d6f0c5487c45bf8a7e1ada194c32910fd11262df844f089214045174449889228da360c34d0a764c4235bc35126211a0e6b7847b15fd0ffe1ff8f748c170dac470458f862e163a302c7b90b7d17f61b683928b4b05f42d245efa31e469a2dfc01b149d16ee4148eec8b530e0493545a58f0222322cfc6d90931165e1d183a708b5163e148838326f50e861d083a70b1b1554266458786361e22014c57913fe0e8c1d084730052161a2c5c47d0af115ee09b91528ab71c4c94f44e78e4e375225ac35122d502262c1808913f60e8c1d084b3813a10a2248c56909ed0e962b484f881130e94259849104160222259c6db07d63faa1d2c401080e0fbc04483eb07460e841058f051e0e44941d287d689230e8c1d08491221a1034885449187f60fd48894441850a03ba1e7c5e9245107ce01a92590b820aac41c89010df502261d083a30882110c04483eb0b3e165c1fe8409079e18c42488f6d0eda4954888910f147a1b7c20483fd07460e842818505119e435c0f990bb006a170492c82ab1b2512461d083a30882110c1f585970b3e0f3c3ba8630879f0e841d18441079e1b54221c3fd082610248864441879e110c36a844088df15b429a444187460e84220845d87de0fec7bb444f8e160e841d388aa889315b422e444387d60f3c24c808987420e8c9ad83cf01120fbc1fe8e23074911067b98423880e3dfa044c3cf07420e8c9ad80891c4e0e92044c3cf07420e8c9ad92c1074900a631484268037006c0448028874b0e941d3842281130e8c1d08089096a160c363408987460e842c18088884715fc2bd853480530e841d180290846)) (q (ReplayFast.packedGroup 6 0x9f2003c5b70f06149c3c0852d000e07dc0458eb71e1e01ac02185b70f061dfc8da91f705da3f742c281bd095e0a7c39185cd1e163fc432c865b1e061b6c6c4408b8b6e1e0c293877f0a5a38a471c918524060a7c46a91b523ee0bb47ee8585095e1c8c34285cd0ece38d427b8e3b0cb613746c2406b91aa4adc78887671211019e00485310a4e147c2968ea91d563adc0fb8e1c80c3474c0144037804600a420983fb23a607dc71440298046181c0068009041a008c00680090a62147c3bf808500521b4436d8287006e018406a806b08da019c72080051d72112c5538d7125ea2f22033c0290da20a1c030800d004600dc0ba806b0d92019c2f186af0b6e0d7446a91f70a3e14c436d86d108da0a1c04c851f0a5a00241a08333058a0cec3bf86d902e213347d382f9019e06f49ba8139006a0314775406b808a47ea033c00900cd01860068023005200dc36486d10d5e002403080679d823a947688ed30c1223548fb8fe100d5018600480611d763ae472e85b10b4901862f1835d11aa234c8fb86ab00c2398c7f08f991cae05b472c40618bc60d74469900b0d5616dc03285a525223b9c16c82d700ce3ce474f83e51e1900de36d935700920a1c36885310a3e00dc0ba86d923f611b201bc33b0a4e1b6c0b8819d006e1f240d040378d960cec1a082f9006600dc9ba8d00806f103478e40338a4e1e042968037046100a6011800d006605c401440358ece1a148f984cc805300d40148ec11d1a0184035c1751ce501863bf87811fc20aa441c87e50f960c243b380e280530d0401a80090f060ccc3bf85e300523a3c0ba82c51cea01842e9871d0ece396c77540619cea07b476c4029805201840ba8e6e80c31dfc3c08fe1055220e43f287cb06121d9c16c8ea2805316dc293877f0f0214b40348f99107621041fd91f71fc21f2c3b384fb005249e48df8e7880531dfc3c0802926ad00d6004833306823a9c7528035058a49e40b68ea91d1216d42038c76806b00247528ea7006a05c474440358bc600243c1877f05ae01a44908ea924f2174c738871d07c21d9c2708ebe806705c400680230066181c03b877f0f021f2c1f187768067003419d834105f2008c22386070f06149c28f877f0f0214b427c87cb0eee1d942c88033006a4d52019d3470c1e234c355900b00c200cc76d8f991d25018676380338ec6400474640238066082c011403b9e1e0aac76d40358092466c9544023806600340118e210dae00243c1833306761dfc1a081f9006a38e40c19255058a17cc2fa927905f64d6c12940358036387c0048e1d1c421e143c1833306760d0437982ab058e00d471d876d0be600ec64d89b30b5a17249ad403580361c9c16c82fb1342022c63d4023806600340fc80090046018408380351d7901860048ea51d4e0d1419d8341081e10241fe80051d523ab491a806b0b9200ec0368e5d04fe3aec17d8ebf04c60b644c5403580123a9402f8ea70a62149c28f852d098a3aa42e480351d564a0c04f8ebe806b00247528ea706760d0401d806d05f63afc16c89ba804700cc00681f9006a008c0838061007606940488eeb030a3b5a048c03500c200ec0d285f500120d0419982c7012206341558868834b3ba476a8f3b252e41e4938403b86760d041f282f90075063676a82ab000e269476185c900d9024601a86d71dd23b0402f9293003617043c287830efe46d48fb92411fea3b6411485c9012216b47728a070cae282a030c03500c23b6c760934b2061018601a80611e1e3b1c0c2d259106a4a5a030c03500c2459c3fd87f923ee402c92c85eb1daa3cec04fc76d013d041e01986d70efe1e043b887ca80471dfc3c081070066003436b877f0f021f2c36b85f524aa07e43c287830a4e147c296876d0c4a01b40118019121e135c27d8185255205ac2674185830a102477e8eff119e3b0a083c029020d061676c84091c41060e3b893ba8273002409c8ea71d7a0ab473841399d0a0aac1578e748123171404840c5818a0b5c071c2db1dad033e6398baf19c2338c0c68ce8818b39bc90b8e9081231b3433e408b8c3649d2043c0091d7e0aa4743403b8eda12ea019c009001a00cc106801b00123ad471880351dc21e143c1877f0f0206bc01d8e9900ba021c1d687fb0ff246d48fb900b0052496478a8f25011601442d68f070bb60f5a045c0091d6a174c2e68ef7088a3c82043ce31036e103c78a403b835e002475a8e31006a3b840d28333068200ec1f280511e4e16bc0438409081e3bdc78a85d30b9e070c1638f250eee3c8479182ab24b21b7c4da85e50c6a1fa2043cee100123ad41998341010e3bdc2e982c71e4a1ddc1558c9a810f002475a921702d639f201dc0091d6a38c401a8ee10efe3c1c030803b011a1fec3fc91b523ee402c92c8f25010e3bdc2e19099037a12bc14f86850ece17ac7934087803606bc0048eb51dc21e143c183330efe0d0493c85d3058a39f42d687230552180425781fd1e4d00ee3bf878100520312019c0091d6a00347708333068206dc78a817502e20b1473e803f055200cc726808723a6061401d40879d32149c29680911e0e13e426f8c9480773a640048eb51dc20cec3bf878106820be476682d718fe31f463883710216301a019cee100123ad41548e9906761dfc3c08341016e07dc17c8ecd05ae31fc63e8c711e02) (q (ReplayFast.packedGroup 6 0x2074414927b12b916ee0cf85b1014a0d445378a8f12de158c9a281370b7604fc4e645bb835a20b45328545063a06bc0d9935d23da0cac4ce82c50236062440e85bb12b103761b883510a960372365ca8f139e26244ae836b274e49ca06ed37910d60b7203cc5a10b561d6c3828a8b06e229ac2b180dd0ac62a242a5893306e20d440d1819f12da4a3c9a2824d26f20b747ff887d026e04f42dc882922ca1b2c0ca907b20a226cc050872d0e5218d403c40dd951206bc0d9830505fe0bec09b832b0702176c4b689b301ba064a2edc1b3035a176a382c70515151cae1b0898924e62572382ca8914d6272439790d08ddb0c1c1a988110f151b862b093448db305dc94046cb835e06cc0d6830f26ba0cac2ed46a58b821b7c25c82af1b2638ca34ec53d167918260be86088bc716842d588950bc613f2070c381035e06cc0b280e08d330dbc1b589608d27401c334c11b250118f61d9851c830f02f40c3460f8a7a301a304c7810712465a2f7c3210bd717bc43f45e38ada1d722f0c87d2711177e24692f88bb70b140988bf48b6f06cc0d6936b058d0f2e3d386b30af10e364e68657138d0a3654489b30df22982076c9b90a3e4e8c4e740a58f8a0294182838d127225640768173062e05dc49e893b051a205c4a483cb10fa20a496b894d0b4b15a42d243cb86b24a3a1c6c19f12ca02940bb831702e6275c2db8353060a0dbc1e5838c8b4b153425091710ed613ea1e5c87d105221fc8c785a1004226a44de85a517d23c0496b8a2b016e28cc1e5856923c622522dbc7c5149502963e280a50236067c2db89a88b870c1c19045b793ae1efc1a685b1072621fc8c79007149502963e280a5149503b60cf8934814b26a40cf896513ae0dbc1ac8021035a009c07687bf0afa160c1c9887d10fe20a48b2918f1226294473f93b120f604dc3938a2b02f648e406c80a48b6b0dac1b6898a8b6741ec4dc45b186de0dc44b845ad851a205a181c1af03660e040b2874b06050c5618a93328b4b21fc8c78da9141d149e04e907e8a3f27cc18389ce89ab056426a450b8aca06bc0d992d7032649dc4d044f38e1645c2095c56d025513160d781ad041a18b414444bd995e0c82244c69d0f69111e58084458906120458e4421890e2f821fbcb0f15522abc32a8ab287c3121c5bc43d988ba3dca1ebc01d002603321e9c55b1d9220b20f4c29103d10f2e2a683b3237614ac26643ad82624a021d4c291061e0b221c7c36f0e6a3bb21aec36f06a24582111c22323850c261d484bc85db171c8db415d8952057427d42eb8ea61d3401d42e9817a08f48d342df86a64cb216ec3510fd61e22159d18f12260b8a13ec11b257909a68c78913200e46243c5425f8be61bb401d425380fe254a118c09b012a00b210ad315228107f631f85fb007507d61a98cdc83db244448d8829104a06540f3d0071e523c020f0c3410efe0ccc00482c50e45023e2b4808e83bb1d84644875a83b3013c65c83cd03a3174c3ce401b803632920e7c01b2065070e00d8cc88383006c68941b980363d920dbc01b18a1069e00d8b8a834b006c159415b8036056a0c6c01b09e5061600d87b282df006c977416380364f1a09cc01b14f1041e00d81e081c7006c40d40cf80364bb2062c01b0d31027e00d87488123006c0b1408b80364732043c01b22a101ae00d866880cf006c38240618036426a026c01b1d1500ee00d85ac805b006c0164037a3c6166c21d400f801e1bf2014c07705d5008e02591fa801b01241e34007850a1f3a000c02923a6006c0038037005206bc0118607001a00243c285310f06149c28f852d00023aac2f0803b009a0a7c03086010b5a230c2d781392406234c8058763257e3a240b68e1c80c314b429880090a4e147c755803b0f061dfc27b8d830eee174c39184af1ff2142a026c029000214b429880090a4e147c755803b001a008c00380370c0e0ccc1a0804d0e4e13dc6c18c9520421dda026c01b0052000429685310012149c28f8eab0076008c01b81af0f0a1e0c75f86010b5a16bc1e9403b8012135c26e84df1d7e01347444001803600340118029000e00dc0d780090f0a1e0c19985270f020d0429685b70002174c93c85ad058a176c300860f09ee23548fb803b193e32540de81e7007e31cc3978e868077006c01185b7001a00a401b87830f0a06bc00380010ba616b493c86010076018426e83d280c33b6c1548e788077021c77540018036008c2db800d0052001c01b81af039e181c00487850f060ccc2938781068214b416380010b9e16b42ed86010c1e13dc3bb88d31b06362c64d900b0ac6079c01d876319ce13741bb82e8800300241a08333001a0b1c01185b7005200dc30380611dca3c2c79785e124060aac46a88d3193647dc8058777037a1d8c0008e9d07b2135c0264061801a008c2db803700c200ec09c85e12406234c46d900b24421d8c033816b1d1d019e15591671d4205b471c406180120d04199800d058e008c2db8029006e181c64d87770e4e01840dc8ba123ee0a1c46a816f2406182478640618f0200dc64f877f193a195c64c87c9192e32042af837127163f8a003c0370052008c006806100ce16dc0038ed91dde178490188d511a6236c8fb900b24423f843b191671cee3a440b68e24800f001c76d85e10b6e3adc90181ed1c42234c73a816d2016) (ReplayFast.packedGroup 6 0x27b40a3c55f10c104061a892dc81c300841b4822f087e068c00c836503da02dc13593b70aae19e47598101107a1dcc1f48085013a04144078883028e0382135c1ed0fa108be1438018804f0d341d0402180320d94304825c8033006401380cb004104063ce87710fa103b60bb84cc804300844eb402b8abe4532010c0ed04ba07b496780210efe16842cc81af003206c4015843f0606465c1a583630f321e5411787b704d60e4c43f8883231e203c3f78441090e0a2416e810107d2181c31886bb0d0e09fc63381350c7a0dca080c1731dc6035408080bd12f50b76042932f215d09ae0d781b306d6083c16e85ef12e908be0f680ed04ba1f44117826b06e20dac4e74441a34e2612135c26b087d0c0e181843e87230dcc08d8de681db07b451c87b913ae29441b880ec86070da4135c9d701db14fc8ad897a81c3277428289d080430084013825d01da0e242b880e102e60674220825d01da15c41c481ed0c1203840b9819d04120c4c18f817d087e0c0c3bf85a70b4216ac013826b0f6a10ec24b879b0ec221c42f1842d141103860f6825d01da18242db8363071210fc18185a1035e00840d683e907220384082810101aa034c3dc828904b6125c8e28fbb20da1ea47e240e181c211f4241862d13e909760f681a081db05f421f83030efe06c40d981ad01da0d8c18c82c70e320d243868385098a2822076c17d036609741338285070a03848cb834b01da274c513853f1b9d03b629d84d51b9e26240d781b1234e361c8c780d510fe09fc3438dad01d913564bb89f313da469c2af918f117e42d212ec50b09aa0d6c12e450b92f2274c4c8853f22b9097623e84d513ae14ec0d781b304ba37b44dc9091060a3c2428f44d592ee09741cd443f83da094a181c17502f202140f683030b6e0e44082843f1432120c04e89f4887f11f423c809d14090e462db81ed101a463c21f8391135e469c4b9443f943225e429f9018872320348c7837986ae3be2181c1b3035a4aba171c37912c50b764e48307136509761b8836d133d07b63e28a4483cf0dbc1cd41d3931a24f44f68963105e27ca0d1c487147d038623e84871439028e29e82de80c7018c4d1405f86a61e1c489918f01b20a7c07085110b76028c0d181ad09a2074c8318171032e3d747fd805f01ee097449587f683a706b42d0813703a605ec85c80290eda42cc2bb90b707f61f820e9c069034617b4170892f2091065618b84d480c703842578079135e26dc4d982e303a622f445f8829231e244c8aa869d02361bcc18189ad0aba24b40d1822f12be0dbc0ca915300c604ec0f341d385c612bc16e81d30de607b434e42dd835e046c8aa8317045e207426a895f105245944d6836f22a6142c27083830b65074e171877b0a7e0d440e9818b103a209c414891d0606399c4d6855d0af2140c4d2822f2496257c4d39153087e136c44d41d385c60d440e9881d104e20a448e82dd06070c0c25091710e96257c28c857b09f5074e17184af06a207b40e98e6683db24b40d781a3122220a418b822f09aa257c4d6836f0ac206548a98063027607b20e9c31703a50b8e29f835113420dac1718305180e0e4c16f92dd0de621fc442811b231e244c43d8f0103a7074c16ec2dd13590b8e1b5853f06a24de49d1824d1ffe1bcc43f864d016e463c8aa811b05c6269c2a993a907660acc4d2850313590b8e1b588ef12710b7629f855d0a0615e44d2885b2496269a0e9c53f05c614642a981d3134e257c2258c2483a716840a9817b09a200a444a40e185ba16642d5872306a206bc2d881d314ca26dc5f4918f10fe140453780e107220c1418384d51399074e4d4802b003204d40e9422f835e06cc18b8f0883a714440d781b3063e074c5da83071056270426a8f0914ae25ac2819153168e27f20e9c51106a206bc0d985bb03a64a3c9d1896b1e1227020e9c51112621dec1a881af034606cc43e887f231e244c8aa8f010d3a399c090811d0dee1bd4153822f1e1225244e091a701720dac4be81450c720a040e98996845f20a449881a312d60dbc2b086e1032a0514034825d014208bc9e245bb835e06b4856904f21a916c603c8a7d135e144452d40e186de0dc41b5896f151e03844e6428d8de619a203cc079014a0a3418c85990b561c7436c82dd951226cc2888a60851b029416e80790366067c525828d0b62422c34c428d8a9616642d5871d06a20e4c603887f051a463c34942dd835e01e405285db065635040cf8699035a292c06ec54b06a20e4c06e8c06814b067c0d78079014a0c7426a81ad105a1a643e487bf05ba0d842dd8a65130e2564365c54522b516de05e80bf12f10b7634c8351036606b416285b702362a3c4b78a65139a151416e8fdb031116ee0d686cb0b7501e603c8a448e570dbc382c56511d21b1213ed2f104ee3b8a03cc7bf00f10376379887f04fa0b2a03cc0dd060a01e40528a4b0e0a067c2d887c90b77152c5438f330b7616da382c07901ba292c18280a5035a1b2e36586f325c20b2a365c54b1a2d037606e80788b770d844c440dd814a0c740d981ad033e16c42dd80dd14e625c42b286cb0e0a04dc0c992671056046c8c7872b05891b2e0d680a5063a16ec06e8a73033e25c42b285b10366273c09f86cb24ce0d849ac4705835a029418e80dd035e06cc9ae91ed0656267c162811b200e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e0e58a46873317fc40541cb9022294c1cc8a2d07e20e241ce80d30e864bc439284a702ba276440c87b7149a14444648995135604e40b7831d025a072c9b0439d90360e6440c87e50a7e0e7c1ce87b7149a1dec1af87b311361fa440e89111f6a1f6c4c189c290371ecc40c83f10f6e1d14526835f0ef60e643f2853f073e0e7444d87e9103a24440a88fb50d6e1f6c46489988f67206c3f24399904a1f9429f839f073a1dec1af88270f6620bc1cc855d1136207445e89111e02216c2bc43998732253a3d9c7e510360d7c3bd87e50a7e0e7c1ce889b0f66207445e891102363c042bc8fb50f1a02dc23986f30c9a272a417c77b0fca14fc1cf839d142a157444d88bd0af21ef450f8487127d209e3f583f090332064412c7b71499206640c887f1226463c7da9007097228b240cc87d07e21f9429f839f073a1fac3db88190ef6226c40dc55d14692066442887b10fe463c3f2853f13e229c41a88d6122aa157428180b7023615e450684732792288c77c895a87331f9429f847d0731205e2e983c487e30fc40d04813837e20b2408c9d90fca0e7c1ce920110fe1122405d1c504e601f477148078e8e1cf401d47b3873e0e743d947ff86de3ffa3fdc4a726491fe633a879c8fef12842b884fa8fdf1d5c24447eb82a604aa0ced1d708d902462b780910339177e1d985de83bf4e240ef887c8faf3b8c334807d016204e407746bb917e230446389130fde1fcc59e86bb06421bcc3eb47e993c614044ef47e587e228ea2ecc4890fa516de1c480d283bf077c2db43f18bb227621ccc399073a0fc22bbc4130aed1f8617088188f6b10d401d47b3a00e152c757428d9226463c803828d1f691eb671e91ea8f5315a491c47a1811600b41e084cc8f37013c8bc46cf89c241ea34cc0010a6917660cf8a47128a1a642ec887c8d331b144b345d992ce0dbc4148699137e1efc18b8a530bb216dc0ef89948d3320a44b3839f073a4b5c51a85690f7e294c34c877d113642f42a286ce8ef3483c8f5859100260f223b5c3c908811d8e2ff82ce8ec30f1c1e28013243d1d6e2c9843a8e930eec8f8473582ca1d5c193471d85223742208c291061e422a16ac3b305aa1bcc990851d0c9a104474a46e1823602dc9e446d98de61e3432693208d9f128451646bd8eae13f234cc56714a51a4e21b808a8cd315bc44a463d9892037c5bc40298bfe00a231cc139033918262c58607a3660de22f7c35f04c10b562a9933b1f6a046c48d90cd05a9178e331803a8bbf18a4246842e8bb715443ce45bd9ba64d722daccc71bd21be470145a786da22b22c5c53b0b1516861a78dce8a8f3acc3e743cb866a46621c6c88510f621f48b283710abe14f41e580a280bf195402f4303890e4532175c2af05590ad636f92a0855b364c0de42318be61db43184019803208c20fec01903f9099e00c82ea84a7006415a401b8032006a036c01900d9073e00c81ce838300640e0420f803227120d3c019034d069600c81a482b700640ad418d803206320c2c019030906ce00c830282df00640b741638032058a09cc0190271038e00c80e2819f006406740c58032031204fc019013d06be00c92c481230064048408b8032022a043c019010d01ae00c806a80cf006403341ad8032230a026c019009900ee00c803a805b0064016406980d249ba0a3c131014b1174295939a808312e401f804080f30d346e740638e864bc202fc54705bd006602f828500c60064525406393ae0d4c031857300be00640d981ad034201e413387cf0c124d9c1b380dd064a0dac49d8975071a0ba203cc28100bd018e129801900c5017e00c85db00be02943e7405f8032017c031c07913ad017e129820f0b7a0684304801906c2018c1a585db028e08a43e981af0b6a292c96e8121023a046c1c9887f10fa14fc3bd80a3180e0a9c37986f70dea0ab40a28fff0c72017a0d7c5db0032068410787d30ae20e240d781ad0b421ed43b68743041a278404e850313a116862ed85a70b421a9a107c1a10bb600642d385a10d4e4d920a3c0a5035e06cc10781a0814b029400c807913dd02962ed80190f7e067c05281468bb70a1c2de45bf88fa23822dec9d71286264c2de853f22ba25ea2dec01900f228e22ddc235000916de8b288290ace064c7aa907a803300644a145b3870a03fa2d8c5570f3906e60e381b88b570a5c855459991c623fa020c109008115ee39f829905f915de02e9225256d148622585bd037620dc991451f86e2157c367450b8ada142a22ec5530bbd07863c181e088170ff422e44038806102a285c15910cd13ce2ee93ae84bf06cc12f44d58d7a29ea262c55509e505762b7815c89130e1c24444418a9a202a21fc55723390fa62e39328820f0cdc0834051835e0142169c66725d5098e13182d2868b1eb43ae418d8efe0632181c6010a4103661ab80d885270cfc14940e38622038a171c31d10bd0b7618c9284820f0d14083426b85321bc207fc77f01fd097605f8bee845f0e1c1a441ed8a923ffa0e9c35106de15842df839301f245a20d8c53f03470d446e7414783a60b8c4c640e186a2048c96e40218abe451200cc1ed0efe00641b28021259e465a010c369004200641b281b1035a09741c2843f045e068c07082590c9a19e413582dd0606051c1cd899086070e6c51342dd87362872135c9f3131a) (ReplayFast.packedGroup 6 0x16da1ebc0e5064101c606a836502a615bc0be8229120e1d343a98757059e200c27c851b0a5612a43ce88b50282495439085d5035a08bc2d7800521e2341c02c8ba725fa01c41eb83ff060a3e9c7fa85290fe1141e2b987d282bb15cc4a485730932111445585070f6e054c49e815d127714fc69285051a9a24ec37d8c208a0f14fc4a98507129e157c2bc88bf0a0a463c48989551aa2254432685ee8b67086c2d948ab92b61edc22285730932054c0ae88ab127b3acc33c85570a8e08fc683846d019245e20aec1530ade05f410d838501a603fc0ae89591b4e29fc27c415da3a60654167859d0e8e057414e48ab8a7e255c455893c888b11142438d7892b715cc28387ce92af14144ab80791275141e3a185b725e2141c4acc19709f9255e651934f18092556699888d1aa125466438d511e0203644a849539a4e32042888d2c9253054c39288f90eee129c4948466929f354c4a78c9092a3001405b8d54929f14446b54947928e2caa4a6c3bb0855252e02490be92931fac0a987cf06ca19d2479c8f3164d251e56e8511166d25164a2850516562c9437d8ac2928b2af458586fb1609250e0bf938c8a8f1d0c3b385468ff30d345f4830718591c261b287090ff124fe18385ac927b34bc619934f1ae524ee6d08d53269e316249cc743120d18661b286190ee224d6401879c9187230c063802c92672c7423d8b0c92630d342d3492f8ac22a62117c781043608ba496c591079924ae23d8af092431b24978491b9f9e3e3c07b903c92133d7c106490789fa4bc42838ee28c8b3e1c7c586b11f110ac632282b0920b1d343a98803038223ac6dd4827904e2e020b3c16702be00b2481cc8d1ace1be46a7466b890e11f469b46618cc219ac13386bf25e124066d391d303291c76188871c91ff0dc42af83530ae64ec49a2882b060a244c34e86f311fb1ddc31487ce91f3146c91348f396661be456c48eb867a484a471c6770cce00ea461c8c30059236e3868eb291af121c23e8d948b130f348a585c90b9e16223b7c7670ede0b22201c00925c90ffe891840307fe442a311c6190c4600ea46ac47d1b3518e61c2863891a3129c27d48cf87ba109c3b684fc80631dfc2b784a1064e19a438185350bfe1d740268d5f087200c233ac3270cea20f2466c0370a69232e91982d2918b12840d38807077e4ac2461c061232523063468d9491774c6c3e748b9890611f46b648af8abe162c2bc84871b2919d633a8665100d22862b780e7114204e2455c10d1b591bc625386f0914312a43fe46d982ae1b6244fc487194d21be14b80fe90c311f46cc484788fa34c241dc47d1b2d20be25085531189209e37c8b528db3053401643a380fa00b2015c02b1b921f1407141cb9d9e11740528e3d0d2500ae01580e30f8637220d1c351074500ae6e28b19039600ac6ab90030a7e0d44413402b8396038c58c84871a7e068c417802b1b99068e24383650346155c33c87d1107a488c0d88cc30a7e1b6441d41a3890e14fc0d1853f090e36946d486d9a31e22fc36c483b97d237920e5c83b1b91002e00581ca90771edc071483786e214fc8ad482f83622fca39dc73b02dd1bae37581150959200e33a866500751a2e1ab818a81c7038c6e5459787ae427a071c0e31b9104261e084d081c7038c2cb882f1a7e0d4c58c854b033e200c16f8c07072616e443e887f231e3c048038861017202ec31a81090f92371a084c803072621f443088291b9a45945bb868b25a24ec483d8a3101b6042436f889e905f2c643e08dc7246e0a045ee459781c62c642cb8d3f0f8220bc43e8829033e21bc41d8b768b2f20dc423882f10fa038c0cf859710c1211e41b80e31632356c6ab8c2325e6067c5b2483781c61efc6e440e39b8a068469f8837163222bc071828311560dc46e640e3915e34fc967853d106e2c64071884722b648dc1b88df8908f2fc41c68bf281c72c641a9853d01c6400c6e78dfa81c70d4c29e8b19200622846e786d9108e22fc46380e30fe6330c5da8320915f20dc14288371a7e22841b587d319f622a60a887450d6d22861a980a30c1e0e4c32686f310fe463c6e3805f25ba3c046c8811b114120de41b8dc4872302dc1c848379a7e20dc58c8287115222ae29e915b17b920de69f883711530db46224837963220dc1a9860f01464b741c986f30c9a046c43f918f1e02228605b84b9028636e241bc837269e364242fc84f10bd227e3f1885e913b14f42bc88a9116d21ae4358578911b21ac2c54249848209241a4458f82a2163a437d06716ed21ae45f918f26d9219e245932090c345946e6905116ed211e1b8836b1a1d1bf637e8901108d200e1b8836f170d18ce40192a88397072c31947dd83961f72008c1cb00211f9e0e587e68fab072c3ea485f8396227a426c1cb1195211e0e5889c9087072c8ba47e383961f8a41fc21d02b520ee9688dcc906f31743f68c36906b455c7804831884e17fc97d482f9192357462f48279b9e37e2412c8bf118e2ed48be462b8c56402240dc0b706e5077698681dc903311cc16a481186b24cda36cc5790abe37322ccd2a30b321bf21d3c6d90f15074e0e983a6901740141a44803802e12b23f4c37122c23f523f2c8491d651ece29f88ac87e30d7c6e7439f90fe07d21ced18f1226072c1af854b200e062c84381090072200a1c6c38d1ab9)) (q (ReplayFast.packedGroup 6 0x14fc0a0845b090e0e4c6e7836b1a09116e6ed8d5d1bb1050643f8883231e244c407915509721a740a084871bb110566e08dc3071a36f2159c3510a7e0acc2af8371115e0e8445f92e31b290ace6cd85371a09069e2db82770575002e2b984150fa2008420a841106a20acc2b985b701aa008420a81a70a7e21fc441918f101e35848aa80b7017202ec08d87d30aae3acc33c81530c0a047c005847308da11ac2958435047e094c22d400b8a0a040c521800a8c0b36f42438103010a497a20ac021082a069c46d84ff8ae61f3a273c5f509f9105601083e18b6e08be3a192f107121e040be836102a624e427e927d0bf603bc8c1923d015223ac91f81ed856e43c20d3c53f034e08bc0f688bf231e36a446b8d95186a1bec6cd41ed86a207b41c9837106da31b20f6c53f10fe463c6d481ec845f008420881a706a208bc159c39304fb0dac1b68c14845f069c43f918f1b52365a0d3c35100421c740d38c1910da008438e81a7183214fc1cd81ed915e366a0d3c0210ae60d842db89e7092e47bc49c8589013a46b20d2c385043605f41b087810b6e08bc99e80e901ce04e40dc80c904b219e43e94141870a33f418e815301a604e406a812d270605ea095c6190eed021e2ab81c080e30b4c133402180422bcc0108b1f00422b4c04380710ae605044978a990256069413e84c50f862c3408d8b1d0c0a42d20d2cb2306de0d3459082a30f4a1c9c47f813711f20acc42b412b86de0d34285812b15ca04dc1839344828300845698071010e128429f818f0cea22044558b2115ca13fc1b58307161a07b422591d0810f00845698b17069a14445f48b21231e21fc58f87b727022c8a010c071004205040d281a716c2158429f83e1231e22fc2bc8847090e13fc6a180871a8d0f861bc91811a62046c9ce427da722021c42441a7834a050401080711a8a19d46a384ff1a6218243f68d490f7a350a0d2c141004234f429c851117d2351c8c788bf1a8a1edc6a4855f0af2121c3e18d4282833214010c071034e00841f08141090e20ec6eb808709fe37720a0c351090e36fc6eb8be9050600c68c78c4b10fe17f2010c573034205f40d380710ae60f840a08021006200846ee8ddf111a13fc6cb40218a7e36fc6ef802117d105062b7817d00e21e042db841506ca050425085550a6a02c40a9845b0e4a17fc1ee81a50e9a03bc0458803043647c41dd8419019a05ec0ff8258828310541b283e10ade069c03884e702ca1d5c11d87b909f613f447c84a707b6200c3ce814104fa1a9a273cdbf0ff2340220ac3e1034e01c420a87351bba340427f836b060e23bc6cb44159b7e14446ee43e1834e32ca018c3650aaa054c3e8866f050600c43ce43098eae0bfa0d3c071082a11f40d381d307c22d3c5b587c316fa144427f8b74834f121c23985730a7e18540d387b70cea139c1b886290cf21f0c7598dbd0a8e1bcc5f4812302a61c9411f88210936341c45383088c5311f40708d8e89cf121c3e18dda834f185423e848708e618a425087eb0d76139c0d382d51bb1139e1b88d990546139c39246bb890e11cc46a81a71bb518a635d851117d236646ec881d231e18a43de867122ca21fc6f08dd50b861e243938d03060a059411f89288d77363c6de8dc10f7a19c46e183710a3e0a8c3438dd505a6054c39384fd11f21c9411f83db094e119c1da803a8c2b0d4429f847d090e11cc6588ca10f7a23f40d38cb7196a32b49878d5c834f19c42b7817d09424c841d98553119618540d344158ae610540d044ffa72240fc9ce441589fe01c420a86bb0ceb0d940a986748d7714fc376855f0c1215e445f918f1ac245545f480b702361aec6c746ed8f6e370c5f4918f10fe170c682874b0702357c0b28881255608fc47c84a707b6065496387090076200c19e87c311ba192a20ac53f00f214fc20a84a111021fac6f08d0506d61bb418386f311de4e446cd4415882a37842888dc2882b14fc1a687430b6e1ef497880d50d0e10546e0812325ba0dac1b68d031152313220ac34d0a2236f43f6883511ee363c05b864d02a61c9427e823f11f22fdc20a846c8d77054c26286790aae3acc38487670ee61c9427e817b20822fda27fc0710a7e0d440e98b4f09fe1aec45f85790abe32dc3a185b70f6e4bc465a88c918060e4c13d836b032a31d235dc4ff0a7e074c5a78351231e244c6d49155194223f465a8b3d0de64e4465686bb118923f63db8cb70f86157c1b883a119611aee45e91650ae632d459e86f30d7632dc2af837125b21e9439388fc8d771d0c3de92f119621a1c35d48c58af212e42af869d196e1edc65a44ff8a7e21fc442918f122621ec6d491550af232842af8cb70f6e32d459e86f309724e44656407180e22bcc27f8071163d13fe03888c515a614fc27f85c312022b9227fc34d10fe463c6b08be9162e13fc4898b21162e0acc42d8553161923162b9920d00e22c7c0388ad3118a13fc5808505162d231629f88ab95322c842888b170942220457285c3110a21ec3f585790abe2c8a3f7c56d0fdd13fe250855506ca1c2c262883d1d6613fa038c57300e206823f8c0df183d1d8e06488c2864f0c9c3a388c482bb334c5f48df480e30a1c2b9815d00e2128429485b70fa101c60ae8bdf0ae6057403887d08a53054c2b787250ec613e2038c15d0a0e15cc24c844500e2) (q (ReplayFast.packedGroup 6 0x64a19fc43f0aae1dfc34f86a10f5605bc02684a3203a1ec42d884d3067e1182477c6630ce6033a3a4c02d01161d220d1c5490345043e1c1810e824f049c096802c8ff7152c79941ab84ce1fea0d4c1a903560512453c5670efa229c85e48eb8a9a133a134c35f04d123762a5915a90df444c2048f8686ff086c1bf886e87b3110c1ec48d7885e17d421448d5826e1ea2467cae3090e33c2175c5c105d5232e15b8abe918b121c54b48bba1ca2eea34dd2d71a090c461b0817d07020c441488f9727660b1c6dd8c610806027c34d48b7861a4d72044c24101112276110889c82b70a441c0817d01fe08741b08dbb02b520fe19e832f05911a6e41f869a915f4394552415b86221c3463093b3013e056c93048ab86e20dbc5b9465986d60dbc5ac423d8cb208f2453c49b11351e3e1a7834d154505960b2878e847b0d3c54283250479228659f865b171922761bf907c9103030c549447b88f611f4562423da1ca030c11e447588ea11f4580453b88fa2c82228c53b08a1212605f88488c93192421d48578caa19645a1462b8c5613da424d0e5155520d605f8aa0904302fc0618ab48c9319241a447498aaa1d2230cc84715e5111e30c8b22823305fc08c4445888a111a403c8d71265100e15e84028ffb04bc08441a786de069a3b4c00b00550bb63b482ec84c71df413147f986de4d12174c35b05d11fc61b6837106de2d2a3d1c8d516451e768728bc68a2b0db43ce40c1988203045ce42cd859a193490c4451913a22dc32d851508a11e7632d80a28f2f0db49c447938f262bca1f8c53d07e11e4e6a38d3121862efa3c4cb0d0cb62aaa3b9c4391bf91dbe1ab871e84f72d5c0c5423b8ada08ec3ab827a8ec717d427b474d966211ec58a466b8cd613f2159c2b318951d1e310803a8e6b036c06b87e2837302d40dc82588e2f0aac87d46fb8f2e19943fe427b84f60bfa35ec1590d7911be3c0846e8b1b12842c646ed87b617cc27e46bb8ada08ea33ac4a708c119be2ca91a08cd7129c3ae46618bfe412a039c07300ee225232fc751007509ae253826a8c57458c27c45aba3a6201417f415f82be16aa135c75104d518a601a84ce8c3f037c626461996fe037c6274091804a005c122809087c30d241f088b509f5181694484f68ab3164482145478a5e0f8229bc17f23bd10567af91a909f90f8629687a306910ade243847d18750ace06f8b7a843f104c2038f7483830d7c0e041ed8ade054c31c400b8502002a0e1c4831a49002e143800a83834c1c491412b890e350a010c7f116c1002e010857303424b3c00587d10fa616dc0f685730382002e005812b15ee2aec29f80210ae60f8457e87cf0df6236c495412b8ae60684967802102561f443e985b7038607b6759871700e207b20e1c5730256070601081c30ae600843e881a10b6e4b3c3e987d103da14a43a687530a360adc401821f038104ae010857319fa06840a9856f259e0d849b483e1082a0c743e788db0e1a14dc09584970e8e1db440182b301a636ac2ac4537801600842b983e10f9e236c33581a1082a24ea169c51b25a509de098939c845f0dac1b68ab8839310e44384087863618aa005c5730342021c1c2802101a6086c1b0815319fa15bc31c81c7045e0324137841b259e4c3412c88e30cee199c33c8605001609dc3a98807039230e213bc38501a6086c010836102a633f42b78639038e09dc2b992f11175021e143808683931c9c29f875d166a249c239809d0b11021e0058573045e021c0e485470fa107262b980210c0a06840a9802119fa0d842b9872509fa129c29b86a905a630e41ed927d11c600ec0e483b521e21d8c5fb453791b61f3a043c573004208bc30281a1001616dc04386290cc214dc30c861f04cd18a610f865e8c3f12341b081c9076a187c87892fd085d18663de8c388a6f19840a9890711f208fc93e848d08da031c07740878ae6008411781a107c216dc96781ed0e9a1d4c47187d30f560b4c04341ed87121e040a9890703da1f4a1f0c3e1034108be11785730a6d08be117800b163d16262ff85f308590ade0a98529120e146c29587ab0ea6200c32581c0838706840a98cfd0ade4b3c1b091ab0fa61f4489a85b7063207b43a687531006279c86f85590f261c5c48281c3056e09922acc9e706c2311c28d84f907ba43c40308403247d07b60a9836125e223e427e927d0bf648f48c181ed188d0ace3b3831d066a374c3b7914b279d08be1438573004208bc18e81a102a633f42b782b30c724ce438687ce856715cc24b8573004208bc005853f126625142b98021045e0c740d0936902a633f496783610f9e1dfc38693390ab2034c6d58589119e01841a4812b0e8e200c159412b91f204aa2acc5730f9e1c3418e8335112d08be18e936903424b3c3c087b70f7a1d0c2db855925e208bc0b7869f114204b49b140718f5601c230ac4a109ee020491c46058aa612840d0817d0ade232c250813102a61c948e481fb04a619a229bc5370341002e2b981a1001614de250802102a61c94334845ba4d202744024415894204c42ad831d02a61c94334802902f50ace475923e801715cc00581a0834f0dc41b58b5c834b12e4603414186e20db4627400b850e15cc0a087d1028215cc0058351004216dc0d288d701aa365c9858ef88283002c01081a70e3a0acc46d841506a2) (ReplayFast.packedGroup 6 0x112c45640dd843a464a051c4871891003e051800f1895028e051800f1965028e051800f163d028e0ad876901460db4007834706221c6475980dc868f3674188c5011b7d03763b4855d229e03720adc00f02b50ade5f588371be108e62af8be682b714fc8ae8be282832ccc55885151621028e0078b1f06da003c05187691bba183c47086f3090611f42808d7b1b2e4ad46df40a386da003c1a8839310fe463c051927317c5028e8d38be4801f003c0518769028208e455b87c311b6056c3db853f157e08bc55c8acb08f60c4211cc00f0146050456987c30e1a236c3db853f06a21da42ae82390b4e1fa43a642398ed2140459281310b0d05060518769001e050411c853f06a21f0c60484871b9e1edc60642398aba1f0c46d815b0f6e0adc29f8c1901823064609831118d505063b4855d06da03040a087c3196105063b487c311b6056c3db8141269e36c20a0c3510a7e373c9a785fd270e233a051c00f01460504560823915461e5c43e91650e6e1edc56e4239863a14fc386836306da0d440808393023621f443f82cb22ca463c42981b50e6e35843db8ab51042084458a88ef04710506051800f068e05021c6c55d2299050624387b70a7e0d446e7853f173a05048ad434786da14fc8ad87330f6e2f9a051c00f01460d1c3e18ac4868f028c0078ad30e1a0d8c18e836d0f862abc10887b706a22cc49c481010efa21f408d91f502890c463978de28147003c05187c3173614fc8ad83710f6e31aa06ec3510f65028e007853f22ba1f0c5f0400f801e037418887690aba028c56d8ab70a7a0d4c99b85a715a2140c2808473159e0b5456a40a38aba121c0518c0b0a7a0d4c1c688e104c215e4606836906d6193445f8c01231e0c5c3a2815105fa0bfc196833d1ac202dc0f782588623003c06e831115462b6c55b834722fe1e5a188c00f01ba0c44605923717290c461b683110a7a3ccc5d243118e3e17f443f918f234e2eaa06ec31d0d72163c188849f045e037224fc53d0ed215742438579117e463c48991550d3a046c379858686231ae43b48b210b1e15740518c17024b0dac06040a38aba028a060c53f06a20e82051c48706a214fc2d3408786e214f41f8850108fa127a007c00f180603042c78087158a2b2429f822f0f7a0c4456540878182163c3b480870f7a31a4609836b06a614f42ae839b115a301c0518c3b0a06140423986f30c9a30bc9908c52810f15cc3e78c19024a021c1a9853d0aba0e6c4568c0701463104281850108e61bcc3268c3326423162043c31d010d163e1b0831d02fa0e0414885a918c236ec04f412598de0dc41a8853f0736373c0808c3f0906140408d86711862029462b40c181822b146348b9b0a7a456c1b8836b18d6163c60940c195821ef4626812501c616640608b9d259a140c280864d1866051c62c4599863a0dc404341258a7a0c7438e8c19010e456c5ce40878abe14f460380a31aba0fc437985b910fa120c8b287a71baa18d439385e50dbe1a543fa88ed131e2132007c00f0ed2021c569836d024a333429e88e1180e028c239848308fa1bcc32685011932329c9908cba824b1ef4114836d196a14f44708c07014611cc241847d0de61934280849f197e32ac9908c9e810f003c1b6831d010e049459780dd837e0372092c087001e0c743b487bd024a166440986518a022caa2f5c2d51615166629f836d06230c743b48c0721a2140c37987270e5e0c443fa8ae0893f0d4c2ae8393180e028c2cc887c824b1da41b68b3706a204948b08dd4824b1c9c39785a915d9021e007831d06c21da411480870f7a04946ec408786c20c74114849f024a021a2ccd1650b31021e18e836d1c16021c1cd87131b5e140c95a8d88893f0d8418e82290bd60496464887f231e14f41b6855d06a6140460380a30b72238423e888510fa1dec08088791ac20a2c05d80b9028a085c32e88df11ca217440a8877093e04922ccc5b921a21e9c39485988bd70db42f58651073636da328c53f063a021c38983d30fea1c9c43089268bd719c42f585030a0236340a38df48bd70c740438713256a140c6be40878a020d442fe887d22ca37542a087270b52342a007c087001e2c720d2c50122ca2cac2a08ae6801f1ef429f8bc106da0e4c43e887f22ca463c48981a5156624dc55a8c07014604046b0855f0f4e37541f885b9007212e4348868f0dbe216c00741a596420db405186510a7e301c2dc8bc107262c8c43f918f10fa45941b6855f0f4e37544a086910dbe1f6c37e4087810e1c7c2fe887f231e469c5d24087810e1ef41a885fd10fe463c8d38be0810f15cc3e780870a7e45745f34087834a038c18e83510bfa21f48b285411baa140439385a90bd6021c5d945eb8bd617f20d2c56f02a60d442fe887d22ca3754393923906a20db429f85fd10fe463c8ae915517ca06945ed406b8eaa1d3c03587b48f43154c3d047fb86de1fea492c31702f51ed6235900f077e1ed2483c017002605a2482d2f10eda1f4a437c3670691087e482821f10dd2416200840d081e3dda47fcf8707f63df247ec0530791116622c88510e4503b60bb892501d90be619b833d06260be2334c75f209617fc33448f790e61f7214bc2970252228a477c64d0b61235e46b804c8f6315c4331867311de006c0b7879120c9155e235846d078210dc01644d39a6a)))) (q (q (ReplayFast.packedGroup 6 0x1c7c3698af2847722f446391650fe615042e18afc82cb14fc003871106ee1cbc6f181258a622b4a091c503160d0386045939a80c7428c26f912c806300c469e81230062018c5938bdb0a7e457462a406382460384003812500c616da092c123006200ac5ed81c10a7e45746214123806234f401880e1000e048c2db81651b7d048e015855d062200c407088a90f7a048c11d8bb3024a2faa11dc53f22b60c0c1b58d0882471ef429f8aad15ce2c941b587b7059100c60708007024616dc018823b00c6351211dc5b7000e05946a24031824603842db800706a208ec007806300622fa215dcac7056f1e5c558423b8246054c07085b7000e059415b82bb17c62fa48c7887f0b8614e410a83050476340215dc539000e0aec3f78ba522b60dac63a42bb81aa001c2988d87000e2e9215bc1530e3a2fa48c7887f0b860c84182823b15d505963db836702c9018e0a983890f6e1d0c3de806312720d9c392864708b20c542a34165871222a415d87430c8e151c39240e182ca038469e416581c20adc58b80e18a7203846a4855f02ca2fa4288918f117e15e4579812b1a8e1f0c6a24165800e3212091c50100550386070800f024605941b8810082cb003c5f4918f10fe0d442fe8c4e81c31c340708501005605946ef470d8e1a03861b880e106e214e4003871d22b62e9238ec00715a51c36003870d231e21fc38885c31a091c460038cb68e1b2fa456e901717591b4e2a0915f0b85188e56d8ad711662a8a1d7c3af21911796083864a8bb3102c5974007853e001c2d445338a6608722adc8072496111223ac913231e108c8d388b315d1001e003900c86c72f14552936d17790d3e40386d285c72d6c5c9854117090b261a78f3307422ca2136c29120dd097e311877683c7069c1c941b790be48020d2c4871bad068e05f80bd1671055609f87f880cf0a440aa812703022272003c00700ce0c7438881a301ce03a409382cb0402019c18e80070bb2068e388831d070a3b8c0b582cb107e27a40f7820304fe1cec3bb4067800e019c97e83850f0205f42b990af01ce068c1b1809904da06da0d1c067034602640d241a3800e019c97e80e7024e15cc221817925ce026498481a3236e4eaa0eec47511722c42033c0070bca0c641b1855b05c61764771816b03ba4bc4350869f00ce0b2416582950f650776771816b06c64c249cf825f03ba43140f1806683bb053c0a4838502fa06140d9822103b9097e1b18571070a17c412f82c88bcb15cc14287d28bb3039c074812718cd156e1488151061e05547718c6701ce049a24fc69d161236a46b844438ae2176215cc2c105710b8e0a985e50349011e38e8776800f011c2b98006856f370c41b8bda834b33f40f641a3a4120614016809324d1011e3bf8363008e0a440a8830f02aa368c8f6822103d6049c164404788861c348628363034a03440d18573034a110c3e18497056e1c34862804700560c7417185030a022c0a171c09d0c5e46b43bb871d07990ade0d28443056e1f0c40342b7834a0344221870d218a011c01583630a020adc0d1d2091e2e04c4171849f0c72379c19e81a2856f157429f8579117a22fc8b2918f0f6a15043ce8da91b410696221870d218a011c015831d06c64cd42d8855b056e0694239871f088a0274317842d0eee09cc0bd811b0a022b9c57a83770201069615b853f08861c3486283630b62156c023802b0aba15e40d288bc856f0d8c221870d266a0adc38f8421106e04aa15bc4430e1a43141b185b10ab64cd415b455ba4123c5c2ad849f0c72119439b8184856f011c01585010aba34f415b80c1229a0dc45f64047863a15bc0a98cfd0c7204b402382ca88870a14221479d8f3a34ea3dacced1b52336a38cc8af15e1110e2b987d088472bb438c914d1771102e2438b2087b30f64221840b0845127e24f81388e9f146c48547118e221c043b3874e8f6707140b7461d8c3a189c01d4793a31e14fc3c942c9870a05f493f806705911e4e780901915651d3e0b792f083c7078c8b7466b8cd613e21d3c081074d1cde110919282671284099471f9bb6121c591471d8b2a16443b247199a36121c576462b9ebe18aa389c00b15f642c455246fd81be2c8231ec63d16391bbe2bc90b511891ae65558f3316411a7645d8d2288f711ec46546358a02310a301c5010ed11796096817a873f463c1cf45a9801e40320a3c30f02b21d6417f860309f9003e0a3800f183d16662ce93bc828f051c0078c84853b1bbc14e458f88fa227a298c48719611456569848319250e9e1cc8faf25e1051e298800f028e145457983a70f6e35121d3c3a7005615742b987d3025614fc2bc88bf063a266c6a345878a0234f2298c147001e14541d3802b15e615746a18303177d145600781470f7a3512282caf31a862efc24388fa874f351400587bd05110d1e6ac85031a55051e00781471a8907062808b16828f003c0a38d4915e614fc1a34147801e352400785050056051c2c787c315e60dec29f8cd91a8e1cbc2a0835f111a378c49181c11a62140c23989131a7a0e9c692414795e6157c5df8211229a0ba428085030c32193469e81471a49141657987c300160dec2af831d0f26351c5df882f1a2234f428286f3038234949d087a4893f065c44943478e66350a10ec5312631068e05a818482b70d4429f81a305be) (ReplayFast.packedGroup 6 0x463c48987930fe602dc0c4819d09320ecc925939b17ee0fa4252801926390676003862300463b8c074803101ce022c2b884b1204a0f04002863901b20aa414b8afb2746108a022c55302fa053c0a48113025649fc1a4852b0442022c0c283c109a20fa49cc837308ce011448c4123831a008c015855d00624bc40ce82890f7a1afc0e58122833b008c97880070ede14fc01885530ae215cc221848902c615e445f918f0f2602dc0c4811b249613446f384990339063601180310f7206342398445076608441cc84b284230ecc07081fb1dc6279c8fd8e9508d61e4428e41fb829e05c48d740e1a5e215c4070816b025e04a431c418d8062008c3db853f00561574003818d042215e446387f303f63b8c2b880e901ce022c11782970f621d5431c9077009a0422117c55d0a7e15e446387f3042b2bcc56985c315c90846011802b031a0e6401887b70a7e15740a8939f261208442bc88c70fe607ea108c149029e1edc2a983890ae21e040be819702e204ac295820f024617c44a681b283db08c41ff418d80461edc29f855d0af2231c3f9818d03da07ee15d8af283db008c9788ee3006203a4073808b01c1063601192f100621edc29f855d02a205ac0708af902cb001c3c7822f115904ae2a98535086e1e82070c6a10d3e0cfc026832d09a240741df816e804700c4095802b0ade054c91c802302ca03840c681ed08fa211c41b8bd083db14fc393855f0af2249c45f918f229a0d8a0c6c023006204ac01580e10a7e001c3b7856f02a648e43938165031a2c8430c8dd51246244c3c4878c831b008c018812b005603842b7815324721c9c0b2853f124e1c4c57840e1806204ac0158023000e08443e184c5025e04a40f6828881a7034c0c684a10ade054c27c852900fa03bc0709391086e02a48e5837281c3034c250856f02a613e42a9852900fa03bc1d9848d263d034e250856f02a613e41c280d30a5201f407380e0831b12842b7815309f248e42ff817d0efe47f421a804d27224ac4294846126fe0cac2d84165804604ac01580310f462c8c00381fb02ca0634108c56f02a648e425084f902fa1dfc2aa88710422357c14b852900fa02c43a442118ade054c91c84a109f2155433484cf099604bc0949025005218e4936862b02ee08320fdc2390515059601187a3164605940c6c0bd1b3611446f04165825600ac0a980310ade1f0c262812f025218e41444023806204ac0b28553000e00ac2b78153094213e491c81fb1abe0a5c294807d07664e6c9c887a1004606348fc8437110d07ee018812b005615bc0a99239094205942b98669272207ec294812f02524dfc31c832b05124cd43e641658056154c0be856f02a6128427c9239064e1e1421a887082570594108812b155611f45e8412b8422059410a812b08fa20dc698412b842205940958b0d163e42c43e1853a842b08440b287a2842308540b2812b0aba001c145821117522ac43048bd6842314fc2ae800705460d5c1088dcf084108461ab853f154a15e445f88c70f860842151cba3154622343e18baa851714fc0038ab517b22eb411bc6070af108562ae914d0a7e05942bc88bf231e1c6487285a116290596095803102ca085411b847309060a2c5f287c30cda072c5e6428b85aa2f2a11bc53f0aba15e446387f3042a001c11b8ba906ae0a2c6e78bc285170d5c0958bc70bfa0a145ce42378a7e15740b28579117e244c8c788bd042a00c42a9843d02561abc00387c30ede09ec05c82370ef6399c3c582690b72126c44d86370cba217446f4237800e2ffc5d58079178908560b2812b00620a2c2398483042a20dc11b8d2b03960b543368d66846f11cc01887c31a8e070e16a81c2842b001c095816505160a8c2418473006208543e1866d0396362a10ac031042a35ac16a8d2e842b469c4118855017a14fc1aa803122b60854192823705d20aa4155864d2676072c6c642a3996e20dc642428b871a05960b28aaa84231fcc5598bb508e105960958031164611a41818165163e00c40a88381060611cc18b851505aa0a1457983550efa0dc41518dd50bc21c9c17e828b028a08442818abc8a2b1f0c59041658a2a0594575451588e61f0c28a82d515ca1b4c2818aee8a2b2bec3698aec860700c40038515039619b41814469964614fc2d08af2860711cc56d82d50a290b262bc850308e617aa095c12b100e1574164853f229a15e445f918f060610846d481b117a910860038bbd0c122e7a181c71106f2366a164c12b100e157429f8579117e463c38c83511ac2373c4108b14825704ac58f82c90606350c41b8bfa8607157418181b1177d0b2658f855d0e3e45345fe412b8aba04ac164803102a20a5c2b9831708d214e42a08523001e14c46a1853f106e108403c45318a7e0c0c39981b1172d148e31c85230a62350c29f883706e210846f545318a7e154c0038487060615e445f918f04d206c45e28b9f0e1614c48c041b1890e06c22a0c71f229a2f9a29cc0310aba2c8c58e8af30a7e0dc408086b91bd6046c385855a8a63046c0fd44698aa60054009812f07821e840bd852b008a026c24c846888b317fc90542c995ca33fc1818bb0847714fc2ae836b22b603045fd4165966a1b4c57c412b8aba059411d82c90e3e1b4c09542c98a7e45342bc88c70fe6170c5df423b82ca14fc2ae823b0af2)) (q (ReplayFast.packedGroup 6 0x2df2113c5f705fd02962ef845d014a025434942238dfa2b22110c0df1895087696b8d00842b11948c941ff8a763662087c571021e1f4a0fdcd4d0a02355a0f6d20519ad07766de8511196106e61ab88bf0542231a0d5c37506de337a022c0450f41019e1878066833b154c2ab4197801209220c6c595035506160bf837e82fb05f42d9416f8452038208bc1170539037606380dc82cb1dfc37d4163867a06e20aac27308b5054e2e082ac828300fc175413588fa21aa095c47305aa201a091c47d2289044e21980db0fcd044624391448213234c27940ef8c761a5442788f081d32e9473f8bda812332cc73f8dbe80af11cc048805681cf16a45f48c2081cb44dc889844d1f91038600d900c81a7052c14b40af88fa08da048c2d51a8d015e2408d24808b060409540359052459436793b080630c1c0aa4023826a05fc088401b806a008c1c485710f0200c40be8007003616dc0a9850b094213e404889e70fee01f43eb88b501de11bc057855510dd006e01a801b0046011402b88070c321ef441d8141158d015e00d80230056011429f855d006a003c02b87bd0af2034c45f918f06f245045eb40d38aba14fc2bc88c70fe622fc8c78b110e320adc41a827a80af00d41444045806a008c3dc8288806b0a140188035004615cc02287eb0fa5011600d88070ae6125c02b8031000e00d41b380230056011404e80e901ce022c1c4878102fa319c8d7936507760ee413c802d0e8205ba035c76702c64bc2022c55d003614fc01185730af222fc46387d30fe622a4281804480af006c01a800706ce008c1c485710f0200c42db8ee3005605440b5805709121ef44f5930923f208842688185204a0eec0ee85730926157429f80070af2001445f918f1226140c24f80d900d5015e01185730b6e00ac2ae8ee3074e05ac0a890af003600d429f800706ce03441c48781006205f424b88070af222fc46387f30a06011402b83bb077210b40c28905044205bc05a83490dd2379a022d18f000e01ac34e85c308ea2eba01ac01b01a2008c2b88781006205f42b985550f72125c3db8035008a0eec07080e501aa039c0698139032e4bc48608297094a0a6c29a843b0b360d140148c67060a201c003853f0a0a0c8443f918f02121a2c4248b0d11f62f42084ccb1194208f45d240e58ae203841c485b7215e3b8c1d38185085a08842f880b51bce10e402640458062008c3dc87b7008a0394250852881cb008c018801b0aaa00d43dc87b7008a034c97880e901ce022c072804902720f24431930881cb00ac2ae80450036319c182834f118e1fcc190834681a715c43c0817d056214d425284a302720f0c0b740458036201c2b9849701a2008c00385b7215e3b8c015815102e615741a788c70fe608547de850301c900d600d857300461ee424b80310aaa011402b80e701d2022c2c684cd006a46ba02bc5b703f63b8a022c03100361554068804501ce03a404584cd094a04e404c8c6703fe015a022c0310046006c2b987b9092e201c3db80070b6e42bc771802b02a205ac1d3855d09a20d3c38a8703117e231c0b7918f0fe60114978406b959e469c5d04045a61207b41eb869c803700c401180070ae6006c3f580d30b6d006e003801b06ce008c1c48781006205f402281090f7a24840898ee3048a279c8fd822f0db601aa089c0070062008c00d8367008a042449087bd0aa60e242b8878102fa15cc0a8814902264c0c9cf9309045e08741a490af041e089c0b985f1002a0734106410985120116003801b004600c42b9828502120e641b383890ae21e040228ee301ce03a404582110ece1f4a084c5530ae24bc422181630ffa038426884cf077e128c0b740e1825205ac31c401b80461ee4144802301c20e641c485710062048c77180e701d2022c10887150e0605bc111804d0be2006c1d9939b085600d625280188037008c2b8803102463b8c07480e70116084438a870302de088c00d87b90f6e00d401585030211048e01180e1073200c43db8553071215c43c0817d0ae605440a78149273e4c24095852b041e17c409183b3085642bc07380188247038401187810ae205f401885530f6e0544984939f029e0524095852b041e18041c485f10f72001c2b98499032e05cc0b5817103660f0410684b104ae341a084c3470476339a070c0230f720a2401880e1004500d601183890f0200c40be8007031a0d9c091847302ca0a2c01a819d1dc609144f387bd02110676003803100460e242b8878102a21ef49cf86d10339042611791fb00d500d60038031004606340918165051611cc1b38553071215c43c087bd02123b8c07380e9011608448f9830b076200d2145c4730ae611141d98831120a0fa426a932082cb048c0c68023124205920cec55302fa05440a781490256155c9e9880a82cb00c423985d905aa1112091c53f00561574091819d02c908e65fb91c882cb008c2bc88c70fe62bcc0b28745057508be9cf88b50d2d067601181230732001c0c683670a7e00ac2ae80310aa60e242b88781033a1ef40848ee301ce03a40458579117e463c13d80b7042200d48f9830b17ed08462a984cf09a212940e5c3c10c7104260be8151029e044c984834923f2088404581090309067600383670ede14fc2ae8023071215c43c080310ae6011477180e701d2022c2bc88bf118e) (q (ReplayFast.packedGroup 6 0x347200dc05715fa2a7c3a686c11629003e11b80e70036038c806855d00de003c0518371014a043429f811d037215e4281847305aa30aa08ec06f1899043603787c318950296806800f00de04343048c34814701bc60f401ba01a039c05280e30aba01bc00780e10286006c1b8810d014614fc11d8c4c821b01bc560401b81ce01bc00d8aba814b01bc0528ac081cf01bc02b8c4e81c701bc31a401b81c60294806806f0036050c007855f185214fc61384870af217bc45f864d231e140c11c40a58a7e0292071c0e701c608da073c06f0a7e157c806800f090e15e445f918f01ce04062af8371004d038e037850118a502962af806f201a003c23d8579117e463c13c8371004e09ea037c0a500de157c806800f02de03843b480e3069a1fa40a4888510f6162c0db80e10ed240340078149110a21ec281806f0b16157c1bd887d22ca1e943d3887f231e0d343f48057023a048429f8deb02021a2c26c8473023602dc90093c908620434338900e8243366446087c31b2d04763b485011b7a36fc3e18dc081c703843b489d50a7e182428087331a6234f46a18d450aa61f0c6a3818b08e6070a052caf3201a003c037837b0abe03843b4853f023a02942808b170372140c2bc847305aa2c02052d00d001e01bc08e80e10ed2157c1a687e9024219c40718503163e1f0c0528b0881c71da486387c301c5047629f837b0abe04742bc8807163e1f0c0ff815b161905163048d328287015c2b987e482431da45978b2d0a020b94592411d869a0dec43640e38a022ca2067c0e10ed2140457a406f81c21da40b7806f201a003c06781c106da08f407087690aba14f43c3829f00ae251c0dc82c880df403400780cf06b214f43c3877b00ae095c071816f0aba048c1b6812b0bfa24c41d0887d10fe1fcc16f860f08fa463c37a86f7144a04047808121023a0a9c05c80fd01f2051410b865d11be1f54421885d03aa0f4428b84db00dd048e02b8122819f033c806800f00ae03843b4855d03820db41a681430bfa21fc8c7850302ba363429f8deb02021a2c23986e082bb0b940ee4143869a0db43b4855d00160a7c02b853f021e17f4013887f231e050c68a87c302b9077602b8dde8383015c6a440cfa01a003c14f80570a7e03843b4855d03ba0db40678931004e11f46db8db50f8636c2067c0570ed2157429f80cf166e1f0c0e041dd80ae03843b4855d201a003c091cafd00ae34a469d853f02461a2a0dbc37b0ef62324868808710fe1ca439684d90a3e48043478913231e0d7c7808fb51cce0f540db41c180ae2cd20dbc0b90b72217a0c5c35f0a7a0dec2af8579098e378c45f86910d1e1ca48c7891304d2062c7da849b01721bdc0db414f86f22dca0a4c34d0bf9050e02b828b1be104ae02b8b22824b015c27f410f80ae1942067c05715ba1d34498406b82ce13ea02bc05701c20a0c035405780ae01ac140800680af038402b81430ed204ac66680cf024a043c3058c78821f01ac02b814302562b5c06781d316a215cc087414381c2050c067805702561da40358125201a23841b58507115231d20a1d00d00ae04ac3b4855d00d6033c2b98adb01820dac63e810fa456043a095c0570f6e32ca067c057190901ae2d4805781c20a1c07087690aba4034067857300ae0d343db853f029e22a40a48dd9038204d40ee806b025615e445f81b9231e244c1b591810d161e34678811b016e050a0e0c0e10ed2140429f855d164a2ba41b582488293033c0a788a90a7e03843db834d0ed215742b98149102209140e0806b025609842bc864d117e06e48c7836b23021a2c1c88ae28293033c454853f01c21da42ae8571081615e445f88c7231e1fcc5f491810b86046c5768d0b029208ba0a7c53f019e03843db87690aba053c6ec821103b9050e326814283bb0a7c0ee4249825608ee0dc8578829f14fc07087690aba053c2808245162e0846124812b825611120a7c53f019e03843db834d0ed2157420585a70af22b2445f88c70182463c3f9836b23020c8460b811b060a1d140a882ff03ee249202bc0cf0f6e053c1ab853f1a86084407087690aba15cc13e855300ae098411d857884fb03843b4855d102234c2108c0e10b0e1da20a7c0cf0f6e351a0a4c06b04221ff40a781490272230a06fca9d01be2d22111c61f0445091629e8487049108ee45f864d231e09a4345852b103500860108af2834b10d413340cf81c209143dc8dd7201a0a6c11d8d450a7e09143dc867906ca2c7c0d287690aba0d342b985790742169c45f918f23021a2c08d80b706e610d4067828104f9033e21f80cf25e20cfc625423b81c202bc1a68257005614fc12287b9047622fc463918f0fe62c7c2fe8da9050230f2057c2570056157429f8af9015e34e214dc257062200aa14bcd4f0517180c070427b9b5230ea11ccc1b0a7e460434583b3023602dc11c427986ae332a12bc00b01c109166ee80e1001600ac2ae8d45048a2c7c29e883b049320942bc42459a8a0384005802b0a0236fc0708ddd001600ac412855d0a7a140c2bc88191af508f61b685bf0aba0d6429e877b06da23241d0887d10fe221416f8c0711c2463c37b86f50202062c0d48121023a0a9c05c80fd01f2212c10b865d11be217442187d511360f440ea84db0fbd08ee2ae914f0af108de3b480e0845f0de467a40df81be) (ReplayFast.packedGroup 6 0x8f66a68cb10a22359211dd239094218120e1c23b03863fdc16b901e83870b640e1423b9fce405211cc4eb02f508de944817a845f128430a9239029a011210fc73d11a1086e84a84e1226508563248534824b09cc0a74123824a048a0b3d0eb238a059c01d8435128600b411282150ee5059e13587511fda08fc21b816684331d3c5cc846d09f610d432f421789d613c42304211a13a138489e41dd9f7a07747a48f9a83ff0acc58f41fb98961a346ef41f5843e10bc00841ed88ee00420efc551004d077607d80f91e7d053e216814f0021068e1ec801081630eac008407b81620e8a008cd25002235fc6bd87bf00f5004603d8d7b00221f246bc4011802201ec0cf8b68802307741a881a3031e1abc140801083bb01ec3e28d7a8347159c3f48c2a827b068c4408a9680232da46be80111af1045e08b886e80bf4ab481740118ff62f2a007c7fb0a9615941b783530ef64d0c02f839325be0b7c603887d10fe193c41481a9231e064c780813d0276028401c8011073a1f8c3ee800f043221cc42588750dc60a9c14741d587924cfc1e341d395be2bd457d85ad159907461c3856a835b45e42e981ad098610d41e44151837e0542003c0071b7e1be46ee4007800e07440cf806e83a3334448183530119072e6588e070df237ba067c1590ea20a6491c80ce83870b847f440b381660d220e0c595089d06e61439024836f065c3b541b18bd24a620cbc44100a64a020c5c3c5198207420c3c47f017e3ea20c2c6170e8d05f6654830719e505be33985e282c30124929415d8d5a0f1c024817a82b70d8460382df0de60b320a8c361052a1c04163414f829e103c20683f51efd05161a98144829f23fc20983fd2249052626e84df214d051619481f482870c3c961411d823a00ea09cc38b032d04d67ab83c722f216c203cc30d04d9015e02b8078825716440b0412590ae2ce432b8b70824722845b64027804e01e2090c39f200d044618e81591bee0652087c42500924aa2003c0070b69043600385088203001c28640ef86b6061a073c37d0ace0a34491882b20f6064c39388d481c7160c21740e18eee1f2a067c6850de103060548610815f13e41f184fa80d71d5c03540a78ea60c8a052c7830f0a00ea03bc07707cd027e2b183710efa152c2f090b1105245949d892d120f6414439684e31136029c077409b876641843c884ca81231eac3b98266811b0dbc1c9887f010f244c0488ddc80ff1ebc3ab8a8080f7001c6bb4079800e2c6a037c8271721015e003807e806b150c799403186e2077a013c00700f5006e1f5808c801f15941c7400b9bb62c8c2428d7e800f002c0038281001d002e070810d004e002c0b78237006200d400d80871915006e0188027006a223411b855d0a7a006c0058487036215e464188bf231e244c8038fb502361bcc9258503190100d6013803106be08dc2ae801b00162b3456b83f1266e11cc2408ad105aa2b3a018c2370aba009c29e801b0016003c02b857315ba333c6488135090e17bc0e980c1195615e43268b5506d622fc63f918f1226034c0a890071e023ed408d80b70de60dcc9d485250395009e005802700de00d411b855d01c214fc00d800b0286163c2bc8031117d01be0058ad2804f08dc2ae80e10a7e006c005805715ba333c0888026806b33340d88c8e8063463c070800b028632140d88da9194d009e02b8add19a632446d481431955006e00d800b05162b5464381b11975006e02b8cb70017003c070800b05060492005c0310036002c00780e1046e14043698027050600d4172806f0c1206c4678406f8da62b9201acae703623422013c6d3001e2bac29f810105063462005c027003600c41ab853f0abe003c070823700160a0c01a85550e160b94037817d022e133c08d8189100e4512037c0790c1207b4037407995be481454a4035846e140466d80cf03f60ddc39784871bc500c629f800f003603841b28031062e0a0c01a809b0aaa0b9441e870b0e12199404f906504be1a0c03c409b801e038414182370a0236f41b8855f01822c5a01ac0e1062e0d9401a8555107a1c2c3848665013e41943bb861b100500d600780e1050608dc280853f0abe2bd40a28d4d1d66121c3b38579117a00d45b181510d6d00c611b80e10036003c013803101ce0a0c1b8853f0abe453c6f540318a0214fc8638101050637ba013c0e1001e0a5c07380ae803708dc04d8501003614042ae809b06ae14fc00780e100620a0c0a7817d022e009c2aa870b099e046c0c480a52289009e2ae8057021e038c6a98df106d6009a018c53f00ae34846b48b3506d6009c1418e088037157429f800f031e0484070828300620b9409181d3003500c602b810f0062354a04dc23702921574280850303ba14fc007805701c20c5c141814f02a202942bc88bf231e460408d817b0136039c04e8d8081370c5c0a8853f2302046c0bd868b016e003c070818504360d5c02b812b1df236846b9870b013600646f381390169053e007828300ae2a7c5c18b8f05ca1bbc8d9814e8293003c02b818f0ac2038411b8501050605240e98b2b01ce006a0a4c00f00ae048c0738d528243015c6b481d3166904760269064821b0a0c00740e78506050a071c0570a023432052c0570e3d028e1ef84fc80df015c5af8a0308be162a018c36f0aba015c1a680270062))))) (q (q (q (ReplayFast.packedGroup 6 0x77c87f9057097232f20efc27d052a444c84e9059255a010400241858f8e06140ef800703d344ac14a913a83bf086c14680072261061610a86cd0ee606120aec15902ba05e42d5415d82b2474c0f891d30eb213a48f182dd02b9068635683c903be47fa0aec9010eae05740d0858103ea1d6402f826b02b207a41438313041a05ec103902483d31f2c0f48365126907a61448313041a07a481242dd92020b6e36b81838086468a088c299048a3dea02fc1590002015c2b4858302221ea402f88950ea21d6440291e3002606b492a87c7030506b60fa81ad058f0b1c78982791c550b1e14c821b1c5d04460ac811109fa474c0f8c31305fd04460f8879500ae1f1c2c1875924aa044440291e303ea004c09a411180ae07c43e3875924aa1d443ca87910b06067c4808159074a053c2958175044a044468387210baa0b1c068859706220a040ff42c7829e0b1c12c81f705f107c602b85830ad2000448081590d0a30440f88175112204441d284fd06620d8429584a711120bb419682d301a20b1e1ca830d06160a347e341f192021a1418780570b0605640bd927903ea07c417684fc844b012409a41f18b8e474c2fa82ff0c621f1c1764143861e05d41d482cb065607c420d4111861e0a4402f81470ad210440ac8143075241ac9c2811103e24d7417f91ed066e1d445e9888900761f1c35485ab26a2192a02fc569061e056409888950b56050a013c7590e960c3c148815905ba009c45b83390676079402f81310445017e3e38bd300be05d436b834c83cb056445b833b067215a40cf830f0db62194316809d0262038c106814f01e2452c2eb83dd0d92059a013c7510f8e1d2c187829102b2009c432862d013a04c407181ef18ca0b1a013ccfd05220b740f2802d03020bcc3a887c70ad21d2c1878001004e4a2c0598225094213a40c28bd300be05d40d142d986de134a05ec0bf017a2f42145cb1301862aca0dcc1b9041909ee2b1837122c23f8a12dc3cd03e90856021857483b702cc10a41d78a9e1f620dec29d053e36520ddc38521f901661b59118808707e42e5835b06f2001410485c90b8a171c31086270b2201648819115227e43bc021925910661aac0dd8891059e3e2481b9271071a0ddc00141bb86b60de42e280590b92189c105836280b30de4104835b0b9617242e386210c4e0dec48f88510f56096c02c81bd03760dca0ded0fd21fe082c14541bb841609ec181883305b217b41a140598c420dec428825b123e1e7c3d585cb06b60de400282090b92171c31385910b5e224490e91e325120a3c26b80590502076c0eb8841108a47dc45281bb037a0e048829083220e17b436f82e10e71076e86990f320ea43d416d810a83af075c0ed85ed220e0b5c851437b8b960d6c1bc8005041217242e386270b2216bc1bf8891059e478c944828f06f60e241c8838d203640e41e78fee872300447b3438d80ca00447c54389a1b2445c032902286f721048fb81bd06f621048fb8ff5045206f40dd8381070b00447b74381855638f47e6437f86b61724313820b06e90dee97f90fc86e70dcc1058f6684f70014147827b24b243f487f828b85163dba1bcc6270b06167a1bbc7ab123d0bde2f682f686eb0dd47ba829722150dd6008827d1ef90d8e1b1911486e7436414590e286db21c442c436b80223e321b1d12705163e221adc62106b618946eb435b8c4e0a743128b1e86b323f48ff83578b220d560ef801d23c50d3e6cd90bd16d50d362c181f485f709cc8ec82fa86930e2c29b421d843a372204fcd431b8e37645f0809f1bb50d1e8e98859211e091c8c3427b84f644ac7c6828b22310d1647481e2816702cc29a429ba26e0a54893428f800a41b40218f7484f709ec887828f1ef509ee14d827a859b441c7b8828f2201077e2c983bf087505762948d5e804f146c0ac8519004e13ec2a7830f0a9a057427c81df0afe0b340fa82ed02b20c3c8e982030b790b36013815905990cfe12487d2867b160c0a7432d89863192031c06309c2137484943298552416a193d02b09be3fba192c21b1e890c8e7a182791f910c867e282951f910c461889035051a40b2188c21b052a40aa186c29505423efa185cfc105423f22181d11b225a0a2c7c7427b9f0609ec7c6407b8a9a128444a807b0a690bf62b491fc85ef01a41708eb085d7004c95442e996222ac432d8b3282b72a6c14f8b6e80d706fc0ad4025802e0094254806a813717242ba409587661dfc04d8045099610d404a88d685cb01240ea42cd8a3623e440283a48593411c26f905685773f1426f8fb0856f0adc146827d22310ade887824522550ac62a682f6855b091488f42238ad2088c44a42a787d61832080c3eb02010a8e1f586128023102400842a1880e004214fc47900210a762428010853710140084299881e004214bc3fd00210a561fd8010851f0fe4008428d87ea0042145c3f3002109f61f7801084f70fb400842798826004210dc40d0021027e3fd809e8293052410d406b8ada01aa110c221163d06c618f852680cb01940d8418d8b460632136c4ed0dd5043e2e4810e814f15b4053426983be311a130c7c5004d059633c816482c70cb40b1420f814a083a12fd1bf243a07d212bc5c911f9088e2a685690f52128494085ff099a478c00981ac81bf088c06f42498f7e015a122c4010021) (ReplayFast.packedGroup 6 0xb140e388c3005a47a40cc80b2808b0ccc0e580b90da21e443e587810b9a1284117875323f233f413b8133008a061c03981ac8397072c05c8d4483a734c4579847f1a85072e05c8d970396079c08941cb81722c7a0ddc333100a179a0c5c37702e2053a0c3c333040e060c3b140a7814e03c208fc1a70d95044e05c819f16f502e60cf830301722df405c8249060637841be877d0172061c19983030da2351c1a8839b0d8a21f443f882922ca42f40d4918f25a241442508dd91b82036c06b86890a8a35844538189017621cc08f87dc8173061c32681bb0396062c073854b06be0df43bd833317de0b9c733825d0d8e02e405d89111a7a20a445381a9023e4b4431d811283170df40c541cb837609243268d4906de062a0ddc18704920c0c3688017033e19340dd8b8f16ce1fb42a5826716e60b7c1b481a70fe205640ca857b03d6238a0ddc19f16c219341b8818b8a960b7a0c3c303033e19340aac24916420d7c733891d0fe62bcc6ae8cdd153d04d625083728223044410d82ac80530de40148342823308341428f5e817b06ec12282991ed5005e36881730232005c3ba806e802f005c05e8b1e802f05e40fa8017017a046400082c708aa0bf402f8305033e19341818249063a074c0d3824d16410466199801705ba05cc0bb8179033e0e0c10481f5029e03f422a85cf08ca0edc1ee8119014a00b40c0846110e2129c01d81fd0c8602d4078819b045502f61048177002e0b7405e8791066e1e6433c877f063e05cc0bc819f03ea053c22a84650632409407e8135058e21c44f2815512360c8c0b280f71ea200143528f8c82ab0a746eb40fd829e07d43bf833307060edc1ee816f23d219d205ec0bd002e0b740b9817706f20d0c25081550c5102f618c8173063e005c3e580eb02f2067c1898209017903ae1998cc4817b07d423285cf08aa053c342833305ba1f2c0fe80bd1eae0b1c98b80eb056603f40e5829d02cb40d413c8f4a817b053c0fa85cf03fa0b74199878108aa250c232838307ba0edc01d802d012e190c05a931701e1005e18f817302ee05e40cf8333002e0bbc3c88799066e062c1c081d90b9e0f3400a8383017a200c25389e502ca384458f40bd82f205dc0b9801707020bbc3cc8791066e062c1c185cf079a00bc8a581d9062a082433f83130632168c31f875d163e375c0c38251017a3f447e686b51fad09461ca8251000a3ee435a8fb684a317041288fa51e7a3eb42bb8faa84a312e41578ca2830f11fc05f8187000a09447e643838dda4e921c0c179041207d2128c0411f61062e177818b03ea01be103818309cd005e18c86810502067c0bc820903ea173c0bb841d066e0f344f28017197219ec3218559014a1a040b983050c9a00941288b1f066638441f08369056603f4481806f0702143c25e40fd9f4640ec07e8f4e8703240c16f8ddc86ff0ccc261405780ae086c14a912880af44bc1469138804f009c02b4007800e015a0d0c1a100ad0dee433805683af075c02b42e585ca015a1bcd2b300ad0dde1d2805685630ac402b43739aea015a17ec2fd00ad088e111805686d7207c02b43639402015a1adc8eb00ad065e0cb805683ab075402b41b7836e015a073c0e700ad0d362ed805686871ea402b433f8b4a015a19ec3ad00ad023e04780568673110402b4337a502015a199c56900ad0cc62a68056865b1f1c02b43178f82015a18ac7bb00ad067e0cf8056861b123c02b43098916015a181c7c500ad0be62c0805685e715f402b42ef8aa2015a16ec54f00ad0b6e2c1805683a3074402b42c180ae15a43b6823a854f124402b42a38b224aa2133cb45246e2e4a0f8c1bd03e22c320d1c42b0345089e19e805680f7015c2b4807a840f010c31841fba106086c84241e58f02099c11741db921e06e600986c280fb01f48f241a5833606944384167a6e23c02013c4a90749001e3e387c1050a009407187cd00be1b6c0ac862d013a4e941a68161000e07940dc400782b2017c01280e30f9a18b404e834d02c2160436d814f10ca07bc48a8167000e47cc1608026800f056402f802501c61f3436d88650c5a02741a6858102c2053c0f7891502ce0bbc17986d10d920a1c2b4819f09ae076c1998051004e16bc1da83b901a2001c0fd41db8c5a1b6c04e814f09d20a1c438820706ce14cc0ed42078c5a1b6c04e814f050e05841ee88650d5e135c0aa8127086e02b41e685af044e0a8c2ee8207054d0a8e078839503fe3e82113c39501e207fc7cf41fb8db607ec11391472276433c2908fd0844f1abc151820791b2479c08041fba27e452485491431f2a318c7e941678ad208fc3d484fb0a5a129c2548023065a374c7ef40e38f92015a012c05f02b207ec0cf8569004a038c3e58da70e960f6c1ee86a9062a13ec432862f013a14b4297834d02c239ac2e980f102cd038e18b87ca804b0c4c02f875703f60e0c012856902b20c24432809d1fbe05840fc80e283f70cfc3e741f183da06f458e4111a2760a8488c40598222016202fc0570b06017a0efc1fb1bad0576189804302b906862209281032e15a400081a0830b058447a415d8306089c318405f920205640ae84fd00be0b6c0a7414385320a341228f7280bf05640ae84fd00be09ac48081790132024c02b92b3074a050c0ba84a9005a06140c181df1bae0a7458f41df83d2)) (q (ReplayFast.packedGroup 6 0xa84072913921da40d40688065045245da03dd117222a444c03791d307121aac084406f852a0a848854043808645bc12d4043838a010c106404d809a17d436b8206809b0ccc026806f00f616442e48e0102f205cc214866b062e081a03dc06f009a33f4014801706661b5c046807f0be612ec82581830cd609a418c807a80ff023436b819f00de01340148017066613f427b91db02e605c40ab84a700fe02243e582690a5e0a041c586a901e203fc96d81630c3a1e6c16981f106e901fe58f807f01232d845ba811f1675023636b806f00520ccc18a809109fa13dc0b984a70e360232048c3150f0233f40c1831910ca01ee04e815700f610a2046c203059501ee19984ed05da0b2c8a580731d8901be0268029025a005c199817502d60ddc27e851b0a5614bc25385f321ce19ac18b806f08521724048820f079a049c96d8e3d0e9d013601480170666017c0ac830f0d7a051c148837709fa146c295852f009a05d409684290b92083c1e682190dae41bc12186a924c90136187815910c900a601486d7003100a6014813502ea07d2014c04d0942062c00c8317065a023403d8171005102361998173247217fc825830f23e501ee02685d3099212840c5801906620ccc0bd8157029a056427a807b00123b1402a822f03020ac429a83db087200ec3838044811748cc3b9408786620ac41638015119901ee250804d099205ec0ac80190232062a026c4a10316006400b8339066e0cf40cb817702ea01341bd83bf00be0112026c33702ea12840c5804d01160f7416381a0809b0cdc0b584a103160ccc91c85ff02ea05dc0cb833d067200641968331003a06048f183b9014a21c421c803b019e011608c828703990066250833106660064022817502d604bc91c83790bfe01340008187058e06b443881f506aa06da026c04502d60de419992390bfe04bc094813102ea05dc00c8331033e128400b83dd0116060402681f51cd60ee4052809100f621c43e58439015a1e1c1a6803b0d460d2c7f983650dba09ac58f81dd1bae0ccc04381d308fe078c1a7887c810f1914002839503e63f32026c1810bfe0cc4936833907d21dfc0e4804c808b00642508017066e0dcc2e980450776021c936808f06f217cc0ac86d90122412a043c4a106e601141dd83370ba60cc4199818b07b610641ee80a5010e094c27a809702f6130c21c81cf005a03b40af83152095021e19b84a106e6174c022818b07b602941dd801906660d0c36c8181098610e40268b1f0097365c6ee87ed1bad01162508373066e00641998001030e0b94158818b058e0054009803709850066250833300324e7419b83730002061c1e0822f031617fc44881ac80331284198833302ea05ac0988129247200649c883b3012a0fa40fa401982d60de419992390bfe04bc0ba81770942005c02f8001030e06b416391d3059e07d417e83bf086a00ec0f2919f0f960d34195832f1fe609fc484401786661b4405c81cb008a005c250939125620cdc000818708c205d4163401781722c7c0e580190cf2044c05c801702b201fa00bc0870096072c00c86630cf20c5419981130172005c30e8865094e046c6ef90bd103a21f422480ef177d021e0e580190cf2044c05c805f163e01fe0d580719b7e2f8c3658d448097012c02280190f3201c4112811102ea02e4368801704020b2c6eb8b1f053a001438b8cb280e3012c00c877f0396005c0a781f5058e3d5c10b8160809700643bf81cb013a4e940a781f501fa05bc1ee83b723d2085a00cc04b0032005c2e285cf03ea05d40b8859110ca2242025c1cb003219dc02285d1002e17142e781f502ea0b2c3b780b90226109c15b808d120500660e580b90da21f2c0258071003201fc064808723b613f41b58171076e026c0a740878396199c36885fb05021a9a03fc1cb066601c43c0804500fe07f425384ab016501fe0e5833305ba01c43c0819f23b613dc27e8943094e029c36c401983960ccc16e80b90da21f2c02580710f0201140cf81d1272e03c419a80dd0de2238c03f89430032230c36c80a280ff072c199852b08aa476c2f385f503e9006602581cb019202e436887cb00e24e5c1b481d10032044c00b836b02c204dc1108191010e20aa025c019039602e436887cb0f020d9c33e89170c8602d406580eb00a601fc0258ffc81d702e436887cb0d760d9c00b819f13ca032c3d785470512026413f817b03f213d40c540cb83a20a2205ac33303960b7405c86d10f961e0421a89430d76190c1b380eb0a8e0e1c14440198666072c05c86d10f961e040228113002e067c3268cfd031a43140758019003a029c0958917019602d4078819b09da027409940b58da219f432189170a5e14ac05a91dd05120ccc0e582dd01721b443e58781034a45cc13f81f9084d032e02280b90da2005c10391e3275a053a053c01d11c6029c46140198da2072c02290c501721f2c0c68cfd0db200b400c88e300e2028a00cc0170da2072c02290c519fa1b6405c87cb0f0203ac29581130c9a032c1b58f57003204ce0bd811b02660b9c6a386c510fe463c0778be482670b9c59040eb83960ccc059c07301721b4419986d9005a13e41ee81bb030e3d5c0fa407385ba06048ca40458666072c16e80b90da2005c2e687910f961e0402290a10d0a486c38d8cfd06c2129c075816b02ae) (q (ReplayFast.packedGroup 6 0x41415482a5101a3b7442540398056018c124817502f200e4020806f007d010602492ad021e45e495482cb00d100fe124802b00c61d940ba8179059200ac1688063041608040028767007e010201cc06d0056018c12480491eae11942e7806f02de1d9401d803901a6190c8c98093005900e616882c900da119415d803900923d5c16e819f01e2139410582910402001403b84bf008307a4020810b03f501de314806280df128c372835a80db0124006894b0d863b241e483d3060616443878249013601dc015817502e205e407181f100d3001401e8cb1123e015e14d80570d62449426f909c807b01bc97b4037806e09e40088ef4806f38bc1508e228007000c14b80368007000c16d80370532449a01bc00305b63e041468f888007000c16d824500223e22001c037013201b405080a7016a474c87b82dd007a0a6489b84530162000c03482470056138485240698bda00f426b83330a6a13ac85282e100d2211490388a525360ad482e9279228502d60538037013201b401e85f5243a4784944801311ea0bf422980b30051029e04c911d0bea4a24846921d09ae474c86e803705ba01b401e80a7061a081c059887100060bdc36f8771224102ce199821f086a189401d40a78166028201bc09900da028401e8037223a029c059c2992229029e36a8494806f1de419980a703aa005400991e3006e16441e284c3036d01b67908efb0b9201b2050c0991ef23e442e485f5014227dc1e440a18bea172471a803d243a47848e982cf00263da47a692a905fa114c22b8f8905823d1c07c888f014220247c94099807a09e47bc8e3504363e2404c8f9524f23d4c05a82dd08a602c48e980031ed202cc26b83330a6a13ac3f08f5a816b174c40b83c9002a004c3bc803706fd026610d8f891c6a00f404c800309de02c42ff8859014e478c00981d481630b74229836c8133086c7c48e35007a1b7c05882dd08a6474c7b480b309ae0ccc29a84eb01323d6a059c02b048e13847ad40b19c6a00f47648f610ec212bc0a08f530ef20ccc053c3590d59028e8f5920f0b220baa04cc6df05ed0246048839121b1024612282991ec500be16d80170146026436682db014e00bc10a81f1012244a414b8f8a8123028c04c802f0d9a081c2ac83af05020c540ef402f81460b6c053807f217e00bc66084af083e3b2404c85c501221b343ba877103e200140bd819f120e0b44058912b052e3e32058c7170216054c36f82cc814f028c04c85c501221b3416d81f1005605c403140a385b6028c05380ab804e46fa053c08703e9028e16d80172439026616d80611296089a048c6cd0461021e04381b923c1021e0488779000212841998331058e14d41ab83c911fa004c043409181e60f1400683c70b2227dc0a7408d833e4e52044c20b00ff050c1ba407b807603142f2406f8e2e0ca2032c2db00c3018410d806e80c3018414682452219018603f9112804f009c16d8064804f0b6c04981af00f6018404e805f013205c40bc8175033e021400b800101120de427e8377004e043c95492ad22f21c9c3a7802d059602dc05580c7011a19bc48f830300ae1dbc04881e3047a34f4579829d053607a435884b920b1024602f819f10fe244c0488b1d02aa2c8432b80e88123220c407887d22ca0414005907b0121023618a87af022d022604e8001012606bc04c817102ea478c11182a280f7018404e805f012602640b88333065a038c18b830d01360194954859123c619aa032c01700c202740b8833305a606ec27c406185b605d404e809903aa04d402f8179002e018403d80650112023469c80851b3e151410080a3020a0e5c6b040a3816e09941ca408d826a34e40be90fd20a612dc6cf408982ea027404c81d5026a01ec032806100be06f41968d39048a086c0448cf31b3e36cc49f8ca88113013414380d1072a3f0a03dc06102ea027404c81d5161a01ec0f8832d161a005c09a8245011a1a144798089224102360f88017009a0a1c068808c80f705d409a809d00be05c40bc807b21fa422457582d703ee4362044c28705d10186030808901c62c72046c245043644742258fc2811301840ba809d0132075409a806501c63652030c30302ea027404c81d5026a05e435781f1011236640bc809d013205d40ea81350d5e07c40448b0d0492005c02f8093033e0214030808d16be4bcc91b8c1d05022ef2046c0850cb20d441c9887d10fe220c8c78913101e040c08280a1017608047338653000a0ccc2a592371f6a399c06c8ff50de6193c41982cb10ba229c5a64061961a067c67b8da116e634ec49f87fb19562f640b38cfd037e0d840308f2c8113023403d808921f9026e1998331094205d42f380291e6218a2046c09d002e10f40f68655001a01ec88a408984920c0c032809d087a003402f80930132005c57d8aed060e2b6c67e80e303e22c7488a8afb060e2b6c1a88b37087a1abc0f683f7037e0d84030828104b22b2406081f72046098c86c407b80ca027421e800d09ae02c41058201000a01ec11485851072479c086407b887a034455680c306150196105809d0126019421e800d053e01ec445806e80f7027421e800d053e0194049911304fa222c8924065813a0a7c21e800d002e019406080bf0615019604e829f087a0034100800500f601948e9806f00ff09f48924065887a) (ReplayFast.packedGroup 6 0x2fc007409981f2003a049c47f001d023600386a2811303dc007408585e614d2037c2f3234a01ba036c04d0112003c0038085011a2cfc036938910fe463c9398303171901b6003837100d902361b7800f0126456c2a583030119023e0f3800e810b02641248085001e0d442b3838f0502023a059c543167901360268d4506062d846a3800f246e02cc97991cf183d00660038018816735241248d4481630e6c00740a9800e1cc2007c00f04922c7a00cc2db003100d601688c30152075a007c19f006a2bcc59180b3000e2c7454c8b2101ce2c64902800e812b0bcc16e830907660b4c04a812906e500d601a80b1162d02ce1818b1e806b067c54c800716462c742b38af306a21fa4560828115e600d45908261163d00d60038371163a2c5c01a8aaa81632b4c2888b1f06062c82057d12d05323e12055c18f0689029e1409024807b06d401e40a3800e0572050c3091131007e274801e813f105c0ed409b86360542012c007004902660038b788127001c5f0408f800e3122046c0071bb102260038dd6810f001c0704085800e376a03fc171024901ee24e837d0efa1b141cd83510a8a21f443f916b07aa0d74414889b231e036c06b905103262e24344813b017623da03bc007051101be8f2853480db09245c740699f1e3d641708f6680c33fb42e98535098618ca02fcf8f09ba3df2029c08f054e358c3a7404d800e350a025c2dd0076238c9824049814a0ed40004045885201fa018c00700610106040819f02d1007e7ec801f20e500fe4558392806f1a0409e81231f9500ce05f8b72803b07d4043814e80270d8c04485f5243a4a24059400d86e222ac32a8b92800f038c18b8d45065a0d440038013006e003413d836f072621f441492d509c604ec9a185650d5e00746ee400d806e0dbc0038013001a1b6c3578e0d073600cc16a8db4806f004c0cf8287050a1fc45c888dd168100ce1a8839310fa20a496a813b2686159400e849d1be500761a8839310fe244c8c787f310fa0e6c3bd854b180e49cc7808e670352145c2dc80bb0e6a18dc473865c800f001c015401381c62c7a006c2db01c6001c0068013060a067c0bc81770066487400e832d03ea05cc368874f0146483c1ad92690b3100760fa802b005e3b24001801d050e00dc5e8803f0b760c8a01fc03f1a720d449a1815a803b00bc001832d050e2c34555865b05162a7457d85490ffd004e00e8033000e020c8f5920f243a46fc12380130b220a1c106817b255204c48124033800e00ac36b8033029e05c40a4821b00c500ce00e86d7029e012418b800703824aa401986d7029e024c0068317000e1d7c06986d1033900ce0198287072900ce006802904160c84146821b1f8d00a60148fc5052e3d0a014c299051a3d0200ec00704be022403040178102243a006c01d001a005c0cf939501c6067c188828503fd00761058017801a1b5c0a7400d800e0a1c3d64007850e0074003800d061a038c01492ad004e0b7400b831700be00cc3ec874f0082004c02281730096478408c404b800e0034186801701c60074013802900661d3c36b818a808b0ccc057404180be0ccc95486d90cde13ea019c04f1c7a23d4954921f044d003600e80070066003201bc29f017e0c8a019c0e30db600a2006c3c50b220f1c00991e3000e0074079800d044d007616d801d01c6001c019802700fe4784944804d174e08240bd4033804e07d200ec13502620cc425084cb01c6001c02f8333003a08ec1f486e50be61ee43ae401d86621284265813501c6001c02f833300660074013877f0f7200dc29a816b0cc208fa019c13506f205b40d1401d826a04c407183310942132c2cc800700be0ccc44891e3006e07d400e81570c2a0c3401991f90eb621c201fc0f901f60c92003c0e31a8a1b6c0cf800702e605dc020803f008a2dec1b7828300e101160cf8b7b033e001c01f82b3060a0c5c1098dde80830cfc014403f800e0c7c58f40078c5a009c36d814f03ea001c0bd8159007e011402080550231011636d814f03ea175c08c40418db60f340718028807f1b6c013814f09d64e940fa833324220ed436c80a500e5001e36d8027029e0f749d281f5033e005c0b580e30052010429584a709d2001c01f83b50e9e01ec84f8f5f03fe070c680403f8db600fc0fa4041804e1b6c0fa805302d6053c1ee93a5002e0ccc02082dd076a0294039802d024e05fc23182190089010600380270db607d4014803fa29604640a74039925a4712018c03100720c0c6cb847f163d00e60e9819f1b2a2c740f38b78806300c40e98d95161a067c01c8249009500c6018819f16f22c740f381d2806311fc0e9819f006100e623f88ab1b322dac6cd854b0ace0b7c1ae86b30f4d00c65868b1d15320514590400b8156038c005402181be111c86880208017092401c8027033e05e4015803100162de401383031a860d440158563163a0e3c6248281013d00c60cf8249053a002c54c8af30ac60d4490287e915ca2b041408af300622aaa01cc171004e00ac036803902ea05e416e819f0b36164401f916d011a03c43ec8281008100fe049819f00c601242c892a90b3600fc03484a50ece0d6a034c8c300830c0c33e403f864e024c16480630c0217e42f980850536015c58e863d07960a0410088a317c2001441681b3046a08b41198cb106d2)))) (q (q (ReplayFast.packedGroup 5 0x1bcc1a881e310fa21fc414916512264b5417180b316e9002600480510361008608a8020801b0be40b9817102d60054003842d010210bc1248303001a144c06890db019a02b40b48023010a008425f877705ea0bc4127402386820cec17d400d85f205cc0b8816b002a001c015842d085e04dc1248023008205fc08a800d079a3c7c023402385f205cc0b8816b002a001c2168081085e0924181814b005a0604011852b0a5a0084069807f0eed008e2168081029600b40c0802b085e04dc01c800d86060d6c06786f300190056003842d010210bc1248303002a0eec02783b7077a47142cd85ff0876279404380c303c20302010c26d095a1b9c043400d80421cac04980b1016a00347e5402186a200fc455887f0e0a244c7da8b70800f10b4040842f04920c0c05c84eb274a13d404385d3014a01bc01080070b461bfc1e68015009e10ec06180be800f174c052802100621bcc0ac81a7026e00ec01183bb009e0154391826506a2001c055850f0ace301c6f040238db2025c0454021876e01cc36c401b84920be416d8303009a01b418f809d085e05ec21681610036008405c80db07ba0e0c01880a1076a0094024803b00ee03d421a8107004621c4325808704ea0ae2010c31f085a10bc049816102f60c0c015802101420ed401980350e460b0c8ec81b0806b0ed405087770b121d94024803b086a008c0658079112e01da019c02b006a1c0404d877706a21c9c39f827b034e00cc06f40358b3a2e9c8e240338aca0d4425a83930156026443f813f231e2e2467c4021823639ac1a887770e4e09ec5b981211b6d006e16d809d049201b4010801a804b0ed402480350096115c06c401b80560e0c21683dd01b602e418f842f02c205ec181801b036206542eb82550076025c01280a7020e49a4021840304ea4992012c13900ed006e0f7801b004a105200dc26f04e2191483681011162200400d805d00b63fba010c04d05b60274036831f085a10bc26b817b04920c0c8ec81b10012008404382ff23aa01d415f828104820d22010c4d70e4e471c22c8067174e029c81283b30042092c1a88f9d04f64d0c0194067801206fc15e835100ee019c0f1827b10fa20a434d80de80f743f4844911320aa4364270925b22361d9c88c400f80f6003a030c2f30d3100ce019800e806f0bcc0304007800e00da039c2f300e5022e179808a80e301c400740df84ce003a06ec29d001d036e179821e80470bcc01140d985e6250a06bc2f308c5034e17984c2819f001c179864081970bcc14940c9a5e6003a063c2f32179031617984608187384400740c185e6243205fc2f31fd902ee17984fa816b) (ReplayFast.packedGroup 4 0x2e240c48cb3016e046c3a7800b1bbe0c540358ddc80171b1443e8567018e003c0154009800201342b382d917c500160008d97009a023c001cb7b00030b6c00087750eda000c00280b9001218bc009928900a5002605c84fd01760d0c16984170309001603682db00021db4004802b000a018c317921c800b01b416d80010eea1dc43b6800902e205ac317802b002e017c10181f9000a00f414b80af21fe21a487140098c5e0372001c0010c5e000a003c06309fa00aa001c0010eda0b6c03680dd0006009c0b8820500c600aa001c04d00da0b6c000800902d61dd43b68771005e000c00380dd00b202f410181f9051e0014155810b00d200440488869223500263ba876d0ee200bc0018007046e0112003c0dd06063b242e480f304ae00146ff833707a600f4015809f196a017c01483530caa02249a18b4c80030b6c03680070002002400e831f01ba009c0b88175001600ac0328083060201ec150821080130024013800b237e0192004c31f04920be411382c703ea00240068777003e0f94260817a801b14ac93c8239006d00260fa82c701ba018406280d7086a01f41918165011219142fd808c800f092417c82db06060134036801b026e05cc0b8816b085e10b404080070056005400680a1076a00840048073005a09cc0a58087034e)) (q (ReplayFast.packedGroup 2 0x4003801900e236fc2a28be91712062465980b7023606fc18c8264800f01b400580dd009a000c362887d10520d441b78001005608749a192d501aa07fc09b834701460b6c02b80a9000d002e00280010612002c16a80951bb9002e0028309009a000c03686c510fe463c1a8836f000201c46df854517d2) (q (ReplayFast.packedGroup 1 0x1c3268e671bba0c5433c86630ce6377c03880c900124b4483d90510032312c09b80d50e4e1a1c10e8bf90239001e02680030d8a21fc8c7835106de) (ReplayFast.packedGroup 0 0x33e0134001836f000a000403686c510fa21fc41491651226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34362 : (runProg 6 (evenMask 217) (s34362,get4 s34362 0) p34362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h72 h76 h80 h84 h88 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7087,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4565,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u44 Z1829 44),Z5509,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),Z5865,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3616,Z7343,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4704,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2047,(R Z5598 u96 96),Z2047,Z2047⟩,⟨Z2784,Z6216,Z2784,Z2784⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3847,Z7703,(R (R Z377 u16 16) u24 24)⟩,⟨Z1411,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2243 44),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2976,Z6570,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5295 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5773,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6851,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3454,Z7128,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R Z4612 u60 60),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R Z5535 u96 96),Z1856,Z1856⟩,⟨(R u84 Z2667 84),Z5988,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3670,Z7373,(R u1 Z195 1)⟩,⟨Z1309,(R Z4799 u72 72),Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z6284,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z476 14),Z3881,Z7760,(R u14 Z476 14)⟩,⟨(R u29 Z1468 29),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z5706 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2996,Z6656,Z2996,Z2996⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4422,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5433,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3229,Z6897,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7168,(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R (R Z4636 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1928,Z5558,Z1928,Z1928⟩,⟨(R u113 Z2713 113),Z6048,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,Z3761,Z7533,Z263⟩,⟨Z1352,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1352,Z1352⟩,⟨Z2171,Z5638,Z2171,Z2171⟩,⟨(R u88 Z2870 88),Z6408,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4017 u39 39) u72 72) u103 103),Z7810,(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5219 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3030,Z6722,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z922 84),Z4486,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,(R Z5459 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z5821 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3298 128),Z6993,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7307,(R u1 Z92 1)⟩,⟨Z1165,(R Z4662 u60 60),Z1165,Z1165⟩,⟨Z1967,Z5577,Z1967,Z1967⟩,⟨Z2764,Z6120,Z2764,Z2764⟩⟩,⟨⟨Z321,Z3811,Z7595,Z321⟩,⟨Z1380,(R Z4839 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2199 44),Z5663,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2908 49),Z6512,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z555,Z4206,Z555,Z555⟩,⟨(R u93 Z1531 93),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R Z5745 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3049,Z6801,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z968 84),(R Z4530 u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1812 u103 103),(R (R Z5484 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3324,Z7045,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,Z7097,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z4578 u60 60),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u44 Z1833 44),Z5517,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2649 u60 60),(R Z5870 u60 60),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3620,Z7354,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z4722 u60 60),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R Z2051 u39 39),(R Z5603 u96 96),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2789,Z6240,Z2789,Z2789⟩⟩,⟨⟨(R u1 Z408 1),Z3857,Z7725,(R u1 Z408 1)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4866 u72 72),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z5689,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z2983,Z6582,Z2983,Z2983⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4366,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),Z5303,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),Z5784,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3180 u64 64),Z6858,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7135,(R u65 Z30 65)⟩,⟨Z1095,Z4620,Z1095,Z1095⟩,⟨(R Z1866 u108 108),(R Z5540 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2671,Z5996,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z7389,(R u65 Z221 65)⟩,⟨Z1321,(R Z4804 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R Z5622 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z6364,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u76 Z489 76),Z3886,Z7772,(R u76 Z489 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4887 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),(R Z5712 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3011,Z6674,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4438 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5440 u60 60),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z5808 u60 60),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,Z6909,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7182,(R u65 Z65 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z4640 u39 39) u60 60) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1939,(R (R Z5562 u39 39) u103 103),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z6070,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z3765,Z7542,Z292⟩,⟨Z1356,(R Z4824 u72 72),Z1356,Z1356⟩,⟨Z2182,Z5645,Z2182,Z2182⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6418,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4022 u72 72),Z7843,(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),Z5233,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3034,Z6737,Z3034,Z3034⟩⟩,⟨⟨Z927,(R Z4502 u60 60),Z927,Z927⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 Z3307 128),Z7010,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3581,Z7312,(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z4680,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,Z5582,Z1972,Z1972⟩,⟨Z2772,Z6148,Z2772,Z2772⟩⟩,⟨⟨Z343,Z3817,Z7601,Z343⟩,⟨Z1386,(R Z4845 u72 72),Z1386,Z1386⟩,⟨Z2229,Z5670,Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z6524,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,(R (R Z4224 u39 39) u103 103),Z564,Z564⟩,⟨Z1553,(R (R Z5269 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z5751 u60 60) u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3080,Z6813,Z3080,Z3080⟩⟩,⟨⟨Z979,(R Z4535 u96 96),Z979,Z979⟩,⟨(R Z1817 u103 103),Z5489,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R Z5844 u60 60),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,Z7057,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,Z7102,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R Z4592 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨(R (R Z2653 u20 20) u60 60),Z5954,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3642,Z7359,(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1281 93),Z4732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,(R Z5607 u96 96),Z2073,Z2073⟩,⟨Z2805,Z6256,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z7739,(R u65 Z441 65)⟩,⟨Z1443,(R (R Z4873 u60 60) u72 72),Z1443,Z1443⟩,⟨(R u45 Z2298 45),Z5698,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2987,Z6596,Z2987,Z2987⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4386,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5310 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3195 128),Z6869,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,Z7141,(R u1 Z36 1)⟩,⟨Z1112,(R (R Z4625 u39 39) u103 103),Z1112,Z1112⟩,⟨Z1871,Z5549,Z1871,Z1871⟩,⟨Z2675,Z6008,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z233 65),Z3732,Z7493,(R u65 Z233 65)⟩,⟨Z1329,(R (R Z4810 u60 60) u72 72),Z1329,Z1329⟩,⟨(R u44 Z2140 44),(R (R Z5628 u39 39) u103 103),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2841,Z6371,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z501 76),Z3947,Z7784,(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),(R Z4900 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3020 u60 60),Z6682,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5446 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z5813,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3245 128),Z6924,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,Z7219,(R u65 Z69 65)⟩,⟨(R u88 Z1136 88),(R (R Z4646 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1948,Z5567,Z1948,Z1948⟩,⟨Z2743,Z6084,Z2743,Z2743⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3774,Z7559,(R (R Z297 u72 72) u78 78)⟩,⟨Z1360,(R Z4829 u72 72),Z1360,Z1360⟩,⟨(R Z2186 u108 108),(R Z5650 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6432,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4028 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5243,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),(R Z5736 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,Z6756,Z3041,Z3041⟩⟩,⟨⟨Z953,(R Z4514 u96 96),Z953,Z953⟩,⟨Z1785,(R (R Z5473 u39 39) u103 103),Z1785,Z1785⟩,⟨(R u113 Z2555 113),(R (R (R Z5829 u39 39) u60 60) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7024,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7322,(R u65 Z115 65)⟩,⟨(R u88 Z1181 88),Z4687,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1976,(R Z5587 u96 96),Z1976,Z1976⟩,⟨Z2776,Z6180,Z2776,Z2776⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3824,Z7608,(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,(R (R Z4850 u72 72) u96 96),Z1402,Z1402⟩,⟨Z2233,Z5676,Z2233,Z2233⟩,⟨Z2942,Z6538,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4250,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1557 29),Z5283,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),Z5759,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3089 128),Z6837,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4547 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,Z5495,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z5849,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3337,Z7062,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7119,(R u65 Z22 65)⟩,⟨Z1065,Z4602,Z1065,Z1065⟩,⟨Z1848,Z5531,Z1848,Z1848⟩,⟨Z2662,Z5964,Z2662,Z2662⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3651,Z7366,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1293 93),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5613,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2817,Z6272,Z2817,Z2817⟩⟩,⟨⟨Z455,Z3877,Z7745,Z455⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2313 109),(R Z5702 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,Z6612,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4395,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3199 128),Z6887,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z7148,(R u1 Z40 1)⟩,⟨(R Z1117 u24 24),(R (R Z4630 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1917 109),Z5554,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2688 49),Z6020,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3741,Z7520,(R u14 Z249 14)⟩,⟨Z1343,(R Z4814 u72 72),Z1343,Z1343⟩,⟨(R u44 Z2152 44),Z5633,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6384,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z524,(R Z3998 u72 72),Z7804,Z524⟩,⟨(R u93 Z1491 93),Z5213,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z5722 u60 60) u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3025,Z6696,Z3025,Z3025⟩⟩,⟨⟨(R Z905 u20 20),Z4466,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3292 128),Z6955,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7266,Z88⟩,⟨Z1146,Z4652,Z1146,Z1146⟩,⟨Z1961,Z5571,Z1961,Z1961⟩,⟨Z2750,Z6108,Z2750,Z2750⟩⟩,⟨⟨Z303,Z3797,Z7589,Z303⟩,⟨Z1369,(R (R Z4835 u60 60) u72 72),Z1369,Z1369⟩,⟨(R u44 Z2192 44),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u88 Z2885 88),Z6496,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4042 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),Z5249,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2381 u78 78),(R (R Z5740 u60 60) u96 96),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3045,Z6771,Z3045,Z3045⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z5480,Z1789,Z1789⟩,⟨Z2574,(R (R Z5833 u39 39) u103 103),Z2574,Z2574⟩,⟨Z3319,Z7039,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,Z7327,(R u65 Z125 65)⟩,⟨Z1190,Z4696,Z1190,Z1190⟩,⟨Z2043,Z5594,Z2043,Z2043⟩,⟨Z2780,Z6200,Z2780,Z2780⟩⟩,⟨⟨Z357,Z3829,Z7625,Z357⟩,⟨Z1407,(R (R (R Z4856 u60 60) u72 72) u96 96),Z1407,Z1407⟩,⟨(R Z2237 u108 108),(R (R Z5680 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2965,Z6550,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4334,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5764 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3105,Z6843,Z3105,Z3105⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4559 u39 39) u103 103),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z5859,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,Z7082,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7089,(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4568,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1830,(R (R Z5513 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z5866 u60 60),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3617,Z7345,(R u65 Z130 65)⟩,⟨(R u88 Z1231 88),Z4705,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2048,(R Z5599 u96 96),Z2048,Z2048⟩,⟨Z2785,Z6220,Z2785,Z2785⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3850,Z7707,(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,(R Z4861 u72 72),Z1412,Z1412⟩,⟨(R u44 Z2247 44),(R (R Z5685 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2978,Z6572,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z688 14),Z4352,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1592 93),Z5297,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5776 u60 60),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6853,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3455,Z7129,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4615,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R Z5536 u96 96),Z1857,Z1857⟩,⟨Z2668,Z5990,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z200 1),Z3675,Z7375,(R u1 Z200 1)⟩,⟨Z1310,(R Z4800 u72 72),Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z5618,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),Z6288,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u14 Z478 14),Z3882,Z7761,(R u14 Z478 14)⟩,⟨(R u29 Z1470 29),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z5708 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2997,Z6660,Z2997,Z2997⟩⟩,⟨⟨Z830,(R Z4426 u96 96),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5434,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z5802,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3233 u64 64),Z6898,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7174,(R u1 Z45 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z4637 u39 39) u60 60) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1934,(R (R Z5559 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u113 Z2714 113),Z6052,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3762,Z7534,(R u14 Z267 14)⟩,⟨Z1353,(R Z4819 u72 72),Z1353,Z1353⟩,⟨Z2179,Z5642,Z2179,Z2179⟩,⟨(R u128 Z2871 128),Z6412,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4018 u39 39) u72 72) u103 103),Z7834,(R Z535 u12 12)⟩,⟨(R u93 Z1496 93),Z5220,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3031,Z6723,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z923 84),Z4487,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1758,(R (R Z5461 u60 60) u96 96),Z1758,Z1758⟩,⟨(R u49 Z2532 49),(R (R Z5822 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3301 128),Z6995,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,Z7309,(R u1 Z99 1)⟩,⟨Z1167,(R Z4664 u60 60),Z1167,Z1167⟩,⟨Z1968,(R Z5578 u60 60),Z1968,Z1968⟩,⟨Z2768,Z6128,Z2768,Z2768⟩⟩,⟨⟨(R Z322 u39 39),Z3813,Z7597,(R Z322 u39 39)⟩,⟨Z1381,(R Z4840 u72 72),Z1381,Z1381⟩,⟨Z2205,Z5665,Z2205,Z2205⟩,⟨(R u49 Z2913 49),Z6514,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z556,(R Z4210 u96 96),Z556,Z556⟩,⟨(R u93 Z1533 93),(R Z5261 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R Z5746 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3050,Z6808,Z3050,Z3050⟩⟩,⟨⟨(R u84 Z969 84),(R Z4531 u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1813 u103 103),(R (R (R Z5485 u39 39) u60 60) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z5838,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,Z7047,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,Z7098,(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4582,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1834,Z5519,Z1834,Z1834⟩,⟨(R (R Z2650 u20 20) u60 60),Z5871,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z164 u20 20),Z3633,Z7356,(R Z164 u20 20)⟩,⟨Z1254,(R Z4726 u60 60),Z1254,Z1254⟩,⟨Z2067,(R Z5604 u96 96),Z2067,Z2067⟩,⟨Z2792,Z6242,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7733,(R u1 Z415 1)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4867 u72 72),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z5691,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z2984,Z6584,Z2984,Z2984⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4374,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1604 u96 96),Z5305,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2494 49),(R Z5787 u60 60),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3181 u64 64),Z6859,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7137,(R u65 Z31 65)⟩,⟨Z1101,(R (R Z4622 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1868 u108 108),(R (R Z5543 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2672 84),Z5998,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,Z7390,(R u65 Z226 65)⟩,⟨Z1322,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z5624,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2838 u103 103),Z6366,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z495,(R Z3895 u72 72),Z7773,Z495⟩,⟨(R u93 Z1484 93),(R Z4888 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z5714 u60 60) u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,Z6676,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4439 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z5809,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3242 128),Z6911,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7206,(R u65 Z66 65)⟩,⟨(R u88 Z1133 88),(R (R Z4642 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,(R (R (R Z5563 u39 39) u60 60) u103 103),Z1940,Z1940⟩,⟨Z2731,Z6072,Z2731,Z2731⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3767,Z7543,(R (R Z294 u72 72) u78 78)⟩,⟨Z1357,(R Z4825 u72 72),Z1357,Z1357⟩,⟨(R Z2183 u108 108),Z5646,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2876 88),Z6420,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4024 u72 72),Z7844,(R u76 Z541 76)⟩,⟨Z1500,Z5234,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5733 u96 96),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3035,Z6740,Z3035,Z3035⟩⟩,⟨⟨Z929,(R Z4503 u60 60),Z929,Z929⟩,⟨Z1762,(R (R Z5465 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7011,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3582,Z7314,(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),(R Z4682 u60 60),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1973,Z5583,Z1973,Z1973⟩,⟨Z2773,Z6150,Z2773,Z2773⟩⟩,⟨⟨(R Z347 u72 72),Z3818,Z7603,(R Z347 u72 72)⟩,⟨Z1395,(R (R Z4846 u60 60) u72 72),Z1395,Z1395⟩,⟨Z2230,Z5671,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6528,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4226,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z5752 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3082,Z6829,Z3082,Z3082⟩⟩,⟨⟨Z980,(R Z4536 u96 96),Z980,Z980⟩,⟨Z1818,Z5490,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z5845,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3331,Z7058,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,Z7103,(R u65 Z19 65)⟩,⟨(R u29 Z1050 29),Z4596,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1838 44),Z5528,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5956,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3644,Z7362,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1286 93),(R Z4769 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5609 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2809,Z6260,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z7742,(R u65 Z446 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z4874 u72 72),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2300 45),(R Z5699 u60 60),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2988,Z6606,Z2988,Z2988⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4390 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5312,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3196 128),Z6874,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7143,(R u1 Z37 1)⟩,⟨Z1113,(R (R Z4626 u39 39) u103 103),Z1113,Z1113⟩,⟨(R Z1894 u39 39),Z5550,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2681,Z6010,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7513,(R u65 Z239 65)⟩,⟨Z1330,(R Z4811 u72 72),Z1330,Z1330⟩,⟨Z2146,(R (R (R Z5629 u39 39) u60 60) u103 103),Z2146,Z2146⟩,⟨Z2843,Z6372,Z2843,Z2843⟩⟩,⟨⟨Z505,(R Z3963 u60 60),Z7785,Z505⟩,⟨(R u93 Z1488 93),(R (R Z4901 u60 60) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z5718 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3021 u60 60),Z6683,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4458 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5447,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R Z5814 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3246 128),Z6950,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7240,(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),(R (R Z4647 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1951,Z5568,Z1951,Z1951⟩,⟨Z2745,Z6092,Z2745,Z2745⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3793,Z7580,(R (R Z299 u72 72) u78 78)⟩,⟨Z1362,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1362,Z1362⟩,⟨Z2187,Z5652,Z2187,Z2187⟩,⟨(R u88 Z2882 88),Z6436,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4030 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R Z5244 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),(R Z5737 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3042,Z6759,Z3042,Z3042⟩⟩,⟨⟨Z954,(R Z4518 u96 96),Z954,Z954⟩,⟨(R Z1786 u39 39),Z5476,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 (R Z3316 u96 96) 128),Z7028,(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z7323,(R u65 Z116 65)⟩,⟨(R u88 Z1182 88),Z4690,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨Z2777,Z6184,Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3825,Z7609,(R (R Z351 u72 72) u103 103)⟩,⟨Z1404,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),Z1404,Z1404⟩,⟨Z2234,(R Z5677 u60 60),Z2234,Z2234⟩,⟨Z2946,Z6540,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4318,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1564 29),Z5284,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z5760,Z2435,Z2435⟩,⟨(R u128 Z3091 128),Z6839,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4550 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z5851 u60 60),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,Z7063,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,Z7120,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4604,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R Z5532 u96 96),Z1850,Z1850⟩,⟨(R u84 Z2663 84),Z5968,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u76 Z182 76),Z3661,Z7368,(R u76 Z182 76)⟩,⟨(R u93 Z1299 93),(R (R Z4781 u60 60) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,(R Z5614 u60 60),Z2083,Z2083⟩,⟨Z2820,Z6274,Z2820,Z2820⟩⟩,⟨⟨Z459,Z3878,Z7746,Z459⟩,⟨(R u84 Z1454 84),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2314 109),Z5703,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z6616,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z759 80),Z4404,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3200 128),Z6890,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7149,(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R (R Z4631 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),Z5555,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2693 49),Z6024,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3756,Z7522,(R u14 Z258 14)⟩,⟨Z1349,(R (R Z4815 u72 72) u96 96),Z1349,Z1349⟩,⟨Z2156,Z5634,Z2156,Z2156⟩,⟨(R (R Z2865 u24 24) u64 64),Z6388,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z525,(R Z4002 u72 72),Z7805,Z525⟩,⟨(R u93 Z1492 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z5724 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,Z6704,Z3026,Z3026⟩⟩,⟨⟨(R Z906 u20 20),Z4474,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1753,(R Z5454 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3293 128),Z6963,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7269,(R u1 Z89 1)⟩,⟨Z1148,Z4654,Z1148,Z1148⟩,⟨Z1962,Z5572,Z1962,Z1962⟩,⟨Z2754,Z6115,Z2754,Z2754⟩⟩,⟨⟨Z305,Z3799,Z7591,Z305⟩,⟨Z1370,(R Z4836 u72 72),Z1370,Z1370⟩,⟨(R u44 Z2193 44),(R Z5656 u96 96),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6500,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨Z550,(R Z4043 u72 72),Z550,Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5256,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,(R Z5742 u96 96),Z2382,Z2382⟩,⟨Z3046,Z6774,Z3046,Z3046⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1799,(R (R Z5481 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2575,(R (R Z5834 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3320,Z7040,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7328,(R u65 Z126 65)⟩,⟨Z1193,Z4701,Z1193,Z1193⟩,⟨Z2044,(R Z5595 u60 60),Z2044,Z2044⟩,⟨Z2781,Z6204,Z2781,Z2781⟩⟩,⟨⟨Z360,Z3830,Z7688,Z360⟩,⟨Z1408,(R (R Z4857 u72 72) u96 96),Z1408,Z1408⟩,⟨(R Z2238 u108 108),(R (R Z5681 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2968 u60 60),Z6552,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4338 u39 39) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1568 29),(R (R (R Z5289 u39 39) u60 60) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R (R (R Z5765 u39 39) u60 60) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6845,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4560 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u44 Z1826 44),(R Z5503 u60 60),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2613 113),(R Z5861 u60 60),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7093,(R u1 Z5 1)⟩,⟨(R u84 Z1030 84),Z4570,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1831,Z5514,Z1831,Z1831⟩,⟨Z2626,Z5868,Z2626,Z2626⟩⟩,⟨⟨Z141,Z3618,Z7347,Z141⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4707,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2049,(R (R (R Z5600 u39 39) u96 96) u103 103),Z2049,Z2049⟩,⟨Z2786,Z6224,Z2786,Z2786⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3854,Z7709,(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,(R Z4864 u72 72),Z1413,Z1413⟩,⟨(R u44 Z2253 44),(R (R Z5686 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2979,Z6578,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z689 14),Z4354,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u93 Z1593 93),Z5301,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z5777,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6854,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7131,(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),Z4617,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,(R Z5537 u96 96),Z1860,Z1860⟩,⟨(R u84 Z2669 84),Z5992,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3691,Z7383,(R u1 Z201 1)⟩,⟨Z1315,(R (R Z4802 u72 72) u96 96),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z5620,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z6352,Z2835,Z2835⟩⟩,⟨⟨(R Z483 u12 12),Z3883,Z7770,(R Z483 u12 12)⟩,⟨(R u29 Z1474 29),(R Z4885 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2998,Z6664,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5435 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5806,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),Z6901,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z7175,(R u65 Z62 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z4638 u39 39) u60 60) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1936,(R (R Z5560 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6060,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z270,Z3763,Z7540,Z270⟩,⟨Z1354,(R Z4822 u72 72),Z1354,Z1354⟩,⟨Z2180,Z5643,Z2180,Z2180⟩,⟨Z2872,Z6414,Z2872,Z2872⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4019 u39 39) u72 72) u103 103),Z7835,(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),Z5221,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3032,Z6725,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z924 84),Z4496,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1759,(R Z5462 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u128 Z3302 128),Z7001,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7310,(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),Z4666,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨Z2769,Z6136,Z2769,Z2769⟩⟩,⟨⟨(R Z323 u39 39),Z3814,Z7599,(R Z323 u39 39)⟩,⟨Z1382,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1382,Z1382⟩,⟨Z2209,Z5666,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R (R Z4222 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1535 93),(R Z5262 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z5748 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3051,Z6809,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z970 84),(R Z4533 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1814 u103 103),(R (R Z5486 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z5842,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,Z7054,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3393,Z7099,(R u1 Z11 1)⟩,⟨(R u84 Z1039 84),Z4583,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u44 Z1835 44),Z5520,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2651 u20 20),(R Z5872 u60 60),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3639,Z7357,(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1255 29),(R Z4728 u60 60),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,(R (R Z5605 u60 60) u96 96),Z2068,Z2068⟩,⟨Z2796,Z6244,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7735,(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5692,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z2985,Z6588,Z2985,Z2985⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4378 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5308,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2497 49),Z5788,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3182 u64 64),Z6860,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7139,(R u65 Z34 65)⟩,⟨Z1102,(R (R Z4623 u39 39) u103 103),Z1102,Z1102⟩,⟨(R Z1869 u108 108),Z5546,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2673 84),Z6000,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,Z7490,(R u65 Z227 65)⟩,⟨Z1323,(R Z4806 u72 72),Z1323,Z1323⟩,⟨Z2133,(R (R Z5625 u39 39) u103 103),Z2133,Z2133⟩,⟨(R Z2839 u103 103),Z6368,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z499 76),Z3923,Z7774,(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),(R (R Z4898 u60 60) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z5715 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3016,Z6678,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4446,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z5810,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3243 128),Z6915,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z7207,(R u65 Z67 65)⟩,⟨(R u88 Z1134 88),(R (R Z4643 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,(R (R Z5564 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2734,Z6080,Z2734,Z2734⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3771,Z7544,(R (R Z295 u72 72) u78 78)⟩,⟨Z1358,(R (R Z4827 u72 72) u96 96),Z1358,Z1358⟩,⟨(R Z2184 u108 108),Z5648,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z2877 128),Z6428,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4026 u72 72),Z7846,(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),Z5238,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z5734 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3037,Z6743,Z3037,Z3037⟩⟩,⟨⟨Z934,Z4506,Z934,Z934⟩,⟨Z1763,(R Z5470 u60 60),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u128 (R Z3313 u96 96) 128),Z7013,(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,Z7315,(R u1 Z104 1)⟩,⟨(R u88 Z1177 88),(R Z4684 u60 60),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1974,(R Z5585 u60 60),Z1974,Z1974⟩,⟨Z2774,Z6164,Z2774,Z2774⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3820,Z7606,(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R Z4847 u72 72),Z1396,Z1396⟩,⟨Z2231,Z5673,Z2231,Z2231⟩,⟨(R u113 Z2934 113),Z6534,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4242 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1555 29),Z5281,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3083 128),Z6830,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z988,(R Z4538 u96 96),Z988,Z988⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z5846,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7105,(R u65 Z20 65)⟩,⟨(R u29 Z1051 29),Z4599,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1845,(R Z5529 u60 60),Z1845,Z1845⟩,⟨Z2660,Z5958,Z2660,Z2660⟩⟩,⟨⟨(R u76 Z176 76),Z3647,Z7364,(R u76 Z176 76)⟩,⟨(R u93 Z1287 93),(R (R Z4773 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5611,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2810 u39 39),Z6262,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,Z7743,(R u65 Z447 65)⟩,⟨(R u84 Z1448 84),(R Z4875 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2303 45),Z5700,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,Z6608,Z2989,Z2989⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4391 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5418,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3197 128),Z6875,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,Z7146,(R u1 Z38 1)⟩,⟨Z1114,(R (R Z4627 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R Z5551 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6012,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3735,Z7514,Z244⟩,⟨Z1341,(R Z4812 u72 72),Z1341,Z1341⟩,⟨(R u44 Z2150 44),(R (R Z5630 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2846,Z6380,Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R Z3982 u72 72),Z7789,(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z4902 u60 60) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z5720 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3022 u60 60),Z6684,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z883,(R Z4459 u60 60),Z883,Z883⟩,⟨Z1750,Z5449,Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z5815 u60 60),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3263,Z6951,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,Z7249,(R u65 Z71 65)⟩,⟨Z1138,(R (R Z4648 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1956,(R Z5569 u60 60),Z1956,Z1956⟩,⟨Z2748,Z6096,Z2748,Z2748⟩⟩,⟨⟨Z300,Z3794,Z7585,Z300⟩,⟨Z1366,(R Z4831 u72 72),Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R Z5653 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 Z2883 128),Z6440,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4032 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),Z5246,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z5738 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3043,Z6766,Z3043,Z3043⟩⟩,⟨⟨Z955,(R (R (R Z4521 u39 39) u96 96) u103 103),Z955,Z955⟩,⟨(R Z1787 u39 39),Z5477,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,Z7324,(R u65 Z117 65)⟩,⟨(R u88 Z1183 88),Z4692,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2041,(R (R Z5590 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2778,Z6192,Z2778,Z2778⟩⟩,⟨⟨(R Z352 u103 103),Z3826,Z7610,(R Z352 u103 103)⟩,⟨Z1405,(R (R Z4852 u72 72) u96 96),Z1405,Z1405⟩,⟨Z2235,Z5678,Z2235,Z2235⟩,⟨Z2953,Z6546,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4322,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 Z2440 44),(R (R Z5762 u39 39) u103 103),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u128 Z3096 128),Z6840,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4554,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u44 Z1823 44),Z5499,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2604 113),Z5852,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3340,Z7064,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7122,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4606,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R Z5533 u96 96),Z1851,Z1851⟩,⟨(R u84 Z2664 84),Z5976,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3665,Z7371,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1304,(R Z4782 u72 72),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5615,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6276,Z2822,Z2822⟩⟩,⟨⟨(R u14 Z465 14),Z3879,Z7754,(R u14 Z465 14)⟩,⟨(R u76 Z1455 76),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),Z5704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,Z6624,Z2994,Z2994⟩⟩,⟨⟨Z776,Z4414,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,Z6893,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7150,(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R (R Z4632 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,(R Z5556 u60 60),Z1924,Z1924⟩,⟨(R u49 Z2694 49),Z6030,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3758,Z7523,(R u14 Z261 14)⟩,⟨Z1350,(R Z4816 u72 72),Z1350,Z1350⟩,⟨Z2161,(R Z5635 u60 60),Z2161,Z2161⟩,⟨Z2867,Z6392,Z2867,Z2867⟩⟩,⟨⟨Z530,(R (R Z4006 u72 72) u96 96),Z7806,Z530⟩,⟨(R u93 Z1493 93),Z5217,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,Z6714,Z3028,Z3028⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4482 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1754,(R Z5455 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z5819 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3295 128),Z6984,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,Z7278,(R u1 Z90 1)⟩,⟨Z1160,Z4656,Z1160,Z1160⟩,⟨Z1963,Z5573,Z1963,Z1963⟩,⟨Z2757,Z6116,Z2757,Z2757⟩⟩,⟨⟨Z306,Z3800,Z7592,Z306⟩,⟨Z1375,(R Z4837 u72 72),Z1375,Z1375⟩,⟨(R u44 Z2197 44),(R Z5658 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2893,Z6503,Z2893,Z2893⟩⟩,⟨⟨Z551,(R Z4046 u72 72),Z551,Z551⟩,⟨(R u29 Z1509 29),Z5257,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z5743 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3047,Z6795,Z3047,Z3047⟩⟩,⟨⟨(R Z960 u20 20),(R Z4526 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1800,(R (R Z5482 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R (R (R Z5835 u39 39) u60 60) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,Z7043,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7329,(R u65 Z127 65)⟩,⟨Z1194,Z4702,Z1194,Z1194⟩,⟨Z2045,Z5596,Z2045,Z2045⟩,⟨Z2782,Z6212,Z2782,Z2782⟩⟩,⟨⟨Z366,Z3842,Z7689,Z366⟩,⟨Z1409,(R (R Z4858 u72 72) u96 96),Z1409,Z1409⟩,⟨(R Z2239 u108 108),(R (R Z5682 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2970 u60 60),Z6560,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4342,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z5766 u39 39) u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6848,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1025 84),Z4562,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1827 44),(R Z5507 u60 60),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),(R Z5863 u60 60),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3355,Z7085,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7096,(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4574,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u44 Z1832 44),Z5516,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,(R Z5869 u60 60),Z2628,Z2628⟩⟩,⟨⟨Z148,Z3619,Z7353,Z148⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4718,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2050,(R Z5601 u96 96),Z2050,Z2050⟩,⟨Z2787,Z6228,Z2787,Z2787⟩⟩,⟨⟨Z406,Z3855,Z7710,Z406⟩,⟨Z1414,(R (R Z4865 u60 60) u72 72),Z1414,Z1414⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5688,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2982,Z6580,Z2982,Z2982⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4362,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5302,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z5781,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3158,Z6857,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7133,(R u65 Z29 65)⟩,⟨Z1091,Z4618,Z1091,Z1091⟩,⟨(R Z1865 u108 108),(R Z5538 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2670 84),Z5994,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3710,Z7386,(R u1 Z207 1)⟩,⟨Z1317,(R Z4803 u72 72),Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z5621,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z6360,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z488 76),Z3885,Z7771,(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),(R (R Z4886 u60 60) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z5710 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z5807,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3235 u64 64),Z6907,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7180,(R u65 Z64 65)⟩,⟨Z1127,(R (R (R Z4639 u39 39) u60 60) u103 103),Z1127,Z1127⟩,⟨Z1937,(R (R Z5561 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6068,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z3764,Z7541,Z283⟩,⟨Z1355,(R (R Z4823 u60 60) u72 72),Z1355,Z1355⟩,⟨Z2181,(R Z5644 u60 60),Z2181,Z2181⟩,⟨(R u88 Z2873 88),Z6416,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4020 u39 39) u72 72) u103 103),Z7837,(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),Z5230,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3033,Z6726,Z3033,Z3033⟩⟩,⟨⟨Z926,Z4498,Z926,Z926⟩,⟨Z1760,(R Z5463 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 Z3304 128),Z7003,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7311,(R u1 Z101 1)⟩,⟨(R Z1170 u24 24),Z4672,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,Z5580,Z1971,Z1971⟩,⟨Z2770,Z6138,Z2770,Z2770⟩⟩,⟨⟨Z340,Z3816,Z7600,Z340⟩,⟨Z1383,(R Z4842 u72 72),Z1383,Z1383⟩,⟨Z2215,(R Z5669 u60 60),Z2215,Z2215⟩,⟨(R u113 Z2927 113),Z6520,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R (R Z4223 u39 39) u103 103),Z558,Z558⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5267 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2398 45),(R (R Z5750 u60 60) u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3079 128),Z6810,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4534 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,(R (R Z5487 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z5843,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3327,Z7055,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3395,Z7101,(R u1 Z14 1)⟩,⟨Z1042,(R (R Z4590 u39 39) u103 103),Z1042,Z1042⟩,⟨(R u44 Z1836 44),Z5526,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5935,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3641,Z7358,(R (R Z166 u12 12) u20 20)⟩,⟨Z1278,Z4730,Z1278,Z1278⟩,⟨Z2070,(R Z5606 u96 96),Z2070,Z2070⟩,⟨Z2802,Z6252,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7738,(R u65 Z440 65)⟩,⟨(R u76 Z1442 76),(R Z4872 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2297 45),Z5697,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2986,Z6592,Z2986,Z2986⟩⟩,⟨⟨Z724,Z4381,Z724,Z724⟩,⟨(R (R Z1628 u24 24) u64 64),Z5309,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3183,Z6861,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7140,Z35⟩,⟨Z1105,(R (R Z4624 u39 39) u103 103),Z1105,Z1105⟩,⟨(R Z1870 u108 108),Z5547,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2674 84),Z6006,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,Z7492,(R u65 Z232 65)⟩,⟨Z1327,(R Z4809 u72 72),Z1327,Z1327⟩,⟨Z2136,(R (R Z5627 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2840,Z6370,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z500 76),Z3927,Z7783,(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),(R Z4899 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z5716 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,Z6680,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5444,Z1735,Z1735⟩,⟨Z2522,Z5812,Z2522,Z2522⟩,⟨(R u128 Z3244 128),Z6918,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,Z7216,(R u65 Z68 65)⟩,⟨(R u88 Z1135 88),(R (R Z4644 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1946,(R (R Z5565 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2736,Z6082,Z2736,Z2736⟩⟩,⟨⟨(R Z296 u72 72),Z3773,Z7554,(R Z296 u72 72)⟩,⟨Z1359,(R Z4828 u72 72),Z1359,Z1359⟩,⟨(R Z2185 u108 108),Z5649,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2879 88),Z6430,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4027 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R (R Z5735 u60 60) u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z6745,Z3038,Z3038⟩⟩,⟨⟨Z936,Z4510,Z936,Z936⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7014,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨Z113,Z3586,Z7316,Z113⟩,⟨(R u88 Z1180 88),Z4686,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1975,Z5586,Z1975,Z1975⟩,⟨Z2775,Z6172,Z2775,Z2775⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3823,Z7607,(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R (R Z4849 u72 72) u96 96),Z1401,Z1401⟩,⟨Z2232,Z5675,Z2232,Z2232⟩,⟨(R u113 Z2939 113),Z6536,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4246,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1556 29),(R Z5282 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z5757,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3085 128),Z6831,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4542 u60 60) u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u44 Z1820 44),Z5494,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2591 49),(R Z5847 u60 60),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3335,Z7060,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7118,(R u65 Z21 65)⟩,⟨(R u29 Z1057 29),Z4600,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u84 Z2661 84),Z5960,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3649,Z7365,(R u84 Z177 84)⟩,⟨(R u93 Z1292 93),(R Z4775 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5612,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2815,Z6264,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z452 65),Z3876,Z7744,(R u65 Z452 65)⟩,⟨(R u76 Z1449 76),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5701,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2990,Z6610,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4394,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5420 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3198 128),Z6876,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7147,(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R (R Z4628 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),Z5553,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),Z6016,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3739,Z7516,Z247⟩,⟨Z1342,(R Z4813 u72 72),Z1342,Z1342⟩,⟨(R u44 Z2151 44),(R (R Z5631 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2852,Z6382,Z2852,Z2852⟩⟩,⟨⟨Z512,(R Z3989 u72 72),Z7803,Z512⟩,⟨(R u93 Z1490 93),(R Z4903 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z5721 u96 96),Z2329,Z2329⟩,⟨(R Z3023 u60 60),Z6692,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4462,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1751,(R Z5451 u60 60),Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z5816,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3291 128),Z6953,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨Z87,Z3536,Z7257,Z87⟩,⟨Z1140,Z4650,Z1140,Z1140⟩,⟨Z1957,Z5570,Z1957,Z1957⟩,⟨Z2749,Z6104,Z2749,Z2749⟩⟩,⟨⟨Z302,Z3795,Z7588,Z302⟩,⟨Z1368,(R Z4834 u72 72),Z1368,Z1368⟩,⟨Z2189,(R Z5654 u96 96),Z2189,Z2189⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6444,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4040 u60 60) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5247 u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5739 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,Z6770,Z3044,Z3044⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4522 u39 39) u96 96) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5478 u60 60),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),(R (R (R Z5832 u39 39) u60 60) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,Z7031,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7326,(R u65 Z118 65)⟩,⟨(R u88 Z1184 88),Z4694,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2042,Z5593,Z2042,Z2042⟩,⟨Z2779,Z6196,Z2779,Z2779⟩⟩,⟨⟨Z354,Z3827,Z7618,Z354⟩,⟨Z1406,(R (R Z4855 u72 72) u96 96),Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z5679,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2964,Z6548,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4326 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2446 44),(R (R Z5763 u39 39) u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3102 u108 108),Z6842,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4558 u39 39) u103 103),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1824,(R Z5500 u60 60),Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z5855,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3347,Z7066,Z3347,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7126,(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4607,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1854,Z1854⟩,⟨Z2666,Z5980,Z2666,Z2666⟩⟩,⟨⟨Z194,Z3668,Z7372,Z194⟩,⟨Z1307,(R Z4783 u72 72),Z1307,Z1307⟩,⟨(R u45 Z2096 45),Z5616,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2828,Z6280,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z466 14),Z3880,Z7756,(R u14 Z466 14)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2316 109),(R Z5705 u60 60),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,Z6654,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4418,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5799 u60 60),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,Z6895,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7165,(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R (R Z4634 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1927,Z5557,Z1927,Z1927⟩,⟨(R u113 Z2708 113),Z6036,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3759,Z7531,(R u14 Z262 14)⟩,⟨Z1351,(R Z4817 u72 72),Z1351,Z1351⟩,⟨Z2170,Z5637,Z2170,Z2170⟩,⟨(R u128 Z2868 128),Z6396,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z531,(R Z4015 u72 72),Z7809,Z531⟩,⟨(R u93 Z1494 93),Z5218,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3029,Z6720,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4483 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3296 128),Z6992,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7285,(R u1 Z91 1)⟩,⟨Z1161,Z4660,Z1161,Z1161⟩,⟨Z1964,Z5576,Z1964,Z1964⟩,⟨Z2763,Z6118,Z2763,Z2763⟩⟩,⟨⟨Z308,Z3810,Z7593,Z308⟩,⟨Z1378,(R (R Z4838 u72 72) u96 96),Z1378,Z1378⟩,⟨(R u44 Z2198 44),(R (R Z5660 u60 60) u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u49 Z2895 49),Z6504,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4202,Z554,Z554⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5259 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2385 45),(R (R Z5744 u60 60) u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3048,Z6798,Z3048,Z3048⟩⟩,⟨⟨(R u84 Z967 84),(R Z4527 u96 96),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1811,(R (R Z5483 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3323,Z7044,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7330,(R u65 Z128 65)⟩,⟨Z1200,Z4703,Z1200,Z1200⟩,⟨Z2046,Z5597,Z2046,Z2046⟩,⟨Z2783,Z6214,Z2783,Z2783⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3845,Z7697,(R (R Z374 u16 16) u24 24)⟩,⟨Z1410,(R Z4859 u72 72),Z1410,Z1410⟩,⟨(R Z2240 u108 108),(R (R Z5683 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2975,Z6564,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4344,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),(R (R Z5767 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6850,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4564,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1828,Z5508,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z5864,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34362 ok34362)
