import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s39008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513899808129212) (lf 1044936275599491104) (lf 57349)) (node (lf 122058542596238) (lf 11677319203) (lf 122058542596238) (lf 122058542596238)) (node (lf 101717107974313) (lf 7822230230848925761582) (lf 101717107974313) (lf 101717107974313)) (node (lf 14295834777) (lf 140754334629998) (lf 14295834777) (lf 14295834777))) (node (node (lf 1122313) (lf 3375405) (lf 1107999868549251108) (lf 1122313)) (node (lf 31338833174565) (lf 7379382255796850196496) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 8265060184905422045248) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 7231952413996934955016) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1140973575) (lf 3440987) (lf 8560181064089500958776) (lf 1140973575)) (node (lf 130304812884133) (lf 6641602569237720039448) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 137998239006734) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 828740400520101902) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087250813074) (lf 1008895936393117712) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 7822230227550390878248) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 1130512369261789222) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101522781798452) (lf 747680004065984534) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1071965570347876384) (lf 1204363)) (node (lf 1400995) (lf 900827140743299136) (lf 1400995) (lf 1400995)) (node (lf 12953526441) (lf 9298077843139431333934) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 7305577260705321746440) (lf 1827037) (lf 1827037))) (node (node (lf 110510650499207) (lf 3178809) (lf 8781478932684030279718) (lf 110510650499207)) (node (lf 101716705222823) (lf 8264916043329066860560) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197695665) (lf 123158724870216) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 1062963870396416008) (lf 1925315) (lf 1925315))) (node (node (lf 1224988445433233416) (lf 3178857) (lf 1153030369411907652) (lf 1224988445433233416)) (node (lf 11142328850567594819598) (lf 7379508360984463310872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15638077641) (lf 138002669142036) (lf 15638077641) (lf 15638077641)) (node (lf 68726792478765) (lf 936831195797438484) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893319) (lf 900809545872900120) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 8265042157312772997160) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929188018558074372242) (lf 138005085290612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 1107982275423682582) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 1108015258624950304) (lf 4630814725)) (node (lf 125905692565637) (lf 13423370312) (lf 125905692565637) (lf 125905692565637)) (node (lf 2056381) (lf 8265006135112823734324) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 828737101985218568) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3547567) (lf 1153056755678101542) (lf 1138699)) (node (lf 8560081976655523119240) (lf 100065222246416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8559955859918876213260) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845489248256140) (lf 3228021) (lf 140751448621126) (lf 936845489248256140)) (node (lf 8781505959233624260750) (lf 9298023787849274884120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249052438445024641036) (lf 16845766688) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930598572) (lf 936838892378947604) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31338296188951) (lf 774711505823563816) (lf 31338296188951) (lf 31338296188951)) (node (lf 93696104730989123407757334) (lf 7527055302971760164908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416725) (lf 1130533261996294212) (lf 16443416725) (lf 16443416725)) (node (lf 2023669) (lf 747687700647411744) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543626759) (lf 3473693) (lf 1062946280089419812) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 14362632278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 499757) (lf 138550545711156) (lf 499757) (lf 499757)) (node (lf 778327) (lf 8707601867903835865096) (lf 778327) (lf 778327))) (node (node (lf 5167751181) (lf 3490125) (lf 140750777352262) (lf 5167751181)) (node (lf 11068316684945203691532) (lf 9298167898639304491024) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412670172895966150788) (lf 1130534357481406472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 8560036924712169029644) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677893637) (lf 3473789) (lf 1108016364176457838) (lf 1677893637)) (node (lf 864788446778294416) (lf 117657945423896) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8117504253868195217548) (lf 1130494776941264932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370664) (lf 936856484565254164) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10268876937) (lf 13087604776) (lf 10268876937) (lf 10268876937)) (node (lf 1515577) (lf 8265006130714777223212) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 138004682899566) (lf 16577650839) (lf 16577650839)) (node (lf 1153056760913526968) (lf 1071947978161569824) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 548875) (lf 141304224555201) (lf 140749836845088) (lf 548875)) (node (lf 4362346513) (lf 918841538447507508) (lf 4362346513) (lf 4362346513)) (node (lf 106115288719513) (lf 7379517380278345973806) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843353) (lf 5460866824533992112136) (lf 1843353) (lf 1843353))) (node (node (lf 22541666230281) (lf 3506477) (lf 9076861023945032040484) (lf 22541666230281)) (node (lf 57728185999399) (lf 9297843639466133225488) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356228129) (lf 8265096213702441074752) (lf 35738356228129) (lf 35738356228129)) (node (lf 942183) (lf 8707691939896383438856) (lf 942183) (lf 942183))) (node (node (lf 96216999387275) (lf 3318163) (lf 1062963873617641528) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 7822194189957278826520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 1130511268139532302) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 1107963581577822222) (lf 15638241481) (lf 15638241481))) (node (node (lf 1237015) (lf 10939924496) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7379517376979811090472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734800) (lf 1130534359494672422) (lf 123159329734800) (lf 123159329734800)) (node (lf 13724936101521842143284) (lf 891795194289324054) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1597587) (lf 3514795) (lf 127557308317728) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 963877535526600768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516157) (lf 116559910174766) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8781316786604770230280) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499205) (lf 3359035) (lf 936857585284857894) (lf 110510650499205)) (node (lf 128104447402121) (lf 6715398548333900709904) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151792) (lf 116561923440716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 8781695088973470040072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 3342697) (lf 1098992671441977412) (lf 79724190736521)) (node (lf 105015240155303) (lf 9297969744653746339864) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 1130537656821645332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315497005) (lf 747678904554356756) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 954870333587488792) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 8265060171711282511912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 1130512370469748792) (lf 64327135158293) (lf 64327135158293)) (node (lf 65428660084791) (lf 936856484699471894) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13221568645) (lf 3522835) (lf 1108019656671526944) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 1135019267223158860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1466539) (lf 7896107282434980642868) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 1044909887320227848) (lf 761933) (lf 761933))) (node (node (lf 11476787339) (lf 3260741) (lf 1071957878195994680) (lf 11476787339)) (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 1130484879457419272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 96766418747404) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3162487) (lf 1153051260267364422) (lf 1543675923)) (node (lf 106114751783081) (lf 9298059816646293913624) (lf 106114751783081) (lf 106114751783081)) (node (lf 130305886871749) (lf 108859906113568) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 1153012774004375572) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 31337759285257) (lf 864783498371137576) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 140754334285892) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249001657) (lf 114360215437344) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 936849888569131044) (lf 4764917767)) (node (lf 127005338443943) (lf 15033720928) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3457359) (lf 17181573296) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 6420223625954293252120) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839052807) (lf 1130481581190922252) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 8560117989505461846028) (lf 16040927463) (lf 16040927463))) (node (node (lf 3556941829) (lf 116561319460899) (lf 8781713156148537688168) (lf 3556941829)) (node (lf 12148170899) (lf 6641602578033813061672) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1130512369127571492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 8560181044298291658772) (lf 1990771) (lf 1990771))) (node (node (lf 2214764557) (lf 864785697394393132) (lf 2214764557) (lf 2214764557)) (node (lf 35737953558569) (lf 7822338316140471222316) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 1130533264412213352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 107763951239200) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1062957271447273504) (lf 1138821)) (node (lf 53328528744465) (lf 1135006073083625524) (lf 53328528744465) (lf 53328528744465)) (node (lf 12416639129) (lf 100067235512366) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 8707493781512778776584) (lf 761931) (lf 761931))) (node (node (lf 79790579942186610048679940) (lf 3457327) (lf 114361021808678) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 7379454313390888255504) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702560) (lf 9298167925027583557696) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990885) (lf 8707745983091911983112) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3473761) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 1433647) (lf 94568200896536) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 140754333843470) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 114361021612046) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256632912558071889926) (lf 878294296514854936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025331) (lf 9297978760649094119464) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 138001058758712) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 1071939182068498454) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 135253889826848) (lf 1409359877)) (node (lf 99517413531813) (lf 12885426211) (lf 99517413531813) (lf 99517413531813)) (node (lf 516139) (lf 123156980039726) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 6789077433839769534472) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3522875) (lf 140751448358950) (lf 110512261177481)) (node (lf 101716168319113) (lf 7379508356586416799760) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 138552156323916) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1153051256106614792) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 3408241) (lf 1153049061109858372) (lf 114908697059465)) (node (lf 131403519221903) (lf 8264961083723387158552) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 138002669158422) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 891794094777696276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14429642887) (lf 1134990677302861848) (lf 14429642887) (lf 14429642887)) (node (lf 1499191) (lf 9298113868637915480104) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1071957874639224888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 1153030366324899862) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3211543) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 25841275035655) (lf 13691805772) (lf 25841275035655) (lf 25841275035655)) (node (lf 1548349) (lf 7896161325630509187124) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1107960283042938888) (lf 16980386013) (lf 16980386013))) (node (node (lf 1140957195) (lf 3211591) (lf 891820490170613828) (lf 1140957195)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 1130494775062216712) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 1071933684510359564) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3342711) (lf 1099005866386817128) (lf 12013707411)) (node (lf 97318390276241) (lf 8265060162915189489688) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323589) (lf 138004279394336) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960495) (lf 140749300727828) (lf 7449960495) (lf 7449960495))) (node (node (lf 10330428900450345598984) (lf 918826688060915747) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015642742935) (lf 7896017206044386557996) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 1071965571220619334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105589) (lf 1107975676205760544) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 1153022670682914852) (lf 11208302727)) (node (lf 100617059360903) (lf 16912449603) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091053) (lf 116560447045686) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348640) (lf 828759097586679816) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 112711552835717) (lf 3391829) (lf 1108015262517346412) (lf 112711552835717)) (node (lf 130303739125925) (lf 7379454317788934766616) (lf 130303739125925) (lf 130303739125925)) (node (lf 963880284776317062) (lf 138000521592844) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 140751448145932) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 810737552788455440) (lf 9076870070726705397868) (lf 117108257235091)) (node (lf 16308920467) (lf 8264916056523206393896) (lf 16308920467) (lf 16308920467)) (node (lf 7449665551) (lf 1130533259848810532) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 1071971070456479764) (lf 16443662547) (lf 16443662547))) (node (node (lf 1279072875734892564) (lf 954870334929666092) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 35737953542169) (lf 8265096202707324796972) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843415) (lf 140754334580840) (lf 1843415) (lf 1843415)) (node (lf 14020088513050675347516) (lf 129754184122400) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 140750642249760) (lf 1138823)) (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 101716973658265) (lf 105564793733166) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007711) (lf 6051198663690790535176) (lf 1007711) (lf 1007711))) (node (node (lf 79791760605869320014209030) (lf 3424565) (lf 140749300875302) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 92368640737296) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 112163608428616) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3162467) (lf 1153051259327840312) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 9297942723055982067736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027399365) (lf 138000521658388) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 9076861011850404134926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044238822162438) (lf 810737553325326360) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103916265447573) (lf 105564391079976) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 138004279984232) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 936838892513165334) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 1099005860212703264) (lf 2483134469)) (node (lf 125906229469349) (lf 918844288233209928) (lf 125906229469349) (lf 125906229469349)) (node (lf 11585104751533025017898) (lf 8264961099116549947444) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 1153003977105915912) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 9076861025044543668262) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 9297969740255699828752) (lf 128105521225897) (lf 128105521225897)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 6789068428839538032652) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 3539313) (lf 1044949476047650886) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 7527136356769936703512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 140754333909014) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 1098959680723746836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619768341) (lf 10939990040) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424767508503) (lf 9298167911833444024360) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804037) (lf 140754334187576) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 140751448227862) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1153012775078117412) (lf 1006706695)) (node (lf 56628540203047) (lf 14228414548) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389140541) (lf 9298122882434240004148) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232471756) (lf 6789140484234552836104) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 3020038157) (lf 3457353) (lf 140750643134532) (lf 3020038157)) (node (lf 8633859947400709554314) (lf 9298077826646756917264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 1130512367248523272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 7305649320498383061004) (lf 7449944167) (lf 7449944167))) (node (node (lf 945853788350218387) (lf 3375485) (lf 1099008065410072684) (lf 945853788350218387)) (node (lf 864788446912544936) (lf 8265096191712208519192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121509793800333) (lf 138005084799008) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040935598) (lf 8560117993903508357140) (lf 16040935598) (lf 16040935598))) (node (node (lf 101715094462601) (lf 963862690173468712) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 140754334302278) (lf 14967038151) (lf 14967038151)) (node (lf 2105577) (lf 882796790993436704) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 1044949473765949476) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 6420151563962208682000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 138550679928886) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 1044931879700856840) (lf 17248821471) (lf 17248821471))) (node (node (lf 918828891648401546) (lf 3424599) (lf 936856486981173304) (lf 918828891648401546)) (node (lf 103915728511117) (lf 8264898033328603856920) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 138002669076492) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1153052355886694412) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136316053) (lf 900827137522073616) (lf 1153056760375722092) (lf 117110136316053)) (node (lf 64325255864371) (lf 95668786282536) (lf 64325255864371) (lf 64325255864371)) (node (lf 1504262754990112782) (lf 140754334023716) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 2007157) (lf 9076861015148939018260) (lf 2007157) (lf 2007157))) (node (node (lf 12751913102) (lf 11543273516) (lf 12751913102) (lf 12751913102)) (node (lf 11511025036863824265240) (lf 9298167914032467279916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101239497) (lf 1130538762238869612) (lf 15101239497) (lf 15101239497)) (node (lf 141304224719085) (lf 17181311008) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 155653) (lf 9335178535360133824700) (lf 1062950674377408544) (lf 155653)) (node (lf 2214797329) (lf 11678277678) (lf 2214797329) (lf 2214797329)) (node (lf 101717107974297) (lf 8264952088618760306734) (lf 101717107974297) (lf 101717107974297)) (node (lf 1745049) (lf 1130538762775740532) (lf 1745049) (lf 1745049))) (node (node (lf 13745036271623) (lf 3391789) (lf 140751448342564) (lf 13745036271623)) (node (lf 22542605918217) (lf 7526956208386795044880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564855) (lf 9298077853035035983936) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 7305739390291907379208) (lf 843877) (lf 843877))) (node (node (lf 3154255887) (lf 3473755) (lf 8781541992974418231352) (lf 3154255887)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 130303739076749) (lf 130303739076749)) (node (lf 1477237857281687620) (lf 1130494775464869902) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13282128667113555558440) (lf 891790796242812942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230218758660702340) (lf 1008913528579162128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 138002669289510) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101522781667380) (lf 96767089836054) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1098987168514752544) (lf 1335435)) (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 12953526425) (lf 112161863598126) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 936830095480487944) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3211577) (lf 9002839861568947552294) (lf 92919001325703)) (node (lf 97318121824393) (lf 9297933711458680799248) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 138551887888456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 1071971069651173384) (lf 1925283) (lf 1925283))) (node (node (lf 1224996691971784716) (lf 3211625) (lf 1044949475913433156) (lf 1224996691971784716)) (node (lf 97318524510375) (lf 7527082313574408159256) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399305) (lf 1130531059751780372) (lf 14027399305) (lf 14027399305)) (node (lf 8389501029) (lf 8707538824106122330132) (lf 8389501029) (lf 8389501029))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 12282175639) (lf 12282175639)) (node (lf 134702322458773) (lf 9298059825442386935848) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 138005219508342) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 140749300744214) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 140753326932000) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 954875284275494988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564851) (lf 105565196386356) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 882780298318970888) (lf 8389369941) (lf 8389369941))) (node (node (lf 1006739467) (lf 3178821) (lf 882806693846089784) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 7379562399781945344016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 138553498501216) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1153002877862707212) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248256136) (lf 3277173) (lf 8781695123058330501190) (lf 936845489248256136)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (node (lf 12249124504285601153036) (lf 101163324604448) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1067481769849749676) (lf 9002749779680795328532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301641) (lf 878296496611885096) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957927) (lf 7822203208151649861676) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1130534361507938372) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 96768029392928) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 1071953479344177188) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 8265006136212335362102) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1153011673687425032) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 127557308907624) (lf 81000834017446539126980612)) (node (lf 11068532865973856059428) (lf 123154966773776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1630279) (lf 1130537656016338952) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1153012773467504652) (lf 7986798663) (lf 7986798663))) (node (node (lf 3556974613) (lf 3506557) (lf 140753461969006) (lf 3556974613)) (node (lf 1466419) (lf 9298167903037351002136) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 138000521789476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 24696963180) (lf 8560172037099036901396) (lf 24696963180) (lf 24696963180))) (node (node (lf 12416393365) (lf 783720904101576748) (lf 12416393365) (lf 12416393365)) (node (lf 35737953558581) (lf 105564659515436) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 138005085552756) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1107976775717404704) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548883) (lf 17248821441) (lf 891820483057057824) (lf 548883)) (node (lf 6509830161) (lf 954862087988478004) (lf 6509830161) (lf 6509830161)) (node (lf 12953526455) (lf 7822239238048180518958) (lf 12953526455) (lf 12953526455)) (node (lf 1646745) (lf 630578716770140168) (lf 1646745) (lf 1646745))) (node (node (lf 40133852274697) (lf 3522861) (lf 1153051257985663012) (lf 40133852274697)) (node (lf 57727112241161) (lf 83572547584016) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806208975238779568160) (lf 116561118134336) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 8781478916191355863048) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956871) (lf 3375457) (lf 1071971072872398904) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 7895981166252251250712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 1130512367651176462) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241449) (lf 140747018076174) (lf 15638241449) (lf 15638241449))) (node (node (lf 47832447000599) (lf 9664225296) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 7822239234749645635624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329702032) (lf 1130537658029604902) (lf 123159329702032) (lf 123159329702032)) (node (lf 16980549875) (lf 114359275880470) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 129756331606048) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499755) (lf 9298122879135705120814) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 9002677715489687502856) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111941) (lf 3391803) (lf 1153030367398641702) (lf 110512261111941)) (node (lf 101716705222821) (lf 9297942718657935556624) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 117661435084876) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 3195245) (lf 140751448604740) (lf 97316511015053)) (node (lf 97318524477583) (lf 98966247473176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 1130538756333289492) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 96766955618324) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159251) (lf 963877532842246168) (lf 12282159251) (lf 12282159251)) (node (lf 9002839869819446395028) (lf 9298077839840896450600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 138002669436984) (lf 51132995510293) (lf 51132995510293)) (node (lf 65427854778423) (lf 8707745990788493377558) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 140753863868448) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1135019269370642508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2056371) (lf 109963242962996) (lf 2056371) (lf 2056371)) (node (lf 1024093) (lf 1062924286098145288) (lf 1024093) (lf 1024093))) (node (node (lf 13624270987) (lf 3293509) (lf 1098979475960266808) (lf 13624270987)) (node (lf 3154485291) (lf 105562780467216) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 1130485978969063432) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 828739301008474124) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422740499) (lf 3252619) (lf 1153052359779008582) (lf 3422740499)) (node (lf 97318524493969) (lf 109961363914776) (lf 97318524493969) (lf 97318524493969)) (node (lf 112713566560397) (lf 138001997414432) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 828759098391986196) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188937) (lf 900812295390167080) (lf 31338296188937) (lf 31338296188937)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 138002669551686) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023657) (lf 1044925280483049504) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 100616656707719) (lf 15033172035) (lf 100616656707719) (lf 100616656707719)) (node (lf 16980123837) (lf 8265060179407863906358) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818524) (lf 8707610875103090622472) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 95117487743109) (lf 3490127) (lf 1071984266475061352) (lf 95117487743109)) (node (lf 97318390292645) (lf 6641584554839210524696) (lf 97318390292645) (lf 97318390292645)) (node (lf 6912794631) (lf 1130484879725854732) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704687637) (lf 734170311808974864) (lf 9076861061328427384936) (lf 5704687637)) (node (lf 16308936883) (lf 7379472340983537303592) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 114360216150052) (lf 7449698375) (lf 7449698375)) (node (lf 7986913395) (lf 1153030366190682132) (lf 7986913395) (lf 7986913395))) (node (node (lf 4093812749) (lf 900827139401121836) (lf 4093812749) (lf 4093812749)) (node (lf 35737953558553) (lf 8265060173910305767468) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255893) (lf 1130534363923857512) (lf 15101255893) (lf 15101255893)) (node (lf 2056435) (lf 108863462883360) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1071964470836232224) (lf 1204357)) (node (lf 53330676293657) (lf 12080021539) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 7822284274044454305838) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007709) (lf 8707502788712033533960) (lf 1007709) (lf 1007709))) (node (node (lf 79791760533807327459983364) (lf 3506479) (lf 1044931881714122790) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 7822176171160722800656) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047669792) (lf 123158187999296) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876163) (lf 8781532959386884407304) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 3490145) (lf 1153049060304551992) (lf 11745222791)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 137998641659924) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 140749300678670) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777027746147745798) (lf 774708756306296856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 100066832859176) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 138001864065092) (lf 7718232147) (lf 7718232147)) (node (lf 16980549861) (lf 1098960780235374614) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 17181573152) (lf 2483101701)) (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 1007679) (lf 138550143057966) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 936831194992132104) (lf 2056395) (lf 2056395))) (node (node (lf 110512261243017) (lf 3350935) (lf 8707908129171172032550) (lf 110512261243017)) (node (lf 128105521160357) (lf 7527082309176361648144) (lf 128105521160357) (lf 128105521160357)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1153052355618258952) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 3457393) (lf 9076861041537218084932) (lf 114910844559503)) (node (lf 96218744414351) (lf 9297978751853001097240) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 1130531059885998102) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 114359141662740) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429905047) (lf 1134996726496591896) (lf 14429905047) (lf 14429905047)) (node (lf 31339772796967) (lf 116559507521576) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262509879316) (lf 1130534360702631992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 1044949472826425366) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 936839992964333604) (lf 13221666949)) (node (lf 30239321546759) (lf 1008922877850550356) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362575925) (lf 8265096207105371308084) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 140746615422984) (lf 14832804045) (lf 14832804045))) (node (node (lf 42332338626571) (lf 3260743) (lf 114362364067908) (lf 42332338626571)) (node (lf 15772000427) (lf 9298059812248247402512) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 138000521560072) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1098955282677235724) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 3449251) (lf 1108013065641574504) (lf 14161191059)) (node (lf 106114751766673) (lf 9298077831044803428376) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 138004547862560) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935654) (lf 7231952420594004721684) (lf 16040935654) (lf 16040935654))) (node (node (lf 84122774184073) (lf 918841537642201128) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 8264952087519248678956) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1130534361642156102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985273) (lf 140748494503968) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 936856485638996004) (lf 13355786375)) (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 193520556818464) (lf 882802293115224072) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 774698310208405636) (lf 3424597) (lf 140753327489132) (lf 774698310208405636)) (node (lf 103915728511141) (lf 7527028270378879615000) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 1130504670935449612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 8707908114877520871436) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 864780748316999696) (lf 1153052362329145452) (lf 117110136283283)) (node (lf 8929043885775664726162) (lf 9297933724652820332584) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754990112838) (lf 1130534359360454692) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577880275) (lf 1098992668220751892) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734892556) (lf 1135001675037114412) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 31339638497305) (lf 116559775957036) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101255833) (lf 1130534364192292972) (lf 15101255833) (lf 15101255833)) (node (lf 14020088513050675216444) (lf 130853695766560) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 114362497417248) (lf 1204359)) (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 12416622761) (lf 109962840309806) (lf 12416622761) (lf 12416622761)) (node (lf 1007699) (lf 6124985639985762959368) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209028) (lf 3473717) (lf 7231952430489609371686) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 6420241635954756255760) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115557171377) (lf 9298113886230101524552) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 8781541966586139164680) (lf 1892547) (lf 1892547))) (node (node (lf 18143082831885) (lf 3195235) (lf 1153052358839484472) (lf 18143082831885)) (node (lf 11142328850567594852390) (lf 95667712540696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455598217) (lf 1130504671472320532) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1153052356020912142) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 7527172394363048755240) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 138004548419692) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 792724803948953622) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 1108013059601661984) (lf 4630618117)) (node (lf 125905424130181) (lf 954873083104755784) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 738665108095631368) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793297612932) (lf 3473729) (lf 1153051258119880742) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 98965710602256) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 138552693194836) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 7231790286609372577804) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 3424627) (lf 1062963874557165638) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 7822284261949826400280) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 137999715434528) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1107966880112705556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13745439023113) (lf 10201096216) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 123156577386536) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 1130512371275055172) (lf 16443482325) (lf 16443482325)) (node (lf 1112522164304265398) (lf 9076861016248450646038) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 828759099465728036) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 14227767363) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094074925) (lf 117659824472116) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911))) (node (node (lf 5167521805) (lf 3375437) (lf 114362498285638) (lf 5167521805)) (node (lf 1417261) (lf 112159850332176) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 138002669043720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 936838891842076684) (lf 7986815079) (lf 7986815079))) (node (node (lf 1220629) (lf 3391869) (lf 1108015264664830060) (lf 1220629)) (node (lf 797232803100295312) (lf 116558433779736) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130305886822541) (lf 135248185573408) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902830) (lf 8707691946493453205524) (lf 16040902830) (lf 16040902830))) (node (node (lf 10268893321) (lf 1134999476013858856) (lf 10268893321) (lf 10268893321)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 138004280246376) (lf 14967038103) (lf 14967038103)) (node (lf 17248886969) (lf 891803990382395424) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208417415) (lf 3457321) (lf 1062963872275464228) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 6641512492847125954576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 7896107289032050409536) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 1062946278210371592) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891447050372) (lf 3473751) (lf 8560172056890246201400) (lf 918828891447050372)) (node (lf 130304812916909) (lf 9297915701458217795608) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259987013) (lf 1130531059214909452) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 675618011578810382) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 918841536031588368) (lf 1153056760509939822) (lf 117110136283269)) (node (lf 29140480991253) (lf 6715425583125804515368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504262754990080014) (lf 138000521805862) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 68727329415253) (lf 1153051256911921172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14899396750) (lf 13087637548) (lf 14899396750) (lf 14899396750)) (node (lf 11511056563710617518104) (lf 123156845821996) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1843413) (lf 140754334613612) (lf 1843413) (lf 1843413)) (node (lf 9445872513900345131228) (lf 882806686598234144) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 286727) (lf 17249050849) (lf 1071957873766367264) (lf 286727)) (node (lf 4362346521) (lf 13087653934) (lf 4362346521) (lf 4362346521)) (node (lf 12416639157) (lf 9297969756748374245422) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 140754334679156) (lf 1843401) (lf 1843401))) (node (node (lf 22541129293831) (lf 3440941) (lf 8707908128071660404772) (lf 22541129293831)) (node (lf 57727112241189) (lf 7822104113566684741648) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564847) (lf 112163071557696) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 936849886690082824) (lf 942181) (lf 942181))) (node (node (lf 3154239495) (lf 3490139) (lf 1153030368606601272) (lf 3154239495)) (node (lf 6936768500368374268044) (lf 7084324427007554584600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1477237857281671176) (lf 138000521609230) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638257865) (lf 114358739009550) (lf 15638257865) (lf 15638257865))) (node (node (lf 954862087049461892) (lf 1134996725959720976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 1130531060959739942) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 828744798566613014) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1107994367903711264) (lf 1597579)) (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 12416524441) (lf 8265096203806836424750) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 8559955857719852957704) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3277113) (lf 1153022670817132582) (lf 84122371432581)) (node (lf 128104984289447) (lf 94567664025616) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 8265096220299510841420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990851) (lf 140751448113160) (lf 1990851) (lf 1990851))) (node (node (lf 1224996691971784712) (lf 3260777) (lf 1062963874422947908) (lf 1224996691971784712)) (node (lf 97318524510351) (lf 7896017195049270280216) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 1130533258775068692) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501005) (lf 1153003977911222292) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429659287) (lf 918841536568459288) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 109962437656616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 17181925552) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 936849887629606934) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 1108016358136594464) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 1008918477656555596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564843) (lf 7527172400960118521908) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 891787497707929608) (lf 761941) (lf 761941))) (node (node (lf 9597722763) (lf 3195205) (lf 891813893100847160) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 7822284257551779889168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 1130480481410842632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 738667307118886924) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248239752) (lf 3309941) (lf 1153049061244076102) (lf 936845489248239752)) (node (lf 106114751783085) (lf 7822320290746845429784) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 138001057775648) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 1153011674492731412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 18143619751945) (lf 783718705078321192) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 7895990184446622285868) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1130537660042870852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 828752495148040224) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 140749300858916) (lf 4764852231)) (node (lf 100617059377319) (lf 14362894422) (lf 100617059377319) (lf 100617059377319)) (node (lf 1024061) (lf 105565330604086) (lf 1024061) (lf 1024061)) (node (lf 1843423) (lf 792724803009429512) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743115) (lf 3359055) (lf 129756332163180) (lf 95117487743115)) (node (lf 11068532857727317475340) (lf 138548129792016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839069255) (lf 1130538755527983112) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 114361021595660) (lf 7986798631) (lf 7986798631))) (node (node (lf 5704458261) (lf 3539325) (lf 140753864622196) (lf 5704458261)) (node (lf 3691421747) (lf 123155503644696) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1130504672546062372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 24696963176) (lf 8781532965983954173972) (lf 24696963176) (lf 24696963176))) (node (node (lf 12416393353) (lf 878300894926897196) (lf 12416393353) (lf 12416393353)) (node (lf 31339772813353) (lf 7527172396562072010796) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 138005219770486) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 140748628738080) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304157438144) (lf 114362363183136) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 954870335466537012) (lf 6510092321) (lf 6510092321)) (node (lf 101717107875993) (lf 8264961095818015064110) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008923978503880856) (lf 6789032397843495747592) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 40134926016521) (lf 3359023) (lf 1153052357497307172) (lf 40134926016521)) (node (lf 31338833158153) (lf 6641584550441164013584) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 8265105220901695832128) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1153022668803866632) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3408225) (lf 1098992670636671032) (lf 96216999387271)) (node (lf 8707709974640019669132) (lf 8264916047727113371672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 138002669092878) (lf 14027399367) (lf 14027399367)) (node (lf 15638012073) (lf 936838891976294414) (lf 15638012073) (lf 15638012073))) (node (node (lf 47832446984211) (lf 13087408144) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740197) (lf 7896026211044618059816) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 1130538757541249062) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662517) (lf 1044917583901622294) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 3383707) (lf 130855843250208) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1007677) (lf 117659421818926) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1153002877594271752) (lf 2056415) (lf 2056415))) (node (node (lf 92919001391241) (lf 3473723) (lf 1062963872409681958) (lf 92919001391241)) (node (lf 97318121808009) (lf 95667175669776) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 9298167931624653324364) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 8781713103371979554824) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 3285391) (lf 8707908145663846449220) (lf 114908697059469)) (node (lf 131403519221927) (lf 7084369463003828371480) (lf 131403519221927) (lf 131403519221927)) (node (lf 630859) (lf 140754333892628) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 828743699054985236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429642899) (lf 1008895936929988632) (lf 14429642899) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 112161460944936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684411689229664310) (lf 8781532967083465801750) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 140753998102560) (lf 11074117765)) (node (lf 1368103) (lf 13690830883) (lf 1368103) (lf 1368103)) (node (lf 2056363) (lf 7896125296833490157620) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1071931485487104008) (lf 15101305045) (lf 15101305045))) (node (node (lf 909820592747806859) (lf 3342661) (lf 1107986675215024184) (lf 909820592747806859)) (node (lf 90068884478223274941366282) (lf 7527172381168909221904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840344261) (lf 137997836353544) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 114358604791820) (lf 15906676901) (lf 15906676901))) (node (node (lf 10109185075051545919507) (lf 3277175) (lf 1062977069367787624) (lf 10109185075051545919507)) (node (lf 106114751783057) (lf 7822338305145354944536) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 13959651360) (lf 130305886871693) (lf 130305886871693)) (node (lf 909415) (lf 1062946279015677972) (lf 909415) (lf 909415))) (node (node (lf 84626873552489231146975240) (lf 900812289283219496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135802102669463) (lf 7527082324569524437036) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672326) (lf 1130531063107223622) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023609) (lf 1071946878649925664) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 8707691955289546227748) (lf 9597689991)) (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058221) (lf 112162400469046) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348640) (lf 8781397851398063046664) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 112709673787525) (lf 3539279) (lf 140753059053672) (lf 112709673787525)) (node (lf 97318390292621) (lf 6715371531134182948888) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 1130494775330652172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 8707754992490189996044) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 878285499884830736) (lf 1153051262549065832) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 7527046293573482151976) (lf 12282388627) (lf 12282388627)) (node (lf 7449698319) (lf 138002669273124) (lf 7449698319) (lf 7449698319)) (node (lf 7852679219) (lf 1044949472692207636) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279055281669701644) (lf 918828892922937388) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 31339772715033) (lf 9298077842039919706156) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761493) (lf 1130537662458789992) (lf 1761493) (lf 1761493)) (node (lf 2056427) (lf 13960085536) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1098986069003108384) (lf 1335429)) (node (lf 53330676293649) (lf 12080930868) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288703129) (lf 8265006131814288850990) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 5534689829625983565832) (lf 778323) (lf 778323))) (node (node (lf 79791760605864921497911300) (lf 3522863) (lf 1071953479478394918) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 8264898028930557345808) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1441187618913452064) (lf 138551351017536) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1876131) (lf 1153029265873731592) (lf 1876131) (lf 1876131))) (node (node (lf 783705509597364358) (lf 3514795) (lf 8781713129760258621496) (lf 783705509597364358)) (node (lf 34637770711055) (lf 7895990173451506008088) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512009) (lf 1130493676355878932) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1062963870799069198) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 878296495538143256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322573477) (lf 7379562412976084877352) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 138001998282822) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1107967979624333334) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 1062977062656868384) (lf 4630585349)) (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 417835) (lf 7084369478396991160372) (lf 417835) (lf 417835)) (node (lf 1126021967398977738) (lf 8707538817509052563464) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 1153049059096592422) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 7822230214356251344912) (lf 128104447385737) (lf 128104447385737)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 8707502790911056789516) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316510998665) (lf 3482023) (lf 1153051260133146692) (lf 97316510998665)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 1130534358420930582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1044916484389994516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026202252887867526) (lf 1135014318682636312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 8265105207707556298792) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 1130537659237564472) (lf 14295916741) (lf 14295916741)) (node (lf 16577781975) (lf 1062963871335940118) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 8560036937906308562980) (lf 13221798021)) (node (lf 56628540153895) (lf 1135023665269669972) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362575917) (lf 116560312827956) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 6125057697579801018376) (lf 16980353237) (lf 16980353237))) (node (node (lf 3020005387) (lf 3293511) (lf 1044942877501489220) (lf 3020005387)) (node (lf 11745452171) (lf 109960827043856) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 1130504670667014152) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 1107962482066194444) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3187075) (lf 140753059315816) (lf 12013723795)) (node (lf 106114751733905) (lf 112160387203096) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323533) (lf 130850138996768) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 7305739396888977145876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462613) (lf 954855490918711336) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 1130537660177088582) (lf 14430134471) (lf 14430134471)) (node (lf 2007273) (lf 96768163627040) (lf 2007273) (lf 2007273)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 936857585150640164) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 6198790635077291409424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592311) (lf 9298167919530025418806) (lf 4362592311) (lf 4362592311)) (node (lf 193520556802080) (lf 891809492369981448) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 918813498284261508) (lf 3539285) (lf 140753461706862) (lf 918813498284261508)) (node (lf 97318390243469) (lf 7822176175558769311768) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 1130511268005314572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 9076861010750892507148) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 878307490117713936) (lf 9076897092324469669996) (lf 99516071190661)) (node (lf 1482805) (lf 6715398561528040243240) (lf 1482805) (lf 1482805)) (node (lf 1504253957554880526) (lf 1130537657895387172) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16309182643) (lf 140751448211476) (lf 16309182643) (lf 16309182643))) (node (node (lf 1279072875734794252) (lf 1135014320024813612) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 35737953443865) (lf 8265105209906579554348) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761481) (lf 1130537662727225452) (lf 1761481) (lf 1761481)) (node (lf 14020088513050138345532) (lf 134152230699040) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1044943972181000224) (lf 1335431)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 12416622745) (lf 7822338317239982850094) (lf 12416622745) (lf 12416622745)) (node (lf 1007691) (lf 6789068426640514777096) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432583) (lf 3522869) (lf 8560118003799113007142) (lf 84122371432583)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 116561655005256) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1153030365385375752) (lf 1892515) (lf 1892515))) (node (node (lf 18143082831881) (lf 3309923) (lf 936857587298123844) (lf 18143082831881)) (node (lf 11142328842320922066958) (lf 6715425574329711493144) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638012101) (lf 1130511268542185492) (lf 15638012101) (lf 15638012101)) (node (lf 8389501035) (lf 675621310113693716) (lf 8389501035) (lf 8389501035))) (node (node (lf 100615582834835) (lf 864780748853870616) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 7822320299542938452008) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 130853695873134) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 828759098526203926) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 140753058463776) (lf 2483200005)) (node (lf 99517413499013) (lf 1135017068199903304) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548467) (lf 7822284277342989189172) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 747672307484590088) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 1153052357631524902) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 7379517363785671557136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663171) (lf 9298167937122211463254) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7305577262904345001996) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 3178869) (lf 1071971073811923014) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 7896071238244798824472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 137999849668640) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 140747420729364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301653) (lf 13087473688) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 138549740404776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416773) (lf 138002669535300) (lf 16443416773) (lf 16443416773)) (node (lf 17249001717) (lf 1153051257046138902) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 114361021792292) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 14228676692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 499765) (lf 9298167918430513791028) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 936838891573641224) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3391821) (lf 1044943977013116998) (lf 42334217707533)) (node (lf 24741897609229) (lf 116557896908816) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 1130531058946473992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 8707601870102859120652) (lf 7047274567) (lf 7047274567))) (node (node (lf 3556941843) (lf 3416479) (lf 140753327751276) (lf 3556941843)) (node (lf 864788446912544912) (lf 8265105198911463276568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629901) (lf 138005219033120) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877742) (lf 8781478922788425629716) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416393367) (lf 1135014319756378152) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 7527136367765052981292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 138004548681836) (lf 16577650887) (lf 16577650887)) (node (lf 2105529) (lf 114360349671456) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 1071971071530221604) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 6715299469142098378768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1071953477465128968) (lf 17248821469) (lf 17248821469))) (node (node (lf 918828891648401540) (lf 3359067) (lf 8781532985775163473976) (lf 918828891648401540)) (node (lf 130304007577741) (lf 92369177608216) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 140754333827084) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 747675606019473422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810731505810817156) (lf 954852740864573456) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 7084360464600666636328) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 1130504672680280102) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 1153052356423565332) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14899724438) (lf 900827139535339566) (lf 14899724438) (lf 14899724438)) (node (lf 11511056563710483300376) (lf 138550008840236) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101239449) (lf 1130537662861443182) (lf 15101239449) (lf 15101239449)) (node (lf 9445872513900345131196) (lf 891813885987192864) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 548871) (lf 17249050817) (lf 1107986671322202144) (lf 548871)) (node (lf 6509830169) (lf 900818892459933748) (lf 6509830169) (lf 6509830169)) (node (lf 106115288719529) (lf 98967723868206) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101141145) (lf 140754334695542) (lf 15101141145) (lf 15101141145))) (node (node (lf 40133315338247) (lf 3457325) (lf 1153049058962374692) (lf 40133315338247)) (node (lf 31338833174537) (lf 8264825971336519286800) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 8560117987306438590472) (lf 827459) (lf 827459))) (node (node (lf 9731956875) (lf 3539291) (lf 1044949475108126776) (lf 9731956875)) (node (lf 8707709976289488486564) (lf 7527046284777389129752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 1130504671069667342) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257833) (lf 1071934784021987342) (lf 15638257833) (lf 15638257833))) (node (node (lf 954862087250813060) (lf 1135014318145765392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93089501971846011145191444) (lf 7084369471799921393704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912656949392) (lf 1130533259983028262) (lf 114912656949392) (lf 114912656949392)) (node (lf 112434676543674628493180980) (lf 882787994900365334) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1335443) (lf 3482023) (lf 140750776483872) (lf 1335443)) (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084382990303170461848) (lf 9298113871936450363438) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056413) (lf 8707529810309797806088) (lf 2056413) (lf 2056413))) (node (node (lf 92918464454789) (lf 3326265) (lf 1153029267886997542) (lf 92918464454789)) (node (lf 101716168335497) (lf 6641611572038928285712) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 9298113888429124780108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819))) (node (node (lf 1224996691971768328) (lf 3309929) (lf 1071971073677705284) (lf 1224996691971768328)) (node (lf 131403519221931) (lf 8264952076524132401176) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638012041) (lf 1130534358286712852) (lf 15638012041) (lf 15638012041)) (node (lf 8389500973) (lf 738671705165398036) (lf 8389500973) (lf 8389500973))) (node (node (lf 100615582834823) (lf 954852741401444376) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 7822338313941447966760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 1130511270958104632) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 8781478923887937257494) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 140753461166112) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 1008918479804039244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2056383) (lf 7822320306140008218676) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 114358336356360) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624254603) (lf 3227973) (lf 1044936280431722552) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 8265006115321614434320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 1130481580922486792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 747674506507845644) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3342709) (lf 9076861042636729712710) (lf 1204243)) (node (lf 97318524526737) (lf 8265042148516679974936) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082829) (lf 138001863180320) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 9002758786880050085908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31338296188949) (lf 810740302842593320) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015777091751) (lf 8264925065921484406828) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 891802890870751264) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 7305739405685070168100) (lf 2617434119)) (node (lf 96218610196615) (lf 15033172003) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559221) (lf 7896107283534492270646) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 6789149491433807593480) (lf 1827031) (lf 1827031))) (node (node (lf 112709673787531) (lf 3408207) (lf 130855843790958) (lf 112709673787531)) (node (lf 11068532865973856059404) (lf 6346436649659320827928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6912925767) (lf 140754333794312) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 140749300662284) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801155093) (lf 3383707) (lf 140753998839926) (lf 46732801155093)) (node (lf 12282405043) (lf 138548666662936) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696946792) (lf 936857584076898324) (lf 24696946792) (lf 24696946792))) (node (node (lf 828746454143238280) (lf 819749701120606252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 109962706092076) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 17181925584) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007731) (lf 101166881374240) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1044942872669356064) (lf 1106053)) (node (lf 35736342700049) (lf 1008913530995081268) (lf 35736342700049) (lf 35736342700049)) (node (lf 12416639145) (lf 9297978763947629002798) (lf 12416639145) (lf 12416639145)) (node (lf 778333) (lf 8559919828922833928200) (lf 778333) (lf 778333))) (node (node (lf 40134926082057) (lf 3408175) (lf 828759099599945766) (lf 40134926082057)) (node (lf 57728185999397) (lf 6715371526736136437776) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568160) (lf 117660629778496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 936856483759947784) (lf 1925349) (lf 1925349))) (node (node (lf 11745239183) (lf 3440993) (lf 140751448506424) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 9297933715856727310360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 1130531059349127182) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 936839991487938574) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47832446984199) (lf 756694357796782104) (lf 47832446984199) (lf 47832446984199)) (node (lf 101716973740181) (lf 8264961092519480180776) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 140754334040102) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1062931982679539734) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3178761) (lf 134154378182688) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1135012670153392192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516147) (lf 9298167915131978907694) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 675614713043927048) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3506491) (lf 1071971071664439334) (lf 110511187435657)) (node (lf 128104984289445) (lf 7084360451406527102992) (lf 128104984289445) (lf 128104984289445)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 9076861008551869251592) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015049) (lf 3375473) (lf 8781695121958818873412) (lf 97316511015049)) (node (lf 105015240155279) (lf 7379517368183718068248) (lf 105015240155279) (lf 105015240155279)) (node (lf 876619) (lf 138000521674774) (lf 876619) (lf 876619)) (node (lf 110016824868412175078228012) (lf 882786895388737556) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159239) (lf 1008913529116033048) (lf 12282159239) (lf 12282159239)) (node (lf 9002857885867424645268) (lf 8265096200508301541416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 1130533261190987832) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798700558169410289718) (lf 936857584211116054) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 792724804888477732) (lf 13221601413)) (node (lf 30239724216359) (lf 13691543628) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126004373065187498) (lf 112162266251316) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305037) (lf 1098953083653980168) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3162439) (lf 140749837828152) (lf 1155085)) (node (lf 11745468587) (lf 7822320286348798918672) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 1044912086343483404) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3309943) (lf 1071984268622545000) (lf 10134659219)) (node (lf 106114751766697) (lf 7896125281440327368728) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301381) (lf 16846028832) (lf 121510062301381) (lf 121510062301381)) (node (lf 909359) (lf 1071953478270435348) (lf 909359) (lf 909359))) (node (node (lf 10330428900450345598996) (lf 900827139132686376) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 100617327796375) (lf 7822230229749414133804) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996332616565440534) (lf 1130533262130511942) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248985321) (lf 1098968476816801824) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 8781478931584518651940) (lf 10134560903)) (node (lf 127004935774343) (lf 16912769148) (lf 127004935774343) (lf 127004935774343)) (node (lf 16980091061) (lf 8265096208204882935862) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348640) (lf 1153012773199069192) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 112711552868493) (lf 3375445) (lf 1071986465498316908) (lf 112711552868493)) (node (lf 130304007577771) (lf 7084306412609045069848) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575462789314) (lf 96766419492876) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1062963870664851468) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 756694357259911184) (lf 1153052362060709992) (lf 99516071190675)) (node (lf 16308953267) (lf 7822194198753371848744) (lf 16308953267) (lf 16308953267)) (node (lf 7449862215) (lf 1130531060825522212) (lf 7449862215) (lf 7449862215)) (node (lf 111830139851395719213236274) (lf 1062963871201722388) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1279072873855746060) (lf 918841537910636588) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 35737953542185) (lf 112161729380396) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101255881) (lf 1130538761970434152) (lf 15101255881) (lf 15101255881)) (node (lf 2072701) (lf 127555160834080) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1107993268392067104) (lf 1597573)) (node (lf 303139) (lf 13087703092) (lf 303139) (lf 303139)) (node (lf 12953526453) (lf 9298023799943902789678) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 666607513789169672) (lf 778315) (lf 778315))) (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 1107982276497424422) (lf 79791760605869319544422404)) (node (lf 10920940896786378424328) (lf 9297915697060171284496) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 106115691389105) (lf 9298077857433082495048) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 936857583271591944) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3539297) (lf 9076861034940148318264) (lf 1187857)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 1130494775867523092) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1153049057485979662) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044238889312262) (lf 783715955561054232) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447589) (lf 8265006128515753967656) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 16846028976) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 140747554947094) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1071984262045827104) (lf 1409392645)) (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007659) (lf 7822239241346715402292) (lf 1007659) (lf 1007659)) (node (lf 1810525) (lf 8781325793804024987656) (lf 1810525) (lf 1810525))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 8781713119864653971494) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 8264952072126085890064) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 666609712812425228) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3506545) (lf 1153052359644790852) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 7379562404179991855128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1130538756467507222) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1062930883167911956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 10200834072) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 117659019165736) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 1130538758749208632) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 1071971070590697494) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 3408153) (lf 8707610890496253411364) (lf 1105927)) (node (lf 30239724199943) (lf 1135023667417153620) (lf 30239724199943) (lf 30239724199943)) (node (lf 532541) (lf 8265105214304626065460) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 792723703497785352) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140957189) (lf 3342663) (lf 1071964475265761348) (lf 1140957189)) (node (lf 15772016811) (lf 8265060158517142978576) (lf 15772016811) (lf 15772016811)) (node (lf 125907840311429) (lf 1130511267736879112) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 140746883858444) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3219847) (lf 1071986467645800556) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 7896161310237346398232) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306960629957) (lf 138004682096672) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 936849887495389204) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893333) (lf 954870334661230632) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 98967589650476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1130538759688732742) (lf 14430134423) (lf 14430134423)) (node (lf 2007225) (lf 828753594659684384) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 6346364587667236257808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592303) (lf 123157516910646) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 114361021562888) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7305793459875714990136) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 7895963151853741735960) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 1130512367516958732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1153051256375050252) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235077) (lf 900809545336029200) (lf 1153055660864077932) (lf 117108257235077)) (node (lf 31339638579237) (lf 8264925063722461151272) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262753647902734) (lf 1130538757407031332) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 9224480056519836713138) (lf 9003056024455457079316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819030159) (lf 11544059948) (lf 12819030159) (lf 12819030159)) (node (lf 11511056563710617616424) (lf 117659287601196) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1761433) (lf 1108015258960576620) (lf 1761433) (lf 1761433)) (node (lf 114852565098911132447113276) (lf 135251742343200) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1062958370958917664) (lf 1597575)) (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 106115288604825) (lf 8265060175009817395246) (lf 106115288604825) (lf 106115288604825)) (node (lf 12765696389844770111562) (lf 7231790284410349322248) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 92918464454791) (lf 3359031) (lf 8707691956389057855526) (lf 92918464454791)) (node (lf 128104447402149) (lf 7527046280379342618640) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728433) (lf 117661166649416) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 1044949471886901256) (lf 1990891) (lf 1990891))) (node (node (lf 18143082815497) (lf 3342691) (lf 8781541999571487998020) (lf 18143082815497)) (node (lf 11142328850567594852366) (lf 7084360455804573614104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13490495625) (lf 1130512368053829652) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 6789077440436839301140) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118207768879251) (lf 878307490654584856) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 7896107275837910876200) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 138004682637422) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 1044931880640380950) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 1071986461069115424) (lf 4630683653)) (node (lf 125906229502117) (lf 1135017070347386952) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548459) (lf 7896071253637961613364) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 96766150311944) (lf 794717) (lf 794717))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 1153055656166457382) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 8264961079325340647440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 936830095748923404) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 3195253) (lf 1098992671576195142) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 8265006119719660945432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601153092) (lf 11812167712) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930598604) (lf 7305649324896429572116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143619768329) (lf 774711497837576227) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104703966975552176150) (lf 6641611587432091074604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295802005) (lf 1130531062973005892) (lf 14295802005) (lf 14295802005)) (node (lf 16577896681) (lf 1153052356557783062) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 1044931881579905060) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 1008923977362178134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389107765) (lf 123157382692916) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719))) (node (node (lf 3020005381) (lf 3457357) (lf 1071965574777389126) (lf 3020005381)) (node (lf 59926403915789) (lf 117657408552976) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 1130533257969762312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 6789149493632830849036) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704425491) (lf 3441021) (lf 1099009164921700462) (lf 5704425491)) (node (lf 864788446912512144) (lf 9298122867041077215256) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8707854109071898132676) (lf 17181925408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 7305793440084505690132) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094446217) (lf 11275624488) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 7896071249239915102252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 130855843356782) (lf 14430036119) (lf 14430036119)) (node (lf 1908921) (lf 1044926379994693664) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 1098992669294493732) (lf 13356032135)) (node (lf 1384489) (lf 7084234350616960499728) (lf 1384489) (lf 1384489)) (node (lf 1581247) (lf 7896125303430559924288) (lf 1581247) (lf 1581247)) (node (lf 17248821457) (lf 140749300629512) (lf 17248821457) (lf 17248821457))) (node (node (lf 1171471) (lf 3391835) (lf 936857586492817464) (lf 1171471)) (node (lf 103915460010125) (lf 6420241640352802766872) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 1130484879860072462) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 96766552965134) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 954870333050617872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638464533) (lf 7379508369780556333096) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 1130511269750145062) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 1153055654958497812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14899724430) (lf 954870335063883822) (lf 14899724430) (lf 14899724430)) (node (lf 106115288719541) (lf 7084360467899201519662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1745097) (lf 1130538762373087342) (lf 1745097) (lf 1745097)) (node (lf 9445872513900345000124) (lf 114361557778464) (lf 9445872513900345000124) (lf 9445872513900345000124)))))))
set_option maxRecDepth 524288 in
private def p39008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc443ab528d803a1aa2945c4b909ba004429a5289896601ac27647878d7a08bc3c3928790d6250e4968942a50b0d9c227528383b63c0a940c21f0dea1aa293fc75b105d49f60ab85d70b4149ee04a886990d249e64ab8830a4ef1d6c4905275859e0cda939cdb506fe34a2938c95f11e7254c47951978fca465a937c4b90a3e012426f526d8d521fac3b98634a4d700344338955101d49a623b848ca4cf2434337526588b21fc2931c4b1098949864aa88cea4bf3f0c7f782851fa949761db8b88a4b7085c11547f18fca1fc2772c11f1dc93c7e0e281bf03963c7a3b8c7eb0ee218d292cc37f0d6600f4116525787f221c44aa88a0a4ab1e8c3ff5253829e05fa928c1fd249f12143ac45418a5a18ec2a040fd8cce080207cc0f9002203f28d1c483234548f623b923ca49b118c39687f4a49719c4248923b9226245445e5221859e0d1419e51cf8c7219aa7edc7e90caa1e544014f818c8e1c948cb48018c4207fa256c20304122cfa0c3c657100106060c08013030d12ae10e80470da20e741588248817f12b421d84aa817b02fc00780bc9e0701bc05e48a580a6136a40ac00d102720544094859818e151c07b408780fa021a40cc345239d0fee4a98858810f12ec2f386f709ed021636284d8800f1b1c14f870e800b016c02e805f00b2045c0438083010a047c00388a51e063e247f58fdb00ae0cac10f83fb0dae001440c82749df71acc115481983462bf2002c05724924074002800105320a847e388191ff90fee02b9249203a087c00280011dfa09e413e8ffd05320f4c7e390250d661b6c1fd48a5823e016c02e805900ae12ec4528efb1f023e0c19586fb09ee47fc333848303f93bf610f924a924b12ec91048a58976047c02e805900ae229491d8fed1fba249437d924d23fd24964928efd06623f82492c32d06563c1a452c007023e02140418087022e017402c8057000a000491d8fed1e0a3f74195821f0df649248ff827920520f2414c86d91ffe3f2440cc6b307f71c0c4918925102a206443488a504560fec16d848706b949360d984f6a4970a841e4827aa493087c37782a504f1491e3d786850e0549161b7844ea487194c2b2524186ce0f5a91fc053030548f622c8490914748ac451523992aa248291ac2db06b9482e0a781b4a03f24b44524007823e016c02e805900ae0ec400392391df63e047c1832b23fd001e1d8811f010a021c02e805f00b2015c002800120363c0c7f58fdb0656087c13e82750d1a1a5c36b86f50dde0a64810901d1f8e1acc00387032416248c40a886904560b6c16f9235203d48ee02b9226a47348e402e811f00ae3f74913c4bb244d48e61d8811f00b2015c8ff92391fda0cac78252398df6015c286921aa46f12e410e8055005516562ca8634a46b15443a152338aa2161a918d2310e05207640e8944a46348ac491522f8da6015426e522d9212232a915c95710d148a61f18aeaa44f177c28684f0a44b143c911c6ed243548862ef850d09e921be0a8844e800f1b6435880050002001c38180dd125208ac410c82110dd2136410884ca43f0334015432986520c8c227521d897613c290dc4bb09e5486637986fb0671483625d920ca42f08cc01552158c9618fc5fc52138666113a908c6cd0e85483e3898752a41b1bec279520ba01647fc7ec5209843e09f20bbc2cf06860cf20b8c17102ee00aa903c4bb09ed48168fa8670a40712ec900c6fb09ed47fe10f86fb04f9252e2ca85c4907b252c41e40078db2001a8fec42108462bf2472c96711c923260b688c9109724b4425489d8c9e1582415c82b113947ee3f48800a3f3255c46251f78df609ea47bc96711ed23a642e890c904f209c474488392ba220a8fad1931219209641288f8a3e7232c484886ca3e3195c2b351ef88d247128f6c89912a6217a8c3c68b230e230a003c00700021ac426291eb8e0647a646289571245479e8eb91e58e261d028f1c3492399478644c895312bd477e3788752a3bb0b3c19c51db859e1cec11a8306a3b31a6434f8752a3af1a343478752a3ab218c4b151d3819e1c6c8e251d1a35e1c9c4b087631267209c49951af88c246ba8e7c4690945473620f84a2a39710548c551c988920d028e3c2210446113a8e2c2cf0615470e3f484710e7a200a8d2c7e5234947061428fd090fb22dc42ec95d10b92116416848c905320a44224811902221f416651bf846211b418251bd822607fa8ddc15703f9225e4ae8896a37312f425f8634a36f16442d951b581e208f41865195a32a1d9a8d9c07d09e546c639382e6a35f192c39387f4a35b0d9c8d5c2cf08da113a4adc64b03e120b68c988b690471f9423187270ec624bc498882d104623944ad87f50c1e463a8d4c30b04620d7a8d3c20504122a028d2c64b0fe5468e0d181fca3430ae41af519f8d9e137a8cec8670eb7255443847598eb21a5c3ad48bf905622fa44ac82b1129246640889190d15224649a8890911b259c446519b829e00aa8ccc2370585465e3b187f5232b24c48c9c95d12b5464621e83d6a31f18442bc518d8826462e23384a2a31311b4183518792aa24628c2c4772307115c24880d9117a07cc431c82910c5460606c81f31083048c24ac85d12ba2102249c65f0ce110a624a8429092545fe31f8457041a07c233ac74f0ec919ce33a860f0ce545f61f584750925) (ReplayFast.packedGroup 6 0x25c0168003006a00c497f90731e8249e413e908125f64c5c9a6427d9cba070c10f805f0966417437c884f269a248c4ab88c5263609f4998c32b065a4cc298dc11720ba397483c801926324c6c17c484f87624d344908955109e06429a6c4b920f21b74965875d0d564d3483d539d9cba3e6483c805f096620e445988d712524bec84092cb0d5e4e6e3e0907ea48f24a44a89246a73320e442a9306a71f087c9c74d6d800235b404b44f78dee12ec27b520180ae01749009052a72f42043e39082a72b01f42785393a0f201fc97b9053263a41fa9c8c05d2722087c82944f780fe13da47cc8f912a624029c8c05d00b6414c7cc938f879247da9c6c079240d4e2e83f87d121054e2635792caa6733d040189339012d4cfe36d9300a4f341e427f84b30b4616fc99f9073006a131c93c8096a6ef077c9bb538789f2486a289c07d0a2546ce8d98f98a70b12ec03e85e709e94b7603392dca6c30a1c02e86e526c113ce25d807f09e54e0e374870ea7030aec387537f83920e0c9bd492b92ae24aa9bec6bb0b5a1e129bdc28724af0edc92b8098a6f307849bbc04501751476362851ca6eb21e43c288b3128d4d0e03593428a3b16fc28e48a992ce22a421c5373a67e49bc839536d83864db297ec5cb07724bf29b8c47f03f14dbe2d68b80a6db0a1c04b927f26d70ed4997536983c2011405b53679e8205240c8536589761bb428b84f2a6c7087c8fb536181321dac3d7933d10f14d7e0e980baa6bb3d04834907f07560e0c590535b9e8206e47e453598972137a9abcf4126ab071c7e45343a65e02641d8934321014d4e23d83d5087a128a9a8c955109d4d3e1da8260a69b156c27053458972013c9a2494f8d0e1a1434185cb25f60ee446a894f0f5d4cfe2df85c1267e41ca1ccc325089d0e3e1cc838f089d026610c8098a30f1c448c3534b82920652289c6ed0976144c9735349865649229a3c31102294c8625983bb25f64cbc99088d4a68b156c26e45598ab2152c31a53438bc206d29a0c32505de032416c533f8d7641fa99ec8b312a1246e4ab891b0d15253e484894e9197087c13d481d903a232a4a4c95512914cee7a09339838a3f22949c0c50256045204dc21900ba0266372929280030264000809aa66f12c401a84c6a66b1c4c3ab520b83aa482a28ec4b90a394cce16b844ea4f349e4462532d84321b941dd8260a0f34cb483c5331a0fa15c4786451d80a61472997c2190dce0982996c7d92105147628e84dea653072c7e450a9865a09e217cc11705f23f2485484f926523974038905320ba4cac8348289261241fc038905300de3e64007801b076a070498e92e11e8221c40f085bf12aa060c450837507f14ca608e84ff1e1a01e483a50a985f2045c02b93291cba01cc038806d20a642a4786932d04fe0a2483481e50a3e02f2996d2b312aa2484381532b83ca0adc05e53299f9241ec08e8f0d20ba1d7c83e932786621d62959c21925654c964938702a63b0ed41c1925725c14bde007801f0d9e4ad62de84de85f3015c83992b51cba00d42808fc9023a3c3403b807900ea414c85490751f320a2c98e81bf25ed0bb617c82ed089d4c8e8fc88d0a5b708640e083b50512064496d8260a643242443b52b580ae41cc039907500e242a4829806d1e1a4ad4144931fa62a41a295ac219256a4c7627d8702a6370bf407b85370ab641cc01a84c4a633003c00c86ad20f61ac417e90730ab603da3aec6ad0e05176e37887bb0d3e1d722ebc5db0bae18d298bd26112414c563ee90829adb3f2408b80311e82053c01a907309724bfc0168d6d023a417478680c50056088c1109311262707dc227531185f24b12987c07f24194bf697d92fd03294c36834930b83823f22984c6cf0b7a49ba8cfc4b9233d4c1e02d81950006025a982c1bf1f914c0e1dd92e0a60313e428487030d6241ca97fc033005e3b6a97ed2d911a54bee37185cb09d94be6965805f25ef249c97ac09725e7242441b52f183b64bbe03780ba87bb1bdc03984f487b70f6c22183dca5db01840c952eb80c2030c0065259842e4962970c21925c14ba61888758a5cf177c27a52e584320a1c12f927f012d4b8e3538699065601dc13c52e18dbe019c13052df897613ba96ec219029206f41da8261032a4b6e43a92d9925a214a96bc07909e50ebe11b817b07570ebc21e83aaa3ef01fc8fb52d58bba13ba5eac45908a611545ea52d3a5a64b547e5828d20014b5614882931f894b4e7248e41051e38ea968ce171c9e0e1471d52cf843a01341214b2d87e60f941f78b2c8e93053c0be47458e921a3c3a252cd92c2221e49a88869117230444552cb8dba1c0a964c2cb063d4b1e369824aa58b031407952c388764b0633281fea57f037477752bd8906121413e52bb89020f5295cc68d0d1e1d5295bd10722161d7c88452b592422554959c8710206097a854c6dd0dbe42a2115c21700720b7c11552b1829e060a957c0c502294ab606280f6a557439487392a98ebe438a94cc34f08d211fc94c51bba37618d294dc62125354a9e33381b4a54b087c951c6f904f9488623e9220a543045416880c506194a7e1a78421017d4a7608a81f8916310e446088b0a53704540ff52998842128a256c20b09594a5e06280f48b2f165c3bb493f92ae24fa94ac22105a200aa949c3b704c14a4623e84a2a51f)) (q (ReplayFast.packedGroup 6 0x41cc358894d20a60a2472e92cb007e12cc491892112ae255446288cf098a131c27685ab0b4e198429688f98c3e23e42e84e5d851202644a8d2770e05253600182f91f32076c0379075106e41744a688f191e23c324a6c00300de04bc1958929816a004408a48f1843e4cc42b882790dea41f241bc4df000513be00193090a3e4d7217cd0691e8241d4001814911e2420417c905300e213bc41b905c85f341e414482f8906f41d437c883691e312cc97e4837843e4e82277d07500063d04834827f05f2414c26fc2a320b90be683c9321263a4e6c840427d8772172c6334003a0f239740018293263d09ee10f827b04f20f0c19440039cba41e413e84f90a0213fc83990750972000c02b805d00b6414c7cc86fb25cd000e72e907904fa140483984b909fe41d427c905d00060be42df805309be1a5434686cb0d9e41ec83f84ef0b8e17742ef90811f321b6c41b876b0f5e2534496887525c2414c3af82a100fe42a483e42f99cba41e413e850120e613fc83a84f905f2177c25c939485f339747a08031000641e413e84ff20ea13e482e8f99029206ec17c85c70bba420441b819510a624b443a92e1261e414a17cd0791cba09f427f90750a0241cc27c88f1210224a403c92f700fe3c3483f90530d5e0be49814929a0f2397413e84ff20ea13e42809073097213c2478c4b909e71bdc96a42f990e22554417809105f2046436593451db5000e72e907904fa140483984b909fe41d427c88f10b7e014c26f868d2366397483c827d0a0241cc25c88f10b7e13e402984df0d9e41fc34684ff20ea41a400185c70bba42041dc936109e6414a001ce5d20d2070c83c827d0a0241cc25c88f10b7e13e402984df0d961a3435584ff20ea13d403f82f920a61b7c57b887112aa3f24417809100064b6a478c27d09f2397483c850120e613fc83a84b911e2177c9ca48f1a0d239747a081c904fa41e427f90751f32052447885c70bba420436d83b9032a215445989510f5e1dac9c548f184fa13e483c8e5d09fe41d48348f41039214048398f99272612e437f84f50dee1bec84083db05860ee40f38aec91ab2434469c95d11e1213e150938e8ab721f424544f78ee218d40ab85a0879b0cac95743cb80fe480a13ed05d1cba41e413e83cb0b8e17742ef90811f3213dc8348837079a22cc41c88550ab520de1d883bb20a60a849b1455ba60a4c1a27bc3b903860f344599398879b1b6c92343cb84fa417472e84f7079601749c882a120a50f2e27b827d1cba41e44698f9907960f3484086db267201f483c920b07620f24829821911aa09821e6c3cb04fa234c7cc807d09ee397437b83cd109e156a1e5c27d11a63e6403e84f703ba12ec83c8839106e0f2c459890920a624a443b82190dbe09841d881b500261c0c98086ab0d5e1ac483f92b520e547de2d68d6d8962131a469c4f720f247dc82986df11a6420498188d590f222cc49487030d5e2352469ce5d11a609f437b8d6ca3ef3974469827d0df635b6982855a91a713dc83c8837121221dc1e5905326061f3484043cb907222cc49484f704fa12ec82e9079043e01fc37d82a109ea47dc1e58d6c89ef09f425d8e5d240241e483488d321021b6c13e84f70df6414c04c8879210622cc49487030d5e1f4483f48d3a0ba3974469805d00b601648298f991e1a0cac1e948d384fa1bdc27bc4f71cba4ca42adc27d0976417472e90790002025c08b803500624bfc8398f410a1216fc45284f50ab64c6417c44f784fa12ec82e8e5d20f220e427b88b300ae017402d80591252414c7cc8f0d0df60cac27a83d31ad913de13e84bb20ba41e441c883711662424494887709ee01f446990810db6026498090530df613d2469d0790dee4e1498086d90dbe41f44699052a4f3086413044f7906e242443b8839116624a413e84bb20f23e6457b905300fe1bec27b84f51adb4cfc8404af784321b7c9a744f789ee09f24a7c717268109f683a931504f923563eb907e91a70cb41e9484fa4164cea13ec27d20a641a472e805f109e20dc4698909210221dc04c484fa0d23974994906904fa414c4278f991cba017c83c86dd1ada000446a807511863c344aa92b291ab397402f84b31ada000404b800f26364bfa469c21920f21b7441c883711662424494887704be0c443ae907b0e9e41f43789334909f397402f81c326da0ed49b5800310ea1eb64968853032109f68348e5d00be41e436e84b30f5a171c27688d5119e24244aa8927105e09f484092cb129e213a13ed0790dba12cc72e805f0f5a171c27688d3125a214c4678955105e23444ab88c5043e09f483485e10df23e640e193070002025c1d8802d25fe4c6c13d47ad84fa41a472e905d15ee3e6403d927921024e7c10f90790dba24a44a89331259609d434283b10f592bde13e90691cba070c9a690810b962e7c3058af6a69b087c13e8e5d00be12cc82e86f9273a22cc41c8001012e00b401a803125fe41cc7a085bf269a248c4ab88c526364e869988278a73b1be410f90790dba24a4998827900ee3c342b8907d0eba4cd483d484f9f3201ec9ce427da0f21bfc16190691cba09f403d884f273f22cc41c939da65235b2951c119012935b602f8d6ca4f34cc41e9484fa0f224a49c4938a87a701ec10f83d3254509f683c86ff058641a472e805f09663e640e1939d0002) (q (ReplayFast.packedGroup 6 0x3696c800ca4171b0438751ff8d9613728edc70b0f961f543bb86a8a3a3120c96051c380de46f60ed80b69e7f07a479f51b3a0be0a2482751b1865a46be37a8278a34b1bec27a51858dda13d28c0c63f0cdd13de8dc84f684f70a8413d4f8180ba4b9277dc4ff25f11e1e10b87869cbb1f947c04b138fca47424b3c4612301131625884c492bb1b7c72e495780ba4dea4aac4632361254e104918485f312e417c481380ee204a49dc06d162524d602e937e923f04ac988491d80d64c8248ac4b325f5244e035936a9213085c77d49078fca4932482c7e924a91fde3f287f6845f085c1174229842e08a2116c2170459132625884c884c70864131425b8432096a276c4b309d9097e10c825e84bb086412e4903890a46f2480c34323b523063f291ae8fe71f943f947f58fca1fd20a6c8c1029921964608864908f230442348ab922a22aa475c9151225238648a88ea91672454470481f9166207a453c8b3114d20e645988389037242440d483f921220fa46fc93511bd236649a88d890f724d443d4843926a210a3b7c9530edd22664a9889890ff257443f481792ba205a46ec95d11b922b64b388ac913f259c44f483b92ae20ea407c955101d1dbe49d876e8d17247c34548ff923a1a2a30fc9070c3d23f6480861e915f240c30f48ad91fa187a455c9050c3d21fe47f861e887322bc21c4849915a10e240bc8ab08710b3643f82cc829b21240a6400d902e0032407c80f0019206e40d800c903f207c00650838d3e1d02840c6f325bd41fe035932ea0fb12ec96b5079843e4af235cc21d258d165e3f5859684571ae41155075897e49f20c3c7e9030d41ce1479258914b12e4452505d88fe200240cc47d1031414e03e9226810b12e40424efd80f63bf2492c07d1249001e37780068eef1fac3bb42d984420b6213cc21f04f109de10f82768a6b12f429a424b843a092a124c21d0491091610e8244848f08741234275843e09d226dc4b909b5138625c84e08e331fb438c47ff8fd21ffa3fec7e90ff91fee3f487fa89eb12ec27a437384460dca2d0c4bf0b41090e10e824290071fa44014fc988ca469226ec4b909b9136625c84d89e831bdc9c2494f8442253a786c07726913b6e03f91fe8f5b12e491744f18cae470a17cc55309b90196224844507ad000e00184f120ea0be40328f0d0f5a04bc82e483780561a6c13c47ad8f5a13c483a82f900d620dc82947ad9f9241cc00187ad00de02d402280431e8207a476d4f03854604bc78150738006076c3d65069833600aa409c2a3025e02e2278c8130976000c3d6806f0bbe13c27ccc7951019204e28a800284c31b7c10c895104c10c3e038821f05460cac13c4309861210fc18747ada0d2000c3d680711f3201a44099074a0d3000c3d6807105f2204e37d851524351eb67cc905310261eb2589c2b7025e02d2409c00300ce0be403985151026417400182b726ee4d6a409c00300ce0be428a88131e1a214c82e492d8976171c2784853825e4caa409c00300ce0be41ee90810776086482e800303ca0be428a8073056e4cac9bb80bb026a3d0401680491db6052483984b103224bac40988508f5b3e64829906920f20a2403387ad09f20be400183dd07b64c3442981e11e824c749c54853a0a641a41da907905124b8443a892d10a6000c03382f900e61bfc57682bf16263c34097936926cd2c4e001806705f201cc58988cf20f92c4e1da90790006019c17c828915da01cc18b8b1321060d2c3e8936920fe4c747a051ad82fa008407947ad9f321eb48d64d6b80e6233e379921a8f5b000c0f282f907ba420428a88cf00e641e46b58219077646cc13f9379017602f482e8f41005a0124021812f029241cc76d8fc91e1a12c497581b90f5a205a8d9c6db12a24c0a6b5c00305f214540398d6aa35b41e400182f907ba420436d8515119e01cc8348e5d1ad7483482943dd8a2a12ec2ee83dc95ef1c4c39f48718dba21c491c92ca929b1b2c9a242f9a62a0be2478c48123590be617c907520f241a447884fb20e64d5c0019069036e16fc8d98d6a91e323c483482f920ea25349ab48f1a0a62bdc0018f41008a01c417c81b711e241d2900c6f50ea535ae9858f9895ef4c5417c935520d1233e00190790d5e1ac483f930920e521e6459887891430a2457b4871843212cc43888cf04c213b41d884ef8b8e06d2263c48503fd0be617c9075263e41e436e8d6b09f213ec83985bf00064c2483f84c720a607848d98f99008a0a241da8af710e2255445083f906ea420c0c187c7028e13bc84051b3808a494a263c00303c2011426350a98a66159283dc3c3089d35ae6b59053263e25364a6800303c241e436e82890e0624844aa887115ee3e64037814f268535ae001807103c20114478d05d054602d409788f0898b00ec06e84c4929b000c83c86ab0d624dca462c0490a3e4bc242ac1b50042045217cd31505f1137e065811485f341a47a0907920ea1b7400182f909f641cc984907f09be076c7cc814909de4e5a2d5c289263913be3b583b90b9606543d7933d10a9137e7a09069000641e483a84fb20e64c2483f83830756012427c86ff09be414c144931d15d63e6415f806f016e04d476d81e91f91137e00184f920f241d427d90730092131e03884df01750be68348f4120f241d436e80031ad60be47cc81db09de) (ReplayFast.packedGroup 6 0x113a197c27f001a3abc6fc90f102663c3485c8283050e422488b86c70492091c17982eb071a113c197849723414d9e08e9040a6cb06fc82053618ae23c629aec071017546f6036812923794d6e01f837f04594d5e03383b524f14d562ef9246a69f23cc47e534d8da2092299ec04109f64cf411640d381a6248a988d31101714d26346921aa68f1a34123534588da47129a1c0ef0ac5067e0cf8158a68301bc0ec80baa67f1b1c123533da456248c9655225a44a456a006c00d21e14cd63589132a6630dfc83992e791460ff2972c55322b5085e4658279049223c412341a98da609220c8c469094602ae222830a801b064485c92b322e202ac78c800d26610636024851b017101863698246801b064485c82a300e2003477a8043026a4b9405c400d832242e41519363076201c40c68f7901563c64061803722b604ec28891a5017202f42e38049008e06dc0d4913321123eec258821700c205240068194a55f0bd41234b2f80de076405a4191a5ce064255ec047048506460c68f79165e064412680ab1e324cac88b92af017a076c7dd83db076a2af40fc848502063022957d32b222e06440c68f7904fe0aec156916b21121b7c428d0730d6648c20c8c0ab1e32018c0c68f7909f2456c09d932b222e4abc899803f10a2422435f828106fe08b4433875b032202f415d916b0dbe228427d825f1f76451c18b89250de645c20c8c85121124abc89986bf09f2456c09d932b222e0a040c68f79007e0dfc116886726a202ac78c806303b63eec1da819090a306347bc92af226600fc25884f922b604ec995911701563c640318219008e0ab405c92f100e63eec8a38149076a13ec0c8916b10a21b1c40a824701860bd477a52af89f2456c0c68f79255e42243d6855326714abe0c68f7909f2456c09d932b222e4c248ba8383009202ac78c8063007a1af4140822d10ce1d6c99a916b0d8a4abc17c8ef4a66b4cd4450806f1f754cc62b89146a5d71f648bc4b2f826a4ce20c6cb2f228e01cc28a818d26d12cbe0c681e1008a4bac85c92e726d202f4995806f04fe0aec156911707b63eec8b5908912261acc439922b165e13ec8ad9133249a16fc8ba84db0702154c11680391de92cbe1da8b2f03824102975c071054602d20c6c13b22b5034e915822c816701cc9b240ab815609fc097806d01a6445c05981e5016902ce0c690b9016602ac0239089050a45ac292915a831b034c88b80ab04fe04bc036832b03ca24a2069c0ab04fe01b46fc80d32112011c0c6916b051242e4187832b0d1a09d4123824906ce0bcc17583cd8906113a0c6c5270165034e147828122d63c3485c40b380da02ac13f812f0172011c84480bd01a645ac78690b9050202ca069c28f0167079488b40ab825e01b40c682bb05460adc8b590b9222e4bac05991330156034c27d915b228e4da47bc921d20a6171c96e8fba81a702ac0599133031a0ab484482bb22d60f3477a80390d660adc88b812f01a601148ad8f7920e621b491692630a1714dc2c340ab816644cc0c684f90156034a059c18d055a422415d916b0d664bac15b9117054642e4097806d267a13e4059850b228e4cc4035826112420ed48d78fbb004221c299ec18d056e445c15d916b00da04bc15190b9266b012405b81b726124da40ed9334831b04bc036818d2266012428f80b8831b0634022804326773de499ccef5255f07a4820484b909621aa0c6c12f00da02e427c80d3825e01b4069916b0576149c05c40d3831a12c41e686b11dea00ec0f081e503b63de488b8fbb02924ce485c83db0432019c450887323f2205493180d325ce4aba99cd2e710254bae36b86df061e42e20c6c12f00da02d405b82bb054645ac85c818d0dbe00849988921235e4b948a352e78a46456a0c6c18d22b517062e08182831b04bc1e68ef505460adc156908900721acc85c911700da4b9c28880b3228e01ac975818d10e23eea973c6b30dbe02dc9738f79246241ca973c1d31f76019c1da92e6879b0f348ad53359f763de42d59174879b0314021812f266a0f3484482f501e50f36036812f050a0f3299ac12f00da010c99c933501714ce6062812f00da13e4288851b228e44cc97591af079b0f3485c52eb8d624baa99ac0c500da0a8c85c86df02764cd427c92e50a36451c89991af12424be299ac13b22f219fc2c55331855a4224997c6b30e054b96288915a8ad31b7c145825e8ac7158c3128568901f1d6c8d7907f00424b920c6c6e700d60864259875b24c246bc83f84ed0182063440751af8dce01ac3ad934704bd0cd619a91aea653120c1ec4191829206f40c853218f161aa298fc40909454c76337887f12194c6e0a7923ea6331be413c531585ae1aa2985c1e126154c4630580b4a61b1a5c39f530b8b4605fa983c31105b60d6a982c4a106c14c068ec87baa5ff19443fd52fd90ba45fa1e2c3c503694bee03388a0a5f31ac438152eb92424b2a973c6b104c14b961d881b4a5c305cc0ac52db8d5e1c0a96bc6bb1ad94b562df9358a58f1b1426e52bd8c561a028d9c48303f1416e8d9905aa56b18bc2b052b3854601c48d852af876a0a245c480ad157949f620883daa43f07ec314921ea4b319940fd52558d5e0982926c5c3233d491e039921ca47301cc8c2521f83f207ec22184450c56056490f522f8a660332913cd690c69)))) (q (q (ReplayFast.packedGroup 6 0x45c68b8832f0ade4bac8b5920321121acc9a3c6d90e05247e017891ea64b0cac9b952a3805e016495152038ade45c4975916b0db20cbc90192f3124e4c9497c9132a66b053c1cd8182a64b45c4975916b22b6480c97989270ade1b6419786d300aa14649ac85bd25b645d2901c3991f7600347579203241b017402f90b9228e48348ad528b8bbe14248d2520d8df62492901c56f001a3abc0a88ef5005e0cbc48fd38b01290e662b7800d1d5e054477a802f065e016c48f839922b54686155839d04910e661cc90f0a2f316f46fcc05526b10e66417875b001a3abc02d856f02a23bd419791711bf23c642b891a1228e42e41cc850d241937e641891f9026637e433f91789bf34bac8b5858b1bf2146499a4df98ade003475781511dea00bc2c4858b0a6e14649319132923f4d9404b484ba3d2498a2b7d2eb22d6212c7dd891f21121acc2b7491f801a3abc4258fbb00b6054477a84f925d645ac8ad84ff228e1404899938f005e0cbc6fc86d30f5a01542a2854f26b2064c2df8f790376024490e882f0eb60e62425d2eb22d60034757915b09fe414c8a3456f82a23bd40068eaf271e00bc197805b0ade20e69b280908adf003475792eb22d6140489984ff228e456c27c81511dea00bc1978df9106220bc915875b045a0e642b788390326151490d868d0d2e4a2a41cc54f0b72136445286cf1ef20e148ba4399a5d645ac8b8800d1d5e01fc03c83988adf003475792eb22d613fc8a384f924390e6685c93b11e31064e2ec85d50c690546975916b065e0034757815109f213fc280915b228e44cc027855327561eb426d86ab0d1a1b3c84485a30b7e24948ba80331ef23eec1c281bb0292212c1164151a1e20034757815100b23c6402e90b900ae0cac949415183264bac8b5815121121acc9d691710db20cbc0068eaf012e066697993248327456c2b79147001a3abc82081bf20a63eea0a8d3ad0ade451c197800d1d5e01340a88f7903263c6402c8199012e06ec0e48fbb222e456c87882ab124a0bd49a3419983263c6441c90f0832705447bc804d043a4eb42b7914709764bac8b5832f001a3abc06280790056051c9d28199123e025c417875b26a20e642e381ad03263eea48fc00d1d5e016c02e8fbb217206b49014199801a4e447574151a7663c649d2800d1d5e01342b79147097608749d98f1900f20314015814f1f76016c9d6832f02a2025441793510eb6051c975916b022a0e6418885c7032615a40cc81c321720ec488b829b26c50e6603c800d1d5e045490383110df64d820a8c04d0976087403c80c5005605446fc8117022a1214878891f07314ece878800d1d5e01649d6832f10724d9c04a4839801a3abc02c804d25d645ac8b8882f25e61d6c493883921724ec618b8568a75b15bc8a3800d1d5e00d4899803321121b4c8ad93ab8a0e0be22b7d1710ade15c478c93a5825a456a2b7c56f005a013c026804b226642247bc832f001a3abc02f93a525e64e4404b53a5a5d645ac8bc90f10d620cbc0068eaf10ee21b49ad8909222e0b6c250836106ba0a8418893618ad242e22b7d1710ade4d8241cd17125d645ac36c832f05ea0a6412386ab0e0515be0068eaf22b64eac8b8800d1d5e017c975916b0db2410441c856f0ad613b48ad80cf065e37dc9d68f79038a025c41891f9274a44cc2a99296a75b45c4975916b0db20034757805f208220e4276856f0ad6456c067832f1bee4eb49d891330d6247ac9d253b18a3249329d2c6b127494eb68b8800d1d5e017c975916b0db2410441c856f0ad613b4975916b22ea1abc8ad80cf1bee4eb449191f9274a44cc2a98519275f16fc45253ada5d645ac8ba86af22e21b6419787029073456c062800d1d5e017c19788d710724eb404a8097039606fc0e2820f042243c488b8fbb1ef201d40a791790cfe12845158a2d00554eb60068eaf275700cc01a908922664ea6369851905f14e9e029924c85f3013c17c53a59ada498c32085910a86237c45753a385661b1c9d0c39b04914e661c09398a73f003475780950122070c0e48fbb1ef2144c28e914709fa44ca9cec07d24454e6e35f9262a70b1bb49c251a18dc200bc08c91a0a7331af4116539786fe2dfa9cac5310e314e4e1b383d8a6e704cc1ad527f91460fe2425c84b02d948d6370825ea44b48d411451a1862e025493f825e865f45c419790f1234245ac007800d1d5e48949b95391838a41029c7c00d1d5e4e2e08f9040a70b143c83e52259e1a3c642b89225228d4686016800f00220034757828b052242e4878908900aa014402691331ef23bd48d091470ae2456c78c832b23ef04cc08a51a18d6200347578501052242248788293222e0a2c85c827f1bf246849c786fb1e323eec13d8059023206ec17983970126091441886d123f247dc8ba432f865e45c29bdd37f04f61a341248247071a0bac194844f078e09d2197c00d1d5e09fc6fc832f228e4dec8b5828b05260a4485c911721e2422403f86fb04f64dfe179839704854dee0068eaf26f6422414190b900fe48929bdc6ed04fe1b1c8ad850f0e1d4dce85c828726db445c9b5c7db22f1468603c827f001a3abc14590b921e20cac37d8278865f09fc0068eaf1bf2456c2b88f19065e45ac1458293052242e488b90f1211201dc195827504f20f0c1e3868d0492091c1cb849785d6) (q (ReplayFast.packedGroup 6 0x150a9eac80524714f4e47985b2a7a309c495d53cf903623fa98fc47b263d4f362c09040a797117c3bf87f2a793101c25153c7900e02fa9e2c12f01994f0607593c0a7870fbc24653c181ca00aa9dfc35104620af29dec36707514eee3158564a7731b2c9ac53b7891a4ed641687f4a76718bc2b253b188e2201432887fe8a7f42e429f53ad8a5a14fa9d5c6f504ed4e961419092a747219447a539f8846128a9c8c4690846129a9c3c4650c964db638d87f4a6d708c41d3536792661d928c5c469068a462a99dc77907514ce62968578a64f05e41d45301884602fa976c96311d619aa974c6f126014b9623d840b09454b5e33291a2a51f1c9c46092cd05c549fe23d840b094d456e242915aa49f058c0f8524d875a112418352398f2e1ffa912c7950ffd466e1a6918b88fa12a22dbc5b70c6945e61b288a8a2eb116c32080e122d705ac0fa515b821e4b028a3c41f22670d5405f51178a8643c40fa4895821e0cf242bc89511d9073642b81cca1e3237c43050b99166258a844c6d10489410629a86349f77258446f854290af217442b4f7988f60ffc8c54f1980a2090a77ac265066d3abe36382449bef0914121868d001e09e2450c07d243920e63638835808e091a28bc517247120be9cc838124fd1a0e03a919a8b871b9c12f456f8cce07f2289c097000a0002287c75b0d050cd640b888f063d054637491d70e1d00360a8800d264e43c218ac079119d0c4e2d692d683d700d477d419780ee0cd2006c00d1d5e15bc85c81eb032e0a0c2e180512111096e36f8702832f065c0068eaf1e3201641899133006a4dac04a92f3124e0c5412d92f922d5096e3ef825a862b096c2b790b90dbe1f7c8b5425b832e00347578f1900b20c4c899803526d60254417875b0ade42e418a83b107b649e483f825a862b0c54287851303fe07ac0a78197001a3abc78c8059062644cc01a936b012a20bc3ad856f2172054433381b500fa451c3738683a5d2097a289c1eb03ae143e0fc8315a49e05420cbcf19001a3abc9b38151001a3abc18991330a0245ac37484fd228e13e496f85c70a263eec2b790b91e32016418a882f26a241040df8197076a4db218ac3132266003475784fd228e14048b585131f7600d478c805910710c4e0f5856f217200347578f1900b237dc029850f1dea170c28e85bf22d61a0c844803306264e4404a84f925ca2292189c6b300661b7c02c8831105e48ac3ad8909045a15a493c836508b60c4c18a868791522204173468383d616fc2878ef525ca480a2e1c1eb0ade42e40068eaf05060a1c1459089222e4e8c8b5450f8a1e45ac0f580530b8649348ba86af0ade42e436f800d1d5e0a2c78c805902a216fc9ac868d0d1e1b4c844868310e64a3c12f4683801a3abc017922b273208b488b837503c606022e1c56f21720034757850f22d61b7c78c828b09f24a8c417875b00b249e497989270b861a0c88b45c38ade42e436f800d1d5e0a2c0f58053076a3eec381814f0d661abc84491750746170c0c246838ade42e40068eaf1e32143c8b586df05164a8c87892f3124e4e92287c51d03d5096e36f91470a2645aa114c04d048d07ae7bc81eb21e2456c09c933883d700347578f1926ce43c47bc822903d6121c0068eaf25da445c0e4856f21720a1c0188f1900b2024441a92f3203e249c287908904b644cc1fe8375070645d43688245055e45ac36f850125f1096e02a825b0d71143e41a901f001a3abc0e4837f07f9096e1ba83fc84533de40068eaf25da445c0e4856f21720a1c0188f1900b20b6c8789391012220c4915822921120bd499d41eba2b6228434386831ef2003475792ed222e07242b790b9050e00c410c8f1900b237dc878825b012e3e04418882f06220c4c18a922b0eb60d7c1ae927905b60ecc114908905ea08c477a80c3023220540f581e902ba22a455788b5092108a61bf822884b743c47bc88a10d56003475792ed222e15bc85c828700623c640a884f922f245ac374850f0e1e20c441782af24561d6c844825b06fe0c44912517989f21aac35886b30d5e44cc844917922e922867bc800d1d5e4bb488b81c90ade42e414380311e3201644509367012122862b790b9273e45ac36f8f79001a3abc976911703920a1c0188f1900b220bc979875b124e22847dd93871df6451a9c3c1510de601f49c38702a73f456c8788f79001a3abc97691170ade42e414380311e32143c418882f24561d6c9d5831104b5143e0068eaf00b24d9c9cf425b8ade42e40068eaf050e3c6402c825f04b61b9c1da91471f76143c9ce53ab86be0d7415782db24b64222976d2ed1ef14dae9c88f18a5db00347578f1926ce4dac8b590f10ade42e436f800d1d5e0a2c0188f1900b24bb404a92f3124e4be489993a58e061aac35986af211245d402a91a09bf31b4c6fc52ed801a3abc018805902a213e427f915b228e1bcc49292df1f76171c0a481bb012220bc9a892eca72300349b38eae8adf15bc878538f8cce07fa10bc6d300aa085a9c5c27911e2232a9b9c07b0792232a9b2c0510da20e8c1245361809e136a96ac50925a94bae3578031241b072477d45e58bca481a901c6d300aa13828b8c47b2395247e01a80968adf05441968758873318d4197c1530b4105468b883991f760034757920d001a3abc19781511dea15bc49392f3123d) (ReplayFast.packedGroup 6 0x1c9482155119902162406d8fed05fa3b32a87c07104e95436421887b024e0a5c06782250619542e32587f4aa130d747fc550786c23fe2a82c3072a070e34227550186be1f747fc54ff819e5292a7ec38d061953ee06e93d6a9f30b4c9ca54f7917e123aa7ac3431ff1534ea698c5ea9e722fc24854f188ee11d461894ef91e231daa70c48506814abe02692aea7eb1c949fa54dd8c965072a69ccc319262034a6e94d329c253b65fd94eb9182192c8ea941ca9c3324c3058b6529c231dc1f59008a9d30fd421454d388b229b4534879d0f361e34a698cb912c6259443188bf247a1244618847308ea31dc1b394e70fda23c4a618bfaa9cf1aa4a6c827307ad53963939042a9c7112418654e199260d9c3b78bbb07ea36e486788f106bd537e3058b64a9bb324c1f0841d08522d9445b885d0bfe532465c54d38ef21e74a6987f2a9b7089417254d98f661edc35454d796ca0fac63b54d591662222994c3672651534e3218cb8a97708c416354ab81ba50ca9bdc29b26f543c623090f0a67b1afc99e549d88fe52eaa2ac07f295551263579454a8771af4a4e527188be49c2a05c46b28154dae103943aa49f00c4a2447e788ba493a289c02f0a251dbe236936a878b05541e242cd8fce1dba10dc21b0599204610d88108b5706f42d554b588c250f2a57c46f2969529623294aea93701cca52543f8da2526a9cdc0412735482e152920a8b8701ac2e153cb8da250fa9bfc64327950c4e01f83128bcb1bcc2f252d580a64b52945c2ab26fd245603e928a89e712ec279406980d22452a68c47f2581018602a8060a7ef11ac9fb4839856a20e28d2c07f23491ae602a86b8a99f11fca1554cd8c7619c2a1ec6492879532e324848f10fa50f299dc4650c9621748c981f126763f22a64c64302ca11940f854c788de05e43d183a8a577099495d54c588aa122aa61c645283910e63248438a98319748c054bf87d210a2a5ec2130ce552ee1a984a89deb120477a54b98a5a190430f54b78346120c1ea54b58f2e1ff2a59c46b08fe502aa58c449087a08c418354af8c9607ca952c077254952b639e81868873036c0f9431988ea0b2c245843907660c622abc071054602e22a4c047055a520a1e0c5490aae18d21dfc3c1085e0efaa55c6fb240e199ca54d07903f915d633085910aea173aa53c0330d663bea2b4c05d0ad15296288947a8a37146c02480baa947010435f8d6ca94301bc0a781d30369527e3798752a93b0e14116545f8d96517aa4dc2ab287d526615583a8a92f0b6c4845495876a0982a49c5510e7d496e35f804124b54a3600f928ca4b7498c8f9925aa5eb4d6c0e492f510d94d6e35f935aa92305ac0b28a7aa91f219c9a88194a91b1ac493154598a0e5162a45c5072915481690287f4a91715443d64303809a0c0aa44c0552905521e3eb87dd0ffd207640e937ca90b074c05a43038d9a0c0c123548385ee4fe28d0c6d1234152063ef83a8a8ff1b1c157870e93c703644f14833907a20ca434c86920e52ace54e80e1156551f602580f2a8f704dc02180b8a4f71afc020927b24b551e61418094a8ef01ec1e482748c0f181c2f992dea8eb0a1400154738c9611943fa45398a7222b2a27c6cb0092146ca275471900e12a2a37c6930d421d0a905c6ef241551b63dc83d8a4e3059c938546b8f161ffaa34c1c906fe2c82a33d23b092550de0289436a8cb171ca2e54638dd21d4aa30c83101214be6979892725f1517e28c85510b7a1362a2ec05f09d9516e3899280a8b31b2ca2754578d2e1d0aa2ac6db0e05514e11e8304a8a31b2c28c944f8aa21372a26c6970e8d512e28688cea893016c0dd8090a88f14f42809262a88b171c1d8934b80b606ec9a554438dde09e2a20c5dd07b1241632a846f1209085e37d807f042d50fe1ce8244a87b03840f950f18c7603840f990f10f4150ee31f924ea87306b40d8802aa86f0e8c19f543585aa0cf23d0c63b27ad1e3e3c787a10d5150ce0448126a863120c33381b303f950be32e8c8ea85b18fc105941c91f7120c0d181f8834b199c0d281fa8aeb15d441388faa857199c0d281fca853120c0d781f8a84f197ca12c63f0416508ea0e942191d219c2a0fc67302460ba6423891685cb0ba421582e4a83b118406c81f2a837082c4b94e9fa2463a7c27e913884d709ac1ed541980a64ee2938c6430efe1fdc93891b6a82f0d2c0a151e188aa4f721c5d1e107150cfe368824a86770cfc222833a920f18ec9768906a82b1644456541384ca0f6aa08c26500ca0ce29fbc65127ed503e37c8276a81b1dfc1c4540b8846502640384a6a3c711f48f1540788d647eaa02c467082a129aa01c07704e95006165872901c20b9a9ffc2cb049e0c6a9fecf41234a0f5a9e9d3d312bd4fee23e834d09454fe6366824690af0c7c42b8578a677056c99d53df88fa4f7a9edc46122ea1dfc432896527b54fde40491faa7eb191c3fa468785961a1a9f9c7730b414fc6454888105c54fbe20b84a6a7db01ec13a488588b62212899c421226522161b283e5044e0e1c44282e8a7d71b34122528f844e0b2c94753e984ca0ce23b0c2cb12b22584446888712660c6c17182850ec14f9e444886303e94f96446831ea7c70d2425453e188d6201c8cd53df869a472a9eec2cb05cd4f6e39686470fed4f663238906910b226444253d78a5a))) (q (ReplayFast.packedGroup 6 0x119421c51a987da318a3d8d1a90f62324a7d1c46512b51ec623f8fa28b37166c3d8878d2a915416a8287529f473e8c8d48c92ab733f941db9008aa0b1fb43899504aa4b13ec74b4fa3882e20647d1524986ce0f527d1d5d11f46106c20295b89f4746a4af28c152ba249247d184052a4a318a7d1d1a92bca2e5c20d95d09ea33d440dd8fa2abcb105cae855e383fa01d40ff55e18c5207f277fcfd51dfe0c5c7f955df99a636441498d98abbb0a3c99e55db9b2235ec1438cd2aba7112418255d1a352492423684a31925573e02180b6a4934924ae78405054256e2a9ed53d1cdd573e92484052bb6573c92491a9082e3054631824f022e107459f80891c7a5744597806f0022004cae981b4abb7106c92455cfa49246a420b8b96ab8b36e46f8828f1af14926ae295cf2bb62eec08b836724920f640fc94d38df201dc13c524986ce11b40d181af29a6492496982eb089e33346a282931aa1576eae795c52b715766aec828d050e3f02aecce3d050238eaaebd5d705120a1c72455d79fbe0a4c71e55cfab9e575c23684a708da0d9caab83d7047e1ef41d3821d14da5362aebd5d718ee30c412787590e9e3f820e6c465039a256aaebd5c517750e4e1c9844eabab0da422755d38cce546aae8c1f9125301b449455cfab8a573608b835ea9a711b403794d30169572e8528e6f051a4162ae4c36b074d571e1478fc0a9a708f4a695593901a564aae2d1a9069e324aae1c06f036957064218124ab7f010c18255bd80f646c2addc071119556e613a940300f607e2adbc4f90e0556d602283aaab67555c35494d904da0f5a8d4c487235156c64069008ab5f39fca879098ab5b12148d547b98f7206cc1ec55ab831207f2ad1c00f04e954f673182851d5554061b3823f11e21faca9e54f588ea0fac24754d3808a0e929a2d34507ea0fac5c7534596620fa457c51a9822e4db41ba91a929ea0f8421488b71986534cad1880d08b24d14a808e52ab4b4a1c3c254f5a352569440694f4aa030d0c05e51a9a352045c20d9500a353045c6618c3108b246a4ad4c8b72479569e1b4814f074956969b68375022e2d94a698bbb2b4602f41fa8e40ab47045c5b294d301163282acbc4590fe554d63109534ab271d64823558f8c8a07c2635c45718d554f61b388f109021fb4a73553380c20eaaa86c79d02f20eaaa77c6f10f75531e23694e307494db6ad1936d17f611542378797083a0364a6388b729de31dc1b383a9074e565c1128861110e0b842188490a9df10743cb8bfb298e22dc22a953ca9b754cc43054c781b21154237885d1106563cacb94daa6db531cad1936d2b2653bc3cb84f1195e115ca868438a98f10749b695a506ce330c3cb846f298e0ea40ad8c311972115c23b86452ace07c2ad2d5232b461e5c2378c312b4a2fec16580d908ae12444a988b70c6e220c401871b05cd569622b879709e2567c65755a3a6da330aad0c79b04720eaaacfd5670871567611b83a4ab3708dc1d5559782b605e40f881ed0c8a03645f854f188ae32bca789596ab3316247ff55978ab610e2ac7c6570caa563aa6dc80307561c6ca6d5595888a0c32ac9c7e9198556460ba83a4ab1f115c652843929862faa9b6c41d26d956360ee81fca6db53ac9b68bfaab170b5422755898c4618bc2b35585844a0eaaa86c4752acd54261119538a6db542408b87ef06ea534c650880d059e11b422c864b2a1a31dc23a8491116e4d141a18bbb0e0202349b6550d9abe23c29b6c459297e0fa445b88bb2a1a464c9b65581a3aa52929a2d19310ba192ca5287f5019e1c6c9a253bb8c424eeaa84c7ef022e2034ac09508a353464c42e846d0c964cec4ad94a51f921fd4224815b019e1de48d45581986248f445b919310ba11b422c95890c964cec4ad94a50fea11240ad80cf0e365604ac255578fda555a11fc46d047e1e6c1d3558988ee11b41b3845909224cec45b5069834241a2ac2d23d117621ec45b91930fde0dd408b94d32b0a3f2411287790755561e03680b8ab0b31dc6508bbb07d2093c0468294ab071c9c16582e2a3531c6c8d4558184620c32abfc23f0f360eaaabed4dd178d55ee27f9106aaf30da48d555778c961194ab881f0aa9b044caa65575847a05d41d554fb849e425285cd3d9217253eaab9c24f1fad55c68ea8fc8aadf221c4304c6b887231aaab6c76b103955ae0ff80c52a3555a606d9532aacf21f424854fb8c8e1cb4a7d556591960d02ab1d43903f95586299951aa9ff53fcaafc4492675557603d8200aab753ac5e3555986d254daa7fd4ff0615555e169844ea35346a41d555558eb60972aa9c63723715546224843f2629553e224843f074d5536088802aaa9705bc01551bb83fa46ec0da554986d61dda40ec81d0625551e01895458392550e1498efaaa830e9c1d48051048d54fe49988baaa7b11d4248553b8e4e2faaa9cc369005554de025817eaa6b4a5c0ff553391be4f5aa98c26702260ceaa97d02900060a147ee5315a38e4c54227552d809a4cfaa95c04d2589548e23b9522aa5321f421455279dfe2e5c60a8c63280654961278fd4aa4711d4606552186d6113a652c4391949547ea7183ac82db113c8e382d30d51002e005816caa0b11b4a82551d88722ea2a8dc1fd03fe01d408a5475a8ea42b2a8cc46d071a125aa8bc021036954562c490e8aa27) (q (ReplayFast.packedGroup 6 0x586c3f4846f0aaa0d9c240930523c64aecac8936d034e06745168a2b2b1600aa982c11702ee18dcb0d87e908de15541b384811fea1e0c0bb811706c24db4a048ec89feb589ca3e45559fea15540bb81172c6e324ca6b8b511d923b2c20d8360a54f05dc08b96409feb586c31b84850f051556b0d811702ee03e432b8637090a11bc3f487970f061ffc40185552c6e3fd420d93051fd93fd624296151fea413c22780f3258a0da400c81ff254e07e2b1bd61b0c6e12143c19636ac83575cb1fc5891d99502606c8be08f13059470b478388de105ca0446858f121a143c1547dab1651f2b1ec45505c55266a4c83acac771acc116563988aa0b9ab1bd36d192558d6007817eac6711bc6778802ac63494cb03562f875201441d3547da8fa08a2b16c045057958ae00c800f01ed58a6012801701e5589e7fa844eab2308dcac8562588de1e8c32a8802ac47010c2ab562181160492b0fc6530ace18bc2e2561bac36330ab0ec58b1ffd586e0bb94ecac33581c02383a4ac2f21f4a625615a68a0d847f35345a68a318c59f83ed172d2fd6a758bf4ac2718a41004e6f851239bab08c4750915583e2ff858aac1b20e41d553d1835e4f42b05c07b0675582696687f0ac0f0e94ac28246ac071b343a055f986ce1e6c3c694e6a6671fb499955f38d2e1d02ae6c1af035600aaacece3d2a4301ec19b525f8fd65482827c04b009a0eaa7fac44905aa03cc025959c9c7b0cf419b8c2f8dea232a31bc637080a30ba2cac6530b2938ee7248e3d050a38ea652c00f022930be31b841b194a413c617846f0fde05dc31b8375022e0d5c3cb8ff52be63b24aeb86570ffe200c3e487db0e6e3fdc7f7876b0d5e1e0449f892324be573471f525f817a543c27c9449106a497aaf9c1770c6e045c61787dd0f2e11bca5787ff0aba03e2aebc0d901b62faaae6c0d9161a02245b8504f8c6e05dc08b936d08320d5c827559b90ba5072aadc3672ab5566622a8490948f0fec0e747b989061ee2522ca45148e00aa114d58504520e92ac2c3a50da20ea2423c847024d55d624183d6aab7120c70554f180fa06d2734c46305ce4b343fb43cd86ce0f32705c3a7089e089416482e299df0e9c366954092a7037439682e491030afc163807124112126022817e8c6f30bc2378e0b02ee045c6528c3106ba53c423080d90596220473483630c6e200c38d82e71112221c431941d0c26556c23b88488c6f0b2c06c8461022e18dc32b895301f233bcaad4ca5985e201c0bb9575185e11bc70589050ffa1ffc38d8657194a2feaabacc2f100e05dc5e380d9185e11bc70589050ffa1ffc612871b0c6e195ca6194db183d329623080d9059632949e7d56f05cd4f1e0ba959a84b3121caba425784b2095c9e7488188c2216c44081ed2b0a0b82734c461074e0ea4112815b1cd130be61794f1278e330a734ce6903d956160ad9584985f05dc617555b86c60d9c454847918c530beaad8c2eaafb20b4248557586ba55c64068ff89c171e5c705555982061d3c411553788fe07fa705ccc31c1653c49e3c0d905964f1aa78c17717f506ce33381b30401382e3bc81771c15534e23c8c76994b1184a618ca4a78f5374430888712a939a6ab782e09ccf11fc8e54e55851e424a705cc2f2ae255f2635d4d307b12d4606c8bfa9003399c72a828f1cd11ec6aeb8e411fae0a2c80041778f6254dc39c95f909e2200408b8b5118d6106c23682cf04620d0c182876f075e110c1b5929701ea57cc0bb4c6b96a220041a1846d059e08c418295f91c16106c118876f2ab20eaa5a8c80108361ec49e384572bf213c470588010fd21dbc1b39523092222dc42e8c6b08722d441f594f0a78f1ec4a9b871b2bf213c49e388010462320432480db29b657940ad841b075554de3d895f91c16200423688030caa106c118846d0ede0eacaa783692a6e0c32a9ac86110864e960818122a3530b3c1a183069c174f1c9b68801083208c43d8879709e21dbcaba83ab2a9e32040ad864901b6579443088df1c16417e38d93d69c17110c3d8879709e22004118846d022e0c34a9a880290031ec440093c72352417c39e82fd083a382cacc88b710ba4e943ee8904ab331ec49e391a91002417c39e82fd07c210742148e0b822e2e5c59f8c810112036c7058ecd0a4602f282fc80107c24f1c3d8846d083a1e5c7ed84f1100618dc82f8b97167e3224640808902ca036caf29527892a049aa88c6452c054e9622b95110c8a32928d4cff90fba200282fc7b10fd253c2827cc150206549a72bce5720be4e9473c4e579cae0a2c148904e90031ec49e395cd100246a43d881170f2e13c4acc551188ae32940f8843902ca2d428d4d511268a46a45cb55fd86ce120422751a9967e54448d4480190025732a88c7e911e120069e387b126da28ac51687e908da045c3cb84f12aea1214a8895791006553440055cdabfa4f1cae656058c8a115cb01c16503e158061428fd6abff01b40388336abfb1ec4afc84f1022e57ee2c48fecabf31e5c3d855f788920e5418355f584ea423aaf9c337004a516a9e3c417278d395e72b82851cc957c60b291b6abdf1a6c3508752ab7f11b411e95beabdb005c014817eabd711fc25355e98dea1d529e3c7b1100e4f1c3d8846d094e110c2368797295e0bdc1d355e7803209d29e3d3c70f61579606d81eeaba3) (ReplayFast.packedGroup 6 0x102c5b28c7726420732b43c1b317762fec0bb8c5f044e2d44b43557387ca55cab46d08927d64b3c35c8f192c3d5a2e0b28f3c8fe3116c16e838106ee1fc2b44d08927d61ff2b43ced7259e3f4a44dc89b0592221c17154b7a96e0cac47d523986ca48e2b42c46b244906ce13f81b2ad070c5c84c568188a60e22b3fc36d257559f660183e3181959ee22c87f4a4db1bdc93655618c565582b3cc167236d205e165845b102d59de04081d08fef117c3fb48818d1a1b3444052bb881e4aeab3ac7590df959ce2fa858c880f11ec20384a686fb220c40b837d05c559c616584630fca220c40b83772b0559b6a9d8cad0e522fe2a9dc7252a7552b623894acacc30fc4a9487e6a8d711c4a35565588e2113aad9c265081a52daac5c0cb0da950260ab863492b7562c4ad479983b607f236ac6530ace50242b24235846a1e6436a55b1860a1c4ca9ac6cd0e7d48e622e923929ad50f6010801b022950362988634a813132c2c5536d8e360c228bcc47922f147b622e816326da1f9a480c465281106ce0d99535177650f44808c9302ee317cad891ed18ee0dec1f1940ca3db29a453691ecab6311c40bb8c5f08ba535c21c8cb92cda32baa06c17718be11742ad51ed88e21fa41678485089e0d0c77a966106da0c14119954c920305dc62f8cc31926240463b83e306ca47b465c837b0c961174b2e9654a3db1174a6b91ed28194c860c4818b03fa199c65f490184ca29a4536817718be103c480843d296e4c84ad8490186860b3c77a811123ba240418291c5046a08cc38995b2acdf11c439e8a2d09e159b639e8fdaacd70dbc1eb51dd8686099424091dc8b3f167c3bb56698b1640cab31c7d109e1598624287e9238e0b3c227834304ca103c77a836d23ba59a4b3155b3881e5982480c343059e3bd40898111090a09948ee840f022e59a494b89012bde4764b3395b2acd308cc02182bcaccf1a743518752ab67103c015836d2b655996010801301e9598eaf7954cacc35364ae69412acbf0f9c1c353c988f64f22acfc4572b3d595e3ca84f0ac8f535c8ea937eaa6b50f40d981772cae30c462f8c932c8e597ca9a8caeacbf115c238873d1fb632e4248887d29ad54d6649845701b654d421c565d87e2156c3f354f7abae53dab2dc21d043e0afab2cc75921e9595ea1e8177198630c462f8c930c9648f445b885d29ae1f9cb2a8cb8ab53575cad452258caa4892a1ed43d17754e7e23f939eaca71d3c61844a5900e129291cc16b247153b611980f10611531602180f4a87b4a640d951cd88fe4732170c36d07b106ce5fd8bbb03660b84b2994c508c20dec24888b710ba530c5dac60319710dee23a8c7685c30b840d9837b29da594c06c846102ee317cb2b8caf176a50f2b2bc657081e09945368a692cae10a499081a3296e504c21e87bd10061cc439b94d8acaf036423088b710ba530c0f68cb902c659563018b64aca706cc649437b86f62eeab28c40f07ad0dee1bd81b302ee045ca62842518ee317c64983e31ffe593e305858aa98b0364230817718ee317c6498b6507c611d40b194c510fa07b2a8ec4f90b150dee08b837b01f2036408b963ea9b705ac75b532199260fc45b2437b85c203640d994ed02ee045c62f840f192629b4534932116ca0fc41bd5321881e0994990437b86f62d92990c1a3296e504c21e87b726414f8e47d8af8836753b440394ed05c206cca6d847d08d64f8aa6dc0d908c22ea4a8e8bb58c921ca4a6d41b388d605dc0d9964d170506ce23586570ffe036423081b3298607b40b194b30f2a2d620d9c46b0cae1ffc0c3871b01b21184430885f1086221c44c88f305ce10d43bc847d08d652cc3ca964d15f22ebc0b18645236e048c1c48bb501fe0f9c0d98b8eac9b11f49f147fb8f261fea990c657030e1ffc39887372641592e37686a885c30b845fd51ad887a0f621bdc16323590b860bb8c5f06f60b82b24c48303650b8661880d908b60b2cb23964b283a184c1709648ac97591c42e9649916e1244649564788ee324ab22d3dd2ade50f2252c42109490dee5dd94ed0842201c23595ea85c3118442e8883102e07b41bd82e0ac871c3416256419dea112495d4a47948e217ab1bc3e318ed46b67658f2d009646b2aebc4652bad53b6a768cc2a6a7068c9a956278c062fc2b0dc24d077905a60ae8169103d1fc645889650fe131ae47d81a318d652da190c3050d9a0c82ab4d56912c158561b6844e8643011c12441cd8112058c0e6431d864210c418e56018d8e0c22aebc85d2326256c1c18fc88dab134c36a540d82d65032ac5c3851f91535e22e864502d607c28e9c4650c9621748c991d2a8fb01140be5409aba247549fa51d3a94a474c3fa41a980aa06a29b6c85f11320e1a982d30518720fbc631530587ca0fa46205239a3da0e227fac013003602d2516c30b060e01349a646378046005407a4555ac0240020bbc555080a18dc2aa848106ce05dc13283d70f8e586c2378a2d0cae48e20d3c46f247105de08b81770c6e586c3f4846f0aaa0d9c2408ff5034e0d8476495d7254f1e5c32b9632834f069c08b81770c6e586c237855506ce12047bc84a7145a195cb1987f906ce195cb1987a30fd211bc2408ff5089e0ca419292492c6207fc31585650ace133c2c54a2dac3611bc31b85550902045c0bb87e906ce3fd495341a78c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c6ec47b789f213ec3db97350f8e37223dbc7b70d1a011c2268441089652843e083a90496364c6cb944f05f20c2aba1c6ad0d5e5cb46f1944f1be95d0609881feae7f0ad41568d989a0b0ad41568d051b315ce6316844703f9341613f829d055a0ac468297388bcf1bdc2f387baae7b360c0358dcaae7718b422381fe9a0b1d6c6bd8d9125f634bc6828da3076e41fc6ca93558a2a4d52682c75b1b224bec697875b07ba17840ed8d950b8641fc18883b10bb6367c2b88d051b2e04c44075739855a0a7415a827f124236646bd86df25b6368438186b12612364ab9bc7c71be15cd63f687eb043a12e436986a8ae671b7436f8d80ae6336bca278daaae5f37346df84fd19b95cb635886af1b895be623596f8ae5701c4023829d01715ca60bf940503095c9e392920495b31ca43938ad8ae4b1ac427d92caae470e0c40e52b58ca64ad42e2572189420d627e0ce3b05220a2c7e0571f82ca291ca88571d841210e2b8dc4630e4e4812b8cc46923a54f56237865127a95c5e0b282071f4623a4a6057158cca11fc0fe5713807a1af4117535f80de01149af55cb822e161a731d5cb050e0a047314c378b5a30dab88c28121315c3e03680b6a8f300cca3c570d85ea0182049c02f023e024aa96c2f52a594e062929380a5131b9c944570b876256eab84c3851ead3f5e7e28fd705063902b83c041045d4a1e943822eaacf45fc1069566ae0b2174b81c90d09255c063298566adff14f416f8bcca0af415c7308e89050239aa82bd6ff051a0a1c82b56ffa0da0a0c84f56fda232422c14090baac6b006cb1a56fba84207ba3fec46b0ff946de31c865d236e235433641cd88fe0732b7cc8090ffd547e23682312a3d53f6236844929f95bde325866b23ea3f22b7ac46b101212a2993c36708064c9ab79c4590e4e4ed4acc56f18f2e5b2ab77c4932ddb1d8cb75c93312215a164039684add31bb496f479f8e6e1e7c40153d3a6fe1dfc9e956e788ba07c286ad0d50a0213fc86856e584860914007868d1195588e45f8428a6a710249a955e58c925792a53c291294d4e462389390a93b04d4b1153c788324f1aa1dc03d28754dae234949c8b3f11749b5437186e2167a2f2c07d0bc95b8e01980028633224c18c487180d621c2407c075101d476e38391daa40b18f490253fd80fa4ff2b6dc4572db55b862ef96d4adbf11dc23a8c10adbb11840f9550d883a543241bc21f106d5b6e2ad81f2833f05bc0cf56d98b7a0ea2b6bd1d527b1557e42e94a5019e11b4aaf830aadab01f427a56d38032003c07956d18df61aa286ece8109f63a0a86ad0d509fa437287dd0fb09fa4402b53d6a709b55b3e22b924aad9b39e473984fb1ce95ab6b5685c4ad9711bc40156c9888610ec1d356c78ce65b1691d8428ad8714f4766560782a605fa970d04f252d4a4623392909fab004c1b481732c0d16662cc92e09c7f38fc7f7828b1fa9165e1b58596ad8305fc1d556bf9bf20bd42b156bd88ae07ca2cec6cd0e8d067e2ce819e8b7716ec81456bb8f5a136445286cf07555ae636186c7074d5ade3629358ad6b321406d8acaad4f0154b5355f788da57daa65c46129955ace237878f10053b967728fecad63087410f82c2ad5f11d492546f98df20f4ca54554b843a552ab56c7ad07555136076802aa5c30da4970419f86d2067a3c8c68d289916ee72385012019165e3c885968aab15547e245b78b7616da0b6c46d02d95aae0588142aa97087c15e550390ba52d2926c46d2499427636584d8a0d70114aa580ba97cb14f45f250559e0a3b3408c8e469cbf01cc02380b89cb30e5ca8148019cbe415472c82850522200282ace5f05260a244004e599cb20a2c8284e5f9cbe4154140828d1001415684e82831d0d397e8359055050e397ab54c669041a12b41038a7ead4f11b402780532a3d424e224843f07593996b53908f21260a4c73256a7ad4e39e41448e70ad4f0a2c14390c6ad4b1a642d0524980ea01dc9244c838c7a18ec6415539a38e54e422756a380e6050ab50c82d085155f622c957d2b2d5a7e4758672ad3b115422c8aa2ad3719742e655178032545ab4cc01b001e061243ed4b510fa5662a0bc0ad282d591607087292c895a5e3948884aa1701849f592cf0ac54db6232885d23265294a8580cf26d949c63939270a5eb00d497a4065881e09940328ef4ad2b1b3412556938e8a4572b48c6b904961b342af5305a60a2e3c5c183e3172d568620d95a09dcb3b9473b568f841228aab43c77f02d638aa652c0111949558e7fa95c2a9bf011c05a53918e721e4c3fe4b518b123bba0d9cb510366080c1048b652966324a5a8c1b316a24c861048c92a2d71d3c87a4b518366080c5b2847f272206cc1018b6508fe501462f8cc317f62d44393916b084602fc2538349087a2eeca5b8c77110a05ac5da516b97f61c9c3258c31059639a43bf8bb48c031174322916a852f11641f1937f105a49a20e6c6672ac506ce0bb8c5f03662eec0e68c9308a65a1c14b94ad195e10e406d88611086049c046808929be328214bc17718be324c1f784531986192c21496472cc222dc45d8cb916ca21748c9887b12b618046508701011a0a5a0e6d68703662eec0bb8c5f08ba0734a568caf0872036c4308843024e0224a598b64839b11fcb4384690366129c1f08cc302ee317c23f8bbb0846) (ReplayFast.packedGroup 6 0xac4223844b2e725d54000814d04c20b146c2973707ae37bc2878dcd047601542b58513067e348a2b5c7e9069e14246fc85bd0bf6341211dd7371bde0edc31986271b7e08ec17b82f51bd2159c67d853d18d908ee03e8def0fd61fa42898d23126a0cfc6f68013046e08ec3d286030bda06d2289c14f0bbe075ca78433f839224d44ab8ded06ea0cfa287c27f2eaa00041308d85029a0ac4b9b8def013621dc979805d09c6143c6df972f006a144a287c26100020534baa82b1058a3614b9b84e32e6a1bf428783430eb1143e6f786b906ea143c4ab4513812e143e0e58d5084c31c1c10e86c7010e0abc0a697550fda1facb9a86a904c23652166c7d91bb10986223844b04c213f43e583d71b461c3450c83b70fb2363a130c7d91b91053600082b119ba0abc66940878fda1fac25d964a80035d54b9c82b10dfe0b14287800119a2335c0438cd90bbe01f41589759240d030602682f502564ab2043c2b104fe5c9435884fb00d6257467284b10dbe08640c487e31246248449391f90eb6498412f927909da0c441d883b30b8e19842ed8ce10ae215ac3a88cc719b6246c03a9293026646bc2c98cc5018200ec40d8d6d24c61904a5c88fd029a0c4c16640018a1e0ac437f82c52eaa5ce40c4827f0fc6000436e805f09fe021c01a86b12e4a3bec4918921039647e43ad9261266e498c27686410b2214b433088fd104a174404d8d3c810f13fc36e8d7f04c2371c04384ff00be1b7449089270eb64984979825f24f213b418883b10b8e176c6e185711a1201d49498cf51a8e072c2894261813649dc13040018a1e5ce40008dbb20a636f2130c6df010f1d74b018dc080035d54b9c827f0d6214040008ced04c247e4491870304b65ccc0438d8c84c309fcb9c9755000233b428086b1266e168c13092f3124e1c0c12d86891b16340cb918d1684c309fcb9c9755000233b42808d0719fe09846c583131a2d098628086b10fd60174130891f076207242f38d1e9a0f1ac428093370b4609fcb9c9755000233b40a78d0300ba098448f83b1036e072c6a585df29e1340e0a780510fda18cc3168627043a36046c684bb1e8249b43058239030533b628086b1088e112c3d386db07ae1c0c491892123f21d6c04d8d811b1601f41898d170bbe0e8e0a781d70369000628086b1006a09fc3f687eb0fd21b4468386db0e06248c490892723f21d6c979933724c6026c2d185370f4a08dc11883a30e8e345c6c381c9288e025c0008ced00b2045c9568d029a0f1b4428086b10fda18cc3f5862d0c4e1fa410e8d0709761aa493686d70e06248c49391f925e64cdc67f85a307461e92683c7c11bad33fe6c68d2b00ba33a60e4891e90e31ab477d450f9a0e4dd427f975504fe143c4388ce91b161f446c74ce9ae6a1bc46c686d70d5e4b6c3b58923127e33a46fc85191b0533a62d185bf0f0a0e0c68b487189c65cd437f86fd0f82362c3578d830a324ea46fc8ced0b7e00bc9068d168a1f4dd4683973505621bfc16297552e72143c37885e10f825cd436b827f0882112c43894990d720bdc17a835119fe33ac69381b719d1349e27f874f1f0133ae017803119d533fe6fe92eb1a4d33a627f85711c064b6c4908927101e4bcc67f8ce90392144a701c75f1be921c627f814f03ae16fc6fc85191bc2378c2b886af1a1a01d4438450f9a0e4dd427f805f09c65cd436b82b10dfe0b14baa827f0dfa50dcbab8e030a1e4b6ababc7d11c0d50de27f805f12ba1ab435796030eb237d41a186b9286e0dd469281c912ad4dd668382b10dfe0b14baa8cd126ea1f44673537580d65cd4158827f19c61abcbad8df90b4616fc66483832eae339404c876b26e95d6e28c8cdaaeaf1bc4bab4d07ae6a0ac437f82c51a0e3364bacc6f32eaf5d2c6704d07aeaa0ac437f82c50a0f5cd4b0185071b02373c02e86ad0ebe374c3788dd712ba13e46fc85bf0b7a347c49a8dd48a0f5cd436984b90fda18cc3168627043a49b437985071bfe1d7c0064507ae6a1bcc2838df31b121ab402e895d09f237e496a85bd1a4e24d46fe450789821d7cba88ddd0a0e37e496a85bd1a4a24d46fa4cf389fe017449089270eb64984979825f09da0c442e387591b6615c468380750266203c94981b70a2633ca287c50f12415d561589757058a36b4baa87e91b7236ac33f880d06921d62babc2af1b215d566d9875f2c0636baba9c5010e05511e01786ad288d4b7629e9262925b003c0288d23125a4b72ba8cd831afe3604a458d86ae9f01744ae56038fda1fa4b01574d8fda527aba5c7ed0fd21d7c66f960385ee580a48fc501123d34de02e84bb0fda1fac10e97350d521aacba5974d2e92525469b574d8fd65d32ba5c7eb2e965d36ba48deeae971fac2808dc72e9317743dd574789fe14046dd5317a62e5c920f5c6b103d55d166e484fd19cd5cfe33f84a310195cc66eb84fb1b8d4b5636992d485630ac4b9c4d05901a1f82158cd0509f20ac43dbc5df11410ac6156829d05623414b9f827f09f2011c3db97451bf2470c2f085bf2e615d1627c97432e7a470a3dbc4f9008e111c22587b707ae52848e197312e7a5d0e6e584fb1b795cf631684472e815cc6b9984f9008e1134220844b0da637e426e93090b460ea412580ef06161c6ca278de52e865cc4b9e8d831a42378c1db876b24f20e0c9ba47b78f6e)) (q (ReplayFast.packedGroup 6 0x367cb9d800b0e9e043c60d419f8c5a111c0cf97410002067c29286b4833f067c48fd60319a5067e0cf82cd8002149441c82cd0d6b02f4304858a859b113422086b4833f1f64673402199b613f46de400b833e002c00081a909f237e428e891e8017067c00582cd033e00843ec97449283000431986272c0654b42b3492d800218cc31385610606157a48fc44108961e74a40419f833e008400584f92e5e37e46ed93a90b7e23f667d8d2303d235420cfc00b0042213427c8df90bf6067a426d74719b213ec66b48259a9613fc666419f833e002c010951d0ea11f0eb0184a28ebb12b4b548a87040a2b1a3a8ccdb09fe372a0cfc0210c5a111c3a884ff09f6335c0cf8cda8ea3002c010862d088e33646e585011b76067e0cf86e5826607fa35ac13702760c2a131c33f0f590086223802100da18b40f5c06f0401067e000823b00c10086023800b00020084349824909f202ec05c84b92e7a13e4220844b2e861d443ea8dda804313e4000804701761104225802103d606a2010c00109f2011c05c819f004202ec220844b043a4de40f28263278208a412142638002011c27c80bb0c66113405c819f04c607949bc87ed0882189c3f4844b019a158409786b52c32561439f830a84c751ec09880cc833f000402384f9089618c410e8262801713e4000844d0c66112c318821d0976002c37280471cbe01cc0cf8135025e0334131c2630055067e27c800b0dca000402380730176397c25d844d0c6608746cb949b0262033401586b5033e491a35ac001089a110412182490d9a0c2a131d2f126f205620f5d3090ea1002e131808709f200040f58dbf0f5a37e43ae9489067e37a400586b50b7a37b23aec0871b310cfe00086330c4e5224b868564801707ac04382631b7e1b4c27c82f919f600bcb9a86f31bd6522c6f487110002018410e82b11b0a086431684bb0c4e1fb4319926d1bde37e42d187ad0a6e1b5c0d4837505b64b542de8d231bda1dac3c2893d128e002448c884d0116002a004c93d1282246441e800901c507ae13184f9067e1c040f5450780fe512a0f5c4bb09c600043f686330c5a189c10e875d0da606a4b9a8df9056249b41ba86f30b461f0c0f58de11bfe16f46fe876b0f0a24f43ad930320a634d20f5c21d0da60ac427180010ebe07aca4485071bf61f746d747c3aea21d7c6c4475dae9a370c3af8dc12c06364a19fc26309c613e419f972d0fa2372219fc001035237e43ce833e8dcb098c66b84f919b65cd43798ce100020184369808719ba1134220948b05f25d2c185426389761fb422686330fd618b4223862708960874372850104c60ac493686a90de61f0c03e807900e6332c1ef8341198e33446728ce107761d723e1c6e50a02087413184f90f861fac3f684bb0d521bcc670974b19a51f0e10e84bb00021134319844b0c62011c72f824725e24de40ac802b2782033409781311b2d1d469bc81e50751098e372850109f21b44366868d0d6212c4223844b20fa4d2402b807d00fe01cc6658cd119be338c66386df2e9a3384388831704c633943e683d50bcd098e10c876b07761a2c43c82628dcb021c27c86e519ba01cc9a48001010e1b9466e84f900e6011c72f84bb089a18cc2258631043a091c978937902b200ac9e093c51b31021e10e86c7010d1b9627c80011bb61b943e68def20a634cc3a893631b0a0eecba687c300f248746cc81330be2162a3e1cd0f1b0a11342238deb06821d7618b8c108ea31f34223844b261e0f7a372c4f920a636b40008447089634cc0e180931b0a0f5414383b50bce37bc372892d050e1fa40008b9115da255c301837517164d343bf8dec8bcf1fac37b974881274d8ca2091a48003000404985e705323652344c05b0386247a2f3c21d00020ac436686fb05320a7c6cc8d9b0fda1d7c3a98d9e8bb737b46df8def1a4617463b5972285631fb43f584bb2da1024e158809300020a6466945939bf216fcb6c409380020a6414f80931b310986b9b8dee829b1fb4900409380020a6413f86dd09fe053436980930eba07ae3f687e91b36524c6cb409383d600040a684ff00be0a6449392f31b2e4ea46a08cf10396024a0f5c00105360a646c8414d80020a6c14c8d91029a13fc36e827f0fc6164c01a81eb03925c94491892123f24984130948d28ba19042c885b30a5a19849a7459380020a646c9456b8f82371a0a6c0010532364c13f8001053613fc02f82992712249c979891f1b22000414c81cb1a81000600082ab029a35ea289c0512669143e27d8312829b0ac400082ab029a334a130c6b10a024cda0a6c001055605346cb841b0a1d053600087d704c21d6c490814d0dbe0aacb96827f2ea6364a130c14d00020aac13085010836364c6cb850f8d7208ee02a844d088208ea19fc6ad0d5e37d46f1948b1ba9098613f80010556053413086df00ba364c01a86b1067e368438186b11246249c8fc92f3266e0c4c48f85a31a3206dc028839b0306053c69781bf1a810cfe35887eb0fd20e7436887a50b4635b4159d1e904b509860a6800105660aac13f87ed0c6618b4313821d09721b4c130833f24da368ca248da10fa6369219fc2612e6a15a41888d95271236843e1967484c3365c49392f300ba09849d48cf1023e3502130c095005e4ea4678423ba7525144185414d80020acc1558d988003) (q (ReplayFast.packedGroup 6 0x378c31387e90c6234842e285ad17d21c9c653493b96d6365a41ec14d0a4e376c6ee883d118f1d7c6f0483d829a20f45c58cf8907b05346ee82db11f2149c6ed86b1033e002c3f6844d0882033c01d853d0bb60c2c4638cc7107a360c145828919b636ac49d8d0d0186038c08d8d4e89571fb46cb8b6b1bba1d7c6f08cc71b060a2c14484aa97371b4400082472796011c6d5829319b512ae66d84ab1b552e2e17a8d9696d71fb43f486cd05ee1d1a49dc04703ca24ea47cc14d1b79067e0a6819f1b791a26930875b0966086483f92890f5224645de871f1759067e0cf8527829a23e20cfcb6b033e056c0a6892d0002189c3f486310a4e1b442e28de30b5a1a22293c14d1bb62dac35b814d001600045c592af19f2149c2ed4b8b829a365a5b5c14d125a1fb43f487e3aa6a3772293d1f912465c920cfc001033e01440a6892d09c6002c29387e319f223e42948b9b0a7a3774a418d968fc700040a683031bba1f8c6cb48f98fb2379a3f1c14d125a138c00580010fd24abc17a86c70a522e8c5cd872d16d5149e0a6892d1b2e149c67c82f50dc704d407c4527829a24b40cf856b1bba00049b28de30d76002c29e85db173647e449185272e4a376a344cbb10e4a2e9a2edc03b25b915ae3f687e92a6909869af81fc83d701b40f5419f9a42053613088f90a4615ac0cf86af0dc6053400587e30f8e371c6db85db19ca5c944918921124e47e493092f30d1123e60cf86e3029a002c0008261174a1f1c2edcdb705261f0c672427d8ebe1fd2130c56b033e1abc3718db91b92357c56380010c5a111c13e8ce6833f05340cf82608ad705340cf856b1bda1f046f7456b829a176c358856b2e59176e371814d001600043f1862d088e2e2c4918921124e47e493092f319a236d46e285db0d1209f467146898dba00d499b868928ba498c2c886610a5a190447c4cd18dc60534005800126ca33446698da71a3a2e942918cd70063017c01881c9012d334e00093650c5a111c3e08db71a56334c13e8ce497171b74371800b171633443814cd380be33a2668c6e3029a33443e08db699a30a4c3e187c119c92e2e0058db50e06176e149828919c6362c2ed8da08dc705343e687dd1c0d1aae108866c8bb7148c09d972a829b002c3f685db0d5605343718dc30fa21f74b96920119e91b8e35587dd029a1aac2ed86e30016110431684470fd21f0c5c5867f101a128c6658cd11afa335414581fd19e65c92668c6b119a633b46684b8b8d6233fa3e1c62d088e000413ec7c303f905365c586ab0bb61e9c0cf84e3001600043168447089618c46f587dd1b5a05343e18d330bd20f6413e414d9b5a1e9c223844b19ba05346c28b9187ae0a1c92e4b8b8d56176c3d3819f0002111c3f4844b0cfe1f44291880d0fba17fc2438ceb1bd637b466e8dad029a36141eb828701360edc43a8b911716407c3bf83f699d71aac3ee85230fa2176c3f6972d19d6340c9008dc29a071fb49008cff99c236cc5638d5699d71aac3e8972d0fba148c2ed800b19ea33ac3ac8db319a6362267acd7f19a6369a675c31119d633446be8ced958e34f2675ccd319aa15a4145875b12425c92669c06b12b9332e3f68cc7865a57a248fc91f19bd2cbe08b86050a6e16223e1c0470a464bc2355c5db033e37c47008dc91b4a1aac6fd91d70f85246e0f28cc48f871ac400580010f864abc67e853d291a230c8fc9261124601a49658d3912362cbcade8d8e965f0a241458db919ce04ec597491b8fda1fac00b80472502339c1458d8e8f870004016803b048e0bd467e46abac0636922edc5db0d561d7c6d296031bf51ad602893a08d57176c3f4867f0fa220343ee86b50d551c466d7829319bd1aaeb96875f1995176e3d3819f0d561a3400580011be21f443ee8dad0bb60144123891b0fba1fa433f880d0882111c2518de90fba36b43f4867f101a36fc00086330c4e0d4c66382f51aa2162c66e8cfb0ace072c08f860b0a7a2a0a35ac441088e1f0a355c19f00021fb43f5821d0d561aa49468017048e1ad438887d11be11c463af87d700024d940cf8ced19a61c44b0182f51b8236bc6928ceb0d625512676c0170a4602e43e8813b1b491c460008cfe8d6b000410e87eb0fda1aa400b8249251a067c220844b0d6a1d7c6768cf507521c4467fccdf2c06334a67ac75f06ea0e6cb96800b19e933b6005972d0ebe0dd4676839b19eb332cb018d191b2655b46d04ced8002067c0408cd32c065cb46654cd3abbe278235ac001002e09241ba8247001636fc6f6876b103a348c3888cdd0d6a26c66f4891bac063662388c52303c202ea35ac71b0c66189c3f48df11b3219fc406835305ea354467d8567023e1ad2355c6e30f4e067c259800b000218b422387e9043a1aac34986cd0da2332c3af87111b7e37b46f88d990ed61f746d68d510bb601446638cdd006a072c4d888d1123628660eb81fc93631b8ca328a18923747e448d92630e4a26c2665c19f001600046f48dc11bea1dac6cd8dfb0fba36bc6a997231a4a2b1cba58cc78a460784662c13b01792b1e149803503963bea50cc7a7088e112c03485711a66343c03a81d7029e06d4aa6898784f20f5a0cfc521033d026e143809a8d6b261c392897a833f067c35a8a19000202040058007174a576c3ed8da4943325042c346b580021b1c9c1973b0266) (ReplayFast.packedGroup 6 0x3e8c32d84eb8b4e22b2257c6c71a9e20f4819423b890a07f20b4c5ff1481040632584930d1214fc29d8a41095e12f425c890b121a244448b888d11ca21748c986eb108624cc7d194a51f9251cc0ad80cf033e1de438d88c3119a587c2b1856712d215fc313897f29d61c74068865f13e204043be876d141a547c4eb816902061d3c18e812505161d920b4c9f108ca1f944ff8811047623c44588a2708ea286a080c6bb103a24640b4874d020213ac2bd46898a7616a4486885d2326529429e94728b53192c249453f8ce614ec520890d0dd61c8229dca410bfe16a429d86890a7e294a2d4c8c7148215fc29d84650c961a6c014801f002e12f425c85230a42182c2ff87e30ce605fc4d4897f0cbe2434a7592052dee21744f8871b0ef252943f380cf141a159ca8f862713ae4e2c04485a91d2914ee46386891482192c34d801f097a12e4b23853b0afe1c4c32f8671121a21748c98fa3294a53247e4947302b6033c3bc871b0ace189c29185210c16266c4b694eb132a547c4c8938b0b523a54898828b214d16a63ee87b08a77290432587e511fa197c338890b121a21748c98fa3294a3f24a3985a9115a14ec3aa453f8a7e290a47eca4108ca192c3f1453f88ca192cb9393f50e4a185c29f46898d12231a47cc15b1f45231e25c900c8fc717d4302860b0bfe297c4d78a530b221f8a41ec67d0cf246e23f1d51102ca1f0e42f88f30b611d56a64860b13491c862ff8a428e27260c0bb8a0e8e234754a3946eb90ba464c7d185ad1f911b8e33291b88da32194a5c46c78cfe19dc33d8d5f23711a2633f86888d6f5604a394689897240622edc5ad0991167600196e32731164e1e3907a8ad71c4c38b833c89571a34a2b439d97020594575433f80e24dda181c05b0066070c1468096859b0764ae142b3a1aa5b32131c4630e4e18f43fa423b868a5c620cfc6b70bb505360a4926a81833fbc1478fe6810f01046b6400b8ca25be2000c001010e06a4220844b0016030428c8592818305340608de2829b1f446f340c18016021c00081a90882112c3bc83a90b7e480c19f8d968017021c00086d309721fb43f5800b250203040a68de10ebe3774a448d96829b021c00587ed09721fac36992810fba3804043805528a21f74060875f1bf50306043973500161bbc0008061018208ec6ed400b8002021c030800b0476365a005c7cd0002021c0d4839d0fbe03040a685190fba002c48d8ce68017000404381a9073a1f343ef80c1029a1f746c787df01820004043851900160a2c5d2414d8002021ca4497350dae06a41ba800b0fd2378c6c18263067e37746f286af0ed6147c284920319b6372c2d1828b0f0a1a2449e40c18002021cb8686d30d6a23f2049d1d70d51021e060814d033e1c6c0498303010e37341598cdc810f021c1668cd88607024c0a680c10606373425587db1bb112ae06084ab0e0a03046d486c7033e1fb43f5821d0d5215ac6ca86c7018236ec0008941255e274c29e8cf68ad7000410e87eb0fda1b1c3548017267e00a4012928d018236ec1438d951b02250478692af106e342c67b83470a7a04644bd44ab80160004255947f1b2912ae6d4844708961bac3778dd717223602181c14d0c5a111c82981fc81270c0c0a68093095603043e18cd88a4f01bca4244ab85665d3467040938606053406080931ba6067c35680c1001637646ca8ccb1b0201743ee8da912ba1f1c6eb40938606024cba687dd1c01024e181814d033e1ab4ba6850d0dfe002c0008447089636cc14984ab124a024c1ea8d351b122e241dc8d3689571bec37b8d892e9e37fa181c14d0ebe067a159c0010c5a111c159419f8182067c6e796031b29067e04389b10fda527c0058001033e0c0c2868ba48607580c00082b119be1c441458d870df63bf4b9c42b18a2204ec72f419f843a067c18182b10d9a366a181c0010c5a111c6bd828b123e0ace28897411cbd067e6c9819f0d62002c9a38d9e833f002c000892323f2366c1818cf10076523429b856a829b1fb43f4892d0fc603046e580871bb6231c0cf8dab0182372c0438ddb029a36f4358800b0fda1bcc39087551b2e0bd41968cf91b060acc2ed419f8182372c0438ddb0002067c6c1807f0ebe37848d88d96833f03046e5819f1bc636f425580871bb61d7c29344ab810e376c36f82190d6212c425d800b00021fb431987eb0c5a189c10e926d0d6a1aa46f28d210de61dac18991871bc1067e0608dcb010e376c25d87ed0fd6087436886a90de6231a0a6cdbd0182372c0438ddb125a002c00087e9033e33e42ce8ddd0a7a05346f18b9b17561c9c5b6414d9b7a1ac429e84b1095636ac3af8de10dc60534390c2930512365c66d92b31b051b8e3f48bab192e0a4c28a8cda8b3b1fb43f4859c89571f746f3419f9b7a002c000804d259e091c1ba86d11bc6067c1cd8d21103a1dac6f287c91bcd067e0608dcb010e376c000804d048e1b446f183031bba36f435884b1125a002c3f484ab177a05366f3814d0f8e37920a6d4490ed61b6c490814d16da26fc38f8918829b1c8439689d112310306000814d125a24ec41e819f19f201341238d97018234342b88527a3ae3782255cdab0526336c3718d96833f0534496819f11f2149c6ed84ab127620f46ee80010fda2dac78c839b1b560a246c18d970ebe331c6f04b6b8a7a)))) (q (q (ReplayFast.packedGroup 6 0x1a8434987431b01342e3ec86a10d261d0c6858d81907a4572685c6a10d261d0c3ea87fc93df3a9414190b093bb0e04aee49c385be27ba29fc80b0a7d20762268d0a8a7f007c012853f084244cc05f83491b0114fe30485f10052007c29f840b0e8f06d4b8a453f8a7e1824302881d0c9e194432686a10d361a4c014801f002e009405f847f094e11a43a3824713ba456c41b870f107a20044e149dda9a211fc302867b0d361a4c00f802525360cac38789dc8a7f1b8c29f40218042372a29fc53f1b1b1994340453f8bf61a4c35286770a7e1f5c3d284672bd5362e01480170c1217ec0bf4d81822a53426bfc28324f5277600f80170c0a4c444008cc7139d24ee321859102ce4f4a29fc53f1275275e000830493a7423c14290c69387005c01280fb0d26091c25d84b913a6275c4ee89c327b603847798eeb1dba4cf47764a5194a2036c4c647218e4228826bdc409103135b61fa96c49aaf081c6a9c9690b3d1c463888a5c9a6b3a5469a8e9c898f043c2634d4f821e07fa69bd4a71fa534d627d8eaa99d31a843498ce90e8520f641e89f50e52292a697c4bd09725c02693c9750406267a692c47709213466105820d12e9343e80696c320553436b7686729a1700041834d0984b649dc12e4d07a256450427d91549a0b056c06781ee9a072134b974b91aaa61fa45c84cff88c2591267cc10114e533d6000844d08820d141834cf38e5243c23aac3450ea933b6403927e99d71a8434984bd097258a42b0856319d3195c3a04ce5841625b2670c4592495337e31f8a0899b714843874cd3a842535a668c585206528a66688a28930712e44c1901899a313945104cc7897612e46638e9f09f6332e27f8e8e998f12ec25c911d0d1244e2653c90b0cd5325e113800297d313942b94baba476123a5d3d50312192e2e31085c49413081c5c549e5941252d44f24b9b8c7e082c4b34b918c7a18ec5254b8b8cda2e26474859e9703194c2e24b6d82c6073a5b5c48303464e4a52fc7010ecd295e132840f057d294ea6b93a30b6527c64f890fb1d0d29163bf8f3894871dfc7e74a23840a598250dc7d50fae3a1a4d8c4671361285e05681e6941f1e5c4ffc46f075127c686e84ff0a0243da4e8c4fd1c91211622f884526fd26fe895853d1de126c61b383ff075126be22c94f493570d9c1ff847b07a9269632f8906932311fc9f749838976409c15a84fb207925ee20d8231075525a647486728a7f14fc8dc49418202295a29fc44b088e1104000894112d228640008d790972372425f8d2d0b8a14fa4b4c3ad03c60e9a4a0c4b91b920004220844b0052005c4bd85a30b5a25046968183074e00046bc84bb1bb212e46e4869b003e10143ef841b1be2232c4b4933c92f712e46e484bb1bb200a400f8017097e25ec2e285ff02fa00046bc844108960dd41d387df08364ddc6f88ce712ff0a4499e497b800235e4220844b0d36007c4a08a0d074e10143ef841b1be2275c4658969850a363a4a0c0011af200a400b8375070a060c696493b897a12fc7028634925b394c1418fe4924b242c249491fabb23f5a48dc90d23264dfa48cc3ef085123f6b088a1e91ab081c0b296fa919b082c33648c9840a26aa463d0af0ae23c3a461c11b023a3842458ce13023e3ad2451c34523dd1b8e32887e90dc520f6392872713dd207600f8017102302dc89980ba8fc711fc9c7476d882a4a423aac47d24e91d36242942a8e43288c2618a2687ef4e6445183f68e2723542d84711942e05acb7346ebad924902363c6570ffd14fe2d6838514191326ae08910820312bc08084f90976007c00b84b9056a1324805900d201e13fc721853f0d8e02e229fc4b9099212ec8058101056a403c29f8673121a21747d184ff1c8613e480691931f921bac0f28ffb03b63e1c2d58fd905463fa2375c4b9003e005c36380b68a7f132425c84bb2016040415a900f09fe390c806853f0e261b1e09d8fe88a7f132425c84bb2016040415a900f09fe390c1ba964714a61b1c29f8f2e8d8f00a400b81e102f914fe0b18603135d132608082b509f2007c36384fd09f640a47248721200213240678137294a4da442e88651e6a24344b286731f920e0c38944c982021b1c27d82b509f240a427e8e490e4240043f78029003e005c0128ecf00761d343889369238602dc79a8f8d036e0524264890d0ce61c4c4c18a452c8e14fc52944c98dd6575c46484c88e23040415a86c709f613f47248711205113268c986eb1f921aec264474d8d421a4c29b853d0e7e40d2390c01f002e079405b871182763fba363c10109f212ec80d82b5203a409c2808e450976007c00b87c70fba1f448128ffd20461b1c05c813b1fd51b1e3b586b1097609fc3638fc7055a3faa363c4bb0052005c0208381273221ac4a1937d0f0a4c2c79842b589760ad43ec9026856b1b1c27c869b0d2613f43ec8e530f961f543ef904d20961c3c804827f056a0aa47e98fe52b72010483f919d27311b1e25c87d920311a2628095248a7f14fc3e881b28a7f12f425c84bf0ca617142b3815b0e3614ee3888fa282d35b5ca5a410182d204042578a410a7614fc799860b2bd914fe52981650c1626ba29dc101095e05a452996470e2614ec52084650c961fbc3f286a10d2600a400f8017004a15fc52286590e7e14b49fa872512b2258c6a988632372) (q (ReplayFast.packedGroup 6 0x260c4cfc7cb1c0d260e223844b0f4e0f5c92e41df84fe00046bc81df1b720a341408ce71b1e01c49bc41df84fe00046bc8da503be339c14887df1be1077e0ef8cc51bcd25d66e48dfb000235e422686330882189c67e830d0ace0b7c5f241ef82ca07ba4b6c01706160c1c062921691fb112421f83a49193089c1724795802e039ca2647118e223e1472081bb1e591c4678f8e1d037238c21cec163073912e600b86cd28b5092e22993c2803f598ca56401789721e5400f8a6d002e17dc125863f0cde2324486885d122e22fc31f8795137e005c388845722fe1074237879702b60ea41d58367143e23f423a83e913c208c4acc89fa91931e5467c48958d623bea3cac9bf003e08345364721859e00a2371c10f11f512e63018016895f036cb1f401f8c12005e25c8a6d0dc612bc00b801f0412349a371c4b914da005c00f897512da0814257455f8e3634322aec639249512fe31e8ce08973007c51b84570972007c00b8d19137a29744b495108973007c00b8d19137e12e467c44bb88ae18fc92544b98c7e12e425f86550f2a1714249815b25fa243215ac10f090a04061678347067900a624288948043199c2634017804229b4080801f097212fc31f855d002e17b412589830cde1f44486885d137e45fc0ad85c50caa203200bc02114da1574080801f097600a400b84b902fe157c4cf8a2702ca3cbc79884fb056a3cd22afc02114da1574339890d10ba1b8c8bf4021820212ec2f8855f004219f433d84af2282139446446e3937a059452e40219b16157c08086650be212ec25791b91192111c96084e51a3e00840f48cf6804304b409480208abf040400f899f0bf6007c51386650be213e425d8d8b02ca157c390864f237228a468f455f89f2007c25d84b914523d7a080c55f134629b430286e3020228fa4d1c9bf0abe268c32d8a410c7e19bc2ff89dc9347157c26389d30fd246e432b86550cbe268c4eec90d10ba26f4b028a5c93a719cc48b88bf140a48f453949a3972219c22afc55f003e181451082051345008625d84b9004126fe00f8a369283391c7ff81c91e65007e00f89bf1281009623281f4803f007c234802513370d4c9cf4995900e4c024c6c0ff1dfd250600f802526d6201c67c453fab1a57aa012c98d0a7e25044ca89bd0052005c01280f519f22944403968502fe29740b28ec2932b007c67c8693900e52b229fc9410a7e1a4c53649418a7e29b410594b319f120f604481248d4b3c4cb4190f48d433f8c82283171e110ba6174866c8d27081c672401f8d26007c4df46938a7e29b435296850c7e1a843498741020227d4b8294b52dba292c0678d2e8d4b14fc536863f107a197c35289d31282195c4038a09034e2832352c53f14da18fc00f866d121a217435289950cae201c0d3899a93a714fc536863f0cbe19b4486885d2a2211844fd49b588c2544241ec53f14da197c35086930e8618fc00f866d121a21744da89a90cda24348c9883d28e629ca4dac99513c926a640394ae932b167ca6b89a892f354f41418291216924b64968fd2906f0f1422746a5932a5c6c4da469bab36243225ed05b13a60a0472a44a5865625e2125c65d14c903de23584a4803f182c00f80f70a7e162a00fc4bd06aa57bc00f847d23c610fc44a401f897a451c3ec84bd083e02b41aa869b0d26007c00b82c7058a092c8b89208897b1a9440384bd0d4a128400f8029002e00941a6883701ee04ec34982470d421a6c3a089e11002415c387857f10791a9625e80f7026623ec07b899108461a4c34d86a529662774a6787bb19b61f824eec6930d4a180c3d2499188ce264225ed301100e182c29f8a6d097a27ac51f865f139f18f44e1d2ed04c512f6349869b0e1e03dc25d84b9056604c40ed937081ef03dc30584bc81ef03dc4dfc53f0abf29b42aec207137903de07b8ceb01ee26fcaf784bb203640b42b88f0502563fb225ec9c313d603dc4df86a10d2612f425c855d0abe1d04067853f14da18fc23089cf03e62174486853f092629b24e7c53f14da081ca5989a28abb270c4f580f7137e57bc310855d0cae33ac51f872722ae11fc6a789fc93871a6c34989c313ba331c4e7870e93bb33ac07b49c381ee33ac07b89bf0d421a4c25e84b9026a04a44e1905d0abe364c3a049cf8fb244ca4e1c0f7137e04a400b92f126e126fe25e84b90ac233a42b14979a35a4c7a07bc9c30d361a4c4bc870f084226fca37897901ee0a9487240f7937e51bc4bc80f70576439207bc9cf097226fca379125097644ec4e182bd1d420d5427e80f6939f26fca378979055e43924bcc6a10d261d0c4df89c3097612e489d9125229a13ec07b90e5097644ec25c912509f61a4c014801f002e00941a68355106e091ca3a89ce81ef28e44f58017004a03dc95f8978937f270c00f8017004a36046858cc7137e27741aa8349238611fc94e49dd9b0227724dfc71b107a005c3498247137d36066c089c30d361a4c41e870f1b2711ac23f84a493fb1d3c4fe4d818e36270c34d8693107a1c3c15789bf900e26fc0014d0b93d61ca451c49c38d421a4c25d801709721d0c68585291386000c12382ad21ca277695495ef21cd270e35086930e8626fc40384b90976342c35086930e8620f46c0913b224a45343ee87d1221227748ac49bf802e12e4012915d01f626fc4e18ef09b03) (ReplayFast.packedGroup 6 0x27ac4d18d6493d7000414782891ac127961f1961093c301140e9891c93bb378c6d58d310b5634824e9c343068e02e24d1c28f050a35f24cfcd45070235624bacdd5070236a243bcda70702371204cc0a30fb202622f0c0011b22358c1c08da08b8300042e08d651aea0e0c68a45c1a4e60e041c28d1a87bb328c6259647193902666cc80011ade15a46d680a3088e112c04c8cdd051a17041618d850bc20f7443b8def07ae0edc5c948779b0a00046b780331b5a0a347a08d3303860ed43de882f1bd917862b48dad014602642e080011ade337414682c317491706316844703fa17042ef91a48b8301ec10f80011ade33740198dad051a373402f83dd0b8206dc04b883124564e643e88dec8b8336b41ee8cdd0bc217021eec0011ade3374019828d0fd20f7433f87d11aa220346f681cb090e0e0497393988bc30004220844b10ee17849d383a703d7014c0f545e1800235bc6d6844108960e942f04877800235bc6d684412b4e053c2f0d4691a45170600b8cdd1b9a017c0008d6f051a18b42238dbf1a064bd4691814f0b8233ec025802b018a07fa2e0d73b1bb604cc6a881cb023e2a0204cc5690c5a111c43b85c101323c0c0ff4099800235bc6d6862d088e3614140891d002601140248d231b7e4d6c433875b12ea570c2f08def013201ac9aa8dcc92eb36b40008d6f1b0a0a04223844b07620f5c83f8f411b99247603780b7122704bc0ff45c190ee00046b785691b5a028c220844b1a6617041ba83a7074a4e9c0228dbf123a1afc0208d850502019c11688670eb602643de8dee8b8321dc0008d6f0ad236b4316844712260e041bf8ded1a4601142e080b7025e08022e0c0450036170248ec2a326b9244e43b856912260a8c6628dda922734cc6d6844708960f546c283b5163a07046a8487783b65ce2407c05d28f11efe09a932a8dcf205c45b45e780021acc3578d748ad31f7405144efae86376a1eec7511bb50c0e0948564810f1fa40438ca283bf1d3c616418d8e9e306a051c0a3031a37c2043c04123f248ac043877f0459028e05187cd09de0c0c6ec80a30c5a18c470381df19ce13fc1ee8d390bd2172c48e8b9f0dce363a1eec3031bb2077c67384ff07ba00046bc84ef0d66179c6c792cb09fe017c0008d7900661b7449089270eb64984979856928ba02542e38103022e203c68845e78606376405185e70dcf0a846d245e789fe2e920efcda5014607940ef8de689df028c0008d790c5a111c1488da519ce214c0ff43dd814618b4223958c8607379c18190531a710c0e31684472b55077e15b8cc4831b1f7c051cdb90146339c18185e71be2077c1ee80011af21acc146803309fe4b2c491922b0319077e0008d790bce37c4359830303be36e40518ce7051a381c36d86e7261e376427f94a7259606dc0e181c9124234e46969261029e13bca2e46e78bce381c3f08df11b7200046bc80a319ce0a346c782c30136260c43985012456372483993a71a59179e4cf80170606077c6dc80011af2028c673828d00661fb422586310faa38149cc88670eb6026c6c7821f0dde476c46543038606179c6ec91a50df6111c22596e128d9179e00b8303043e1fb43f586e71be21bbc35485e7054a36920c6c18d04591b9e0008d790146339c6dc94a70396357a181c3b11b7200046bc80a319ce0a3401984470896363c1eb83d51e821efa0efcdb9000235e40518ce7051a00cc223844b03be0ec418186e71b1e0f5403e87bf9bb241fc439922b273238143df818d2c7637c2373c62d088e01dcaae45e79b7200046bc80a319ce0a34220844b0d861b14b5c8e052e8a0e045bf4303888e112c1eb807b07b1077e6dc80011af2028c673828d0fda1fac316863103be01fc03d8dd91a72070c1818e070bd20ee42e58b8d18ce09bcba284ff251a1b146f8430380fe376467380011af21f2ca538df083bf077c703830307bb179c6ec43039b1e1b9c0ef8e071b7200046bc80a319ce0a3401987eb0f8238149cc88670eb6170c9ab8d3900ea178468887bb062e1bc470041df9b1e015c6dc80011af2028c673828d00661fb404c887324564e6470281df00ea01f46888dd907ba15c44c18e0128c60b0a0efcdb9000235e40518ce7051a00cc6c78057013221cc91593991c0a21dc9798d3906060f740ef8dd887bb4bdcba241df8c5a111c03c82008147028c6d2418d800235e41c087c11c09028e05181df057637c44d18d8f12ea379c09d8db9000235e4223844b26d234b483988670eb64bec69c81db2386004c0248dc909f637641ee85df07ae06d2051c1df057637c44d18d8f031a25d46dc80011af21104225801b001e028c039806f1bb234e427d89131b9221cc97b922b074e41cc69681eb8b7e060a0efc62d088e07ac6f3813b28f6077c05c49a39bce04eca4e855703bf33f40228d2d03d2357a0c6cde7027636e40008d79089a18cc2208627089609fc0ef95c5050234b41d28d8f06fe5274038920b19fa06346fd830d0ace5bfc6e449759bce04ec6dc80011af2268c13f95c50502363ca4e8071241606344ba49a39bce04ec6dc80011af2110422589a31b1e0a8c2ab80451a5a0e949cb49a39bce04ec6dc824d13a637c415d89a293a736e40008d790d661b7c3818923124248ac3ad907325f634b469c89bf808a01bc0e980b6937b01c415193789347))) (q (ReplayFast.packedGroup 6 0x184b0f4a0daa5250724fac47128d64e448fd8733033127ae0b183f12a5207b24f0c0792439277631c866e9347164432e85ce933f193c2c08680930711aca38497f8dea0cb42c9827692eb1b3c40146838e2a031c29a4017802e1a0a0e6c017039905b600b816c92bb005cb594951802e542248ec0172a7121de00b906a909b005cae64825802e41a23c8c0172bf11e3e00b954c8f0b005c98a4751802e554237cc0172a011aa600b945a8bcf005ca7345e1802e53622e0c017287105c600b81708ad3005c3c744ef802e4f02225c017243d0fde00b91da87b3005c94a4199802e1aa2015c0170055034e36f805d0d660a3401983d924f2066404b83e701a6096a0ccc6b303310f6636f86b3051a2542158c7ad0a8a406c6fc87ad0a6618ac0d487b70b3248dc03c81fa84c301b40fd400980121e1210bc1312b0d065e0a781d70bbe53c424189150df2028e202924081330a6410b4093855a0ac2043c0a30132024c3e387d107b2021c2f09730810f0f6404980990ad2021c0cb80a309de19fc2f382610bc22132130c9a30c5a111c3a882610f4e112c22383d7000211041d389a30b820fdc1068b828ea300042258441074e189c3188db51b4e13ec6d4807326f217142e0936f1a35179e2f384ef0cfe268c37f8001088e1fa422582c3057e04ec3e3858d101a0f5c29b84870ea21e441fb8d651b6a346c6d3803d287647cc2ed47918dfe000416182bf088e18b44f081fc87ef00042258441074e268c31386310b8a17043c88d151a2e34a468e8041076e0fda3c8c001038e4cc46b08d671aea0edc61b4751800236dc6bb973100e64da45148d2a87b315a404c80870dfe000431684470ea201243c882bf07b207f23c8c751118a5ce23a8c001089611042b483a7014602640438093032e13bc33f89a30dfe0b0cb9c86f90b822e0c10687b713e91be62df81d7263513be27785e18f6e5ce2277c6ff0c5a111c6c1875109de012498485e107b21be40f089dc8df31d4437f84ef2612012431986270fd21be43c880b7026a0d5440685fb0f334ee42b284da8f23000422584410ea21bfc2779309074e006c0f589dc8df300042258441074e1d4437f84ef009202ec00d817d13b917863a886ff09de00043168447057e23140fe43d983b624720cbc569010e028c3e88001089611041d384470f8e0f5c69e8d3b1a8a35744cf83b71875024e04380990ad2028c0498197000234f469d8d451a021acc031895d07b1065e2b48099010e268c37f8001032e0b0c04980a31a7a35144c183d98f8e35720cbc5690132021c4d186ff01460004220844b00da0f6415f9379032d0f6603680930ad20004220844b025e4da41d28d3b1a8a344c1bf8c4a8127021c04c86ff0ad20004316844703fe07f4af1809305860afc0ed891d025e0044181834902290c0e8d38b3704062b0a049c5690132021c4d180a30c5a111c0fe809317420c0c0eb820715e10c0e22080010896065e1d28b7f0fa21702049c60915e208144058b94810f026437f8569000211043168447261e024c1818087032e577c16383d900f609d42f084a323462e545108af104262e822f0c0871a810f6604380990dfe15a40008197058e024c3168447089627ac03b8200832f18b42238799010e0c0c04980a30ad20264316844703fa065c987800107b209fcb9d86f919e2358c6ca80390d664b2c491922b045a1f442f046f9808646f21ecc0710c5a111c13c92f1017a23140219741089a110400083050dfe18cc31387e90ac21e4495540878ad2021c18180a30fa200042258441074a17046254087814615a40008441089626f404387d1074d021e41280a30ad20264049830307b21f4498785e7000218cc31686270c6228340438d651ace489c5638cce810f18b42238a0d2bc61be42f3897f12ea21dc50c8cd51b6a36dc1489449010e248a50cc5e707022b1c671497f964228646d48cd512fe369a50cc28f0396336499e8cd6941b1bfc00092d31a9634ec6a3899f26790f66223844b00a616fc9ac868d104a48fc00d814f24121f1c1ec48258c5a111c50c43038126028c2b48099261e1bfc00084410c5a111c3f4844b0c62283451387511a061f4433f83a7101a20943e3848713ea014c18185bf03ae4d641ec868d2d3248224fac001147213fc6d48d6913ea347c0e59330947300046678cd5199228de1478a29838e4cc2513c447089601c415189eb03b6231466284ee941b028c506867f1b2d28362208569088e128c50641978fda57a2049c09306565cea049c0a30ad2026498786ff0882111c3f480930946065caef880d1443000422584410ad2028c3e883a701321fa433f86090be217ec3a88af1173e2e745bf893b1745287e2c88a058c864f4a0cbc4470ad211042518093014611343168197067a1fa44068609021e02f20cbc19703fd0c0e2df923f0c1a053c2f44093814615a404c826704d2024c2268447067a281437f8001058e112c22087d1074e128c18181e1030217ec5064303802e111c2b4844109461fac3f6821f0d52000422580a30fa20e9c04c930f0c66189c2e08a0d0c1217ec50f86cb009202dc18184da943f1bfc2778c4a941b028c3f4880c940b110422387e92e7d024e00b87eb0fda087c134809293fb012426d49fb869220324fac0011b520a3c6b449eba6320f6413a49a38002) (q (ReplayFast.packedGroup 6 0x1f64b2d49ad8c6e08344d649b38c7a519a4d3c63d2b2d156e22b855b2c09268618b9090933311dc9254997932e266451c8f9c93330eec51f908e932f433451f8fa09327087c10e90652e22433a4c2c98513e61c944f6498f882e128a4c2c7270e5229224bec727138125c6087833692d708748324811843e0874408965b097a277a408c7d9017d1e9621180b48e8f11fc23591c68c6f081c1028a2a82fb18240b386950d4e18dc2fd87a50e8e00540138183101605f44cc89b3134e1dfc3218811131e1084aa5913306920d3c4b5899713260b2c5d08b9d1cd120464d9877f043e0874b43816b1e860a0c7a34747802a00743a3860501751d1e4058015003a44cc30280b682fb005430481671016007430288110c1205f42fd8015004e060c2f887470fbe1f2c4e48f1f0e2207043c4c1c71c291d1e0b3874708425ac23a3c01d0c12059c01385f10e8e18dc0b385fb0be2202c10f821d081649fc400846913b627544e389d924e227020bec16712e2181440591330f12182431b86950d4e08742fd87a502fa26644d98993134e290c4c7417d804e00540be86950d4e1e944be89a10d2a005400e84f9011e02ec9ac8a0692fb1a5435387a513b627544e589c692e31e2430486370d2a005400e80270d4e05f42fd86050f4a02dc4d09359140e25f40458971130925f600a802301e6009c0be899912d62e74a6d89a68f13059c23480270c12059c405927f003a17c43a3416782ce282c30486370d2a005401386a702fa17ec3d28789142a058c79c877f14b125c64b889cb12f9272610f801d004e088caba81b482cf17ec50580270c1200540be8637145e28444d981631e5a27244c281670fba2bc20b3c6371492284430489b30d2a00542708a5502ce3cbc30284c3147928ee4b08965110e22fcb1c84310919282e5058a29840a28ca505c6091371281e10e8e431c2e4b4472785ad1415268600a802703061a5435387a5134228f45038a3b1397059c52249c98c1228a44e58117043e005400e821d0fba18143ec80b7058620044c7820f1391272e51481170c12087c00a801d004e08743ee85fb0c0a1f640c180b7144a0b0c4e489c71396263c1f8808b199133560fe84850229331e302935894531824514820304122672514c5fb0c12009c00a817d0f125a2c52c47898c121e244d34a259f8238ec7ef82831f9525be34e8695043e08747e98fe5050a0a0c81e8ff92702394a4adcfd320120dfc4b748c390ba464caeb895b1f8922c646188b092ef1094056954a92df0e04abb47898c6e2664b2389b28c6f17ec2f88637100a1a9c01385a10ca21fa435180231b1a19dc9e646378bf61a5400a860526b2009c3048183100a007410e80b70c6e1e244d08a2912ee080c7978eb71c2e3c9c06d80d90112496a3c4c8050c12009c2fd86370c0a005400e80b7144a1a742f884f50d2a4d640c1821d198e1e244cc896b02d633544b784fd1e5e047c75d496f9e62047c75e4789843a1e240b38cd5011625bc66b8f31039608147aa842112e5335e27f84fd1e5e3d8c0e587df1ea533567108e1f1c3213ec71287df0faa38741c08e2a8f1325c40458788998f182401385fb0c0a005400e80b7144a1a742f884f50d2a4d640c18cc7011e33544b8878984061e2266ac08f02ce0fcc7108e1f1c3a13ec3ef8e24998f201430480270bf618dc3028015003a02dc512869d0be213d434a93590306087c10e899912d602340b58e211c3e386470d8e0909f60a045ce8a1b276128962fd86a7004e17c42d080150c12060c30288050ca21fa400e821d134e282c51d8665106e18d451283f1198e02dc4be808b041e332696887d71c81331e351802315e214d231bc015004603cca56863698cf1174102965c986f00540138223043a0e9c1d2879d02fd2f9608b821f002a0074111821d00460ec45f28c3704fe319c66387791992120c1ea8cd5074e0eac23380f303a63b1476380b70d7a13e476482bb06ba3b3c18886df1a11335650a8117002a008c10e8be518ce331c0798ec507023b2a667c0f31d9533266338c37022e087410f82bd0586088c667835d09023322667c21f044611ec664c7cb07ad331e2418cc7043e319c11187c107ad331e08b801500462f940798ed298cf103c61bc9df186e2f9408b8015004603cc10f821d1d8a3b1c1408eca986f2f9461b811708160d847644c37822e005401180f297cb03644fb4ba18e4e26ca517c9b314220fc45174a43844e290a5cfc0d913812e7606c899295b30f8c91c4aa384ca490254fcad9153e1c945514b95972a38cc7d281c91e412e565ca8e2303863d5a5cac1bd03763a125c8c33d0d520cda174c2e902492e3600c800f01e9253e5238fa2906f11fc33295e32e2a53443f4846b27ee2024b7a84a7129e20da5bfc29d2b752cde3f2864310fd2bc6332899e958f12149604ac3890a043c0fc4a8188fa0d248c64a738cba2772536d5c30026470a532c0d9279e50b252ec459276a124225cc2cf0971294e1678101068e12e619b91c509720c12528c4e50b9d292e38d8fda9483056c42e8fa28603199448142f1840a114c325965c802f1994960801703f90476322816b14a502461788301089d016602c811d0396024251fc3b9076a425a51ccfa1076e3e6a514c163140d289e23393fa94431a5c20283670d321a342f34a198756) (ReplayFast.packedGroup 6 0x13e428f8e51052600c4979892725b641243e8904c81330264284cd1320761acc3578fd11a2e412204cc097200e344c81d8f3b007a40947fb95471ca201242dc403d812e401c7fb8d1320763cec284803d1fa202646fc8fe30b7a41242d581198f6e3e5201ec509012e401c7fb8d1320763cec01e828f023239440249309209216e47ca85ab037a3f8c41786fb05465c2a2dcd1c3029b04ec81841198292025c8038d13207605347f1811901a50536284930e8293025c8038ff71a2640ec79d86dd0dbe1b648128fe3208a142404c8915234a4acc1968fd11f2a171c7288edb20e6016c0dd81490762523a04bcff71a2640ec04b86dd1a36409204bcff71aba025c7f182a1029a3f4402a86d3251602644768247204a01dc1758f09055725fc68a414d9fee025c7f182a105563944689903b05220532155c0490a3e07949ae414d829a1f5c824414d9fee025c7f182a11a2640ec79d943b10ce4d440a682ab199e3942155c4f9054213fc812884f26c64694a228f94829b3ceca1d922b1246344c997903a812f344c81d8f3b0432025c7e8828505560534728805d0b720044007804f1daa1f5c824943b10ce21b43ad92f304be203c9518311022e045478445b9812e3f4415585b920921b3c2de93590bb3146481845b99a2640ec14286b31e7648c4a1d42b18aa640c20a6cf3b007a3fdc024851f26120adc42981e5118a02ec3df89cd20923c247ca80571daa50ec061814c8557025c7e88ff70232394415b8cce823313e4689903b050a09347fb805d09fe409481881190022003c027944b1daa0aac433875b04be0c448fb86a085573ceca1d822b2092517c00641199fee3574a2c800d02320b6c16f8ed505f2154c09c868d26c258ac42c85b9032613d208cd459001a344c81d82851e7600f46ae890910ce1d6c12f83111a121bcc3ab92df0d1e17642a740979fee344c81d8f3b1aba015436982ab255e091c76a82db006e025c27c8df90f5a16e429b8ccf1ca20a2c27f90250562064c4f08f090f6e04640618f95249e20cc0714ccf89f2331204bcff70556344c81d80970516347204bcff700aa1b4c15582470492333c9578ed523424124689903b1e76025c68ece510a3e33160f28cc52061025e357805d006e1c0c49392f3012e4a8c0dd8f0903ee3e5268dc6df0db23f8c822807f054246c2428c28f10a134669878fe29a2f16f46fc4d158ae24112689c7d92099344629190309a174acc684c75f2089340e322816b0b653406007921c8a9f13749ac854f0a8a16d431a4cfd8026003c0da406980d24c8c1894cfb808e4d7267cc4632d421fd267bc90d0bb533c65c28bbb176e2bf4675c59f11d2176a529c481059e0cdc13887e908e2294cb0a84ee94a711c43f48481059e49145294cdb80ce336a3c8c4050f21024600080908bb7081ca604099800202620f7c64503dd00fe01f85da8a4f01142934ce9840a581219fc2a7067d144e0ea85128f3f195c3cf46bf8d7e5c1a40ec4572e391a0e1c29712889b1114226454d8a9a1a0a220c44110391cd639a94f88a2314446b54ce5800235c2671c0011ae533860008d7886fb116c1be47f185be1fc212bc21904ad3376af191ba863322f418c45e78902179a66dc28929291e46240879099b34274b534cd785ee5afa440c6c11101333e00095189757118cac146f9880a1be2476c00126f51dde0008e588ea31064ac8444d889a1d421b7c36f0eed184610a86728c1f11dc30786110af2215c476842b29e526065d5866e92e725cc013820d130133261278f48986f1fa4b2a4ba186221a8c34e8757173b1d3c8234167843a059a4d6c4851405267620d817c92ef282c31bc9770c6d25ae10f896b21320a148764637935a18dc4ce4a5993c62622521d1c11fc5278e5058747154608843f489e3090a088c227847117ca11445ce863f1486279cb8281f293cf18fc4f384750cbe492a527c79709e1278e08b874714162a8c351869d003a008c52781150eae278ca5684f11f321e5c52c49e3822e0054011835d01e6278a527c74714162a8c5d08a4f146529663a38b9d14b22e8651c8a3294b328cc50a8a5908ae05acab34b9d941629a2551d68f022e0854a0d4a618cae5bc2527d59f149d295622b95669493040c5cd4a458c7e508a521d42713d12906a1389f693cf03644f34a3f90ba2434a664a3d88ba10e251cc477140528be2d09040945716d483a4a1188ae27aa505d3d502f91d1e3f4874693c7087c7648eff13c50c5e7828fdd062e40b2503c21f043a3f847e68285206d27ce232863d2ace0e14abe494f82c6253a013c5f1004d27b6b5088c082cf192c22b849102ce55f24ecc0232a3504762c8811c9393100455141678ef222dc52083aa804f121c0b389c907c2182461b846d14de26e44fb8205004e5294432896511812726304848702ce1a7400a86a7004627243dd8405186e11b44ec89f713da009e06c80e11312009c52749ed999e30dc23680150046009c07d8eca939327244ecc205137127262438167139227642368a6f090e059c4dc8a61143a062c4a78223043a056c0b283ad0f3a29624ecc48702ce27244ec8a6f143a27dc4c484752c2e53724ecc48702ce009c8ad96df13ee532c52749d58cca07f24e4c21f080a27241ed4027802a009c10e8af10fba17ec3e896c09397519c21449c78fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x538212dc7ff0cae1d0a124c4252d6108ae73190a520e20a0c7464223843e087485d908b05063ac210bc21f043a42f484682831d65074e4bc953d20b20a2c843419f8e4e465a0a6c627238d02e631e92ed26fd00760138aa2802b29645378a59003a00540a6880c802b005400e898914b205340d98aa3146640cc4b7821d1fa6357c10f8fe50d3a1a543538223174226b48e382ed02da0bec76b8a15208608ac4ad89f310ce0f8423a875b0852097445d86df0dc24d9a011c65d0cd5005600e835d14b20d844c48015004603cc05c89fb029b009c51940b9829a116401380b8829b1a54351874113d21c9c06c8ef681731a54351874103662a8c5f290431dae1c9c4f389e8803b262405c849f029a11a4011801d022a4b0c52081b2829b02e4234849f0936262452c83490d461a543a08015004603cc10f821d029a067cb7e414d93822e7c3938ef6817311fc8e3862d13b2296434a86a3068a1d0423f821f238e02e40a68197033f1c9c4fb419799ca361c1408dae829b0d244ef40b994b21a5435183450e820d2425080b912fa37ea08cc72722e502e610f8015003a363c67082830f4a339a04ccce31b660a046c44097890a30da04ac4391961024e32b880280ff201497f40778e0202342824063847a254202fc113022200ac426967e80830b1402382be807b0f441e7844e80671f6481940318062405c689903b006613e427d8501204a40c4728803d1fee4c3c0498a42807b344c81d8031202e00cc2808e51206213ec812803d1fa2024c7fb403d812e401c01984f90062405c689903b206213ec81280410a0239440398ff7261e04ec7f193691e7641cc433875b26ae0462019d0310062405c01e8d1320761ac403190250dba47ac03b8e5100c6409402f803d0062405c01a807f012a344c81d8033165e523203fcd132076018c81286dd0062405c01e92f880c71434019403d807a003403180771ca1018e0318fe304fe344c81d8d5d05260a447fb900701723f4203bcd110065018e689903b05160a1472880631fa100f67fb80331a2640ec01e8fe305163444728403d9a2640ec01e8fd10522342c728403d84fe344c81d803d2362342201ec27f1a2640ec6ae8019001e01dc038807f1e1239448128293200e4a2c01e82eb055500f69458243048e0e34346868f065209dc16c8592806700cc72880991aba09fc689903b1fee0a4c803828b1fc60a447e880b9001a1d7c8269045007a0cb49d5800f2e420f0c1e3928b092d02e636682f729060914008800f072e0e3413d83290d2e0b642c982748133026481880b91daa344c81d8031202e00cc7288035124647e4a4685371fee04e42c340b99a2640ec01890170066394401a892323f2523429b892725e602e481292a320623c2483e86fb1fc60174ae58094817300c480b80331ca200d4689903b00be5c94491892723f24bcca4680950a6e045c0e940998062405c689903b0d624b2c38190250083344c81d86df1a3100ce7fb8d13207600cc7f18041204a02647e882a30dba01c49bc8f3b0172214480340b980663f8c1518cc481330534b9540419a3200ce689903b00663fdc1449007029a4caa019c0331fa2010400680638a923fda020c0331fa2011c01890171fee40c415680930276085c8128a9101723c2402091f9033e3b5417a96d2808321cc08185c28067344c81d82850066248c0cb40338066409401890170082344c81d828523f248aca4689090a6e0b6c12489210eb6096c00684ab20620934288907d1e12018c04c425b9a2640ec1428031202e0104915890923f21ca4a4642499a2640ec0cbc031202e1ac412d40338062405c689903b050a4c5c7fb814d2512171c689903b1fee0a14018901700660adc8038041032e21cc8fc948d0a6e074e2c39030832f344c81d907f25f60ec47ca80d383b629b2019cff70062405c0208d1320760a140408d5b206204ec54880d32512065c43985c306220d6c0199496832f198402086b123f248aca4694a3121214b43208591098a211c30f40d380820a1446888d7245621e448493070b8502667f190450d4248d2019c86d245a142c9cd4031806200cc28e903a80671764019403d84fe46c47fb40338062014c9d390490d5e00f404c80d3032e39440e98fd100664e64915892304924ee4006875f208a0ac4965902500fe233a158c4ff204a141c81842498b7e00c20e9c0310b7e37e20cbc0d3006226f47fb40d380624e9c82480990d5e3f8c2df8df91fa2065c66d80d31f2a39440e98148832f00c42df8df91fa23f8c04c803d274e41241248e5109fe00cc8129399032e219c7ca875b25f509267f180310b7e02640f081491f2a4bec439922b006216fc6fc8fd100a64ee400688a5007a08ac1588ed48293014c9294099a00e025e3ee904c807b00c413f803d200e025c7e88291050a394419f8fe2812f1b4c35a403d84fe00c40298293051e0a247288fd11fc633ec3698df902f20922018cd1320763fdc04b9007029200c413f8293051e0a247288fd11fc601249848cfb0da637e4123824900e20bcc4e993272a1d00c601e9025029202647ca8509012e401c7fb8d1320763cec01890492a8e16ac7288fe3009205342ab4031829200f48128097200e344c81d8f3b261216f47288df909fe00c44348fd0829300f48128149012e401c689903b1e76) (ReplayFast.packedGroup 6 0x26442fd81811e7a058c0b28c5090f3022c09348419082529243bcadf10ee21e465e8b5d191a083c0bb817d18ad25ae32587e692d3464c3f2837d24c9257691e8c2c8c23098c4b188eb0c2110ae3a7842a90f321e45b04939921a245caeb962290f321dc660887915bd233eabc88f1036921e6256880d119e357c49c8c8f17ee21e4486891710ba22fc2cf89af18e6256e4788c5a9273323c616923d117a23ac43c49278c7e245622b89138cbe2662476c20329d521de65f887716c1059e231816691571f7440c487791562b7c43b8cc091af23445fb487790ee0d14234821123a6243443c48ab99822d8456f88ab18b62e2443c48d18cbe5c6a467c21129d522ae20b8467042221dc43c890d122221748c9933b10f652947d18fc928e60d9c067815b0ef21c6ca8f94c7044a30b45db8c7307da0a561278089052921e610885a890ef0844a758bf690d3474c486485986ce4cea429c0cf274921461b394b6909f0d9c635484d887a31aa423d40304ea01ec9b8448d918220b424648378906141c06292c090675a7c4b1453f8cca11fc23588090a7e20da412c7010ce92046405918a901f52b47cc84f08ff70f3c3dfc15500f606d23d2c477097d1526112963c896f2e9ca6644b5868a12ce20b9290896312cc32f84b1146a115c3df863f096a10cc92544b58f7e12cc31f865f0a9112c625894cf096a52cc53844b58f4a1efc259863f096e12d43f2931c896312c453884b30c7e1f9432f87bf0a9112c63df84b313765a1452d81650cbe12c23e1c6cf09b11efe259820b131612cc1068a350966081c3df8a71296626ea3dfc4b3040e26ec3f2847f096618fc25b84b528561e944558963118227e43dcc46913351e96259865d14c51e561a99300896712cc53547918df607fa3c7d4d527b91d5e39c88028e8f199c0cc82008a93152493347138e4e33e2258c4b1096e18e438989dc8e8311fc4c146fb82161bea381c8fb0dbe1bee08380268df30854b5746e1890a08840fc46df821650a236ec77909e11b6631e866e8c6f20340d94569880a15a21dfc24f077d12ce25985f114c512ce31b86d9096612d4a689715031203fc2ba46378c6e28d236cc5fb14b51b261a98f788d6b14c401546378c1226ec2fd863714b51a9e04386348d472014a5644dda5be4874346800f09b91a86246953f0ecd1a7668084da8d2b115cb2e464188b21d3c72e455b840a156a31bc4b1096e18ce32281650f8633a2313c3670f71187e40286650ca21a021c6c3470719183e38d88a28bcf1c94a3945e188ce4a12215c10308ee085432f860f2496124c21593e5121517663bc9193134d170611082008b73444c7558287216916ae2d5913109fa45122d5c50109fe44822c9ccb91986591c62f456986ce27fa2abc8e91479152625a84b710fd147624094108a231194902450b8d5e551a284c3431de9141e332827b03f9141627787fb09b113be2a8909c891b115424644c5834623ec0f38107021605c224cc9692991125e67e9340889704d416a80cc87ef110c8e443c7821e0cea1e1c3c302c605ac5a243c3964205946234385870a55b21cbc3852b4a08b214ec29d19f5017e36487150055005600a805e871b0054529433f802a27d200bc015002d0bb600a8a2085b300544b642b1802a1e520e6c01503990aae00a895c8507005443b427b802a213212ec0151049088e00a8790844300543c7421f802a1be210ec0150bcd085e00a85e0833300542e04171802a05c20cbc0150ad1053600a84ee823300542254067802a0fda015c0150331009e00a802a803b019c9964015804e1f7400a821f003a087425e87d9004f007400a896b0fbe264a00ec9df003a00544e380151ff1007600e89df1466108400e8a33002a204200ec9df002a121c00e8119004e18da08cc01d090e277c00a8976803b00742438118803b121c4f1801c823329644b940998c5a07fa00ac0150d461a7434a821f043a02641aa8353029a065c08c821703a61d043878223130a15fc4f7800282330534351869d002a02641a6875706a60d5434a89c1138a1d3c3a387410232276a0cbc14d0d46005404c83530d2a04ec3a3874122ba026423f80150276065c04c83530e8e261409a86950d461d042b2862b1225065e00a8099025e41720a6c6a30d3a005404c834d0eae0d4c1aa86950942127c24c8747029a1d0413d825d027604d48e386950d461d0410f86330442065a13dc9db13822714393874f1be6471a12ec21f043a09263ec8800844315944c242178e8e02620b3c72702cd05f63258a2282cf18f48cb4099802a28cc04c816702fa277c10b827b0561085e00a821f043a289409d952e82fb02b41244167813228ccb33801513720974501874f1452085c0b3845513ed059e00a96671466097451c8491117a23ac00a96671466097404c8a030e9e085c1ac8a390442282c4ce817d02ce29ba110c67314d1085eb33801506a2281c4ef4099acce005404c825d140502665199667002a0c443a782ab06b2277c04c82170276458c34a869d0e1e0054b3389df14660d6404c8217015e26e43ed8a292009085e10f821d042e1f6c8378e8b0506428204cc21f04420f841f483ef0132287450a846d07990aae51984770dfe00541a889f70cea24e445f959905560ac61068a68855728cc13dca0b004d097610f8221021e)) (q (ReplayFast.packedGroup 6 0x3182376c6ed0589175e2fa85d6850b4264876828520c915562aa897d0512571a4becfcb05023f7a2dcc5b912fa3a3414590a4870b40347998003070a40ba2ebc5d713821eba2ebc0570fba20642eb46598386385a2ebc0570bda1f643ee85f50bee11a44e0847f0bae128c334858b0eb20d3c66b80bd205a391c969818d01162bf22ebc0570bea021c40385ed0cd2196454281cd994a11fc33381fd039a032c2eb4a858fc6015a538c6210c56159a537c68d261929b634886990e1d29ae7ff8e47050e3f72534c2312a9e46fa531d29900ad296e31e863b16a5296618586cd0609294e3e385e8949718fc6694a45966a2b645ad4a438ef25a02415c3871056245a520cc952d6a5292503ca072079015e02b8a28947323a4ae84a3599163254a648b42876f119472e40578bda17d433483b7101a1e5c52787ef00ad25264ee88e9299116363cb8949141d015e1db83751382171c334858d143a40bc80686bb0f8e1f743ec80311ffe40a43b586db00ae1e02519c46d236928a64e085f50f5d0ea61d48949ac5e494a3d7c6692cd1015e49e8945127e49844a4922d1246015c3d7901b0772177c7c54a2588ea11dc5544a21933a52ba50ec4d90d9e33622a0c0cb0c6913ae654816516a90aae32b82aa887318fc32f843901b614b4af2842d09d6150250ac8b71a49282e23a8c66876f17d41db4a0789f6409a501cc8b29ae310a1dbc5ed1382280c2fb801f076d025e1678096940719a42c589c1101a40ca4ffcc85147a310a410c82115b9276680d902909f613fc80680491c8d274602491fe925745543af915c90432aecb238ae48f271e4c41084fb13a1208680e85011c891e4e805900f09fe390a397c92b0e5d1d5e23887930ead0ede0c086690b8e16344ec8f330f8e20343ec87d10fba0f0c01887ef205240bc7ff86db0d5e1dac1c18781127a251c4a488210f5e41cc1dc83b700063e2c7ee87ad2e56177c34449df93be03a401349fba9222a140b18ab493f337e49dc830c93ef114c4cc49f58e4a59ea276c65f2671015e27d97250a1e13b4a2e827f1e66015c9bc8e46872f454c8a88f6d224616b435d876b072d27ce1f189808c4f101431349df93be009a4bec97d0b7127be0818c188993132433949eb847a0eb24f4c7d10fba0ea21c9c00107251a2674f8689199644724f3c1b103320f6406649e593c62cd41f18b2a8e131c14384802a8b8312142e049e387d60fc461d45ab8b5634d24efc3d9245d0af620782bc93b7114c4f249d9ace640ca130c0b7238609824e9c667090a07fc0fe81ad04412736a0181fe877b093c1de49c1841627044e3c20d15952706a6789b38416081c5454879885e12c4b428adf0b4e52b423f94b301ee21e45db8cb516c20224a9381ee90f3036c6554695846246fc18487f92a9d169e2588807085d060e00d800f030503de1a780f6885f169c2178adf0c1208241018b3c885f2b7c25885a7085e1a5440293d50c1252b422b8bf701b2316c4f58b608d2b10bc2d3860915be12c42d38805295a2f7c06c93d5187e116c59e816303da218442188790c0a31ea217c4b10b4e270456f8cab085e18245b0442fa7aa115c34a8431085e316c40e816307e2218442f8887113226ccb408bf70ef24ec234ac69518b5271623892248d2b192434a49c195be31fc2d384b10c92036c328880527aa30fc51e886111be4f5c38d872923f611c45ef49bd8f7e0cda4aec85d1039169e65f8adf041612c456f85a7137a11c44ae86570e7a3f6cb788c5b0c7e5c144e0495d8c7e257465549c1a9ae32d22d3c4b115be50bc31f8a450ce22f7c486847110ba169c63f873d09e23f6c3cb8c8729ae30fa2d3cadf096218fc249890b121a217446e865f0c7e036c21c8a3d2bca1e842a0852d085a30fc38d88ad2c4a169c64349bda84e2fda4ddca4b0ec526e621895989367037439482e6935f1d3c96447738ee6055c2d049ad87d65b6a4cec7390e6600aa4cdc74f2671264e24093e89317093c18e497988ba07ca258c4b119812576b82881c92b71a4484148ff88d20d3c8e648d788ca192c392956927e912c646b86090961235e65f88d7090e262c47f48d791ae25e42588adf04122b7c0bb8c572c8e264a46bc95d12f22b7c10a863d08b220346af849311ae243448b865f10ba464c45f924b1f46269c21489770706256a4aec95d0c6e2b7a4c9c603196525764bc8adf042a26cc4ae495591824b344aa498b84162b7a4bcc8ff15be082c64648ff92f223fc647476d868a1db247fc4b115be262c4c48bf49037206c47f498b8962235c4c4c469068a4e7a10dc81b0435261631e867123ea4f624bfc85d29fd25f61498e6e92f312c43ac81df2c9e40b24b6c2eb05e6113a258c4b1198123b607c8ed689632d842588adf11da2fda258c96d096225e43258a23043e316a4bcc96d10ee25dc22c8adf041e124445b885d19d217ec65a497788ea31ca4b9c6050b0d12c6258896d090e0d7456f820f0eb2077c7f944b192da21dc61681df0eb2192c56f8477041e48f452e957d116e22ec38d877910ba210cb5e8ce91f46033c0ad84b10bf232d2258cadf041e121c258951f06be3fca258c20f08ee1a5462481032c41095e2588256903f12c440f48ff896223fa345c4b10d15206e258881a902b12c440a496f85a209ea4b6cb61191e21dc56f82031016) (q (ReplayFast.packedGroup 6 0x57440b29433085a201cb42929f176510b620b8bbd19760d3c3ce898c81ef2444421890d10ba11fc108803b0cd214e467880f7085914e6108808901b6049a216d5d112f9090631d803b15be081c2ed865d1216243442e88d32326179c57288072d0a2b74120859102ca54442d8842d0a7128862358cec93cf466c3ee93fa931b08c45348d0507551d562028797047e58bc10b827b27251b2601d87550cba1b2410385db096e24345f18cdf2326310c2f38c950fd22634242810f15860d1c1679521119d263660c865d0c7619a43ac874f0a5a3554816931d0b0a16442ff8c8a8d93081c364863b0cba19bc48783fb121a217401d898d069a043c561829b031233f4a8b8c3f01f6289c09e83e12ced263631d865d0cde243442e91930bce1f9c25b847f0eb2279c4c68c3f0f062ff24c6c3531319279e6198783180d2636296863b0cba19bc48588e50e9e355499c8573263a03fc4c685c926e20f4c01846c98c761974337890d2326217425b87e70bce1b24188810f13cd1b2631d865d0cde242c47286690d921d64296874f1aaa4ce42b9902d263a03fc2e4858526e200c41e9898d027228823aac63b0076323c23f82070cbe5334679890d17ee217423483530fce128c20b8c5a8537043c1a6847f08d20b3c40c92210eaa335c8ec91d70d520a6c8d449e78c7612dc3f389e70d920d341c68f7917ad279e6308c3313ce2ff266bc10f2b3a2b0a662c213249506c623a8c6c807706c401d8057198a2b6a668d7050b3d333e04483ed03a1332e40381a6998b509c5f7469b8d3619ca65ecb07284a2a0a080c3470202053423891d90971185631d94b510c2210ca5586151765090631d8240836306c401d8cbd284e2a2a65ec057162126ae53f90b9168121f6394887c8b6752d458244af86c608948f641b1840e06c401d805701f219a425741b1807633cc0d842418b662b720d8c057154906b62f08333135500ee33384c7007503f637a80fd035a06c423891d9048132ce1f594ca94cb217451a487d88aa21f42188a64991b02c40a24b7f96fe04f2643c22720c1320e2b8902698ff09941614c7b939258ca62bc40f06960994058964298a329645c84c49844e3d1261fc7e7296a2f5a61ec7e71875279e1ff89e697eb05040a1804301f52fb63a7816697cb5bac335459b88f24ffa01dc03b0b36081c5aa403b8b3600ec1038b1a807700ec3f180ff0cbe1d3c99c88271222197c31d866a930711fc1a98982974f082c53a4a7b841629ea504c20b15111cb6474872c8c2b036c2d9c16511aa07bc30b861510c2217c46f88f30a8628242d94ba1a94a52d45fe4a098e362822532d4b501c24f3a4ecc3ed077d166e2cd89d9184528263bc87fc93b32764334858914c920ce234835325c9166e504883317422e9c06e8c330c76166a5d3c83313b22ab25d0c83313b2015c5e5483393b228244198ba100ae1d143348b5d2ce640aa5d0c0dd0206507a419c05710662b949ec8aa493b317d44ec4b4d8cbe28fa4ecc03b0cd211fc33387e303fa06b466885850eb21f642ef86fb205a27640c646c997961b246034a658eb21d3c81649a1a1ce26847884a538e4a1ca458743d986aa4632169c44319dd09060a6899d06160c2416983d9048200aa51ad4b517b5065e0cb9548941300ec403846b1412015c51a4a3b81b603845524a358cd21d642c491630e9e28d2504c47f141128d66798bca9443343476885190a7a404a508c74f1635283632f94cc941340cc254c4a902661f8a4a4c45508b22fb224cc2071291125e103849883b3076424b439f840a28421c9c39f0725178623d85e08a0f120c283487980ae21e2284c2cf0a11272624089c893cf0d1494842ed89020bb201fc6bb007d230e23288c2930b085492547f18fca1fc218cc4550631245622a8a3a919b118453247b5841228323c3c20923050e760db839c8e5b18fc466466d88ee308a2f4c63f0baf115c4c045a5875a1c6ca71459b930a4f6439686171f75132604584c88b1f18ec31c8b4c89c711b44bf41cf88ee566201dc03b1712073c4938c22839f00ec5c4863b0cbe19c4486885d039e2c6c67485ed1851073e31d8914807700ec2f68b891906197c336890d10ba28d201dcc85183219a42eb8b89286200ec67f8be280771d645a186671712073c3a78471244a197c31d866d1412242c486885d11ba280c31d87ef0b361e5c0d394af1442188c312871b275a1e8401d80cf0f6a2394296865f05b618ec333866909da15cc07f84e30bd217d40d6858513ce377c8af9161047a22b43b580030b4a1e1a0e7c52d0cbe18ec338890b121a243c472885d07f61d3c3f385731886319427185ed191605940f79511019e10b4456858f14a606240e783e107da2e641a88694973f059461e45d780ae16242eb4199833207f25c4c20d040e2d0a5aec72517f92cbe1318cb095b322344d745d786ba175a551d13d229e13ec89348ab8fba1f6415f45d7ad523fb202bc0570bae462c02b88ab0bad25fe8c9897e8e8f500c3a34a63808e011447e95be8baf015ca6785d694531194b9345d78bae28a24e0c1811e7925fe9c3897e8e8f5924af387468baf17d44e085d714c6015c54c8669017a162c3f194310fba500c535438187025c22138c2710ea9235631f88d495231b04b004a85a6762ef23a3d6492b461d1a4beccb1147a) (ReplayFast.packedGroup 6 0x1d145298b1b0eb2198e3a79157026643ba254c47f0cc611ac328880909521a022edc50516ca1ea42828b650a7e202c4c88b550bf62cea282cb551686176c38b850516ca456c58d87670e9e456c3ac887f0c822d9a43fd3b1100a4f543eb90f522360d445814767a862120c96080ff0c921d3c23b8b610a5a190433088570af22d9c21b88e7100a2714541887e8db31984a0a450596ca176c46f85050fde1d9c36c8b388ecf2d542828b1108b24fd44b08933110e210c3928aff16362b1c07f87670dfe2a2c06e8953122a0484112828f07c2020457e82c306560b1a57fc45927ea258444387251192478246fcb4316aa176c5b2850516ca456c46f864115fd237e22c93f512c2237c3928647174114162828bad168208245444bad8ca2199440289730d011c5e1048a8a8a0b2d9c40293d50bf6181433286510d0214148ad875903022c6c38b874f026604ec7be92c324b20f0c3ff90530faa16aa5d0c0e127ad2db6330852d17d10666333819891674f5c46f896128e52226394864908c203849ee888911664f5a5a6c621098d07360e6853e96772c445b38b2b27b62d6a58ec48104ca103c10b966a96072c0c1f4922896072bb41f78b1c950b58bcb0347e78fce4b7a541c59116b51b9e23b83e306ca1b9c4c64a4d937a30da523c3472389176e2ed8b649357040c3ac8f0691db17c429f45db8bb626ac4764a4186963bd2476cb55162223b467f8b1a91db23b4583915b1506036407c88051dad23b68ad8805119223b24d5c5db100a26aa51ad203061928b6afb8a2c93b3486c83e96a28fcf27843f347178e2e2c6a4d5c9ab0bb618148ad84710ca247ec3ff94870faa3fe417b8343017a4b4c57e49ab8eb228448234977967605ac58f47e78de64c3c19d47178eb245aa2edcb650bb61c5c3f3874512ee202ca728b0692ef176c3f387450e2e202ca8948c981b6232246acb03049e2b9a464c0e114ed1f9e5aa87170f52240454547a990164daa38bc80b0e2e2a245a994d1132203fc594849581b6048c24a8a3c8e2f4dac5a9874514a6410a36cc9ab1609176e5b28b4316aa2d9c2f3890112ca2a2c45f923d22b62c6a275ccfd24a5139e1f389770fcd084e31e967a82c34b3446440f789ce13a440d400981ee00ec655865d00123214109816118da06c41f585e882c303dc01d8cab0012058464282130c7e176c22b890d122e217445f81f10fce53a40ad84eb189e2eb423787a30d55058664282130cba19a4658880d08b21b644868917232622fc59794f5247a53a45f78c6d18462eb42848343021e5452004c207001200ec07b8cab0c7e176c486847f10ba1f9c3c18c4e801300ec07b8cab0e2e31b4658863d0d9224348c98b2f17de243c1fd885d1216227c0c5865d149a3f2424c8fa3294a51cc46a877902b60584067871b0e461c74627951f11462eb4611824113b21ea43d580088e2f288401d80f7195632c431e86c9121a21748c98fc91f461f9c3bc815b1362313a048d6250f461c5c1d380912421283632a87a32c6527fe403899093eb0e4c4ebc2d5004d21662028858931b115423b848a92fb0fc45b6497782c6291a1dec36507790b4e16989a8929f1dfcb3c453988da120c2028367277a58bc1d39557047e0e4c10b853891ab0f9c4a746c98cba19ba355c40127790ef623c83bc8c2b03fc4cd45d793c610a2118d17d046115a616a95fc84632f6c0e78c1081ef03dc11894bd12ba2432118c0f7007608c42b4821308ae175c2ed890d122e217445f94f51469175e4bb8c7319662fda2b4c0f7042600ec11885690c761974337890d10ba30fc8bf815b085a03dc109863b0cba19bc486885d296a464c4fa8bfc8ad3084c6798bf6846318ec11885690bae1974109866f121a2174236845703e6544406786150d5611cc23a96df158231c4167810f068e589492f8c508d57115c662461588ae084c337890d08da331423a96df158231e41a391d28baf084c639845707d6584445e88eb141915a610989e30ad21974337890d10ba175c23a8c3c8baf084c2eb456992ee1852118c2130c761aac364865d0cde243442e85690c761974109866f04622434236897d043e0d9c61988d516f125f6109863b0cba35b4337496f88da0b3c4eb95ac84630d9c11882130cde243442e85688463084c3378917117e53a423b866f121a2174236845722fe26040ad83e1074a08c454248d588024cea364c6c919821d561b38483186e0b4423695570ea91b261b3846d0426125c65a84050f3a4cec3b788b729d22eda355c63b0d921974109866f121a21744b786ab0c761974109866f121a217446a8917117e19a4087850929d233c24b7c59f157523562cf8c068d93084c31d8c5b169a1f9a355c2130c7611dc30a865d2d9d18566338c5a8ad345fc0ad842c8a7325bc99441ef88a6089cb1e8435070d03de36480f7007650bc29c85690c762b2c355890d11ba217410896b503de322c82f96248ad31b2407b803b285e18ec56586ab121a217410889fe8a7318ec56586ab121a21741088a4083df5ad40f7442d8f2e15a207bc6c901ed0ef61f683bc8483062c66740f78076090407b80f914760844216865d0bb6509446a890d17e62174b428ba0885b084425885a717ee5a147738cff0c2a0d2461640f78482084431d88790cba1aac486891110ba210c07b80db2bca)))) (q (q (ReplayFast.packedGroup 6 0x1c5a124c0df05ee0bbc25481b7013e03f43aa93450d2a534c36c879708e21fa412487dd2d9109260db886f071e05fc007804504ea092236cc6d9172d1a86184924d01d61a82373d5e302991b662ad8bae8d43494c0fe4695982a3094a91855a84df318ca91855b18dd027e07e84a9036e037c1a88797083625ec3b78a6906d203ac0bf89052c4a1e8c1a886950ede05341b5809f133a09bc9df461b8ab632e207ec0df130603f22e9ccfd0e9103f625480df0ba6186c1a382cf036e00a40878485012e0cdc07e87bf1585186e06f810f0719186684e8a348ba7324c2548caf18be30c423b88da8953037c00f80df095204041a9899488331044635437d87e22e0a0eac2b106f9050624186df03f207540a043d5a59e2af409e40df81be52cc20c80df07aa0b4e20b846b0f061e5c16945498a92072c0e08e368a933a2c0df8fa6898b15fcb55441981be11fc20c81ed8cae11ac0f644258e36024a20cc0df27c22fec1ea80df16ca288420c8c03181a307c5bb816301c25a5a20cc889195d0f7e07f87e287ab037c4039132876715fc2678560870f1184a00431b986231dc1278bba85bf1f1c01841ed900e521c25340df81be324a0eac1ab0561041632b8cca81bf2fec22b88af020a07540f6837b195e037c1029599116e217467482df0bda32e216fc657040a0decacc88b710ba33a463b83eb2de21c6c65f8cb90bfe32841c384e50696106c3f390c481bf0dec10280de83db07540828457115e081465786572a4607b4acc96f111761c6c4998c310e9e1d8a0f6d52301bf037c45b8c5f07e2058c0f6836518ed07560828205115e32bc32b82df09060c6c23783672de24ccc0ea431b820a0b7c62f83f1063610a2032c10f00c90c6e62f88b907f60ecc08791b285bf041410288af020a32bc32b848308ae1fa461884772b3222dc42e888305be33a423783672de21c6c65c87a3080a382a16fc10518be0fc461884772b3222e41fd88b7116a223416587590906115c0b181ed06c61d3c4d7831b01fe093424382df076706244be42df87aa0f7c20787c906b21a920eac7370297101416f4105890e040432b814b020a043c01084c7158618ac18f8b650342066c1588809015e0754b78871b070f0dec63b8bbb19420fa438086a083ab121c982838718be2eec11381d4870f1ae49f58566815f02bc2bf813e83ab32fc65088a109ca419c76c81d51e7d0c7e087838685bb043c47d8b2707de2be4032c34b04ca290403283c705ae477a082c4870202131422b8b6505ba1d9c618848702022d9416e875905960dd41bd865718ee0fa43a796f10e3604144978762820b223447b831f063603fc0829257076a0ecc0d288a9197e186430d85d309ca32842bf8dde85bb1d641bd8657071222d445b888d110630c41658c770e9e166c5dd842508de10646d888a92de21e5c1b182dc884b31dc62f8365115210946d844c58296115c5b288fb09061b7c0d181070496100c0b78a17109d092e3ac88fb01fe50c42a488b50712122465f88fb01fe152447788b5186223ec07f94310dbe317c4d7874f0496223c5dd84c5197216443058d03194248741bc84e51ba2205a2a4c88d186211dc4d74389a4d230c20a5c14b090a0e24a158b648713121c080810f070e0dec242865716ca07e40d0819b056220241c49599116a22ec4998cbf18ee2eec1f496f1083a180c38d8d431e0232e432286d90ada1d8a1c4c0df18be22dc42e94d717690e1e47d8b648297121c080865708ae03545b2814b06f6566445b888310ba5bc43cb871b083a30c4165963d044a54341d58cb902b6563a0a5cc5f2c6e121c0a58c310dce31da0a5cd3f0f52350a06fc37b2b31035622b8487022e2d940d188fb18621d6407f84770596299c3a78d551fe63e4419a8359025604bc0a5827f1da2393406a80df00b61fda1bec5630aca1354299802685bf1e5c1b3821718f50b7638d8549074d07b644b885d03e207b41c383890c260b7c16e837c85571cdc15548af915e2fea46fc6210401236e3248c66915f121c29b8101040a21f2445c44906d62e4243fc107015a209e0b781e68ff3120c63544c5815a10342624101820232ba381c22720c519063fc8cee8203324c28281010e06190440ac2cf068e2b0c3718485021e066c0d08cd7029a2022320ccc30c8230c23c7c647276d1c0e08085050e8a59b4661880d17f6116432390f30e0630c41a58bbb0dc631dc1bd83e9276d1c0e22c93f512c2221c07093dc886f182c2c241018f1e141421b8ac3090a043c0cd81a1020110de21b85f7197d10de6188477086e31dc22b864908e21d64296874f0e062eec1f4824f0e9e11dc93488b51176205449989bb19711c0e1a880ad084a439c864858507c61c34a5d8c5e886f192420888fb2346120ca1880ff0cb632fc296874f1336215c41382c9086e22bc61b859106da32e438180a50989205644686d9086e0c6a3c7c5050f1e2fec324852d0e5203842a188db11c6222cb1c84370e9a32fc36c8bb4901302b41a5813c8f1f14b46188bfb08aa1ca432480e10f1e150a3fbc81528c11ea6212835882df05bc0ba80268ecf58dc62f471787561fe4a63450596ca141425485f116aa17ec405853f13222d9c323872515162d6c59580db0efe1fdc8ea86008bb7194440486808953176c2828b6516aa1ea4254915b29a2) (q (ReplayFast.packedGroup 6 0xb2c466424b833a092c15988790cba0bf455c87a5154d0bf62158c068567067412582b3153a2ae45538263105a073a159c19d049610ac60288d1177d092e20e824b0566116431e88790cba121c90286710e36243442e91932abe45fc4d3835f02b61de44bd42b3849621e432e82b315560b7631f845713310ace12c865d0856303c23a82758c7e115c4c2426f97fa50b4572425988da1074241836716d608fcaab8216833b121cb54819d163606742158a8a833b0674556819d157611dc243825904ea10ba12cc627158245f4118d69f117906760ce8009085608c4238873d149e52f47ed890d1802217467442318856067460380090cae1fa423787972de21c6ca5e96c7121a245c1f08883117e2f2c11884552ab5067612c863d04de0acc55382dd153621e40ce86c9155224342ec853885bb18f433496f304c628944b1862711d61b2443b42b38c7a519c91e426f84b210ac1378879033a52f44869193134e1de46088539180d09be21582590c222f2a12cc259155611dc137887904eb197425d426f88ee5a7424888bd11d652f212cc42b1865092e334825883c7195c0d3419d8cba11d422c863d07d62602025c7490096011409e406998be01a41aa834d06a600e45fd8cc3186204ac5dd4171a6fe1dfc0b5838a82571174947406980d2324a07ec19d05c101a60348c5e81ab192cb79406981fa01a406a835101de04ac1f083ef07e24c1457c88fb2346068c083810b026604bc310862b03ce05c49dd85610c165062095c0d500d204ac1028039101a2d9407783470eb2594c88d8ef903d2078c7be412b81aa0d1c01c880d0eb2594c82340d581aa04ac1a5824b07e20b74982424b97f60814246831f06f504ae06a812b17f612241f88453015259f41258b16825704ac5e38477040a2114b138b0c8257114c618847724d204ac45b40d584de0fbc1f880d50696043c9f1930481ab0354ad48bc681ab0fc406a8477247a59c445b40d581aa59f2137c429116e464c9bf803913da2fc490a8a230c062c32054c2cb0e4e1f94054412b8e4e0b2c4b440a981520ddc3f886868203468c47d812b277502a63f293f106f25824171409f8ac6490c26986b480d3027c0348355177501a662f809f00d20d2c5dd40698072040404f806906a202a41f88c92815300e4b3680a917d632b46408949183e19b41c482cb12d222da054c039015232445fc8bd504de0e22054c0392cda0aca04fc0a9013e0d4c5fd409f98be02a404f834717f5027e13a827f0202027c07e8caf0567117c32387f512ca22fc1c48c9284eb03f43928cae81fb00e466140a980720b6c3a2966d05660d3413a8c5f00720b6cb368745044e422c25087d901fa02a213ac27f048a4ae4b298274856700e416d966d0e8a09fc080880d036e027c88c84270566422c1138c5e856709fc78c8eaf157a3dec8b68eb103760a2c7de83c9217509d613f8eaf157a37dc8b48ead051642da137c8b7232600e49ec8cc284933a6c75484fb1d25056621e8158845f3a2480181c51eb5037e06f822f05120a4c735422fa1660a1c75340a9815208bc146828f1d4d08be7448291222102a6836908505263982034c0a900d103f609d800281bf4444744828b213d02a65dc87251751027e04f837d172d028605480a1004d027e1f983f5188101a65dc8b9717062ea45bb847708b20fc43c7403981be007c06f84710fd203f401c82cf068e00a40878485012e497c25c83372af203ac0a686f504ce01ec4ce85c1145a1884b65403981be260c11784a901be03f43aa81b7013e4d14034890504de1a54a6986d9049e00e4ad7909927da3d4201cc1a70c4252bc3cb875506ea11c417b83ad0072110c4e6422f813e037c07e8755095206dc03489052c6a09d49a2826f295e1e5c1ba86951776093c84c803985ee0bf416d87ef217e3b8c82c86bd007208bc43589430f021da43b5899d21821f2c37886f703a642ac097813b118d01a612480df01fa01a42d184a9036e027c3aa93450f2e0dd43f7831b0fba432c84786851db609dca0786ef04ea543c03d893d218a1b5c86690c71ce23e7493085cb09fe5172124c0df01fa01a4b12879705ee1b9c06f84a9036e03f43aa8069013e4d143ee962505ee0bf42d1879706ea11c416d87ef074e0dac4ce831b04923b6c377950f0bfe16fc4f88ca08493428c76f90510d7a1a1401c928680d312a40db809f01be03f43aa93450f2e11c434a826f29a61b6412782490a7a01a490184e10eae1ce43108307088a1a82034c0df08e203f404f87550f2e12a40db93450d2a534c36c826f049e092429e861b07361c5c76d8277281e1bbc13a950f00f60acc3ee90cb21863e747a590c500d2433238bc7dd211d0e6e0bf839b003657d230dc0df08e203f404f87550f2e12a40db93450d2a534c36c826f049e092429e861b0dcf1f741d5461b836e05fc1b487dd074d14f600780eb047a09d4182908f08921f6c1d680451cad092625480df013e06dc07e87550f2e11c412496f10c421c5c37382f50a7a1f7407e96f10c42283c22183690f2114f690181b7268a1a5413794d30db2093c0bf839b003609d484f909b1dbe14f430d8c808dcf1d9c92983ad0756110c1b486e729f91d9e0fe8445061a04ac0fd471781fa092406f879708e203ac11e830d0fba553a124c0df01fa0bf417b82490fba) (ReplayFast.packedGroup 6 0x17fc04d8c4a80e3067410c8c4300e25a140c08379100e11ac2978b2b0012195c3ff8779018217d4339890d10ba26d40b291b717a10306334858b02ca3dd204dc4c9157501c610c819d18860de4038840b08420d6c19a87df059a211c71f40718432318425e80c1013614f410983790eb219a42c58c4b0ce624348c9857909960a8c15f8071016e573c02493870ac50a8e15183168af30b0c8148e47261e13fc80d453d8432030404d84bd04261ae41bc86690b16312c2dd80472d2a02dcb6985628a5f2f3c5248ab489973294b87421386f219a42fa867310ee24348c9821317ad026e10c819d188619a4386858b0f961f6488791670faa459405f827f055e0a9415d90b11d4a16748ce809a897b002459540c184320d6c1bc84cb066a12f46fb80c11f8512f625e8abd1cc9132e3ec82191d5e0d6c19a9065219e0a0414690991cfe01c4a214379840e29ea166c9291fea4dc43f182cc866b2a345248b68845708ac75785b885332434539424f90ae187419a424b8192009a10cc19d04960864215824f04ae062423f91cb06a60f64a6789ff0c0618fc14c837917b62fb463c437986f20e265f98bed19750de632e866b1216223447b89a309ca0acc3058be685671d3c5f6859b17790a665fb8bed1981095e23f91cb082a4dc4083810b025e209a127c63f0bee323c2158c65285e1d643a7824f190a329c4728b6d04a3182c63e424f8e9e50bc334824f101a11bc3cb80930e360e22127cc8f285e107430191632236322c2bf859118fa19ac272890b11ee268c1dc969a8433092c159821904a2096456088ff1532093c42386690eb21d3cb2790ae84a352cc1bc421988fe5014a6785a72966119c14c88ff04b2211c301865d041618fc338890b111a1d6410c8c711766040c3a7898a8433082c32e841d0cd2164424c8219177a093c63c42198432082c31f8671121a464c42e8511267652947d18fc9166e1c6c38e872308920dac06b80d102b6057c3bd852b0e3255fc01586d704ae1a2c5c98251103d1266b278fdc8533082c23f9405299e169c32e91cb2966119c20e863f06b6180ca12867117e62ff448684650a22217442c96f703e21c743918bdb0ef6056c0af81f30ef200dc2d683ab0c16568406893c705324d6412b8fd88567092c0ce8acb036e0acc5f1805704b250bc632820b0c7e19c448889331086242c472888d13de4e943a7831d05d215ec06b87650ec6093c43842b3841653ac1598cff192a1c6c5308c84882723ac470918f0cd50de65728bed1549092e0ce824b06f227fc5a143798c7e081c00486572de21c6c3a796ee849706741258379168611fc233841709460d4c5b38bed16210de6209820706f1104e233847f082e128c1a98009040e197c31f84132e06123e103885d2326123c65d89b517f9123e31f846509321fd43938bf28827119c23f841709460d4c1ec82070f3a197c31f866f121a244449983bf177a1d3c3b285ff0e02328a1dfd19310ba1194a528fa30fea033c0ad871b1431092e0ce824b077e002420980090c7e082c2498b551216243406d885d11ba1e8421c871b2c4a2d6a1dfc24b077e195c6658aca877f092c5248657149e069c4038be28497092c0048a8b001218fc105849316aa28e41be424b8496197c31f866915162b9456582070fca119424c88d10e9e124c9028add154a242c486871b10f2239444f885d232652947d187f3019e056c3bc86d52a3e26c42958a9915824c742b983ed031617241df424b841618fc2498911126624348c9885d1216239444681031492197c1258b1116ce11b42328859294a1fd4391874f166a035c174831d0af61d941278efa8497082c31f8493122224cc421890d2326217448588e50206292429b865f0cd2123c43c874f107a5884a0f857b0af234343b280cf0a5614bc38d86ad25961b54491824b0e5d123e105863f17fa119424c88411f461fd43f9962117e6033c0ad871b0ef22f9c265961e882727fc53f424ba982243442e94c9091e092c645834f0826138a109c263042512a63ce8538891f119431f94c1121a464c3f9877910ba3e8c0ad890f07f65c5c6458add176626c41208c7084271974a128ae4833b0ddc6038377033a084c25484e108565b7c2478c2c89c3002458d44a98bee00ea109c377033a084c2fb842b2dbe08342548a4f185a530448b88bf2b322f2a254c759041a121c334880d208e077c247c65d0849084e1bb8212885b309c4688bc28427084c254890d10ba2c6c6748c288427115c106863f090e19a43ce8759091e0d9c20285390952243442e919303e645fc067815b085a4ef41d5880d087e30cc109871b2c3e4e5426985b500c2085c03387e0891f083431f84932dbe115c1068917117e123c58d84bb87d63042254c20d0ce5122605381448857120c1b388fb0806068c63586df10fd109610684ba875b06ac2cc439b88ee002401d8b5516c218ec32e838b841a5b3a1c4cbe50ec50df60048b6686f319a4406875917390b46168922e82e705cc4f44377841a249a18fd42110390bf62e59026849753745f9419d841a092c556819d10f2197416e424b833a21e4125842b180e19743aa96df04e90676125819d05fa2ab455d841d0c7e1e5c237847708ae2954248815b116e0eac42e8883044a5af45528a3b05962b6c212963c85fb10aca138bca8567))) (q (ReplayFast.packedGroup 6 0x179c16782cd10f246ac02b865d0c2203fc08881130656065c0318fe51f2e3f4c1da8281151e028c5764611890a07e4ab18cfd24a61efc7298f3d1fca0d040e4895725d200c22f3c0510a3e26441ba80710cd20d842c6c0210c1a15fc819455f8faa0eaa28fc0511ff11336242959d03f1126615882a2891f0cec19b86e90899088e224843f2d725502028c37500e219a4028821f035a2034202836708de4a9c2c692ba835b10141b3848508ce4ccc11189b12c5e0e9c9298001035a07e2199c6110169065e2428057119d01461ba8071090a19a4028841b1502203423786572de21cdc0cb810f15860d2c24741978cd20dd403880511502203432b96f10e6e1cc43cb846f0836065c19a83330e0e0abcae4802a866b0ab411b83a70756274c1b494a10dc10cce02881970cd20dd40388a81101a11bc3f4841b090a0ccc0fc811102260cac192919912390cce028866906ea01c4540880d0cae5bc439b873108de106c242858d08920dac1b4802b04d20cd411083410e96157a0cbc66906ea01c4540880d0cae5bc439b87310f2e11bc20d83330f8a1c1c015836b032e2a1450743338cd20dd40388a81101a195cb788a4f0f2e11bc3f4841b090a0ccc11b89d3099a07e40fe81130c5602dc96284990a3e1582266d5c329420da450743338e6e11bc3f4841b090a0ccc0fc848f91161632028c37500e219a40288ac3098e0b340108cfd0c42494c3ee8317944e20343cb96f127f20eaa028c37500e219a402883bf06c2105c18b43bf949e0d1440643178fb20dd40388485062e3fd41df81f90dc2044c3e88610877f02f42fa9562862f0dd4038848500a20d843c183bf0b4e13340fc80ff06561ec42478316899b01441df837500e212141b0878308ce13343e88cef08920da467e87bf044214868f38340899b01441b0846706ea01c43e883bf19fa545c2f38521022613322f3c6690c1913361ba8071090a07fc31586212a2e33f42f384cd01e6159a2f3ccfd048e494c1d543bf86ea01c424283610f061f8c07f832b0f620efc18b40518fba0dd403884850cd24a44406846f0cae293cb7886410e621cdc224836b0056014437786e906710146334837500e24a444068797090a195cb788a4f08de190439b888b02260da4110861108921cc41b5802b243203fc2f381fd0cce0142308d4df2b6901462d3866906ea01c4948880d0f2e195cb788a4f0e3619cc308805125a60c5c7c1818b172518461d5822509921c44308861b837a1962308cf931f1a3e24717850b1e39179e3348cfd0bea162c7f645d9ac5e58c22e4c70502a21bbc1a045bb88ea2cd2264c90d122e220c45f8b43162226e4b1e4237846e56d2247c63f0d92243432e848e885b10b499d8a88885b2174a16933b161d0efe1df842d284e125c5b943a9875213222d1c0f9197a2324766459d93ae38f22cdd5e10b8915e67dc910f037a3dd229ecaf3296a2b9a264c4012c810ea61328a41035e10040d582d50992009a1bec3a908ca0df2297d4a111f90ea60048a5b0ce224348c9837d27ea2344583409188de02441d4452192a258c2264c2372c5a23f225ec449137912662908523066510b65d888d116dd0efe54b849715250cce0898111090a0b1c19982c4866b09a48cc4333866608dc48e431794ea2e6c57342cd821e12141a382cf08da1c84077925f09710a8e16a922e84db1a4434687ba806b1ac4b92803510950956058870d058d094e0048b4e848313048f841df81de0c220cec009167904162c8815f0ef603dc40f969b0f561a2a038c19d00e2041412081df17fe52cc602825304c61ee45df4253833a01c4082824103be2ffca598c050c7a08420efc5f7183211fca5991cb06a618fc0b3c1670cba2f2c4e18c3282cf2f1461581df02cd09060828071033a0904603424ba5da179a120cc19155a11fca02820b0c7e533c2d3865d0ce2244446c890d2326217412088ff0c060964a59824b181e2dd46058fa31f9216b403b860b1811092e23f9405041618fca6785a70cba19c4486919310ba090447f860304b2211ca598669140230cc5bc8c290a2252947d18fc90e461c7406b80d102be1dec24c825504a6206a120c63f296611fca0294cf0b4e19741208aab13862a6a120c47f280a533c2d3865d284a2f2a10cd43d049504160ce8071020a301c2708c19163611fc233841709460d4c5e589ff08fe119c20b84a306a6081c31f83d92e0a26d4216879d0ce624341df8c328423197c976410580e2301c10c807109c22c6c5568211020a105c23382a310f209b4486890f07f630cc4bf8859069e0902151c2110ce6243442e942d17950906608824116f109b61088672843301c40ce8c188147070c174409b84da028a038c0710432026c15182cd0f722f5a166cbed29663182151c07101361d6410c82a306a62cac103874f1fe50a8e5958bd7040e1d3c5f69047100e3182109c84d263d01c610c8abb042601c415181b70cba18fc1058671122224cc421890b11ca2234081874f274a0ba418e87650ec615ec06b86ad057f0a2c77d42a3841621e2109c071043206741098aaf153a52cc5f68ab8842701c404d94cf043252cc258865d284a2f5a060c0db01b22f3204dc219033a310a038c219033a310c038809b100e52b425e409b86f221e41bc8b2b18c218f4364890d10ba2aeca64810318aa) (q (ReplayFast.packedGroup 6 0xcdc3ce814b0ede099c4a8414b843e121416783370dea1e7471e959d241e006c2e091890c5218841c985ff2d5902c601d821f08da0b3c3ce84850162052c3bb830502f74a5c0bd8cfd009e07f43148b8a829711b416792e128a6052a058c21f0162106c17640b18076087c3ce80b081230dd4038806b006a02441668669077e09a2048c37500e201ac166803500ae12143ce821f01220cd40a5c46d059e121405881110226088448e85990002569a058c2cf090a07e426684bd0edd024632984d502f6252c2e28cfd2bc101ae035814b0c7e0dd40388197069605cc048865d033a1014058419d82960dd40388197069600d403581730c7e024432e837d071e0d9c506419780d60dd4038814b02e600d4048865d021e1e74242837d08de589432a856b09561d0c90786cd0052521caa7406b8296067403581968147320c823406b86ea01c401a85ed0cbe12143ce810f080a06b41f0834b02e61f743ef85ff00d62b0c97880a280d718fc035866e844701842df83aa833b0dd40388485006a1e740a5810f032e06741a585ff0472088c0a885c90682232c03d8ac2833b194c0ce84d502f6171431484c6847300d42ff814b06ea01c40cb834b0bda043c3ce8485035a08e49788ac284730dd40388485006a1e740a5810f0bda06b42ff8197069605cc3348313101a1f8413684f3048e0eac2df92d304710c4e1ba8071090a00d43ce814b021e17b40d685ff032e0d2c329866908de2414b12879f0e62190418b948308920dac2df802b25a608e498786f3068108e63c98ba4832f0dd4038814b0cd205cc0cb9570835b194c26a817b19fa584c2e2419d821e0d9c1d693d10932009a0b9c417144d052e0a58173007612c432e81ac82e7052c01a866905460dd403880350cd2105c11c85ed0f3a05cc0a5834908ce3f54110819d090a54dc370862b2a2e06d4079807b0daa33bc224852082e705cc18943358fba09a2189c0350cd2052c151c80d04d317fc3d742398f3a13540bd904f0bfe162c95a419d88ce12141b393d113620e9cb1789f482e70dd42598070829719a411c80352d0a11bc3cf865506ea01c4b128731029606741b0841b0f3a1c6c19a817306260dac01582690e0e0a8c161431388de00d4b12968506c2106c3ce871b074e0a8e11284c90ce505ce01a846f06ea01c420d879d066a5894398879f075e1954242817308920dac1b4802b044209a438381ff058618a41c985c50bfe48cc4a0417388de17b43cf841b0f3a0ebc48287e9090a05cc2278329074e1b8419382af29e21f1c2cb86fd0f0906763348239032f00d432a9625120a11bc3ce837500e21e7c398814b0bda065c0b9819d090a11bc3f4844f05aa1e7420d83af141e1b8401394a12a620c4c3a9419d88de1954a4392a6832f11bc3cf86552c4a12141b4888b022608840da84d502f6166a048c0090076094c0ce807d90fa2c2a01ac07d006a0dd403882a3068e065c04887e906ea01c423795fd006a01f4151834b069a0d1c32f863f071f002401d80b116c10a8e151837500e212d410f80350cbe002431f8b430b760e2a151c0350cd208e62c4865f0012168a0d6c00914b619c448688dd197a232452987a0812300d432f807d06ea01c41678091069a0d2c1d483e1001218fc338890d122e217445f84290b662ce2048c65f06ea01c403e832505ae0b3c01a8009090a06b420d8239087e11243cb809124220e9a0d6c37500e201f419282cf006a00242428361082e06b411cca5b0ce224341ba8071059e10fc224842c835b1e5c1c840b1801219c4486885d054614f203ec37500e20e3c01a807d090a0b3c236925f021e1c8425c80eb043e00ec19b86f50ea61fb4aab95790f7e1b8203ec37500e20e3c08780b1005200d401d81ad00fa08e40cb43b38a6a502211cc485066e1bd43f4846f089e1efc10087530c4215acb7841ad86ea01c41c780b1006a00a4004865f0e9606b452d8671121a24448c989330472294c3b14239960e23045a941ad821e1fa423783cd099902c61ba807105ae0e3c08780350076121433481ad083602c4aa782390e86065c048c4492de2188404882008163106c3cd878d089a0c4c058860c835b0e3c1d48417006a06b41ba80710cd255c4202810f090a0ecc34691d7078e232c9b9800f2c6a0804849862127f25bc21d9c2d70e862d34b7843a9806a06b41ba8071021e12140cb8391887e1124b1985d911bd0e3e01a86692bf50c4e134870705890bb616784cc854719743388917117e2d0ca5f8b34850348649c641ad8f2e065e32f837c81471214729903d05160a447f28fd306461dda035c917117e10a45cc40518c464eca01ac05106ea01c43348035043e0d9c313840505da4f440d69207204e01ac0878ac3098e06ac310862b05620a8c13d83b30c1901ae1d8837500e21ebc27c950704fe09944e4870d1fca1f0481e806b24aa412a03ec34b075100d6028837500e219a42c6803500a21ebc05184f90836357c1ba8071090a0c4416d82cf235655e402b8777071e0e447e98f3d20961a0c433886d0eb648b41899019099e088437089df2ac601f43df892d204e170c7f240a380a200d420d89912a0d00d6028837500e2028c01a834b1ff100d613f85370f5e13e4386903d20661464291850d2032394c01a90268147147c02890091abe0dd403884850c7e) (ReplayFast.packedGroup 6 0x1024337890d10ba07c40ad81e7015a04bc109416f834e468c32d817b02de040461482dd1915069e0bd816f0202069c243807108ba18fc6148bf318e20b2c111836508f206b407f892518e211e456c41ada99e32d49b881a103360ac405788a1193a5304272890b1a9222a20d3cc8b06ee30a20bdc16f020200fc0a5810f0dc6197c31f817b069a315409e80cf033f19c4474897882f700fc31f865f0ce2245c45f8c8b18aa276c638416f820205bc03880cda9ae217448680cc82df18e4080865f02de069c0bd8cd3035905be561819b03421d3432f86e3021e18e4080816f033e06c40f18229147e535a114c03f096e2f420f1ca7303c6243423a8a64836306c40f1c4570ab905be32f8639007e0ac4404867102de24341c5885d08ea535c61d4101841a078c08082239952322c5f989a5296632ea0f1c1010c7e08340cf817b035a533c5fb8cab27b652cc66041ada99e00fc6268bd1299e2694a598c5882f706b40b58591140a197c0bd847f10ba078c8ba940b17f9078ea598cb0835b197c23f803f17ae313c483940b18c1067e0cf803f191e2f8c6219431034a50ac3a6846101fe11cc0d68c18833f197401f8c8517c6310c8ba885d02f7243433541018c7e04020b3d431085d04060808167033a082ca678adf041619740bd4167820252cc0ce4101833e52cc0b3838902ce069c03881e3020223ea108c36d0df5040607f865f0e9e104c44989370ec60c7438d824d26a604cc08041e38eb2117432f80b90e9e31e45fe847906ca0b2c335890b111a22a415983551b39059ea5981a7299e059a0d3c14b1586043c1a681a103360ac409e419f833e069c10681e3192a2fb45f141e380e2305c609821126fd069e0cf820d00e2069c8d188fb286218ac07f8c190cbe322c647816b0e9e16443358413121a24dc42e88d30ec618042d8871b019e09020d3c07108ba30640d381a5285603fc23981ad8cbe31945f183650e9e0b2c12741a798321d6432f845d191631945f18c8f02d611e41b2874f05961644335890b121a244447288a911a624cc30e8ddf0b621d942b9857f09f631f20cfcac3021e1b8c0d0819b056220241068c8b02df197c01f8c43173231945f1836502d6116c11383e51056473a01fc63f007d03d6004820d1685028e335803b001224348c9802301e900fe01f80a302de2e22051c16f007e0dd40cf8071098e2b0c087865f0c4206840cd81a7056202bc404866b121a24448c98933035a08340518be2835b00fcb78871b041a31f452f8b98834f19a401f819f06ea01c40d6816f041a197c335890d034e464c05141ad883a2b0c0d084c70c421b8c08787972de212ac9078437282e58cc46583f6834f08345f1419f807e05bc0cec20b138d05be1ba807102e605ba0bdcaa513862b92011cb6700462c420b7c16f136600fa050c0b1014101ae0358e0a82df00fc1ba817b08fe01c4a1593df02de1fbc258802384c6258c4758022832f118c0cf417b807e0dd403881732966082c572416f84162a9201fc375007e01c2084cb5d17dd028e1318c9480eb01d4b0540918b7a088a01fc03f012200d456181a10336043c40482b1282e19a421b4091806a00fc561814b083a02443cb84c70c42069c32f8109036e19a430581d70f8e1f643db83ab062e00c4030802d0f26460463e8917117e10a4051816f02f63cc479a86af2a8505ee2e8900b0a16403a0b7d0392046405414988948147390c70b85d11c9d024601a803f02961074263862d15861b8c242810f021206dc334860b03ae1edc4068e53204e02443ea80a31a6e40f2048cf3d2012412c048850b00621f2c81e414b958606840cd84c70c561b8c0878485014a02b412e844b0b39028e78583a1072a113c114813d027e0c9c82980a281233cf4804904b07561dac49a80611fca40649b1972309fa409a01fc035021200fc334860b101a1eba01fc7ef021200d433487970bee00fc04886030b120dd401a827f083a06dc7ff9033205e182cb5d900d0d761f1c3ec803120521dac3c08947127e229c49183f92e4a0ee480d88a11f150246334858906c23fb201fc0350c060dd401a8797021202449e3827f08de024c0f18537083a1fbc0db86690c161f1c3ec86730b164ee4018890d1ffe40a4806902f0ed621743578781128e2514453922d07fa00fc8bf409188de1e5c049809103c600d42fb841d090a19a4953836108920da4445811102260884140816f07560184023860b0f8e1f642c580310f263ffc799900d0ba240ba084c03527be533c24294050b4e1974334940b021218fc2c480f90ce23b34486919314762cbc5f74109806a1214a0593df0c7e533ca0285a70cba19c4486885d04de464c42e8035082a2a049ef866928e63e8ca528fc90e36056c067877907560184b27856281eb2d3c5af93d91615033632f89dc81630b54084853301ce0332050c57f0142050c0a2810d05610246346868f055501ae00083a6806b19a41ba8071090a00d43ce806b043e024401d800901620d0c1a380f502260cac2c48335066605ec5358ecd15e6036c53a40f580d60dd40388035012202c41a3833500d60dd40388035012202c41a383430076087c242866903f207fc2c48cfd2ac6545c31680f5235641543df8a6b153102c6242846d059e497c058810f0e420cdc25c86f501d60394a8282cf090a))))) (q (q (q (ReplayFast.packedGroup 6 0x591c1188b5a831f02e403880952c8e2d6c23b83a90bda53045b040b9807601c404a845f049602e423f9561031e0844080824b10f2197431e86690ce24814488871b1086214c36a4211849602e423f803b2ac2040447f846900e2025443c82410cba117c31e83751766108c9cf8671240a243438d88c305ea06a42b3862123460844638418f80e2063c04a4211908e55ca05cc071012a02e422f863d1225063e12587ef06ea180c41040b9812a01c43f780b8807701c404a822300e20dd401187ef007612c4120860300461fbc01d84b10cba18f465482ab104102560388095031e2d9c31f821104522d0c23b965716221e1c5458231806e17b45b04229842202540c7968516cd084604a818f16ce01c41ba8b5b030205ac1088b4308ee2952108c8071e79063e038818f08a608c4692418f8c06092c08088790cba01c414c818f2966094c65d418f8496040443c8c950dba08a204ac07106ea008c31f8223020221e432e809508ee084401188790cba18fc0c7428195ba093e14094d6812b01c404a82238c7e008c01d8b551516093c11140958c7e008c038810110f21974338890d10ba0ba40cf94b308ba0252174cacb057f52cc572419f80465ad431f819e853301c41ba882129662b2a108c4531309063e4fb8aba820b197c2c8810509d2063c2e740b988ba18fc30180b9020221e432e8299042216a4081874f240a242c488884105d21c8c44688e51266035c18e857b057e1d92166c63d127219c2159c2d1018a562a14ccac904822b12140c85d053100ee01d8057020107ce0388101161e2c64504845b059601f45af94310cbe1d3c0f98b3284a7082c39694d6849f19745b04229823a322a100d41d29ae2fca0f9c36508f2093a0f8c47f0add03360668ca883db25dc0b18b9e83c74874450807903f105be0c584e681f701e409e407d849600dc0388b2b00460b3401f403781f601f40b780370536092c1408b1082df01f407d8759049600dc23f8b1b0e9e2fb4588846906a620cc2518b35084247f442394fa81f701f4106863d1272124a07ac0ef0e7a11c4523407d849601f407a8b670c7e124c486885d29ae5a145ad40a388fe028a07ac07d04962d0c32e824b2982245c45f89db166a078c48c8b1b00ca2bf203ec023049601f423f81ed16cd028e0f6802280fb083401bc24b1685008e01b8023069a03ec051402380e200dc0118376806f092c07a8035001205bc595824b00122d0c125803b001200dc0f8807d04a507c6125803700122d5432e824b00125334486885d296a2c4201bc24b056a1d2c2298037056a0d1c242810f059e0cdc37a824b00760024238838d0566080490786211fb6200c3bc8a4482df092c004839b163500de31f803b0012197c338890b121a2d545b089b716ce239442e91930a5a13b40f981f10fea3f242b980c3006e057438f872b0efa03da07ac16f01ea0d340388023849600245aa8353069a0edc12580090c7e00ec114802306a60d341aa88071442211c1da4229962a2d5c1148b0a876b092c3ac800916361d3c8b190bd027223540708ef886d3120c67e416f81ea05bc051c24b0012197c1b483770e820a6c051437784961d041da416f877203d407dc24b001203ecb42817305360dda07dcac3021e092c01d86692d0a0a6c0b78cfd2a2e03ec5fa813d0a4616120b7c24b06ea0a6c3a284c70cb6043c9728065087e0f54014874b0c7e00240b783bf032e2d4a1dfca53190e269457d416f80122c1c0b78b0e853720cc14d43b981ea0ede1259685076b0ed40048b5516ce1d3c1db43b5849613821d7c20d167903d612580f4873700241cd8b4286ef2ca459189a516010ace167838d1499092e08087b9017108460389647182505be31f824a817302e40b7860b02020d1c1a8863f1832197c3358911126631f44128b9882df02e4080834702dd02e6080881502020844159865f003e0ddc64a80b90c06322a1bbc10105660ebc1bb96df041a197c22e863f13e63042108c60b076a02b433485850cbe05bc108950f0c7e329c32f875911ca321460c861513410ed633485850cbe05bc08082b3028a033c3018c8b0c02217448691ce84230404159845d0c7e120c47d86030cd6322c486816b10ba07d40678145015a0294108841882df040415983af2dbe083432f8a4b0bd20f8c301816f18150ebe32f820d082218fc47d81a30cde243442e917f02b6079c05680a504221fe21d6cc95145232121d4c45d121a53dc48b43a7880621420eac65303a905c622e817087434d8430c4395840a25f2129c03b04a50e4632295f0871f00044b6438b8d222c721c4c20522f90df6321894e86d7083ca744215842a5b1a1b4c58f0a090cd6371842a866701c46014317836e00d2168c0e905a10c4e1ba8070801306dc00442ed841610e216ec5190a9d0ace40a807085575084ae842818cba273a137c20b0d3509a63939056849b05ac50f41ef87de07ba123c7271961090648d8a72847332546459647188508a68ba956f070d088e2ab8670842718fc10689ca83c711dc21241b1841a276a080c603020105be1bb8c6482b318a40ac4101820205bca138bf282df04040b78adc820305bc0808639007e5c14a6b8abb29862f5a0d6c40d2825069e20484a507b505ee56c88b482df04040bd80710c7e11740d391a311f6068c241865b02de) (q (ReplayFast.packedGroup 6 0xd0c8ee850904ca0b3c240819d021a05341b6844f23ae2bdc220419d818a2e34b329297298a0b641198af70d820b020b3c2cf2b6247120afc3510911049e272913c820b1b0457b41018fd61fb401540378ca200da055c43b015503de03984f481eb1f441d183aa81e319842c88a5081d3002499040cd80122ea45dc88d71529028e0048bfa812b00243048039101a0024034808d001200e440a8ac3021e052c0cd81a1027a0ac4b36874521e5023600496532cb101f6054848c80ef002431b40718aa64d8202bc6432de500fe3d9836e807700240d94037900a0cfa011c7270e4a2f72004c009041a008c01d80370012081c03e8094804700dc0048207007601f45b09431166a2d0c23f8b1b00461d645f6874f162211a41a984a3084247f43a394fa807700dc4d98008806f040401b81010012082c125805715be008c038824d0c062b72011c03b007e00241038023004201f41d793e116bd008e01d803f0012081c03e80770046028c0f983df16bd008e011869316cd01de004820700762d0a01fc009040e082c50496a908d611fc01f88070f065a148c5964d06f25a24066403f8012081c1058a7906265aa423f846b100e2884b4284a714fa06044fd8421174e211c6644037931200da01dc0370012082c12582be806f0024125819c806b0b3c236896f00c60c12004c009006a08a432e80370c7a023422c80e90df200dc004803f006a00ec04680e90c7a0964114865d08da19c4486891110ba464c8e988d91f463f241a18b930c0631c42d680770c1631a2074c009007e00d41258259045219745608475097d023601b863d0fde002401f803500760b3c125848504b208a432e876d08da19a45658a3118ca0eb428886710e361c8c38e890b121a28cc47b885d23263e8ca528fc9019e035c068830d000255e411082d104ba170431581050daa322a01bc009006a00dc046847508ae18fc114865d2495023601b863f001200fc01a824b04b208a432e8c791582293c18f8c6c806f18fc004803f006a00ec12582290cba1db464a8acb149e3214b5a8671121a244442e88432bca056c3cb897b1732049c0468250801303c4004824b006e00ec59580f5004203a467b8c5a81eb00dc004824b165603dc62140f181e2002401d863f004600dc63080f517ae1184249890d10ba544462a80f72d0a310a07bc63f006e124c48b88bf001200ec10994e913c601945c240f18012092c01b803b00fa008459240e9806e00ec42e9193294a098ca3980cf0c1e2f5a05cccf501d1002605c8009006e2aeca7581b117ad02e633480090fde2034078960f2065002601b8009046203c2004c0f1006e03dc31f8abb18c22cac004826f01722f5a07bc0f1006e040411494c1121a217455d8c611886207405c8c4e81e300dc3348abb1426315431f80f118c253ac24b8bd7165621e432e94c10b2214440d896f71216243448887230e3a310c40687790ef623dc42e88d9042a5af47d183e101ae03440af85ad01ee17343d387e10dfe182c2818c4a81e300dc55d863f18aa03c459580090ce609bc4868bd711a621e42788779072103c631f803718aa2aec08082290cba53042c8890d10ba234c07884f10e7a1de42d784c102ce1a4c621416784ea5af421980cf263a14ac8f840f1806e08a4a60890d11ba21744858abb05da313a066c18114ee29d44fd8c48806f18fc66880cd049600ec01b8094819b0334078860302ce06b40d88211033d06c601d8879068a11a443494c0835b355c5b3419f8bda12c20b3c0f1019a19a415140f1819a5a1406680f102ce18fc10082e913ca067c3da8b1114162f6a0cfc63f1516282c5604167820208a432e94c1121a245c42e88bf2d0a02e40cf81b118da207456040f1819a06b40b380f11aae18fc545826f162103c601d887901e233ac11141678402059c108c65d19d62a2ca128b10840321e467580b9044506b630180cc81e311ac10040e989020b3c23488a3089e03c4074836d044209c401340cd819a06b411482410cba093c11c82cd197506b60d6865f0421090601d810104520d14234824f298221a465d421190f208a431f866f121a21742cf96e729ae27eca128b0884030b3c1a293c92cdd033614c80cd048208a4100885d116e06c41088b348483114c31f865d04a611d44f940cd8532121c0b380cd035b33ac15540cd85020a64066810109e252b401d87bd042a068c1f781ad04810ba6565942717c50a6631f9705019a0a64100c879045218fc2cf820115150a6631f865d0cde243442e8a0319d60a64155c24f16b50a66349810084a7093c63840cd8012088c11482810c7e1974337890d10ba28f40664241849e2eca118d68518c1084618b85d6812b00845b0403b812a00ec1088b1b045304041258878842300ec58d807d045211fc080865d007601c43348211155a18fc338890d10ba25e451e80cf1846558436a871b0e7a14446194229842201f432e803b00e22c6c60c8aad059a0404619863f092602e4486895d1845084601d8071049e30a20c7c1a324f902e6334880e807700ec04acd5300e100ee04a80b904222a2c01d8879284e2c4201dc65d0172025401d818f04222a2c5a180712c8e2d6c22f863d0cd24814338871b121a244442e91932bae2364a528fa30fe6033c0ad87790bfe587c5a584c100ee47f4b0e421180e2) (ReplayFast.packedGroup 6 0x190c22c895904fa44e205ad15b1831026647b80f11859024e25d855a809b202c4c8403d81be04141a281cd01ba03cc051803d009a0d34049809904e2089c001858b0c16094a04cc26f0e4e51cc06c8160812700f4026825901261c9c0b34093aa1a00ec1a681670e9a169c3f28661059a192ca3980d916260fe42c8895912c222b442188870ada048414882e4807b080c0db834d009a024c01d8089023e127c23e8099023600f204cd37106561f642aa403d836e02f427c803b2ac606bc29380b5009200f42aa87c50f9e14941c28030807b0cac19180990079047e0db849f199a247c195832926e21f8c3fd411b8fb217d405e92d281e7073410540df86aa0376082834d0219024e1a683450942126c01d824f01261c6c1828727030e06ca049c7d70125033623093e705cd024e1a68345094200ec12782010936105c151840b08460cfc0f9845b044e0ebc0b18899110a257c07083150d8e23040d9404d869a0d1423e8001009a128424d943f0076024c06693eb0d9a4fe43bb800f064a0c9c16b825b0681033623e87fd0366105c12784630002089412182450546004c348840b08460dcc19f81f3089e226c1d740938e3603ca026c345009a033401d849f01ba4fac8448093157a3c64757822501be1c9c1bd82ab2d1a08cc0b8877f2d0e05ac1498f7681bf00ec06f88070495037e9f59089012600ec55e8f191d5e4b3c403827106f25a3406c82d102d63b0475c82931c11024e10a87290e4e081c049820c81bb033401d8345009a4b3c9f5849f1e322af4134811f1d5e037c844834d0236083404980dd040d037e06f832b1162392c80182932069047e9f58abd1e323abc00082150686037c0f396e5064600f208dc7ef044a0ff2066c345009a42249f5834d019a03ce12783050e4e06cc2358092819b01341a682a304020d148448abd1e323abc9f5800101be5b9419180cd22323dec1c19176819b127c134803d03ce07ca026c34d021a05dc20182d308ce0d140308225069a11f4066804d02360854106872707f9013600096d3009a4abca9580f30d1a1a3c16a85690ea6559208dc0010ac6162c53881ff064a0cac198811b24be4e540238709023e08847708e0f050e3ba2110c32b04420a4c1458ede8443000408d80470442383208fc32b0002046c02380df064a0e4c1988177023e0934110875f1d1509360f48e248443000408d804706561bfc14480df00020cac198811b008e1d7c736411b864a575411040cd86f2033407c8589049a3bbc88488351072046c346914d1e2a0c3c14490ac88070b4c4d440dd8a6e1ca406e8b5085a70d1438d8225069a0b4c08680a307fb0364172888712c223040b342d3868a0b4a1a0c47d12b60f3422683410bc2232a1fcd19528e50fde48f944325a50f967968e4107bf3fd4a3e41cd869207340824355900e00ea0e6c34906aa07341ef83491865073632887e903990f7e1ef834f06922f2a1efc80b06aa0d3c1a485fb0fde5c5433294d108fe55aca8d943d194a032cb9483e50e8a256c32783df0afa41d435343e58e4e410c77b81e91ef50f7e32797150cca55aca8d95610ac242a44ad83cd0d9641d40808634879b1a34af941cd839a53421dfc7270e4a2f020decfb3220e06f47b642478e22091c3c48e2e848f072478f8f1c821304243948246860b2a7c9fb83150e52093a134c22f09423d347f881c51cf5093608b85891d4240ac08f8eee84270c14109826904990ee62a49004876f3a8c0df8fb6845f08bc1db8e4b038e389a1dbc1c903963cda1dac8190eb2002488543af86ca058cb2f43ad887a574a1d4d2df234a1bb210dc21b115107562c081d480130024b29431b80120c6a034c00900d100e6004803887370024282438d8012164a1bdc0092a750de6004966c86ef00241bd4177801205da1b7c00929a50db6004952286870024586433f80122afa18fc009178d0c5e0048b16862b002456b4313801230e2186c00918c50c160048c7485ff002463b42ed80122d62174c00919110b660048c2485a3002465b42cd801232e2162c009197d0b060048b3e857f002464842bd80123202155c00917a50a8e0048ab68533002459342818012314a13ac009188109c60048c5c84df002462f426380122cc212cc00916c9094e0048b6284a300245a3424f80122a82126c00917b1092e0048bf8848300245f5423980122f82119c00917e108c60048af8845300245c1422380122dda10ac00916e1084e0048b8e842300245cb420d80122ee2105c0091775081e0048ba88403002454a41f380122a1a0d9c00915c106c60048c14835b0024649419d801232ba0b3c009198504360048ae2820b002461840c580123282020c00915a1005606283430a120994207870d00820052062c343018a47740828167087a0432082d1dd020a29bc9074105818a47741a18167087a56cc28482cf23ba0d0c0628105033a06b418487ad021e12040d895ff016d06c618a87931a1e3b9456641ada3ba03141a182330612099457b86c1081e01020cec50923ba161c09880c50686059c21e8265033a043613284810f965942082c0c523ba0d0c284810d020a0c241198014821b03148ee834302ce11a4284810d0466043c21e95b30eba067e0888506833b103c162410d8686295a062c5090686099408682ff057a031409494c4821b))) (q (ReplayFast.packedGroup 6 0x1f64030c7590012008403490f4800f00840348039101a023401c880d004201a4242810f00ca475c8ec808f059e0cdc5c8930f005e026400381df0b0a43a2003c29d000e0182047c02100722034032802f023602c401c816723ae47940878069098e2b0c04786df028209ec076813d14e2029c28d408f8c96023a032c021005e01a41e382b50072203404890f4804300e401780210e96002415a817302ce0244032834b078d024600481670c960194132808f84b2028c0d680dd05fd019632582590416028c0d6820507ea1c4a010c039004211fc03a811900c901d6233898e80cb0d4c0514021805e0264010806501461d6401c880d208e2c4c15f820504a501963ac803901ce00e4406916306a204ec8238eb300ca0b04047821080cb081412c405988020d9c241846d0a72555c11f878d042e026c0b6402180722034017809900b20194087833b261e452c2429435067a2b0c01080750122050c09e8eb30b0a154c27e913681230a740488265054e14ba048c0bb0506010c052406580b20ad401c880d005e02641a58ac3004222848a580651d6604d49af80a480cb13fc27e916f226e18343ef809080c339fc87084ff21d901668ec91d7021e12140438059068e0b3c8d588f1172252c466b40599586131c2f2862b0c42475c01c880d005e02648f2805900de01840a880bb0092010c2b385851a0d018601c880d00422b0c8ec860d08361e7403294ef294258343f040599586131c2f28629004247648eb810f090a00e4406802f013201641a58143027a16142a980b101da16ac13d860d091e1e7413383a31701016656184c70bca00e4406802f013205442d580610042121430685bf012216f4202909319ae0cb40e9820a805f182401c80a9066a00bc3a58759102a052c56193df0342066c0ee880d024e054461785b9041a2c4c10a402f8152026430480fd013a00bc23f94cf07b250149ef841504ae0d4c0f187d90fa200240eb953302c100be07e860900722034017810f026600248b1402f8c1200e440680fd01520cd40178013001e05d402c80a50186205400440c380722034061834b05fe059c10580a3035a11d41f4848c81870024052d0471efa07a477c402f8c1200e440680a9034a107407e809d013200bc0d0819b1142075c12e8059027e1614058922f13be00241ac88fd1d66452c15784ff22dd016601c8139056205341bc9692805f182401c880d0152107407e809d06ea2b0c0fc81fb03ce002421d844502f2446c017813922c500be01c880d00123acc78d9047022e3be409f802f0186161429b80a504fe0164418883b01c604665898166814b14dc77c835905b627e4071913714e220fca41886d0d7e423204ec09d014a076c0f08135025e046207ec0a90c1200e473380fd0296002407340a98c1200e403480a9029602940ed81e103ca00243ac80e708fe4dc425181fd02b21bea054c0a9012903f630480fd001212140878ac3286a050c09e825d01da161207ec6090072039e40690f481531824034809908fe533c0f180a90b0a05140a1810f00121d6489e8ea309fa13fc893914f009e4b1a054c0990c12533c23f81e300d200e405480ed01de039c12e937103fa2b0c09686fb0c4218ac00487592d22108c30193010f8e1f6407e8161058e4ee408f40a981321824a67847f03c601a401c813d028a041c08780090eb202a412e86fb26021f640b0855108fe108c3019301032237e43e382c701fa047e4238997042502a604c860900d204f4087875900120514a67847f03c600e40b8805500a615440ef842326024e7c0f387d908a2068c1638847023e39941b7820d0452085405490c882e305c40b0c24902c213fc27e912e82e31f649804161a286140488f4127821e2024a0b82b10b09047e18f82230e060cca08dc3790e8a16148ae40f1840a5bca04cc099018a024c078847718d2037c5a583eb0ab603ce2fd8c9c8133031404980f108ee456c24192c1031a03fc04c8be72592224445d845525ae2d2c23b82050921026604c80f1818a02d463e40df8c12031204cc0c522b6120c96b92c101be026410280f102661d640c68ff281e3031496b86df0cca120c0fe81ab01be02640a692c1020e09ec0c4815f0bf6081422b861f01e22e8c1fa971e81e3187c64d4099969202641cd40df818a1b7c332848303fa06ac960810704f64b5c0498b4b0c96115c23b820505e248f452e957d116e1c6c392877910ba54447d1815b01be0d9c23689ea81bf31140ea8c4681bb1c9c231847507d64eda05ad15b0eb2534405a809310162bc49b587450212198a049c5fb012618248ad80dd01be2bc49b5839b077e03c460e8bc30c96119429680e10a86238c43281f502c6264460040f18126037c9b58af101ba456c4c88c2317964f6c60340df9016024a06ec093016a18248ad8c27163219140b2880b22b6024c05a8af126d630845e4852d08c203843949116816b11fca6886652dea04cc2ed40938126456c2fd8c288127024c2f8915b185902662c0861e8127164405a80930132160c30485370736456c60d84c30c65026630480930a6e0e6c3308591016a08146748d4d0da1024e8ad80930b02308a049c0b50cca024c04c81fc8127456c23984830126456c3048b1a813306248ad87590b8e02d46118af10c0a20143ec87b7183630cc04c812709ca) (q (ReplayFast.packedGroup 6 0x24ac8b1406987d60fc4189404b82ca0a02014c81d0339001e047804b000e11dc0348029011a0962034c0a10145001e03a80a1063e012c0038029011a0c5a003c04b00ea028418f88c112c6218c003836d066a0c5c674806b05b100a632580f0800f012c06e8727017601a40148075012a01f404e81b104ea0b2c32581630256033410880cf0162001a04ec727040a027203ec463062e0a64160847700f9037601480a100960aac11c809502fa0d0a05dc0690052028401c83790e8a203487940a180aa01d4014803900120282058c57f191902863ac80e6813b192c22c87f50a7625940b188bf247a0cca03ac0750146023c242810f0096015415a8815059e475c8ec89710d521bd4220809d11e2028412c40af85320fbc11840a18c96288c137409d8c960bfc1bb809d019e03bc1cd82051359027602a8b7f0611023e01481ac80eb00a40d6808f040a001c561810f0096096403a81a10336067415880ae811f012c3938463011e192c460853b13da5bcc4b0815b07c210c41bb888705c61b8c112837f04b209bc0b283ab0f3a0b32047c04b0e4e00a4087816911821adc15e8963019e218c03582e929920b04057802e80d717fc003404b8072059a014c03902ce012c03588c112c2221c014406b80d605cc087834d0096001c13782db00ea06742bf84c52a16325c10540758c960384047404b813a012c035829b0145012e01c847f007a01d40038833063e0aac0878ac30dc6012c0d583430816315c0508163042a0de43a283f31eb50276188806b1066028a035c47f0fca0024232806b0e4e23044ac810506de0b2c17f876122f2082c1ec826e80d71d64004847f0146015423484a30842211c18d9094805350c423f872708ca23044af88f300520cd423383ff06ce01ac3bc879d059a0b141c88258805301a4972843f0816001c39382db08fe09bc04e8105021e315c4b8802907aa082c139920f190d02764608961110e2eac095822504aa082a02ec46d2afa29743bc85a480ab0d1c1a9805500720174004959280bb0154046825906a6015410281ac80ab01543a7809280ab19941a3875900aa027404683510162017405d90fd224e04ec07240bb838e07040e58f651f5a0374749405d81620d1c3ac809d011a0d4402e813b0176442c0e381c11ee23edc06ec14f008a4d7c2fc817e8177017409d83470eb201542f886050132491c3ef8aa280bb02c41a3875900aa0274046835101ba017405d80e30b060262071c54909f2038c3e5939d01da3a2c0e38e290faa17ec2f8814f02fe0604b1a81b5047a1baa076c1cb09fa440a02ec34706a202743ac80b101ba0b6c0768ea3076e42bc0e28f7100ba13e427e80f58f6e44f202ec05d022e02642fc85131afe000a076c3470eb20154072c1330b0607ec04c87df01c7414c0b040dd81ba51dc1db813303f503762a493ed07a21b9405dcea30396442a058c3470eb240b43ac867f208d029628a924680ab02343328055027204cc2c08583258207ec96187ad088a026c24183a123fe17ac67e405581761f7405d86650bf6029402a809d06a20d1c30280b10fbe136426d93af143a1a34007827903a60e747ba40bb814a01542fd80c30d9602ec072810701364b02061c60509b102ee33285fb014a015404e8351068e1a44346868f0d8a1b3c29a80bb0dbe141ca18853904f2004c029804909a21684400839d010e18d433e8f7481771b2c02a8665011a02ec075809b03fa17c467e40bb8bf6029430284da814b0154332809d06a20d1c0778af101621f6409f81070216029434692b90e76134c26b82790136141c00b819903fa1f7411780f5100202ea054c5bf0291029607783510cca02c409f810b15e21f6402a809d011a0d1c3ac85f10bf618143ee87d1010e4d6490e801300a60eac052822f05de0f042d08775172a0bec98940a581760fdc05480a501ba0a3c06140a98786071c05440dd81ba029205dc39d014a02ec79a80dd83963892061ce1903963c9a05dc75f1ee102967ac875f1eb90156332835100020bd417582f30da601540d480b1027e041c05d409d811a0d441cd80ef0c9e160404e80a500020bdc17582f321524d0c9dd8055035202c409f80bb82161bec48e81f70b32331a052c08d0736160432780ef014a1584030862b06a217c430287d9013202ec0619259025e278434440c38f6e4bc434440bb801e4874344812f25820da40fd40a5813a02341a880a4816304bc46281fa814b0e6c57887d90b0217c42fd86050fba49bc04c8afd26b2003c90e80a9014a2d82054ce852af6419c1489100814b13940528e5b052641da052c28f051a3a6204fcb03165a2c7a04ec08d0736160432780ef06a20d1c1a986910d1a1cec85493430aca027c9dd86d300c21f7404d839b0d9e13c426b86c50da61a34283827703fa005c462957f10022bac5768afb15d22bd414b8aee813710ecaca40919f1e392c0dd8f3680c7018c1c7408f8e4a22ca046c60b005d01963a78c1880c3189495e4027900a4892010c27b05c2009a003c00700c2008403480650e9600a421f89e680cb001c030829b0072059c58980a280c3001c23f802100d200bc04c80090eb20184032808d21be078c3db81f0811b1d640048069090e3fcc87584fb09fe435c8738e7d289e04c409b87dd26e20644864804b0d723d3c51b906280cb) (ReplayFast.packedGroup 6 0x20414882250dfe2bf41a482c713260ce41f0961b166902c612c88ed16ce02d454594d1000203241fc86ff08ca192c8cb874b28e62584443884301fe11fc33295e32e2a02c458880d912aa048417282c901020a441128afd06920b1c6cd833901ce43ca064c25911da2d9c23f86652bc65c5438d8727162202c640c8cf5078a02c2000c259073602d454588ed16ce1194325847f0cca578ca68864f163605a4ab08a112ad60454aac919701922c4438d84692542159c1858001069e17840d4416982d2096405a847f0cca578cb8a885529a105a612c8665073611fc05a95610c9e17bc4768b67010e18d42ca84650c96578ca688a112ad6045465280c9032e465c588871b08d227e4ac4406980d20c341f3827482b30dfc7b94105813e04145c383e716f904165968104818f031c0ac4165a052002c806415f82be390c724809d1c89058602180470759057e0af900f027e40720afc1410016402a0acc5470a6905462fb869c829b003c9ac414b8a920ee472681c31f21052637996d48157111419080aa82870274894400b8a02002a0a0c4ff001504fe27e800a813b13ec0054095813a0252010c483004104e60cf8ac681d703ac0af40a983ae02a209ac69f071504ae2f18772816b02d400340938126001a093d3d50081047e24081a6823b09fc115411b87ea0fc41f58b7a813f2c0c04f8aee823306e40e38fa4813315ec30b857680d301a404c410f86b201541af41078b4e10bca0384b0820700ec08640cb8bf619ec33b839881630b3c234847d089d01d6032820f00e9022e045800a80eb1d3c5564037816211c401b80390cfe47ec39986770b0201d409887e9258207ec24181db0be2030ca8b83b281874744ae140758196030c01c80370b0202c402a84710fd219fc33b91fb0ffe1ccc03a86350b6e1dc483a85a102a6079c085839a819717c401c40c3816211c4a4340758a9a14d4065813c806f11c4058948700724f5440289c50c121a8c1cd84710be24ec49c8803700aa01d43ea8055018606dc0c081070796181400592470206043a083cd070c0a002a03ac03901621c1c2f888050c0a002c03a8d07248e0ea2081ce650739010601c804081e7002c503901881e31b2c93740ef89ca002a06fc441060e12bc22740dd900e09c2062c20302ee09ba057c107015e0b0204cc26307c60a6204bc5290d12002a020c10d02ee01044ff84ac80b3492410c4057807a399a020c10d02ee52cc074400b801631f402b8059012e026402088ed0962015c02685fb078603145a48b45143e2c82062c0590bf6013402088ed0962080c5678ad312762ac2020c5f10081025e128820301e1016602c80c51016015c2fd83c31381016602680c480af1824020c04110160312005c09900ae016460d8097194648f445d8933108622d4446847715aa002c062874f2ab2040c33a831d17ce04941458ba50bd603741ee409795aa015c60d8059018a040c04b811908ee05ec0e7409780ae1d6460d874f00b2161c8164057812e0164062800b01be328c2f59431193a03bc02b40df812e03148ad8ad501b2002c242942b169603141cf93d51895025e5f3848500b2002ca158b4b01be328c04b836301e6312c511816307e219242148c99116e13c444b8a4281e72d2c06f8ca327aa031206fc00b010e03143258a23189623c463480ef07d6156c2f58c9c80b3026406284870c120c0a020c09900760102005c11b01be2d2c64f80c500b2328c32893d5100a312c0b1845d01e632743229511023a05bc430885f10ba1de4634888707f6226445b800b276201fc3ff8c7d17ce1c6c21e83f1072a26340f7818918364aec5d240f38bf6031202cc11b01be2d2c64f80c500b231f4079804d189503ce062896b10be23cc1be80f280b3046c06f809915aa192c5a5817d18960164077878717ce047c093405996962b540be8c4b0c96101402c8ba5017a0fd404487b51ce2047c5f34059810e0164a758be6824f2b542368127116e22ec42c84e326da474c43d8c6907c2106c1128c1b052a2e92093c087024d047e0438ad50c962d2c5118c4b023e22dc093c38906d631a402c8ba4823f2d2c3258a23189611b456a848710ba2164a528fa318d203bc067815b07d6037402e8ba5017a0d7c1758089090a1ddc720411b818a199406f8b4b193e046c63e853f0bf6202c0268ca3193a312c101837d15aa23d44cf936b10ca32648ba8be68237083c04c8ad482331a8c5f340c181822aca00cd2df0d321a5c00c410f9c463d842808f6c8033487400c801b145d042e38882470382186a082c3ed186903e6137816b0599028607c810d014206040824107820e0fd41f98274820f08441f88228820b1d7475b804b80960a640b582ec8097058c02540fd8bd6136a078c099008103be23a8c6881db001c3ae40e780f6107c24e9537078a484a072d15b000d038e0bb810c81c323fc105860b0f7223fc07080e3081235ec47d875900123294ac3858b0fb20ed47518293229d038e3dc88ff084620642c588470eb2002418d90ae81c300ec3ca810c81bb192c22b84912afa22dc3bc885d11f225ea06dc45d08ae09d2050c11701b6028412040cd87e602241f240bb837e389a058c6510071028606c80e1062902760e281bf1e49025671681b91c71023e1028ac480fb3ac43af8eb280eb136484e897480d7)))) (q (q (ReplayFast.packedGroup 6 0xf410180c5022e040c03b85a712d653ac42d889f000e028c17f834f03160ef410540778406001c0db81770bda00e202cce4703823a12025d1d7255500a602781448043072c0e381c11d3a3dac4df8fb0803f58d49b4401581b20432004d0e1013a4362003c009003e5a140b3801f08160024025802901c209642548007021a03140688015069e03341054015803e002401480e104b2001c08684a9018a0344205801500b2082a00ac01f00520024003810d00965a1448080e104b2031432580d10a761c6c00a819d0206102ca76875905661cd413d8021042e1f1411a405981120fcc73883df1e9500562348483059e0d1405c80df002a0fcc10340298096028c00394eb021900861358020803f01640038103009606b401487dd003e3f9a014c007021a002402581ad00ee020c1f0840f08520d8445b965710ba00a2041c0090096001c02c81ad0106007e00380e3003e0002041c5ff2c3901663018008809700243018082803f0fc4137400980120164003810d095a038c0c0804b2862040c40684830142038c08183b10c1a1f743e387d90fa2007c79680311e6a3ce405786db0d5e3cac13f835d2b6e0c4413289212aaa3ca2050c007021a12b407181810096040c406839b0142031423880e90fba188479681ff07e203fc24a82bc81d3001c0868103018a2034a438f2d07e206b2004c483034607e4a18800701d2038c20881a30012001c08185a701d2068c08d945506563fac7c185cb05bd046e3e3818e81d3016400380e902190166003810d0906046c101800101c2468c20488fb0c5a047c1b38f7908ce17841d3835b0ea2016208fc11b000e0434101800111f610240d1810300121f1c08f4009820632940048759287a06140f3860b0f8e162c1ed881321cd046e00380e30206201c1c6410582360412092ce731cea027473c4123a18a39c40a090c68243193c85441158b02001a089c583000d0446011814481eb44dc8a5813f1d6503b670e8f55027e3d4a073c39b0396071c74b8f67008a5c3a05dc0bb21a5018e031912a816b02d489240bb9cee04fc86d40b5a27604fc75040ad9f6a40ac0df8ea0811b19fc04c406ba1f23a14005910680cb1f7c2af405f80163a8202ace53203204fc813402781de4522011c023000e187c01380e50eb2008c003808d010240b405a810f0cca01542fd805f133e1f7488580ad0382071c0538fb724a63dc202fc7450212455a013c74f0125008e049874f000e199409981ff090616042c1802f24b203943ac813b004617c44508cfd073608147269021028204fc81b90130bf65ada011c093000e199407280b500aa01ac2c0813300ca496496181ff088e02ec013802301cd009e3328651100a009c8fd87ff09561e2c02f84f681cf1d8c498888317c60e1c64240bb8be2001a056d02d03963a8a035c0b501ca01943ac810f000e19942fd806b015a04bc15b82ad014e496496181ff24a6110c1d281ed1ee101ae05a80e500ca1d64087800700aa01ac38682b90c3e00bc3ec8af10e8a008c1cd8ead207e072c88a406b800e181405a80e500ca1d6400380550c3e00bc03587dd01ce17c405d40e7816a325432580e500ca065a05dcbdf160a03bc07a814a80d703943ac8055000e2bc43a2806a804702d402a80231929024604880bb038a06e471a40bb81763c8a06bc1651c8d035621d924081a3058c062408b81160742067d10721f2027487f40c9813a3a0a01cc03901070004101805c80730e3401c810d0076201c0768181009600e4799858b0b12000401c810d0076201c0348f2d0f92109c3ed87d3006209fc79a84f11e721b6c3578f2b2b6e0adc150835d1242385c79483110eb6020c12f40b1a1b2438409f8e7e8133406c806809d2051018e752813f22810176003810c806b03bc813400595de082453a400180022d0c0408a8b041202c407f8081151609641cd800516ce1a8c58889670c8a00d2002c00516560964b238034800b00045a1800508ae049c5b3805d1622087c2368b1b10b2285202ec12716ce0204a758a8a800b00045a180811516082400240358bf62d6a002c081151602c404c80011686044c0888311166a11d407f89b708ae03245b387e501aa192c42084911622297406780d701a222d445b88bb0e3a21744218fa3024a056c002803516560d940ae821a806b121401a806300b903260008b4308ae2cd423a80c90916049c4f240c981022a2c05880ff04b20e6c45d8843024603643518b1081332cd405880ff01022a2c0008b431636032410480e71622045445a88bb11ca210c4998125163602c407f8a110cea050404c411580022d0c12c839b247a1a8c5b340e7841203644b381230c2620a418c40c984b20e6c2be8001168602045458a110eb2082481640b181022a2c0008b43041209645638b1b01022a2c50889aa810302c406480e5142203fc0408b1104b20e6c578880510462d9a064c25907362bc43328001168649640ff92c30886120c4f285fb0be213ac4f440b181ca2c6c0008b4301022c4422a825907362bc493488b7232620144608b668103039412c839b0b020154508875921cd000612c85f10002032407380810161039e12c88110001020612c88ed16ce51cc4b088871086256444f80b515165344b8a818901fe11fc58883cd01b22554907812105ca0fe41648431086a) (q (ReplayFast.packedGroup 6 0x2ce94180b18f6e025a005ce331f66002c7d440ad81923a02048d15522820504752408b81a2031203ec009002a4d6202fc0a10189011607b8045220e03dc0e092b11f65016e74281191c8d009e0138f5703963cca013c1c503923ffa006c05b001a009c05a8089010a0284b5b804f277603143ec805b804e0034750914d028244ea013c00d014602e40048083004e041a00ec069014603849d780530b7e151416e81430d2200740a980db0b4100be05180e109b6136400886910d1e28ac045401d80a6581a006c091001a00740178ea7017201f40419080805f1edc0058de9014603840048078803b0244006805f2299003602d800d015a0074017914c803b0074056c00d225a024604196e880b70034048912d2dd24e7402d409189ba03f4007921b0d1a037c26c405b81b602c41cd401d8d8a5ba4911800f01be4d62006c00d1d22020c06e400d8166003400e84dd005e031c2df8f6f03761edc7da401d801a177c00e802f015900769d78090801b02ec01780d901ba171c06f85dd0bbe37e40068fb500065b8c987805b0d660a4485683bb003a21cc43a922b25b208b49a5819506ea3dbc0a381ea81bb0224063d21d018e4b7a06cc0db01ba040c90e80c78d1a053205dc39b01ba0542017c0a301c2151401781430baa487496f801b2d4902ce89280b9226902c67d59011037e3a42055c0232655010e00481288077002401180ab21c500de0048023006e1b1405d40378046475c01b40398282388a01bc13721e500be06c81588013022406380b90012008c08981150072136405890f521c204c42b88f1280130024017802301664e1409e40098172002401190ec8013044c08a803909b2008c0048043006e04e2004c1090226008c05c803b00110426011812d017204da01cc02323ae02e408481370d1a044c0a2916f22da13bc01c8093228a04c42b88f16828b008c8eb80b9021204dc346811321e613bc09cc039001104de876875f21e9042605c802f00461b043618a91028a0424360812d8172008c8794109822a0422092d0750285031e0728758807700bc089803a807300bc0898038811714d40a1402f81c2028c089802f018e1a5c045808325bd024e09c91452242002c74e408b8172022a017c02f022602e404196e90117008c0ad8137022602c203dd07901f500be0a1863102b604dc089802f02be064c0ae402f810602e40178143025a022c0ab80e501f61d6424181b500f6008c35280928117058c01780810046044c09b815b024a022c0df8f9e82c7050c089815da5be487434c801b0112168209cc139013a050474a415b822a044c17c93610d1e0364063815981c216d40a1c0690c6900be089802e82733aac09f91308253008c8744119838e388a07bcf6d038e441a075c6fb0185035ea508045090606ac3c840cd82ba3db2055d0db013a434a046d151028644fa03cc0f903fa01e44f0848509be064a021c0ab019a1d14537804301ae274416d809f0112020c3ee87d90f8e1f441cd80bd04fe03dc04680eb26d202dc08c8013005a011c0618003072e2424436922d01ce3d5c88690f90a1e43fa073c39b038e056c07340eb803601bc424811881af033453780b9013e02243ee87d90736427404b80d700d65b840e581c11c6502ae2c38043817203340118a6f13b2056401180cd0e8a29bc041809f0fba1f6407187c7012e04a400780eb0086298c0b080ab03fa33f40728986815710ec055412982b21f6404b808d01c602bc3ee8089013e008c066874514de021c0b1873f02ca04e407c843b088a04a452c41658d9a038c05787dd0112008c04392f100de22ac348802301ca52a483c888120ea07fc2a0827a82c70e6c34f87150c6a41d4b038119837a04640aecf6702b702747b04159802a47fa0a5c40708f64642090c38102b1001e0908006828b4bfc003408d811a001a061c0c3000d032e06580068277227400340fd81fa001a026c04d000d018603080068273275400341338272001a097c837000d049e283800680ff01fc0034017802e001a08fc301000d046e5788006822f2b1c003410dae2a001a082d4d1000d040e303800681f74b0400340f9a4b2001a074d2c3000d038e33c800681c319dc00340df8bd6001a06ec5fd000d036e2f9800681b3193400340d18cca001a066c805000d03163408006817319fc00340af8cfa001a051c67b000d02863278006813f1824003408b8dfe04940a0800b21a100de255803714dd02262fd8006810717c400340779016001a039c605000d01a60038605010d017604b87d900c5015e4b9800680833ea47d7809d1f6500f6082809e80771bcc01cd21b004601cc07d40298f6659aa003c00700b90096b5b801580460124014400780720004003803b100e001c070803d06ea045c0b380a30c96230400a896310c6009430180f8800f001c0d6403d807600f43f7880d00720004137803d01c2015caac80a2807b00f40208166807b001c01d80dd04e9001e01d8487101a00e400080410412121c06d800706ee124445b885d04de535c30182cc807300f40d6820302ee00f4034842911720fec03b808b000e06dc2ff803880ef045c08180770b4e062c0414069836e001c0344083800e0bfa01ec11700ee080c01e81030b4e05dc0db80d11e56001c2e98f8303160bfa01ec117020600f44038166807b) (ReplayFast.packedGroup 6 0x23c07785748037000c070823a8027020c039800300d2002404f80890c5e41d42d080cb0026006c05b802782160002012c0e10142050a011c00b0006038405086e90ea614c40a1800323b20384044907524a1000e00187d90056002a00fc7070e16040406880a102ae0554a068066802f060c9b44003800e01cc00180970f6e01cc04180070006025c008c9e101f1000e0018011000e01cc04180a50082033c00b809f010601cc00380a5019e00440208003004e029c017814f01d5005e4df802e8007020c05280450106027c0018081085d000e03980ef00e600440038041004e09fc03780cf0106027c8a0803b21b61f4405b80d3055a023401683b1105e000a008c01100da062407c4011813e004403980170102573a00bc0110016001c02280730106027c044813b243a018404c87d101024da405e80b7019a08dc0f6820913f5004600380730106029406781c10131002e00380730106027c1cd8011003e002c01180a3002e029403581c300b1008e03480730106004404480d10031007e03987b70021005e03980830022461428b809f0112028cb1a80368017020c00580732dd20042005c011000e01cc0418089002e002c07080a300d2006200bc0110106029200ac023057602f2008c01500e6001c02b87d900c6005404f839b0fb2015c00880730112010c00f8578802b015c0038073013201cc0038057019e004404f839b03820102008c057013e0e6c0038073010600540378017238602f406989bf2b9e011c2418025005e1f543e582bb00220aa41eb80030052058409080c11d7d00be06681c7013100a604f839b00e6071c0198098804b01cc04f80bd000e033c3ec82bb21d1005e00a8083002e034406b4017800e01cc0128017019d00960038073004a005c04c4025813e0e6c0038073038e033400bc7d900850056039800700b900463e587d500ca1aac14f80d4801f0bf47cb4007800e01a405180e1017201cc0418089001e120c0fe80fb002200bc2a280b4802301a405180e1001201cc04496b7010a1b142a28ca50c6a41d434c81350e1d003e00380e1001201cc041809f0112003c01296b6801f027c03980070012038400b808900e213bc0268df9008a020c00a8029007a00440078cfd19a900f600380b900e6020c0449359233e09b43f0402983fe03e407481170886026c67e963106ae00f409140178092098200ac007017201cc0448df90106027c16182c7002a005c07c8cfd07a600fa00bc0b9001201cc04492a50fc232948cf40158656045a003c09f0106001c0688015002e009667e81fb03fa121465240178112027c0418073002e001c0688025002a021c0268df9008a4d648cf93b909b61a341d5805123ae00a4af1890301360d749554029816e00a401e82c3058e4824195807a80a3028434880d10a96156466e90750b421214a1e81fa802f03440438df900a64e9c452935927721a4400b832f0ab1005e05090a9002e5b240c0400781a2009400a80730112001a012c07301121f6402f8084800f001c02480d1090607f407d8df9004e31fc6524007a772136c093812f000d00560118073011200549dc8025009601f2026c083011201cc0634045821a014403b809f01060004039808900b601340c080d1020a11fc05f80c5094e008c050843d017a034c4fe93fd0576026406780e70089022e5498a970efe2a3202dc09f00a201dc044804d030200ac01b405180ee027c041800100e6022400480bf021a016c0268181012210f421d846908d612c4045835b022e4c942c38051023a0e72028c09f00e61edc03480a301c2020c02883d719ba1514076809d039603bc710409d9e5e3cc409f8e1680a3028c070807301121f2c09580510a8a050a045c077017e0d24045409180ee57aa045c09f021a02240268181010601cc03b805b0f6e02fc004800101160f4c15287e10122467c6528104812301cc0af8051038e07140568a1a811701dc04f8089010601a405180e10012015c082847f2ac250f466e863527e6052a02bc00900ad016e05f8009017a0d2407091c301a6004423d951a80a3042c3db80ed02be072c7128e1f013a3882027c20904062bba01fd19f0fc100a674290ff0282441a013c0830052052405888c5004e00e63ee8090804f02c446280a9013e009c0004029813e022405880b3015237e401480bb0f861f44015c0a1011500a605887b7016602a446280c9015e1f7403b87d10f8e00a401b92ab021e00ac09940378736009e013805a8057013c2b284d700a214c401f821d00560f3c37e4029811203243ee80370b4e038c04380b10f6e02cc05488c5213a253424181ff078241d401492e31dca27ec01c80ef1ed1032605887b7118a024205dc405075502d631a84f702561f8201cc0391ecd02ce04180b5016601843e880b50166018405880891bf2027c67e93b926b21f7403b80a923ae0eac01e92b6816b02c404480a109b6027c67e40b3816602c4044809f19fa1e62059c0b10112013c9b093590d2241d404380d10ab100de05888c50112044402793590d2241d49b080b3010e1564071894d006d02ce2ef96d50d1a01f2058c0b10166076c9af80b507361edc0668099038e033c072947703b64bbc023802301121f7405d84050106076205dc285073902d60ed87b70166026408d935f019a02040e387dd019d))) (q (ReplayFast.packedGroup 4 0x22a00ec00100e6020c04f80890816002c086401b80021f743ef80730125005e0f6820f13f5004e00087dd0fbe01cc00e8092801f0004039809f011202f420d8016800f00043e6803100121f740398083013e001c00980bd0842003c2174013800e00043e68031014600243ee87df00e6020c044815f09de003c0834007801200043ef80730106027c044800302be002c20580068017028c0708cfd26b2136c34885450249001e0048083085e01cc00087dd0069000e00080730106027c05e840f01a500060398007000602e4009800101e6020c039809f011202943db921d2c6a009a000c0450106000c004842f00e603bc00080730006002405c800b002a00848824001813e000200ac06901c2002405087b700f1004e00987cb0046020c03980032dd20114004842f0172001c04f801b003e452c07a80151f7e172c8bd401f80ea000200ac0130016000c00480730106027c00a401b8026020c039800b00065ba43e58045001210bc05c8007013e00c402a800f002b02f4265801f0185004e3e5808300e6000c3ea80e1013e004c1b88a6d026a08ec08f81b480271f2c011808300e6000cb7480090172001c04f801b0026015400a80bd0a3a034a009c01b0312000c005809f010601cc0228013004a14ac004842f0112045c07f80010406) (q (ReplayFast.packedGroup 3 0x44006401380021f740214011814a01040dc80cc8017000400287df012e002c039808300210036015839a8017001400087df012e01cc3db4009800a01cc00087df0071001e00280010fba40ca002c00500e6020c04480a301c201a400a8018800b0024039809f000a000c070823b099603e2002c00700d2028c070800900021f743ef80730106027c0448013003637e42778071001a007400b839b0a8a00140058cdd0476494404d835d026d0016070800900021f743ef809f081e120c0fe83c903a6001200bc01d0002022403987d709de01fc6fc80090fba1f7c041809f012a002c1e48405081e005c0e98f7f009e) (ReplayFast.packedGroup 1 0x800300e6020c04480c700110006001800500021f7c0398089015603c4025926e8007001c00280010fba1f7c0398083013e002c009800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39008 : (runProg 6 (evenMask 217) (s39008,get4 s39008 0) p39008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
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
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h63 h64 h79 h80 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3208,(R Z7438 u80 80),(R u1 Z3 1)⟩,⟨(R u79 (R Z776 u77 77) 79),(R (R Z4417 u63 63) u127 127),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1441,Z5514,Z1441,Z1441⟩,⟨(R u108 Z2283 108),(R Z6700 u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z141,Z3527,(R Z7544 u40 40),Z141⟩,⟨Z991,Z4741,Z991,Z991⟩,⟨(R u93 Z1590 93),Z5720,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),Z6829,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u39 Z307 39),Z3737,Z7699,(R u39 Z307 39)⟩,⟨Z1139,Z4953,Z1139,Z1139⟩,⟨Z1834,(R Z6112 u80 80),Z1834,Z1834⟩,⟨(R u56 Z2647 56),(R Z7071 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4030,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,Z5345,Z1322,Z1322⟩,⟨Z2071,Z6416,Z2071,Z2071⟩,⟨(R Z2968 u60 60),(R Z7294 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R Z7457 u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1457 124),Z5557,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z6755,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z174,Z3581,Z7584,Z174⟩,⟨Z1020,Z4808,Z1020,Z1020⟩,⟨Z1650,(R (R Z5782 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u113 Z2516 113),(R Z6858 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3793,(R Z7740 u64 64),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1173 u24 24),Z4981,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z1861 108),(R Z6204 u40 40),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2743,(R Z7180 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R u79 Z543 79),Z4082,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1351,Z5377,Z1351,Z1351⟩,⟨Z2133,(R Z6484 u24 24),Z2133,Z2133⟩,⟨Z2990,(R Z7341 u24 24),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R Z7481 u80 80),(R u1 Z45 1)⟩,⟨Z928,(R (R Z4588 u63 63) u127 127),Z928,Z928⟩,⟨(R u93 Z1488 93),Z5603,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R Z6782 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3620,(R Z7632 u64 64),Z194⟩,⟨Z1038,(R (R Z4848 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1712,(R (R Z5862 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6911,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3845,(R (R Z7775 u40 40) u64 64),(R Z403 u80 80)⟩,⟨Z1200,Z5010,Z1200,Z1200⟩,⟨(R Z1946 u40 40),(R (R Z6304 u24 24) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2782 u120 120),(R Z7207 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z571,Z4254,Z571,Z571⟩,⟨Z1385,Z5422,Z1385,Z1385⟩,⟨(R u108 Z2178 108),Z6552,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7398 u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3455,(R Z7507 u24 24),(R u1 Z99 1)⟩,⟨Z960,(R (R Z4690 u63 63) u127 127),Z960,Z960⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5652 u63 63) u127 127),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6801,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3677,(R (R Z7659 u24 24) u64 64),(R u14 Z267 14)⟩,⟨(R Z1116 u24 24),Z4896,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1763,Z6016,Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6965,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z470 14),Z3877,(R Z7813 u40 40),(R u14 Z470 14)⟩,⟨(R Z1253 u120 120),(R (R Z5046 u63 63) u127 127),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1972,Z6352,Z1972,Z1972⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7249 u40 40),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4312 u63 63) u127 127),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1413,Z5459,Z1413,Z1413⟩,⟨(R u108 Z2225 108),(R Z6616 u40 40),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3100 124),(R Z7419 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3306,(R (R Z7443 u64 64) u80 80),(R u1 Z14 1)⟩,⟨(R u14 Z791 14),Z4436,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1445,Z5522,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6714,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z158,Z3533,Z7559,Z158⟩,⟨Z998,Z4749,Z998,Z998⟩,⟨Z1612,Z5733,Z1612,Z1612⟩,⟨(R u49 Z2496 49),Z6834,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z329,Z3756,(R Z7707 u40 40),Z329⟩,⟨Z1144,Z4959,Z1144,Z1144⟩,⟨(R u108 Z1846 108),Z6132,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2668 124),(R Z7080 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z512,(R (R Z4046 u63 63) u127 127),Z512,Z512⟩,⟨Z1330,Z5353,Z1330,Z1330⟩,⟨(R (R Z2080 u103 103) u120 120),Z6436,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2972 u60 60),(R Z7298 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R (R Z7462 u40 40) u80 80),(R u65 Z32 65)⟩,⟨Z904,Z4532,Z904,Z904⟩,⟨(R u29 Z1468 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6760,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z180,Z3589,(R Z7597 u40 40),Z180⟩,⟨Z1025,Z4814,Z1025,Z1025⟩,⟨(R Z1656 u80 80),(R (R Z5801 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,Z3800,(R Z7745 u40 40),Z380⟩,⟨Z1179,Z4989,Z1179,Z1179⟩,⟨Z1867,Z6224,Z1867,Z1867⟩,⟨(R u56 Z2750 56),(R Z7189 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,⟨Z1356,Z5385,Z1356,Z1356⟩,⟨Z2146,Z6500,Z2146,Z2146⟩,⟨Z3015,(R Z7354 u40 40),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3410,(R Z7486 u80 80),(R u65 Z65 65)⟩,⟨Z933,Z4614,Z933,Z933⟩,⟨(R u93 Z1493 93),Z5611,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6787 u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7639 u24 24),(R u65 Z232 65)⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨Z1737,Z5964,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R (R Z6934 u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R Z7790 u64 64),(R u1 Z408 1)⟩,⟨Z1232,Z5019,Z1232,Z1232⟩,⟨Z1956,(R Z6315 u80 80),Z1956,Z1956⟩,⟨(R Z2786 u120 120),(R Z7226 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z579,Z4270,Z579,Z579⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨Z2203,(R Z6568 u64 64),Z2203,Z2203⟩,⟨(R u124 Z3085 124),(R (R Z7403 u40 40) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R Z7514 u40 40),(R u1 Z103 1)⟩,⟨Z969,(R (R Z4706 u63 63) u127 127),Z969,Z969⟩,⟨(R u93 Z1528 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6812,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3684,(R (R (R Z7666 u24 24) u40 40) u64 64),Z283⟩,⟨(R Z1121 u24 24),Z4938,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1783 39),Z6032,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2602 113),Z6986,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3946,Z7833,(R u14 Z476 14)⟩,⟨(R u93 Z1286 93),Z5314,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6368,Z1976,Z1976⟩,⟨Z2893,Z7259,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z682 14),Z4326,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1418,Z5474,Z1418,Z1418⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7424 u24 24) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z7448 u80 80),(R u65 Z20 65)⟩,⟨Z795,Z4462,Z795,Z795⟩,⟨(R u124 Z1449 124),(R (R Z5531 u63 63) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2299 45),Z6726,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z162,Z3540,(R (R Z7570 u24 24) u40 40),Z162⟩,⟨Z1005,Z4789,Z1005,Z1005⟩,⟨(R (R Z1630 u24 24) u64 64),Z5745,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6843,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,Z7718,(R u79 Z340 79)⟩,⟨Z1148,(R (R Z4965 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1851,(R Z6168 u64 64),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7110 u24 24) u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z533 u15 15),Z4060,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1337,Z5361,Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R Z6452 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z7303 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R (R Z7466 u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z920,(R (R Z4549 u63 63) u127 127),Z920,Z920⟩,⟨(R u29 Z1474 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6768,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3596,(R (R Z7611 u40 40) u64 64),Z186⟩,⟨Z1029,Z4828,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5816 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6877 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z3827,(R Z7758 u64 64),Z386⟩,⟨Z1184,Z4997,Z1184,Z1184⟩,⟨(R u109 Z1905 109),(R Z6264 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z7193 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z556 79),Z4113,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1360,Z5401,Z1360,Z1360⟩,⟨(R Z2158 u44 44),Z6519,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3028 124),(R Z7369 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,Z7490,(R u65 Z69 65)⟩,⟨Z942,(R (R Z4620 u63 63) u127 127),Z942,Z942⟩,⟨Z1500,Z5632,Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R Z6791 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3644,(R Z7643 u24 24),(R u14 Z249 14)⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5980,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z6942 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R Z7805 u40 40),(R u65 Z440 65)⟩,⟨Z1239,Z5024,Z1239,Z1239⟩,⟨Z1962,(R Z6328 u80 80),Z1962,Z1962⟩,⟨(R u39 Z2803 39),(R (R Z7237 u24 24) u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z590 u44 44),Z4277,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1403,Z5437,Z1403,Z1403⟩,⟨(R Z2212 u44 44),Z6587,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7409 u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R Z7521 u64 64),(R u65 Z117 65)⟩,⟨Z979,(R (R Z4731 u63 63) u127 127),Z979,Z979⟩,⟨(R u93 Z1535 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6818 u24 24),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨Z292,Z3708,(R Z7680 u24 24),Z292⟩,⟨Z1128,Z4942,Z1128,Z1128⟩,⟨(R Z1813 u103 103),(R Z6056 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7015 u40 40) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,Z3998,Z7844,Z489⟩,⟨(R u93 Z1299 93),Z5322,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1996 39),Z6384,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R Z7268 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4344,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨Z1425,Z5489,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6672 u64 64),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z3180 u64 64),(R (R Z7429 u24 24) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R (R Z7452 u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1453,(R (R Z5541 u63 63) u127 127),Z1453,Z1453⟩,⟨(R u45 Z2304 45),Z6750,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z166,Z3566,(R (R Z7577 u24 24) u64 64),Z166⟩,⟨Z1016,(R (R Z4798 u63 63) u127 127),Z1016,Z1016⟩,⟨Z1641,(R (R Z5760 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3765,(R Z7726 u64 64),Z354⟩,⟨(R Z1169 u24 24),Z4977,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1855 108),(R Z6188 u24 24),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2731,Z7165,Z2731,Z2731⟩⟩,⟨⟨(R Z538 u15 15),Z4070,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1345,(R (R Z5372 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R Z6472 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R Z7312 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R Z7476 u80 80),(R u1 Z41 1)⟩,⟨Z924,Z4556,Z924,Z924⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5593,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),(R Z6778 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z190,Z3616,Z7625,Z190⟩,⟨Z1033,Z4836,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6906,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z3832,(R Z7770 u40 40),Z395⟩,⟨Z1196,Z5003,Z1196,Z1196⟩,⟨Z1931,(R Z6292 u64 64),Z1931,Z1931⟩,⟨Z2778,(R Z7199 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z566,(R (R Z4118 u63 63) u127 127),Z566,Z566⟩,⟨Z1370,Z5410,Z1370,Z1370⟩,⟨(R u108 Z2173 108),(R Z6532 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3035 124),(R (R Z7376 u40 40) u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R Z7500 u64 64),(R u1 Z89 1)⟩,⟨Z954,(R (R Z4670 u63 63) u127 127),Z954,Z954⟩,⟨(R u29 Z1504 29),Z5641,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2381 u78 78),Z6795,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u14 Z261 14),Z3656,(R (R Z7651 u24 24) u64 64),(R u14 Z261 14)⟩,⟨Z1091,Z4874,Z1091,Z1091⟩,⟨Z1759,Z5996,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z6950,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3873,(R Z7809 u40 40),(R Z455 u77 77)⟩,⟨(R Z1249 u120 120),Z5037,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1968,(R Z6340 u80 80),Z1968,Z1968⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7242,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z599,Z4290,Z599,Z599⟩,⟨Z1409,Z5449,Z1409,Z1409⟩,⟨(R u108 Z2220 108),(R Z6600 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7413 u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R Z7540 u40 40),(R u65 Z127 65)⟩,⟨Z985,Z4737,Z985,Z985⟩,⟨(R u29 Z1564 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2467 108),(R Z6823 u24 24),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z297 u78 78),Z3719,(R Z7689 u40 40),(R Z297 u78 78)⟩,⟨Z1135,Z4947,Z1135,Z1135⟩,⟨Z1818,(R Z6072 u40 40),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z7033 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z501,Z4012,(R Z7848 u64 64),Z501⟩,⟨Z1311,(R (R Z5339 u63 63) u127 127),Z1311,Z1311⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6400 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2946,Z7285,Z2946,Z2946⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4367 u63 63) u127 127),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1437 u60 60),Z5501,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2279 108),Z6684,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3195,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3209,(R Z7439 u80 80),(R u1 Z5 1)⟩,⟨(R u14 Z788 14),(R (R Z4418 u63 63) u127 127),(R u14 Z788 14),(R u14 Z788 14)⟩,⟨Z1442,Z5516,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6704,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z146,Z3528,(R (R Z7545 u40 40) u64 64),Z146⟩,⟨Z992,Z4742,Z992,Z992⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5723,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2490 49),Z6830,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3738,Z7701,(R u39 Z310 39)⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨(R (R Z1839 u40 40) u44 44),Z6120,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2652 u60 60),(R Z7073 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z509,Z4032,Z509,Z509⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨Z2074,(R Z6420 u40 40),Z2074,Z2074⟩,⟨(R Z2969 u60 60),(R (R Z7295 u24 24) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R Z7458 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1458 124),(R (R Z5558 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),(R Z6756 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3582,Z7585,Z175⟩,⟨Z1021,Z4811,Z1021,Z1021⟩,⟨(R Z1653 u80 80),(R (R Z5788 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),(R Z6859 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3794,(R Z7742 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1175,Z4982,Z1175,Z1175⟩,⟨(R u108 Z1862 108),Z6212,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2745 56),Z7183,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u79 Z544 79),Z4084,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1353,Z5380,Z1353,Z1353⟩,⟨Z2136,(R Z6488 u24 24),Z2136,Z2136⟩,⟨Z2991,(R (R Z7342 u24 24) u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R (R Z7482 u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z930,Z4596,Z930,Z930⟩,⟨(R u93 Z1489 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z6783 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R Z7633 u24 24),(R u1 Z195 1)⟩,⟨Z1039,Z4849,Z1039,Z1039⟩,⟨Z1723,(R (R Z5868 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z6916 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3847,Z7783,(R Z404 u80 80)⟩,⟨Z1228,(R (R Z5011 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z1948 u40 40),(R Z6307 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2783 u120 120),Z7212,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z573,Z4256,Z573,Z573⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨(R u124 Z3082 124),(R (R Z7399 u24 24) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R Z7508 u24 24),(R u1 Z100 1)⟩,⟨Z962,(R (R Z4691 u63 63) u127 127),Z962,Z962⟩,⟨(R u29 Z1509 29),Z5658,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R Z6805 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z270,Z3679,(R (R Z7661 u24 24) u40 40),Z270⟩,⟨(R Z1117 u24 24),(R (R Z4897 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6970 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3878,(R (R Z7814 u40 40) u64 64),(R u14 Z471 14)⟩,⟨Z1254,Z5049,Z1254,Z1254⟩,⟨Z1973,(R Z6356 u24 24),Z1973,Z1973⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z7251,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),Z4314,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1414,(R (R Z5463 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2231,(R Z6620 u40 40),Z2231,Z2231⟩,⟨Z3105,(R Z7421 u80 80),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3309 124),(R Z7444 u80 80),(R u1 Z16 1)⟩,⟨(R u14 Z792 14),Z4442,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u124 Z1446 124),Z5525,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6716 u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z159,Z3534,(R Z7560 u64 64),Z159⟩,⟨Z999,(R (R Z4750 u63 63) u127 127),Z999,Z999⟩,⟨(R Z1627 u24 24),(R (R Z5737 u63 63) u127 127),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2505 49),Z6835,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3758,(R Z7708 u40 40),(R u79 Z331 79)⟩,⟨Z1145,Z4960,Z1145,Z1145⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨(R u124 Z2669 124),(R (R Z7081 u64 64) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z522,(R (R Z4047 u63 63) u127 127),Z522,Z522⟩,⟨Z1333,Z5356,Z1333,Z1333⟩,⟨(R (R Z2081 u103 103) u120 120),Z6440,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2973 124),(R (R Z7299 u40 40) u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R (R Z7463 u40 40) u80 80),(R u65 Z34 65)⟩,⟨Z906,Z4534,Z906,Z906⟩,⟨(R u29 Z1470 29),Z5575,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6761,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z183,Z3591,(R Z7604 u64 64),Z183⟩,⟨Z1026,Z4824,Z1026,Z1026⟩,⟨(R Z1657 u80 80),(R (R Z5806 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,(R Z6873 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z382,Z3811,(R (R Z7747 u40 40) u64 64),Z382⟩,⟨Z1180,(R (R Z4990 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1871,Z6228,Z1871,Z1871⟩,⟨Z2751,(R (R Z7190 u24 24) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u79 Z550 79),Z4100,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1357,Z5388,Z1357,Z1357⟩,⟨Z2154,(R Z6504 u40 40),Z2154,Z2154⟩,⟨Z3019,Z7357,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R (R Z7487 u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨(R u93 Z1495 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6788 u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7640 u24 24),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),(R (R Z4858 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1749,Z5968,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z6935 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R Z7793 u64 64),(R u1 Z420 1)⟩,⟨Z1233,(R (R Z5020 u63 63) u127 127),Z1233,Z1233⟩,⟨Z1957,(R Z6316 u80 80),Z1957,Z1957⟩,⟨Z2787,(R Z7227 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z582,Z4274,Z582,Z582⟩,⟨Z1395,(R (R Z5430 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2209,(R Z6572 u40 40),Z2209,Z2209⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7405 u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z7516,(R u1 Z104 1)⟩,⟨Z970,(R (R Z4707 u63 63) u127 127),Z970,Z970⟩,⟨(R u93 Z1530 93),Z5675,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6813,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z285,Z3686,(R Z7674 u24 24),Z285⟩,⟨Z1122,Z4939,Z1122,Z1122⟩,⟨(R u39 Z1784 39),Z6036,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2603 113),Z6996,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3974,Z7835,(R u14 Z478 14)⟩,⟨(R u93 Z1287 93),Z5317,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),(R Z6371 u40 40),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2895 49),(R Z7264 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z688 14),Z4332,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1419,Z5476,Z1419,Z1419⟩,⟨(R u108 Z2269 108),Z6660,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7425 u24 24) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z7449 u80 80),(R u65 Z21 65)⟩,⟨Z796,(R (R Z4465 u63 63) u127 127),Z796,Z796⟩,⟨Z1450,Z5535,Z1450,Z1450⟩,⟨(R u45 Z2300 45),Z6743,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z163,Z3542,(R Z7572 u24 24),Z163⟩,⟨Z1009,Z4792,Z1009,Z1009⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5746 u63 63) u127 127),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z6844,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R Z7722 u64 64),(R u79 Z343 79)⟩,⟨Z1160,Z4967,Z1160,Z1160⟩,⟨(R u108 Z1852 108),(R Z6176 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2708 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z534 u15 15),Z4062,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1341,(R (R Z5362 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u45 Z2095 45),(R Z6456 u24 24),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2983 124),(R Z7304 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z921,(R (R Z4550 u63 63) u127 127),Z921,Z921⟩,⟨(R u29 Z1476 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),(R Z6771 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z187,Z3613,Z7618,Z187⟩,⟨Z1030,Z4829,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6880 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z3829,Z7761,Z389⟩,⟨Z1186,Z5000,Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z6272,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R (R Z7194 u40 40) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z557 79),Z4114,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1362,(R (R Z5402 u63 63) u127 127),Z1362,Z1362⟩,⟨(R Z2159 u44 44),Z6520,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3029 124),(R Z7371 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R Z7493 u40 40),(R u65 Z70 65)⟩,⟨Z944,Z4656,Z944,Z944⟩,⟨(R u29 Z1501 29),Z5633,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z251,Z3647,(R (R Z7644 u24 24) u40 40),Z251⟩,⟨(R u93 Z1077 93),Z4866,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R Z5984 u24 24),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z6943 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R Z7806 u40 40),(R u65 Z441 65)⟩,⟨Z1241,Z5027,Z1241,Z1241⟩,⟨Z1963,(R Z6332 u80 80),Z1963,Z1963⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7238,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z593,Z4280,Z593,Z593⟩,⟨Z1406,Z5438,Z1406,Z1406⟩,⟨Z2215,Z6588,Z2215,Z2215⟩,⟨(R u124 Z3091 124),(R (R Z7410 u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R Z7523 u40 40),(R u65 Z118 65)⟩,⟨Z980,(R (R Z4732 u63 63) u127 127),Z980,Z980⟩,⟨Z1553,(R (R Z5697 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6819 u24 24),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3710,(R (R Z7681 u24 24) u64 64),(R Z294 u78 78)⟩,⟨Z1132,Z4943,Z1132,Z1132⟩,⟨(R Z1814 u103 103),Z6060,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z7022,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z4006,(R Z7845 u64 64),Z495⟩,⟨Z1304,Z5325,Z1304,Z1304⟩,⟨(R (R u39 Z1998 39) u40 40),Z6388,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2933 113),(R Z7269 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4362,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨Z1427,(R (R Z5493 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u108 Z2275 108),Z6676,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3181 u64 64),(R (R Z7430 u24 24) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7453 u40 40) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1454 124),(R (R Z5550 u63 63) u127 127),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2307 45),Z6751,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z167,Z3568,Z7578,Z167⟩,⟨Z1017,Z4799,Z1017,Z1017⟩,⟨Z1643,Z5772,Z1643,Z1643⟩,⟨(R u113 Z2513 113),Z6852,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z355,Z3767,(R Z7729 u64 64),Z355⟩,⟨(R Z1170 u24 24),(R (R Z4978 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1857,Z6192,Z1857,Z1857⟩,⟨Z2734,(R Z7169 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u79 Z539 79),Z4072,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1347,Z5373,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R Z6476 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R Z7320 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R Z7477 u80 80),(R u1 Z42 1)⟩,⟨Z925,Z4562,Z925,Z925⟩,⟨(R u93 Z1484 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6779 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z191,Z3617,(R Z7626 u64 64),Z191⟩,⟨Z1034,(R (R Z4837 u63 63) u127 127),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5852 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6907,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,Z3837,(R Z7771 u40 40),Z398⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨Z1934,(R Z6296 u80 80),Z1934,Z1934⟩,⟨Z2779,(R Z7200 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z567,(R (R Z4119 u63 63) u127 127),Z567,Z567⟩,⟨Z1380,(R (R Z5411 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u108 Z2174 108),Z6536,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3051 u127 127),Z7390,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,(R Z7501 u24 24),(R u1 Z90 1)⟩,⟨Z957,(R (R Z4671 u63 63) u127 127),Z957,Z957⟩,⟨(R u29 Z1505 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6797,Z2382,Z2382⟩⟩,⟨⟨(R u14 Z262 14),Z3671,(R (R Z7652 u24 24) u40 40),(R u14 Z262 14)⟩,⟨Z1095,(R (R Z4875 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1760,(R Z6000 u40 40),Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R Z6951 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z459,Z3874,(R Z7810 u40 40),Z459⟩,⟨(R Z1250 u120 120),(R (R Z5041 u63 63) u127 127),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1969,(R Z6343 u80 80),Z1969,Z1969⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7243,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4306,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1410,(R (R Z5453 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u108 Z2222 108),(R Z6608 u40 40),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3096 124),(R Z7414 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3512,(R Z7541 u40 40),(R u65 Z128 65)⟩,⟨Z986,Z4738,Z986,Z986⟩,⟨(R u93 Z1580 93),Z5711,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2472 108),(R Z6824 u24 24),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z298 u78 78),Z3721,Z7691,(R Z298 u78 78)⟩,⟨Z1136,Z4950,Z1136,Z1136⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z7053 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z4016,(R Z7851 u64 64),Z505⟩,⟨Z1315,Z5340,Z1315,Z1315⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6404 u24 24),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2952,(R Z7286 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z4368 u63 63) u127 127),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1438 u60 60),(R (R Z5502 u63 63) u127 127),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6688 u64 64),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3205,(R Z7434 u80 80),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3302 124),(R Z7440 u80 80),(R u1 Z10 1)⟩,⟨(R u14 Z789 14),(R (R Z4420 u63 63) u127 127),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u124 Z1443 124),Z5519,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6708 u64 64),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z147,Z3530,Z7552,Z147⟩,⟨Z993,Z4744,Z993,Z993⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5724 u63 63) u127 127),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2492 49),(R Z6831 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3739,(R Z7704 u64 64),(R u39 Z319 39)⟩,⟨Z1142,Z4955,Z1142,Z1142⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6124 u24 24),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u124 Z2662 124),(R (R Z7074 u40 40) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4042,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R (R Z5351 u63 63) u127 127),Z1327,Z1327⟩,⟨(R (R Z2077 u103 103) u120 120),Z6428,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2970 u60 60),(R Z7296 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,(R Z7459 u80 80),(R u65 Z30 65)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨(R u124 Z1459 124),Z5567,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3585,(R Z7587 u64 64),Z178⟩,⟨Z1022,(R (R Z4812 u63 63) u127 127),Z1022,Z1022⟩,⟨Z1654,Z5797,Z1654,Z1654⟩,⟨(R u113 Z2518 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3797,(R Z7743 u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1177,Z4985,Z1177,Z1177⟩,⟨Z1863,Z6216,Z1863,Z1863⟩,⟨(R u56 Z2748 56),(R Z7187 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u79 Z545 79),Z4088,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1354,(R (R Z5381 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2144,(R (R Z6492 u24 24) u64 64),Z2144,Z2144⟩,⟨Z2997,(R Z7345 u40 40),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R Z7484 u80 80),(R u65 Z63 65)⟩,⟨Z931,Z4602,Z931,Z931⟩,⟨(R u93 Z1490 93),Z5608,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6784 u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R Z7634 u24 24),(R u65 Z221 65)⟩,⟨Z1040,Z4852,Z1040,Z1040⟩,⟨Z1735,Z5956,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R Z6932 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3848,(R Z7786 u64 64),(R Z405 u80 80)⟩,⟨Z1229,Z5014,Z1229,Z1229⟩,⟨Z1951,(R Z6308 u80 80),Z1951,Z1951⟩,⟨(R Z2784 u120 120),(R Z7214 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z576,Z4258,Z576,Z576⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨Z2187,Z6560,Z2187,Z2187⟩,⟨(R u124 Z3083 124),(R Z7400 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,(R (R Z7511 u24 24) u64 64),(R u1 Z101 1)⟩,⟨Z967,(R (R Z4692 u63 63) u127 127),Z967,Z967⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5662 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6806 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z276,Z3680,(R (R Z7662 u24 24) u40 40),Z276⟩,⟨(R Z1118 u24 24),(R (R Z4903 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1770 39),Z6024,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R (R Z6974 u24 24) u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3879,(R (R Z7816 u40 40) u64 64),(R u14 Z472 14)⟩,⟨(R u29 Z1255 29),(R (R Z5050 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z6360,Z1974,Z1974⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z7253,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),Z4320,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1415,Z5464,Z1415,Z1415⟩,⟨Z2233,(R Z6624 u40 40),Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7422 u64 64) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3314 u120 120) u127 127),(R (R Z7445 u40 40) u80 80),(R u1 Z18 1)⟩,⟨(R u14 Z793 14),Z4444,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨(R u108 Z2290 108),Z6720,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z160,Z3536,(R Z7563 u64 64),Z160⟩,⟨Z1003,Z4786,Z1003,Z1003⟩,⟨(R (R Z1628 u24 24) u64 64),Z5738,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6838 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3759,(R Z7709 u40 40),Z332⟩,⟨Z1146,Z4961,Z1146,Z1146⟩,⟨(R u108 Z1849 108),(R Z6140 u40 40),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u124 Z2674 124),(R Z7087 u40 40),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z528,(R (R Z4048 u63 63) u127 127),Z528,Z528⟩,⟨Z1335,Z5357,Z1335,Z1335⟩,⟨(R Z2082 u120 120),Z6444,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2976 124),(R Z7301 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3341,(R (R Z7464 u40 40) u80 80),Z35⟩,⟨Z907,Z4536,Z907,Z907⟩,⟨(R u29 Z1472 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),(R Z6763 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z184,Z3594,(R Z7607 u40 40),Z184⟩,⟨Z1027,(R (R Z4825 u63 63) u127 127),Z1027,Z1027⟩,⟨(R Z1658 u80 80),Z5809,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2523 49),Z6874,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,Z3823,Z7754,Z383⟩,⟨Z1181,Z4991,Z1181,Z1181⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6232 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,(R Z7191 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u79 Z551 79),Z4102,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1358,(R (R Z5389 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨(R (R Z3021 u60 60) u63 63),Z7358,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,(R (R Z7488 u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4617 u63 63) u127 127),Z936,Z936⟩,⟨(R u93 Z1497 93),Z5619,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6789 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3641,(R Z7641 u24 24),(R Z244 u77 77)⟩,⟨Z1065,Z4859,Z1065,Z1065⟩,⟨Z1750,(R Z5972 u80 80),Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R (R Z6938 u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3855,(R Z7803 u40 40),(R Z429 u13 13)⟩,⟨Z1235,Z5022,Z1235,Z1235⟩,⟨Z1960,(R (R Z6319 u40 40) u80 80),Z1960,Z1960⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7233 u24 24),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z586,Z4275,Z586,Z586⟩,⟨Z1396,Z5434,Z1396,Z1396⟩,⟨(R Z2210 u44 44),Z6580,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7407 u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z7517,(R u65 Z115 65)⟩,⟨Z971,(R (R Z4708 u63 63) u127 127),Z971,Z971⟩,⟨(R u93 Z1531 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6814,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩⟩,⟨⟨Z286,Z3688,(R (R Z7677 u24 24) u64 64),Z286⟩,⟨Z1124,Z4940,Z1124,Z1124⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z7004,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,Z3976,(R Z7836 u64 64),Z483⟩,⟨(R u93 Z1292 93),Z5318,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1993 39),(R Z6372 u40 40),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2902 49),(R Z7266 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4334,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨Z1421,Z5479,Z1421,Z1421⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6664,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z7450 u80 80),(R u65 Z22 65)⟩,⟨Z797,(R (R Z4466 u63 63) u127 127),Z797,Z797⟩,⟨Z1451,Z5537,Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z6748,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z164,Z3543,(R Z7574 u24 24),Z164⟩,⟨(R Z1010 u24 24),Z4794,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5752 u63 63) u127 127),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6847 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3763,Z7723,(R Z349 u103 103)⟩,⟨Z1165,Z4973,Z1165,Z1165⟩,⟨(R u108 Z1853 108),Z6180,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2713 113),(R Z7147 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,Z4064,Z536,Z536⟩,⟨Z1342,Z5363,Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R Z6460 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),(R Z7305 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R Z7474 u80 80),(R u1 Z39 1)⟩,⟨Z922,(R (R Z4551 u63 63) u127 127),Z922,Z922⟩,⟨(R u29 Z1477 29),Z5587,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6774,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z188,Z3614,(R Z7622 u64 64),Z188⟩,⟨Z1031,Z4831,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5842 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6896,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z391,Z3830,(R Z7762 u64 64),Z391⟩,⟨Z1193,(R (R Z5001 u63 63) u127 127),Z1193,Z1193⟩,⟨(R Z1920 u103 103),Z6280,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z7196 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z562,Z4116,Z562,Z562⟩,⟨Z1368,Z5403,Z1368,Z1368⟩,⟨(R u108 Z2164 108),Z6524,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3033 124),(R Z7372 u40 40),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,Z7495,(R u65 Z71 65)⟩,⟨Z945,Z4666,Z945,Z945⟩,⟨(R u29 Z1502 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6793,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3649,(R Z7646 u24 24),(R u14 Z255 14)⟩,⟨(R u93 Z1082 93),(R (R Z4867 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z5988,Z1756,Z1756⟩,⟨Z2574,(R Z6944 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R (R Z7807 u40 40) u64 64),(R u65 Z446 65)⟩,⟨Z1244,(R (R Z5028 u63 63) u127 127),Z1244,Z1244⟩,⟨Z1966,(R Z6335 u80 80),Z1966,Z1966⟩,⟨(R (R Z2835 u120 120) u127 127),Z7239,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z594,Z4286,Z594,Z594⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R u108 Z2217 108),Z6592,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7411 u24 24) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R Z7531 u40 40),(R u65 Z125 65)⟩,⟨Z983,Z4735,Z983,Z983⟩,⟨(R u29 Z1554 29),Z5700,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6820 u24 24),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3715,(R (R Z7684 u24 24) u64 64),(R Z295 u78 78)⟩,⟨Z1133,Z4945,Z1133,Z1133⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z7029,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,Z4008,Z7846,Z499⟩,⟨Z1307,Z5328,Z1307,Z1307⟩,⟨(R (R u39 Z1999 39) u40 40),Z6392,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2939 113),(R (R Z7271 u40 40) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4364,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6680,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3182 u64 64),(R (R Z7431 u24 24) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7455 u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4510 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1455 124),Z5552,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2309 45),Z6753,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z172,Z3570,Z7582,Z172⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨Z1645,(R (R Z5773 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R Z6855 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z358,Z3773,(R Z7733 u40 40),Z358⟩,⟨(R Z1171 u24 24),Z4979,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1858 108),Z6196,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2736 56),(R Z7173 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,⟨Z1348,Z5375,Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R Z6479 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z7332 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R (R Z7478 u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z926,Z4582,Z926,Z926⟩,⟨(R u93 Z1485 93),Z5601,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R Z6780 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z192,Z3618,(R Z7629 u64 64),Z192⟩,⟨Z1036,Z4839,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5855,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6908,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3842,(R Z7772 u40 40),(R Z400 u80 80)⟩,⟨Z1198,Z5006,Z1198,Z1198⟩,⟨Z1943,(R Z6300 u80 80),Z1943,Z1943⟩,⟨Z2780,(R (R Z7201 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z568,(R (R Z4120 u63 63) u127 127),Z568,Z568⟩,⟨Z1381,(R (R Z5417 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u108 Z2176 108),(R Z6540 u40 40),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3079 124),(R Z7391 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R (R Z7504 u24 24) u40 40),(R u1 Z91 1)⟩,⟨Z958,(R (R Z4672 u63 63) u127 127),Z958,Z958⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5645,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2383 45),(R Z6798 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z263,Z3672,(R Z7654 u24 24),Z263⟩,⟨Z1101,(R (R Z4888 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1761,Z6008,Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6954,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3875,(R (R Z7811 u40 40) u64 64),(R u14 Z465 14)⟩,⟨(R Z1251 u120 120),Z5042,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1970,(R Z6344 u80 80),Z1970,Z1970⟩,⟨(R (R Z2839 u103 103) u127 127),Z7244,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4308,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1411,Z5455,Z1411,Z1411⟩,⟨(R u108 Z2223 108),(R Z6612 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7415 u40 40) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R Z7542 u40 40),(R u65 Z129 65)⟩,⟨Z988,Z4739,Z988,Z988⟩,⟨(R u93 Z1581 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2473 108),(R Z6825 u24 24),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z299 u78 78),Z3733,Z7693,(R Z299 u78 78)⟩,⟨Z1137,(R (R Z4951 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1822,(R Z6100 u64 64),Z1822,Z1822⟩,⟨Z2626,(R Z7069 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z506 u78 78),Z4022,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,Z5341,Z1316,Z1316⟩,⟨Z2067,Z6408,Z2067,Z2067⟩,⟨Z2953,(R Z7289 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4384,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1439 u60 60),(R (R Z5508 u63 63) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2281 108),Z6692,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3206,(R Z7435 u80 80),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3303 124),(R Z7442 u80 80),(R u1 Z11 1)⟩,⟨(R u14 Z790 14),Z4430,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1444,(R (R Z5520 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u108 Z2286 108),(R Z6712 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z148,Z3531,(R Z7556 u64 64),Z148⟩,⟨Z997,Z4746,Z997,Z997⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z6833,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R Z7706 u40 40),(R u79 Z328 79)⟩,⟨Z1143,Z4957,Z1143,Z1143⟩,⟨Z1845,Z6128,Z1845,Z1845⟩,⟨(R u124 Z2663 124),(R Z7078 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4044,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1328,Z5352,Z1328,Z1328⟩,⟨(R (R Z2079 u103 103) u120 120),Z6432,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2971,(R Z7297 u80 80),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,(R (R Z7460 u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z894,Z4528,Z894,Z894⟩,⟨Z1460,Z5570,Z1460,Z1460⟩,⟨(R u109 Z2316 109),Z6759,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z179,Z3587,(R Z7596 u64 64),Z179⟩,⟨Z1023,Z4813,Z1023,Z1023⟩,⟨(R Z1655 u80 80),Z5800,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3799,(R Z7744 u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1178,Z4986,Z1178,Z1178⟩,⟨(R u108 Z1864 108),Z6220,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2749 56),(R Z7188 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,⟨Z1355,Z5383,Z1355,Z1355⟩,⟨Z2145,Z6496,Z2145,Z2145⟩,⟨Z2999,Z7349,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R (R Z7485 u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨(R u93 Z1492 93),Z5610,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R (R Z6785 u40 40) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7637 u24 24),(R u65 Z227 65)⟩,⟨Z1041,Z4854,Z1041,Z1041⟩,⟨Z1736,Z5960,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z6933 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,Z3849,Z7789,Z406⟩,⟨Z1230,Z5016,Z1230,Z1230⟩,⟨Z1954,(R Z6312 u80 80),Z1954,Z1954⟩,⟨Z2785,Z7224,Z2785,Z2785⟩⟩,⟨⟨Z577,Z4262,Z577,Z577⟩,⟨Z1391,Z5426,Z1391,Z1391⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7402 u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,Z7513,(R u1 Z102 1)⟩,⟨Z968,(R (R Z4705 u63 63) u127 127),Z968,Z968⟩,⟨(R u93 Z1527 93),Z5666,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6807,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z277,Z3682,(R (R Z7663 u24 24) u40 40),Z277⟩,⟨(R Z1119 u24 24),Z4937,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1782 39),(R Z6028 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2591 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z475,Z3881,(R (R Z7817 u40 40) u64 64),Z475⟩,⟨(R u93 Z1281 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7257 u40 40),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4322,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,(R (R Z5472 u63 63) u127 127),Z1416,Z1416⟩,⟨Z2235,(R (R Z6628 u40 40) u64 64),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7423 u24 24) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7447 u80 80),(R u65 Z19 65)⟩,⟨Z794,Z4452,Z794,Z794⟩,⟨(R u124 Z1448 124),Z5530,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2297 45),Z6725,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z161,Z3538,(R Z7567 u24 24),Z161⟩,⟨Z1004,Z4787,Z1004,Z1004⟩,⟨(R Z1629 u64 64),(R (R Z5742 u63 63) u127 127),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2507 113),(R Z6840 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R (R Z7711 u40 40) u64 64),(R u79 Z334 79)⟩,⟨Z1147,Z4964,Z1147,Z1147⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R Z2677 u120 120),(R Z7099 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,⟨Z1336,Z5358,Z1336,Z1336⟩,⟨Z2083,(R Z6448 u64 64),Z2083,Z2083⟩,⟨Z2979,(R Z7302 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R (R Z7465 u40 40) u80 80),(R u1 Z36 1)⟩,⟨Z908,Z4546,Z908,Z908⟩,⟨(R u29 Z1473 29),Z5579,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z6764 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3595,(R Z7608 u40 40),Z185⟩,⟨Z1028,Z4827,Z1028,Z1028⟩,⟨Z1659,(R (R Z5810 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6876,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z385,Z3826,Z7755,Z385⟩,⟨Z1182,Z4992,Z1182,Z1182⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6248 u24 24),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2759,(R Z7192 u80 80),Z2759,Z2759⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1359,Z5398,Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6516,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3023 u60 60),(R Z7362 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,(R Z7489 u24 24),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4618 u63 63) u127 127),Z941,Z941⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5624 u63 63) u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2357 109),(R Z6790 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3642,(R (R Z7642 u24 24) u64 64),Z247⟩,⟨(R u93 Z1070 93),Z4861,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6940 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R Z7804 u40 40),(R u65 Z434 65)⟩,⟨Z1238,Z5023,Z1238,Z1238⟩,⟨Z1961,(R (R Z6320 u40 40) u80 80),Z1961,Z1961⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7234 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z588 u44 44),Z4276,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1400,Z5436,Z1400,Z1400⟩,⟨(R Z2211 u44 44),Z6584,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3089 124),(R Z7408 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z7518,(R u65 Z116 65)⟩,⟨Z972,(R (R Z4730 u63 63) u127 127),Z972,Z972⟩,⟨(R u93 Z1533 93),Z5688,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6817 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z289,Z3707,(R Z7678 u24 24),Z289⟩,⟨Z1125,Z4941,Z1125,Z1125⟩,⟨(R Z1812 u103 103),(R Z6055 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7011 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z3986,(R Z7839 u64 64),Z488⟩,⟨(R u93 Z1293 93),Z5320,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1994 39),Z6380,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2916,(R Z7267 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4336,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨Z1424,(R (R Z5480 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u108 Z2273 108),Z6668,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,(R (R Z7428 u24 24) u80 80),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R Z7451 u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4468 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1452 124),Z5540,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),(R Z6749 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z165,Z3564,(R Z7576 u24 24),Z165⟩,⟨(R Z1015 u24 24),Z4797,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1637,Z5759,Z1637,Z1637⟩,⟨(R u113 Z2511 113),(R Z6848 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3764,Z7725,Z353⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨Z1854,Z6184,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z7162 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z537 u15 15),Z4066,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1344,Z5368,Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R (R Z6464 u24 24) u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),(R (R Z7306 u64 64) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z7475 u80 80),(R u1 Z40 1)⟩,⟨Z923,(R (R Z4552 u63 63) u127 127),Z923,Z923⟩,⟨(R u29 Z1481 29),Z5591,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2329,Z6775,Z2329,Z2329⟩⟩,⟨⟨Z189,Z3615,Z7623,Z189⟩,⟨Z1032,Z4833,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5845,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6902 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z3831,(R Z7765 u64 64),Z392⟩,⟨Z1195,Z5002,Z1195,Z1195⟩,⟨Z1924,Z6288,Z1924,Z1924⟩,⟨Z2777,(R Z7197 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z565,(R (R Z4117 u63 63) u127 127),Z565,Z565⟩,⟨Z1369,(R (R Z5407 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u108 Z2165 108),Z6528,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3034 124),(R Z7373 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z7496,Z88⟩,⟨Z953,Z4668,Z953,Z953⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5638,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2363 109),(R Z6794 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3651,(R Z7648 u24 24),(R u14 Z258 14)⟩,⟨(R u93 Z1083 93),Z4871,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1757,Z5992,Z1757,Z1757⟩,⟨Z2575,(R (R Z6945 u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7808 u40 40),(R u65 Z447 65)⟩,⟨Z1248,Z5036,Z1248,Z1248⟩,⟨Z1967,(R Z6336 u80 80),Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7240 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z4288,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1408,(R (R Z5442 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u108 Z2219 108),Z6596,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7412 u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z7533,(R u65 Z126 65)⟩,⟨Z984,Z4736,Z984,Z984⟩,⟨(R u29 Z1555 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2466 108),(R (R Z6821 u24 24) u40 40),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z296,Z3716,Z7688,Z296⟩,⟨Z1134,Z4946,Z1134,Z1134⟩,⟨(R Z1817 u103 103),Z6068,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7030 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z500,Z4010,(R Z7847 u64 64),Z500⟩,⟨Z1309,Z5335,Z1309,Z1309⟩,⟨(R (R u39 Z2000 39) u40 40),Z6396,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2942,Z7280,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4366 u63 63) u127 127),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1435 u60 60),(R (R Z5498 u63 63) u127 127),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6683,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3183,(R (R Z7432 u24 24) u80 80),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R Z7456 u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4512 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1456,Z5554,Z1456,Z1456⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6754,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z173,Z3572,Z7583,Z173⟩,⟨Z1019,Z4804,Z1019,Z1019⟩,⟨Z1647,(R (R Z5778 u63 63) u127 127),Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R Z6857 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z364,Z3774,Z7737,Z364⟩,⟨(R Z1172 u24 24),Z4980,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1859 108),Z6200,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2742,Z7177,Z2742,Z2742⟩⟩,⟨⟨Z542,Z4080,Z542,Z542⟩,⟨Z1350,Z5376,Z1350,Z1350⟩,⟨(R u109 Z2128 109),(R Z6480 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,(R Z7337 u24 24),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,(R Z7479 u80 80),(R u1 Z44 1)⟩,⟨Z927,Z4584,Z927,Z927⟩,⟨(R u93 Z1486 93),Z5602,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6781 u24 24) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z193,Z3619,(R Z7631 u64 64),Z193⟩,⟨Z1037,Z4844,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6909 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3843,(R Z7773 u40 40),(R Z401 u80 80)⟩,⟨Z1199,Z5007,Z1199,Z1199⟩,⟨(R Z1945 u40 40),(R (R Z6303 u24 24) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2781 u120 120),Z7206,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z570,Z4253,Z570,Z570⟩,⟨Z1384,Z5418,Z1384,Z1384⟩,⟨(R u108 Z2177 108),Z6548,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3080 124),(R Z7394 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,(R Z7506 u24 24),(R u1 Z92 1)⟩,⟨Z959,Z4676,Z959,Z959⟩,⟨(R u29 Z1507 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6800,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3675,(R Z7656 u24 24),(R u14 Z264 14)⟩,⟨Z1114,(R (R Z4893 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1762,Z6012,Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6960,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3876,(R Z7812 u40 40),(R u14 Z466 14)⟩,⟨(R Z1252 u120 120),Z5045,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1971,(R (R Z6348 u64 64) u80 80),Z1971,Z1971⟩,⟨(R u56 Z2841 56),Z7248,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z605,(R (R Z4310 u63 63) u127 127),Z605,Z605⟩,⟨Z1412,Z5458,Z1412,Z1412⟩,⟨(R u108 Z2224 108),(R Z6615 u40 40),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7417 u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R Z7543 u40 40),(R u65 Z130 65)⟩,⟨Z989,Z4740,Z989,Z989⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5719,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u108 Z2478 108),(R (R Z6828 u24 24) u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z300,Z3735,(R Z7697 u40 40),Z300⟩,⟨Z1138,Z4952,Z1138,Z1138⟩,⟨Z1828,Z6104,Z1828,Z1828⟩,⟨Z2628,(R (R Z7070 u24 24) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z507 u78 78),Z4024,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,Z5342,Z1321,Z1321⟩,⟨Z2069,Z6412,Z2069,Z2069⟩,⟨Z2965,(R Z7291 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4396,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1440,Z5510,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6696,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3207,(R (R Z7436 u40 40) u80 80),Z3207,Z3207⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39008 ok39008)
