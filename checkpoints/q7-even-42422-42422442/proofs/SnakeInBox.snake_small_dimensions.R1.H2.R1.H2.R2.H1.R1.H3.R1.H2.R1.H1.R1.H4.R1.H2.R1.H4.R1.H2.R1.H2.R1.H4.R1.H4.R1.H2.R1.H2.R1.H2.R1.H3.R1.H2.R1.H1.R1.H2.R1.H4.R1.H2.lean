import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s12615 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362575917) (lf 2023543) (lf 131951865233436)) (node (lf 11610988677) (lf 16040730823) (lf 3408183) (lf 16107044928)) (node (lf 1286299) (lf 1826971) (lf 89620666875928) (lf 1130537657895387172)) (node (lf 8707709976289488486564) (lf 16577781959) (lf 9664102416) (lf 140753327095916))) (node (node (lf 2483200005) (lf 12819226783) (lf 1720445434319454270) (lf 954857684640202796)) (node (lf 10671480967) (lf 15101206729) (lf 3211591) (lf 16845438984)) (node (lf 855771350710796430) (lf 778271) (lf 13087522846) (lf 1130512371275055172)) (node (lf 8781505959783715651726) (lf 1126030764565946538) (lf 783720896249823256) (lf 8781505959783715651726))) (node (node (lf 9597689991) (lf 11953940565910645915652) (lf 3178761) (lf 954873083842953262)) (node (lf 936845489248256136) (lf 5704818709) (lf 3195235) (lf 1130484879860072462)) (node (lf 1026915284114751620) (lf 106994141370981130044981282) (lf 131952334995520) (lf 1130534363923857512)) (node (lf 11879702673) (lf 16175194287) (lf 116561655005208) (lf 11879702673))) (node (node (lf 9597722763) (lf 118210990497927) (lf 3227941) (lf 15033172020)) (node (lf 1237015) (lf 1108007568553951382) (lf 3219847) (lf 16845684774)) (node (lf 7181033515) (lf 15906676933) (lf 16107462768) (lf 96768029491236)) (node (lf 65424633258023) (lf 141303419347121) (lf 95667980976156) (lf 65424633258023)))) (node (node (node (lf 1204357) (lf 4094009373) (lf 16577781975) (lf 10603724830)) (node (lf 25840603766799) (lf 130856783577286) (lf 3473723) (lf 15034024032)) (node (lf 10478020865789331144716) (lf 6241820701) (lf 116559171977240) (lf 1130531060959739942)) (node (lf 8707709976289488437388) (lf 1621357445551800420) (lf 13422952464) (lf 8707908128071660404772))) (node (node (lf 13221568645) (lf 11806492703664705601584) (lf 2105473) (lf 1080973873275338796)) (node (lf 26939175854093) (lf 16174948497) (lf 3342663) (lf 1130531058946473992)) (node (lf 8191210140077751713934) (lf 14967038111) (lf 1080958479508570156) (lf 1153059506470518852)) (node (lf 35737416622125) (lf 132507057873069) (lf 95661135872024) (lf 35737416622125))) (node (node (lf 11208351879) (lf 125907571875973) (lf 3162383) (lf 8855446057362144362542)) (node (lf 7748434236364146507923) (lf 134704470204565) (lf 3309929) (lf 1130531059349127182)) (node (lf 1035923583015338118) (lf 1892515) (lf 1638563) (lf 1130538762373087342)) (node (lf 16174686381) (lf 62129856913489) (lf 14227767320) (lf 16174686381))) (node (node (lf 24740957921293) (lf 1044949476249747592) (lf 3211559) (lf 14227767350)) (node (lf 47832447000599) (lf 5839167513) (lf 3408255) (lf 16845946950)) (node (lf 11745452171) (lf 9003074085041038983332) (lf 9663873040) (lf 140748629475366)) (node (lf 499763) (lf 9445818464106941382832) (lf 1008892084880850972) (lf 499763)))) (node (node (node (lf 1335435) (lf 4362592287) (lf 2105591) (lf 117658348077086)) (node (lf 9731956875) (lf 130856783495310) (lf 3408193) (lf 123159530176596)) (node (lf 846763051944411276) (lf 14832803997) (lf 774708756574732316) (lf 1130511270421233712)) (node (lf 61026049777679) (lf 197919610052710) (lf 131951059927056) (lf 9445840948013237714992))) (node (node (lf 1105927) (lf 581699) (lf 70926084087873) (lf 123156845821996)) (node (lf 26939175837705) (lf 16174948497) (lf 3277145) (lf 16845471756)) (node (lf 1368227) (lf 12987084341976450695248) (lf 11678277678) (lf 1130534361642156102)) (node (lf 62125695688721) (lf 15906676909) (lf 13422198808) (lf 62125695688721))) (node (node (lf 13356032135) (lf 8412670170696942895236) (lf 3490077) (lf 524340)) (node (lf 46732801155093) (lf 1761367) (lf 3375473) (lf 1130500273425743892)) (node (lf 1450149) (lf 7315726437) (lf 14227767363) (lf 140747018862606)) (node (lf 3691421747) (lf 62129722499121) (lf 15033171992) (lf 3691421747))) (node (node (lf 10537246859) (lf 14027366541) (lf 3457325) (lf 116561655005248)) (node (lf 86871553228934) (lf 778333) (lf 89619861536784) (lf 17181139072)) (node (lf 26941055082509) (lf 7047274535) (lf 8855139796094808195088) (lf 135251742343216)) (node (lf 1548459) (lf 16577880275) (lf 10469507100) (lf 1548459)))) (node (node (node (lf 1409359877) (lf 516151) (lf 2105577) (lf 783720897457799212)) (node (lf 10671497359) (lf 1712329) (lf 3522881) (lf 131956428636256)) (node (lf 8117414155484147122316) (lf 794719) (lf 10469531676) (lf 1130534360165761072)) (node (lf 131403384938639) (lf 1974505) (lf 1008892084880637976) (lf 131403384938639))) (node (node (lf 2617368583) (lf 1630403) (lf 3285391) (lf 954858784151830574)) (node (lf 10035244958226898321416) (lf 14295916691) (lf 3408225) (lf 1130517865075179532)) (node (lf 55528894341157) (lf 140752589652176) (lf 4496818230) (lf 1130534362313244752)) (node (lf 62126769446929) (lf 7449960495) (lf 13422297112) (lf 62126769446929))) (node (node (lf 1188963496839159814) (lf 12027736550504384708614) (lf 3490079) (lf 963886874261880884)) (node (lf 85771907383428) (lf 118211661586583) (lf 3277173) (lf 1130500273559961622)) (node (lf 1908913) (lf 7315693605) (lf 14362894422) (lf 134150351650836)) (node (lf 64324987297813) (lf 111225898279995991998988336) (lf 86871887822876) (lf 64324987297813))) (node (node (lf 95118293082253) (lf 120960239304844) (lf 3211569) (lf 14227767360)) (node (lf 1677893641) (lf 2056413) (lf 89619861766160) (lf 1130512369127571492)) (node (lf 90673421238059478307651620) (lf 6912794663) (lf 8855211853688846254096) (lf 140750776959046)) (node (lf 2056383) (lf 1675403389523623988) (lf 116558702215196) (lf 2056383))))) (node (node (node (node (lf 90117) (lf 4362575901) (lf 7986896951) (lf 900814494077648926)) (node (lf 11611119757) (lf 14027382927) (lf 3424567) (lf 1080980472224153684)) (node (lf 1302683) (lf 1126021967398977690) (lf 94568939094040) (lf 1130538757407031332)) (node (lf 8707655931444491223180) (lf 15503777959) (lf 1008885487811166224) (lf 140753461313646))) (node (node (lf 4630683653) (lf 1441187619047702576) (lf 1720445434319323198) (lf 1080958476085624876)) (node (lf 11745353871) (lf 16174948553) (lf 3227975) (lf 1130493675550572552)) (node (lf 999886538786652302) (lf 1843423) (lf 783720904101576748) (lf 1130517868833275972)) (node (lf 8781505959783715618958) (lf 1941613) (lf 94561624227864) (lf 8781505959783715618958))) (node (node (lf 10134560903) (lf 14295834821) (lf 3211529) (lf 8855392014166615818286)) (node (lf 10134659219) (lf 7852433429) (lf 3309923) (lf 1130493675953225742)) (node (lf 10847144907794593103878) (lf 1892581) (lf 1335360) (lf 1130534364192292972)) (node (lf 16174686383) (lf 16040943791) (lf 131954818023448) (lf 16174686383))) (node (node (lf 765696608578928779) (lf 15503909063) (lf 3260709) (lf 16107044916)) (node (lf 17044108140551) (lf 1108003719927611542) (lf 3416479) (lf 11811553307)) (node (lf 11745468587) (lf 15906676901) (lf 16107044931) (lf 114360215797796)) (node (lf 65424633159703) (lf 141303419117745) (lf 109961632186396) (lf 65424633159703)))) (node (node (node (lf 1335429) (lf 12684992669) (lf 17249001717) (lf 954873082769211422)) (node (lf 25840603750411) (lf 122059750949006) (lf 3506491) (lf 16107765872)) (node (lf 10478164998020038606868) (lf 1843421) (lf 1335320) (lf 1130533259983028262)) (node (lf 1433647) (lf 1621357445551800420) (lf 116557896908816) (lf 9445615768031868780592))) (node (node (lf 10000375941) (lf 1441222253865320496) (lf 8657969249) (lf 13423181868)) (node (lf 44531361898509) (lf 16174948553) (lf 3195211) (lf 1130533257969762312)) (node (lf 303139) (lf 1826975) (lf 11544059948) (lf 1130517868967493702)) (node (lf 26941189365777) (lf 16175177957) (lf 95661806960664) (lf 26941189365777))) (node (node (lf 13355835527) (lf 15369674949) (lf 3457297) (lf 123156980039726)) (node (lf 1220629) (lf 1098999269653364932) (lf 3342697) (lf 1130533258372415502)) (node (lf 1368229) (lf 1925283) (lf 1638467) (lf 140746616209416)) (node (lf 132503030833297) (lf 62129856913457) (lf 1080981565829988376) (lf 132503030833297))) (node (node (lf 86321394720907) (lf 1044949476249731208) (lf 3309863) (lf 14362001462)) (node (lf 47832447049751) (lf 6510272537) (lf 3441023) (lf 16846225512)) (node (lf 15772016811) (lf 7449944167) (lf 6420169578360718196752) (lf 127555160834096)) (node (lf 417835) (lf 9445818463007429755056) (lf 954848888547180572) (lf 417835)))) (node (node (node (lf 1335443) (lf 532543) (lf 2023657) (lf 8855446048566051340318)) (node (lf 96216999387271) (lf 1712209) (lf 3440961) (lf 131955623329876)) (node (lf 990878240020267148) (lf 1810589) (lf 89620667072540) (lf 1130512369932877872)) (node (lf 91277957943850287122169894) (lf 197919610052708) (lf 85765531074584) (lf 91277957943850287122169894))) (node (node (lf 1006706695) (lf 614467) (lf 17248952545) (lf 11677368366)) (node (lf 44531361882121) (lf 132505178546321) (lf 3391835) (lf 1130493675819008012)) (node (lf 1400995) (lf 1153045214564942032) (lf 116559171977268) (lf 1130538759688732742)) (node (lf 35737416605713) (lf 1080994218402152620) (lf 426008) (lf 35737416605713))) (node (node (lf 1122313) (lf 1468229559387742274) (lf 3359007) (lf 116561655005236)) (node (lf 46732801187861) (lf 7986667603) (lf 3457393) (lf 1130512368053829652)) (node (lf 1351817) (lf 7852597349) (lf 14362001443) (lf 90169885884436)) (node (lf 3557187603) (lf 70926084153393) (lf 16107044888) (lf 3557187603))) (node (node (lf 11610988683) (lf 14832672909) (lf 3359023) (lf 1638464)) (node (lf 117657878806662) (lf 778267) (lf 734172510832263184) (lf 17181925504)) (node (lf 59926672416805) (lf 7449927751) (lf 85771570872336) (lf 140749300564016)) (node (lf 2056381) (lf 2007157) (lf 954873082634993692) (lf 2056381)))) (node (node (node (lf 2483101701) (lf 4228243487) (lf 140753999134952) (lf 7822203208151649861676)) (node (lf 11745239183) (lf 1843409) (lf 3195205) (lf 138004682096667)) (node (lf 1302559) (lf 6510338079) (lf 89620801306654) (lf 1130537658700693552)) (node (lf 7010555477762724118670) (lf 1908937) (lf 10469212184) (lf 7010555477762724118670))) (node (node (lf 4764852231) (lf 1728707) (lf 3293443) (lf 963865983540789294)) (node (lf 79724190736521) (lf 16309215443) (lf 3490145) (lf 1130531059214909452)) (node (lf 10773348923200854310916) (lf 843877) (lf 1335350) (lf 1130537660848177232)) (node (lf 11216124826914795126800) (lf 7449927727) (lf 116553870213144) (lf 11216124826914795126800))) (node (node (lf 1188963496839159812) (lf 14430052551) (lf 3522847) (lf 14227767348)) (node (lf 116558702747794) (lf 135804116066455) (lf 3252619) (lf 1130512368188047382)) (node (lf 1044931881714614408) (lf 7852564517) (lf 15033720928) (lf 135249863294996)) (node (lf 11363464594523139899412) (lf 141303419363565) (lf 783712101364776988) (lf 11363464594523139899412))) (node (node (lf 10537279629) (lf 129756332327052) (lf 3244337) (lf 1080981565829988416)) (node (lf 237595) (lf 1810587) (lf 89619861864464) (lf 1130531060825522212)) (node (lf 130304007577741) (lf 16577847527) (lf 94567664025616) (lf 140751448047696)) (node (lf 2056363) (lf 16443662549) (lf 117658213859356) (lf 2056363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 4094074925) (lf 7986667575) (lf 95668115193886)) (node (lf 6346382602072256233604) (lf 16040730767) (lf 3359035) (lf 14228717652)) (node (lf 1269907) (lf 6510321749) (lf 10939170840) (lf 1130500274633703462)) (node (lf 8707709976289488486540) (lf 9076870068535266164902) (lf 9664200720) (lf 140753863966836))) (node (node (lf 4630814725) (lf 11806492703664705601584) (lf 1720445433782452286) (lf 11543248940)) (node (lf 6420178585566483398790) (lf 16175079633) (lf 3260743) (lf 1130512367248523272)) (node (lf 999903581552459926) (lf 15101321375) (lf 94568939159596) (lf 1130534361507938372)) (node (lf 8781505959233624260750) (lf 13429734148749317144620) (lf 94562295316504) (lf 8781505959233624260750))) (node (node (lf 13355786375) (lf 15369576645) (lf 3293449) (lf 116559910174766)) (node (lf 14161191059) (lf 134704470319301) (lf 3178857) (lf 1130511268139532302)) (node (lf 10847144912192639614982) (lf 1876131) (lf 548928) (lf 1130537662727225452)) (node (lf 132503030849681) (lf 1080995317913796782) (lf 1638424) (lf 132503030849681))) (node (node (lf 1155085) (lf 14430036103) (lf 3309861) (lf 116553870213174)) (node (lf 30238650343447) (lf 1108007568553853078) (lf 3359103) (lf 16845766704)) (node (lf 11611234443) (lf 16443547813) (lf 702640708586242064) (lf 140748495257636)) (node (lf 11437512784544503578646) (lf 9445818464107210014896) (lf 1008892084880834588) (lf 11437512784544503578646)))) (node (node (node (lf 1204359) (lf 4362592311) (lf 2023669) (lf 13423067166)) (node (lf 9961448974183116652550) (lf 130855843971214) (lf 3350935) (lf 8855401042256591503444)) (node (lf 10478164998020038606860) (lf 15101304989) (lf 548888) (lf 1130534359494672422)) (node (lf 26941189316623) (lf 1621357445551800420) (lf 117657408552976) (lf 9445669811227397324848))) (node (node (lf 11074117765) (lf 1441222253865304112) (lf 8657969217) (lf 8855392013067104190508)) (node (lf 44531361898505) (lf 14027399313) (lf 3211601) (lf 1130534357481406472)) (node (lf 319523) (lf 1843297) (lf 95668450803758) (lf 1130531063107223622)) (node (lf 35737416622097) (lf 132507057823917) (lf 109962840096792) (lf 35737416622097))) (node (node (lf 11208417415) (lf 14295801989) (lf 3375389) (lf 131953073193006)) (node (lf 29139004497941) (lf 990909030104334484) (lf 3244397) (lf 1130534357884059662)) (node (lf 1450151) (lf 1990819) (lf 1638595) (lf 81373255860236)) (node (lf 16174686353) (lf 62129722695761) (lf 14362001432) (lf 16174686353))) (node (node (lf 9731940491) (lf 1486246156182241290) (lf 3326247) (lf 15033172022)) (node (lf 118208171532435) (lf 6510256153) (lf 3506559) (lf 16846274670)) (node (lf 1417261) (lf 7986815079) (lf 702640710196887568) (lf 130853695766576)) (node (lf 11584834534455200006170) (lf 7986913395) (lf 963856087936139292) (lf 11584834534455200006170)))) (node (node (node (lf 7158066364012550996100) (lf 4228309039) (lf 2105589) (lf 123155906297886)) (node (lf 9731956871) (lf 62128917192721) (lf 3473729) (lf 123159664394326)) (node (lf 990895282651873428) (lf 1826911) (lf 954852741669879836) (lf 1130517867491098672)) (node (lf 91277957943850287122169870) (lf 132506789404873) (lf 85766202163224) (lf 91277957943850287122169870))) (node (node (lf 2617319431) (lf 680003) (lf 17248944352) (lf 95661807026222)) (node (lf 44533509398541) (lf 14430150867) (lf 3318163) (lf 1130494775330652172)) (node (lf 1351717) (lf 123709958095056) (lf 1335348) (lf 1130531063778312272)) (node (lf 62126769446957) (lf 1957999) (lf 4295409688) (lf 62126769446957))) (node (node (lf 1188959098322862084) (lf 1468220762288046086) (lf 3408159) (lf 117661166649396)) (node (lf 117108525670547) (lf 7986667591) (lf 3482023) (lf 1130534358286712852)) (node (lf 1908901) (lf 7047258181) (lf 14362632278) (lf 96766955749396)) (node (lf 7717953587) (lf 62129454063665) (lf 711654507326717980) (lf 7717953587))) (node (node (lf 86321394720901) (lf 15906414733) (lf 3457327) (lf 963886874261880896)) (node (lf 1677910037) (lf 12765570287955020955674) (lf 774708755769425936) (lf 1130494776941264932)) (node (lf 59926672416781) (lf 7449927719) (lf 86871082516496) (lf 140750642741316)) (node (lf 1564851) (lf 1675403390463279188) (lf 13423050780) (lf 1564851)))) (node (node (node (lf 4630585349) (lf 516143) (lf 2056435) (lf 8855220876281263800364)) (node (lf 10671480971) (lf 1974481) (lf 3293509) (lf 138005219033115)) (node (lf 10551960982613777399830) (lf 778327) (lf 10940039198) (lf 1130538758212337712)) (node (lf 8781505959783715651750) (lf 7449976939) (lf 109961766223896) (lf 8781505959783715651750))) (node (node (lf 2617434119) (lf 1459212463387459588) (lf 3482023) (lf 1080959575597252654)) (node (lf 114908697043081) (lf 14430134419) (lf 3514795) (lf 1130533258238197772)) (node (lf 10773348927598900822020) (lf 942181) (lf 13422321728) (lf 1130538760359821392)) (node (lf 11879702701) (lf 16175194347) (lf 117653516058648) (lf 11879702701))) (node (node (lf 13490069641) (lf 15503794375) (lf 3178789) (lf 14362001460)) (node (lf 116558232961156) (lf 1108007568553951430) (lf 3449251) (lf 1130534358420930582)) (node (lf 1400875) (lf 6778560549) (lf 15033172035) (lf 140747421515796)) (node (lf 11363716799950764785700) (lf 141303419363561) (lf 7822203199355556839452) (lf 11363716799950764785700))) (node (node (lf 11611021453) (lf 129757137731724) (lf 3391797) (lf 14362001472)) (node (lf 253979) (lf 1827027) (lf 1080953530431176720) (lf 1130533259848810532)) (node (lf 130303739076749) (lf 16040911047) (lf 783705504295010320) (lf 140753058660456)) (node (lf 2056347) (lf 16443547861) (lf 8855446047466539712540) (lf 2056347))))) (node (node (node (node (lf 1106053) (lf 4094074909) (lf 16577880279) (lf 1008893184392560670)) (node (lf 1171471) (lf 16040648847) (lf 3391803) (lf 14362935382)) (node (lf 1269899) (lf 6510321693) (lf 4496818200) (lf 1130512369261789222)) (node (lf 8707709974640019669132) (lf 1908841) (lf 1080973871396290576) (lf 9445525689442251440164))) (node (node (lf 9463472261) (lf 1441222253865320508) (lf 1720439936224313406) (lf 954873083708735532)) (node (lf 1187857) (lf 15101206673) (lf 3293511) (lf 1130517864806744072)) (node (lf 999903581552459918) (lf 1827031) (lf 94568939257900) (lf 1130537660042870852)) (node (lf 1450033) (lf 16175177963) (lf 11543085080) (lf 1450033))) (node (node (lf 10134610055) (lf 13490495621) (lf 3326217) (lf 117659421818926)) (node (lf 14161207443) (lf 134705007206597) (lf 3211625) (lf 1130512367651176462)) (node (lf 11745419399) (lf 1892547) (lf 1597504) (lf 1130537662861443182)) (node (lf 11879686289) (lf 1974385) (lf 1080980466318344216) (lf 11879686289))) (node (node (lf 24740957888523) (lf 1044949476249747652) (lf 3162407) (lf 524342)) (node (lf 47830836387863) (lf 6510272597) (lf 3383707) (lf 16845930564)) (node (lf 15772000427) (lf 15369543845) (lf 79168327057424) (lf 96768163708966)) (node (lf 516157) (lf 8892402629997261095088) (lf 10469408796) (lf 516157)))) (node (node (node (lf 1335431) (lf 4362592303) (lf 17249001705) (lf 116558836432926)) (node (lf 96216999387275) (lf 130856783577230) (lf 3375425) (lf 117661971955796)) (node (lf 85837127663780156267462668) (lf 1810645) (lf 1597464) (lf 1130538757541249062)) (node (lf 61026184060967) (lf 197919140266084) (lf 123154966773776) (lf 9445777897618454413360))) (node (node (lf 13221798021) (lf 565315) (lf 8657838145) (lf 117659287601196)) (node (lf 44533509398543) (lf 16175079633) (lf 3244369) (lf 1130538755527983112)) (node (lf 1351843) (lf 8657838161) (lf 95668450885678) (lf 1130533262130511942)) (node (lf 62126769446959) (lf 16175177901) (lf 11677319192) (lf 62126769446959))) (node (node (lf 13355901063) (lf 15369543813) (lf 3391773) (lf 123151745286196)) (node (lf 46731190542357) (lf 1098999269653364884) (lf 3285391) (lf 1130537656418992142)) (node (lf 1368201) (lf 8929278100447367282850) (lf 14228414548) (lf 140746884644876)) (node (lf 1080961229026328720) (lf 62129722695729) (lf 1080987063388209176) (lf 1080961229026328720))) (node (node (lf 95118293049483) (lf 15906513093) (lf 3391789) (lf 16107044918)) (node (lf 118208171532423) (lf 189121772027928) (lf 3539327) (lf 16846340214)) (node (lf 26941055131685) (lf 7047274567) (lf 702640711002193936) (lf 134152230699056)) (node (lf 1564861) (lf 16443662547) (lf 1008892084880932892) (lf 1564861)))) (node (node (node (lf 872488965) (lf 4228309023) (lf 2007273) (lf 131951999451166)) (node (lf 96217938927759) (lf 184725470322704) (lf 3506497) (lf 131955757547606)) (node (lf 990895282651873420) (lf 6510338135) (lf 10940022812) (lf 1130531061630828592)) (node (lf 131403519221927) (lf 16175145161) (lf 109961631989784) (lf 131403519221927))) (node (node (lf 4764803079) (lf 1614019) (lf 3187075) (lf 1008901980485500974)) (node (lf 44533509398537) (lf 16309199059) (lf 3375457) (lf 1130512367516958732)) (node (lf 29140078338053) (lf 140752589668560) (lf 1597492) (lf 1130533262801600592)) (node (lf 62125695672337) (lf 7584210991) (lf 442392) (lf 62125695672337))) (node (node (lf 1188963496369373188) (lf 1468229558381068294) (lf 3440927) (lf 1638452)) (node (lf 117108525670533) (lf 7986667543) (lf 3195253) (lf 1153059503249293332)) (node (lf 1450121) (lf 7047258149) (lf 14362001475) (lf 127553281785876)) (node (lf 29140480991253) (lf 111225898279995991999184944) (lf 8264852999531353325596) (lf 29140480991253))) (node (node (lf 9731940485) (lf 129757137731780) (lf 3178801) (lf 1080980466318344256)) (node (lf 1677910025) (lf 1827037) (lf 783715955024183312) (lf 1130500274499485732)) (node (lf 90671650296583557193433100) (lf 7986798663) (lf 900814493138124816) (lf 114362497499206)) (node (lf 1564843) (lf 1675403390463148084) (lf 8855392004271011168284) (lf 1564843)))) (node (node (node (lf 2483134469) (lf 516127) (lf 2056427) (lf 11543150636)) (node (lf 11745222795) (lf 1712273) (lf 3162439) (lf 1130480481410842632)) (node (lf 10551960982613777399822) (lf 6376054815) (lf 10603749406) (lf 1153059505128341552)) (node (lf 8781442908838841073806) (lf 16040960235) (lf 10603446296) (lf 8781442908838841073806))) (node (node (lf 4765048839) (lf 1459221259480481796) (lf 3547567) (lf 11677466670)) (node (lf 936845489248256140) (lf 1744981) (lf 3539297) (lf 1130534357749841932)) (node (lf 125905692565637) (lf 876647) (lf 117653516083264) (lf 1130533264412213352)) (node (lf 132503030849709) (lf 16175194343) (lf 524312) (lf 132503030849709))) (node (node (lf 900799099506311300) (lf 127008023060679) (lf 3195173) (lf 1080987063388209204)) (node (lf 116558702747780) (lf 999917328870719638) (lf 3187075) (lf 16845668388)) (node (lf 3154485291) (lf 16443613413) (lf 15033983072) (lf 9445525680646158417940)) (node (lf 11363716799950764785684) (lf 141303419363505) (lf 7895990175650529263644) (lf 11363716799950764785684))) (node (node (lf 10537246853) (lf 14966988999) (lf 3424565) (lf 15033172032)) (node (lf 221203) (lf 2056415) (lf 10939924496) (lf 1130534359360454692)) (node (lf 6936768500368374268044) (lf 16040911015) (lf 95667175669776) (lf 135255768875116)) (node (lf 4362575925) (lf 134706416615636) (lf 123155772080156) (lf 4362575925))))))
set_option maxRecDepth 524288 in
private def p12615 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1252273c1a9035e15e2223c037088d116e22d84e386da0e3a270c211044d0bbe16a82ef06ed0eae1d383ab069d124e241849289bb0c44030830303e6045a24ec30709790e5607680ef00290bd618c80fb060e0bd20a3c307028e1274198425f872a097c1334291864e0a420f8c2b5064e096c3f082df080203843f141a3853a0a3a0a3c20900d20432049c1f103de051c049419f834607dc0cf411380f6044a064c2bd01910eb61db81eb843e0c8421241dd810e1efa0b7c1eb02de07721d4c3ad07520d3a26dc21308450a9621982a505ed13661db842489ab120c22b40938126066a268c2b505bd133e1db84d10849130e10f842309831e7408f44bd819a042a23ac4050845102e02387a683db030c3e140498092102a0cac371006a0f4c3f881d1042a065423a81ec896b0dc41c7425186ce0942160c35d0581007e1ab801e8677111419d444786de006c1ab844687130d5c1b583cb0712007a128c02f04a1111e223805486eb0d6c00f418f86ea063a259c35d047d02ce1b980170166136200fc01f02e204ea1c4c28307110cee264833a866f0ad419b44a586ba04ec232824085df0bbc25244a3864e0a3a243c02506ae0e34263849b047d0b060128241057e0372117c0350fd9008e011822e84af0dbc12b82c10945102e0cc837f02910da620583db06d10e26263838886030c0414542c1890e0a5a117c2c1045d12be196843487271f3c1d0439187aa0cee1c9833b072112ae1958122894f00e427343d386e2050a17ec3d507a21e22163c2fd051501ae0358014847b0dc41e9412b82560b1a085c0fb0215047e07e811e827b04ac09e410d81f60432087c0fb021d042607d8108845f08bc11e411d81fa04720a1c12d0285001625a8004891312d4253444b89aa112a23fc4dd08fd0bd627182f48877138c21d448789b612ba136c4e104d90d06261834085eb12cc17a426d895609b20f6c48903d910ee24381ec800b10ec002432582021302186c30d064912a609787da874300fc26740c9820a0322088c1010221044e08081128233040408c4141825e0502129c41f0741048e08181228253040c0944121820604820c4c36f046212a4129414586e204b43eb81448307060c0f88188893f0f041f3448b87820fa221cc02904cd09661b7825908721f72228c45103da12f424542598462127c12c82d101e50b961b782e486730dbc19c41e380461f2427281e2896f0c6425b47d78fae0e3a3f9c32b0511078e117835503c5090611782408fe304b40a2444186de11023f7c36f04ad1fb600c80f900ad0f4e1e98390831f04b40c744e786e21f9a26fc3cb071902c6058805489970d4c3ee44478996111a26bc4e109ae0fd2167c30f059d112626f8448890b139c24281ec8fcf04b43f3425584620952128c23704a113061888112873b0e741d2427384e60c0a046c03706ed016e27084c10681000e001808c80b30164000805a8fd708bc00e82408fd30a1c06047e7831a050a1bbc23106ee0b5412c446d899611b2172c2e508d912a61c7848d8f9e13120c7c18f02850b9624684a904ad0b8e17182fd05c91f9615a82e083c70b04120403d83c600f2265c48d09960e2a222c4b5088900f60968371007a05123f1c0fd0632087c211879d02391f86193825b05b91f7e0ff82010c3d11c626a84708fbb0dbc1c747db86ce050221bc09d00290ce621b84c4866f0c9c18140c78206031c18142f786720bdc19b47d986520b72275c1e509d6120e26e8482824f088409341178202045a192c32506691f5627084d682cb04cc0b2801489b300dc3ea4441888210de21b849f04ad133e1bc82578462095a231c231007e096222fc463099e1362221c05508be1384221447b89b611ea3ebc46709891f56118825700aa127c26f84408fa7010414543f1869e10741f88302844b083c112423f845e08fa3e8c23104a51f3e26f849e85f70bec13c413b825604ea1f7c41d07dd1f361178355047d1f2e191833487df0fbc18147c986aa0e3a3e3c30f048609e225dc0fd042e039408e4497872e0aac1f54125866208a425d84bd092d037e081812481b719fc21686988013036c00480de896f0cc4212879b096d0b1e1ab813a858b0b14163830289630c3c13e443989be1312177c43909620bba3e2c16d039d1f0e11b812f005e00523e0c2b506050d1e1a38343053209423dbc30f06050b6622d838e84ff09fc16c830288b7131c141c4e108bd018e083806283430a0c14081a0887f116c198843f097d114e3db84528f7f0ed40d04149826205223dec0c301e11eee0b181bd03411ee605181a08f6f139c25b47b581ae035400a47b3861e0b32093c32b0206028c09344cd89b613323d8c699075e18c224dc4e10935127622784b888df138c2374465893a12d4232422b862608aa272c49b09c2131a269c39f076513461ec84e509ce134221ec43d09a51eae10687aa8f5f1244227c4e3089d1eb6100862a818f031c092447d89c611f23d5c1d103c9119e26f84668f5308b40f34499887e126223ac4d508e911ce27384728f4f030c00a47a58206049a3d1c2b5059d1e86247879f89ce114a3cec4ed08b312f422c479b89ce13923ccc229045b1394273848e84570404041820b022d0456080811483cf08b40f3822a8f2f03ec183820302151e5607e831b042204723c9c20d0455) (ReplayFast.packedGroup 6 0x6340a144b7885e136a0a1c3710285118e1db84b68163084418d8124802f005c058445f803601521bcc37908c50b2e18782ca867b117c19e45b983a2076a150c2a10f95159e0da8472893b040c19b40218042159a1e1c207093905ae1e1816a84b300fc12c45998ce20bb42dc457b843218d2210c23902621082104c2090219148e10887dc89ef022440144d785fe0a3a16fc32705bd134e1c1834e84a70c6c226844f0f3e12e408f80af0661059e1a7816704a512c618c812488a704bc229418985aa0622249c213096d120e17f828888db0c1c2b9445784060432229c133030110f6128827a88430e0c1d5441b883616ec175867488370bb417385bc87f30fe42e482eb0d1d0fe617682e70b990fde1fb84f7035213d21fbc1b3035a148a03bc07700290fc6100852a87b30ebc14e881687af01ec3e043b1863608441988453023d0e1e3c4811e862b08042bd41df87f60fe20c3c07d053e12c20bdc1d10685039610b80e482bb08342494135850e0a1413340eb842e03aa088c20b022104260ff81de810719fc0418699037220aa041c0db010605340c5815702a205643a587650efa1da41b883570fae0f4a041c67f0c9220ac34c864b0cc219fc06d82130c92079c247879b076e108420084d9062a125421e80a7039e020c1d1817b07b20f5c09a8293070e1a241d8825b0f8e106c1f283fe810719fc0ff80db0c92079c1db8109014e073c0a8848f0416020c0c3815d032619b21f2c40705760b721d4c3f308350e7e203840907510e061c083f081cb115c24180e48687057c102843a83ef0ebc3d340e583a203920eec4d3073e0d0a0ebc24f04f504260eb810909ae0f940de83f703ba16642f241dd8cc206f40b182070cda086433f8227091e1244227846d0c2a01940fb81dc87ef20ac1fb85fd0bdd0fde303821f0b9e081c33f866d0372089c3d083f68b33175c2f785e90b32193e10f81ff1065184e10f88328c0f181c0dc86128b9f193c0dc865e87cb036c1cc83c1085206f41d783e489d7084c41744278432109c20280e909d5135e093810883bb1e7c3cd81dc88db081c3d5439b873611b2213c31d084d042632585cf0cfe042421a85ff0732075c0e481ad078e1dac3308429040608a4248844f06121054208876f0ee20d4c1f6836d0716135c26342d9889e0c22084c67f0b9e06b40eb82d9039219840ff85ff0cda17440e880cd04461244227847d02110b660d680db1056075c0b68157029a05440ac874b0ed21d943be837100360d5c16c813a8c6f1ebc25e434386860f120edc0e909a904d634c881b0d29042608481db00ca04d440945cf843a086431b41d78b9e1854318867f042219b43f6848f0f3e20642e8417783ae05da2e7c5ff0c62209c33f820901f61984109866d03a2173c247848502ba057c32581c30f71209e31885ff104e19fc0d982090cc2036c10984730922113c3d5c109019a17422e7c20d0fd9135610c840509d611d2249c7ab0926088a184c2070612034c085431f841a089a0eec21f03b903ae075831f03ca135408e447f88fe115a1fcc3fd069d0fde40c85ce867b0fe419e83f682f308040bc48358642087c08e47bf843e1efa419c2270f422062418c3c103450b1e19382c6833f028c0cf47b384861eca1afc35f076520be3fc8424898307ac10f83210981109e2028426905b0af41814473840208a20c9c21d08e6064a415c43501b61dca414c30f04ed0fae1cc83ea84d30a8c13448278c6201a42ff47af8f5e089a412c3090406033c085437f86fe0f120cfc3c1033d208e21b84aa84a70ea4129834e9017087c190880b03d5208612d881c903f009c02f481d864e0a223cec31f043e11d4075880a83c3086c1db81e10f3a07aa40dc31d09b11ee611087b881cb03940f24819864212ea40bc083062609f2163c2c705bd1ee61e087b890230ed440848158392060a134c39704d1204e1d7818282d705ac1294811810e068a3fcc7f909dd203e1e0880d853a0fa2405c79d0239201619583c11009202622781b3100f124411448058146068a0eec1eb03ba1efa3fec3270345078619087fc832707840c941118106044221bc0a1086d200e10d811e90031e8408f4649835a06e432445fd837217f23ffc30f081d1ff6044811e8ff71e2425d47f98932089a3fbc2990f8d1e9e10580830309103e1218276877b0ef41df834e86d3103c1b444dd86e21e9a252c10109b905be102816e804b009425244d9843a13623fac35309c5159e1ad856689cf06b427344c38642130a25ec20709791f9e01c87e684db08cc13644238642108a23ac21908e912ce19187f485e70c8c1794363804a12ca049c1c1012504a61958128805b0d8c01644a9805e12a2211c21f084511d618e84748feb0a6c14747ed840206cc11147e3898e138a094c221014604a2199c0e50f290bce185829b066507863cd842508420bcc0f084848fbb0c7c073811c8fb702643d241f783ee07bc0e483af03091f06189811682fb0a7413e414187320f92016c02d02fa05021e9c03507a50b0624d82c08adb0c3c3e04337861e0cda2b3c1d9027911b6121826a828711b40a1446585320a2a11fc35d004a08fc232813a8acb15942b380cf0ad9159606980d10ac91f261ea84468887110c09d47bf8642047a3d3c35107191e263d082268af31244111447188e2)) (q (ReplayFast.packedGroup 6 0x60608001005a00a40a78002805300a417f81f90fb6017a001c1810182000401b81a702aa07ec0fc8003031606740cd83b5010e0a1c02081a7031e05cc39f872f0e160d5c1ea803e800706040608001006e00b401481a702aa107c023805109ae000c1da837d06ae0f141e3805502e61b2c2dd870a80ab0d5c30181eb09da11643df85bb0dc1014605d81750c55011e01680c1000200a40d3815505fe0a2414583b5010e02ec0ba80418982180a016c02d0001000e39a873f07a20d640b987090d92063401c80af037611e423b82830892000c09d4037802e1bec37e83510ec60bf40a786f50b761b0c02082f904a609f2000c0c103021bcc00b805100aa02cc000876305fa1bec35186f9016e00da000c059008e131c26282830f9e04ac000801b0fde1a92023c3910e6e1cac1e7836f008d016639a873f0d521cb405b835900b102ce0d38155083e0d841d983db090501560d38155002e107c02a836104ea0ecc1e383db02921d8c35186f90d6602cc37f414982e21aec35c869f0d6e02dc2234055834e005c0c78149016e015437e873f0f921cba02ac149016e005c0b983d10df61be401bc03704ad014606081810de6005c0c2805500a21bec0b9873e8293005c35181730d55014637981810182061402a81a7031e0f5400b815b00a20e0c345849f0291063e0c7873680ab061400b8055047e1d8c39b86a706ae006c1e7812b0506131c1c5836d047108fe02a8185034e055435083d5034e02dc31485770fd20f9a02ac185002e1bec39a873f0d520f441ac80b7003604ec22e846108ce133423d81bb03160e743a0828706fa1b2402a870900a205220bac017047e05d437e423f82e605c435e41dd80a20e0c0a44185834e055400b841f083a0d841d9842102b5055600b81fb03e605fc13a81548183060437581850de6005c06087630e46077439c836b0796121a0eec723002e1d8c20f83db03ba05b41af873b06c6126c26387f50473104439e41dd802e08fc3b140c1830a069c37982f90dce030415983db04f200b40fd81f903ba08e4129c027017702ec02f41dd84a60772016c04500590ace376819906d60f5424340c18de6061437383d501820acc35683db0d150ace00b82b30d4503060c286e70182066600b86de818302dc379818105420f540d3841f05ca161c177837f03320302177c2ff05120a3c028838301360522172c3d507b61bb4159c36b090d0a860d38285802e056a129c027083e0bfc1e2837d051601f411dc04100bd08e60a7819a830b0be413b418188321bca0bac1750d65054605e881e818f131c25a40c5818a031c0f78114824b08441018307021a113c129880680ef06e414a812480eb02b4036807680d702b403a806a815b054405681810abd05460c2850f0a8e08e411d82eb0a6e15640ff83190426089c247879b02a212dc29084010fb109c60ff822682a31e7c3cd879502a212da137c42b08c509060d8821d099d08de2158236847b0c6426c4237843a118a117c07902fd07b6159839707d1065e1cc83e8831f005c3b181730e2905560fd8154830b02b42af4181885e151a0aac0170301054e29187a109c102c618382030161044e189811282a3038420082e282970c6425b40f986160a6c3e540ad8a9a0c2c150405587a21f9c19f83a4806700cc056805480b300dc00d8442808f0d5c1c6402f866a10d2016c2ff0fa5007620f819706fd006620f841d0472134a00bc14b0dc2005c0a986a0802f179400b8019006a0b9200cc01708ce1314235844508d2126c2f2837102a21074017802d06ce00741ff801905921054117823d0dad00761a7804706a600741c8871a805f0164016c02f083a0d941ff82bf082a03e4016871081f30d543f5405984de07ec0f98271030a12a2023c047071a0f541e440478e2a1cac1be84df0e7100761a883530e8a09bc39d40178bca054400b86e5008e105400e8059005b08f4394401d803a00b2023c5e5002e00bc0238059806a05442f280170dca13140c784a70e4a1b1414383930e41011e2f28017005e131c24d801d0f9900be2de84b4805b0d5420e836507fe0afc12084e50969005e0a880170dc900661b3841d07fe0b2411786d0802f00d42f28155031e00bc07c873907aa02dc01a818f094e1b341b3823706e21fc420f81fd05fe0be409781ed0e920e04398833b002e016435f802d0e86137426287cf06f203a436e8047003107b601a818f094e1b341a78401007a0e1436e804b00321afc19d8016803300d401680610e861f0c26e80c309921b54222801900a903e601785e5006a07b42208017050a03e4177802d07221ae2177c3910e6d0a162f28035005e0ce40f6c34f06f60df425386c70e661cac01e83d5016e1b6c19d8047006a005c02a86b7003201840f686d2805f00d40c785e5094e0d3c01784c9088a005c177837d068e0a1436343478bca00d419c802e85df09c435f402f806a063c1a78367046e17940aa841f03fa0bfc17c812f005e0dec1c08731099610343a3402f81f200d40c784a7069e0bbc1be802f04de1dfa177c26f0e8503e61e784dc805f1fd41a7802f006a0e141a38285057e1b3c16486c10d8e03e417745e582aa1baa2ebc40905b9173e1d0873287930f24389837d0e310d3e20f841d025e08dc1b3834e8b7b0d541a98726807f00fc0a145bb8072) (ReplayFast.packedGroup 6 0x5842aa8549025a0b9c2a741658a8605742ad80bd085e15241cb8131025e1da43b2877d06ae12d426384c509361f3c1b183a10eea1de4121825b0a9e0b9c2aa416187c60f7c410854882bb0a9405ec56106960d2405e815d0a3a049c29883c5076e000c3c1415d82ba02f427f81e1037a14c20aec0bd0a86073c1f881270a3a14ec309850a82af10a41794155885e150a0a9c2b5064e098c2eb40f183860e641e080f108222032078c0f1074e05aa078c127064e1f9415a82dd04ca054c00980f082a70ad419382dd04c609943f2812700621ef41674151856e1eda085c42f0b7d03d6101848f09221e7c227879501ea042a0a7c3b5027504b6187812c807f0c4c01f414d83fe054a059c1cb01650526215823c80b70ca402d4033805200ca0a2c1ff02b9050e14f83370602041c082826500ea005412682fa82770a7c2514051856a0142084c327106103de0b181f6816701f4409405f80be02cc09781a701ee060c2a18531035a01f427f40f780be02cc2a183af0a6206bc2b0405f8a8602cc02f81a7021207bc22983af01ed042602f81310266069c0ce83c101ed017e099812f034e030428b81a70406017c270848f09221e7c227850b00221e5407a879680bf017c28e40f789fe06e42b040c1841608ba059c1a7016502f607b85428167003c29340b1835e1ea41d640ab83a20422042c20304220c6c058822901562002012c31904810086109842f0961006e14a826e802303e42ad400f8016004c0978011001e009404280d9004210542088419003602cc3ac87570ea61d6c3a6835b08b60dd2059c0b3036613c427c80cd09e50086009800b01b204bc3b287730eba02f43a7401b8ede003c009800b01b21d5406082bf025e1d840ec833d0041003e012801b057e003c09d84ff036614aa09dc12f0ee61dbc3b0841108320d6c3b8876b07da0fd43ea87e2804b03e41f8852b0a1614d42ad853b004a074418f848f0f3e0ccc28e805f0a6206a40af86e309090096106820f0276017c296401b81f2156c28582ed0a9d003e1a2834d07fe10542068417004a003c0058013025e090c0a1801b0f221e2c3c3878f06ba0b043f1414387ee03ac155848a804b01ec1a2834d07fe0afc097832505921d943a787730eea05c4012413d863612ea09dc211041a146a02fc1310266088402f411d8632109208bc15f076e064a00dc75f0f1e1e4400d878a8183030408e85088183030408b853281d704ec07584f5036a13f209dc4fb0a8206dc293412d8556103a095c0cd0a15017e04b819a801f04c4005800f025e105c02f411d8a0a034c2804117819a145207bc42d0ac103ae0d981b90a51031e20280ea80bf017c0ad40c1819e034428940bd82e202ca05dc43b0af102de10386368167149428180cd0a2102be193825b08c902b63c4811c813f0a7c13e408d813212aa037c221012e0482034c4350ee50186163828d01c20ed4405405b857a03b41704059863613da02bc20300d220241044055885e09c2028c25b05bd011e0b1806f013e018a015c061005600d2021c7a503de045a020c3ef058a0ffa01bc321006d00fe123807f04f100f614d830c806f087c3cf879b0f7e109404383b5096500d6056840a806702b40b34031815a077a017c0ad073d00b60568822805302b41de4027815a10da00fc0ad0729007605683aa803302b43da4017815a059200ac0ad0029000e07c8434800300bc01680190002060400b82a1003a0a04001401d808a054200bc019005a00040c086f3082a1044014801d098a1f3c00b85cf0e1d005e1508017003a131c262828308ce00c437c8707003e129c35b86c7017a009c11d40318f9e005c16a837706f200c437a8151003e1ad2016c019034e000437980170822053c019802d0d461abc3528357031100b60008019034e00b4019c1fb03f206840ee402d8de6104400b86df0dde1ba41ab808d091a138a00dc36d03c5006637286f30002066400c83e3005a0dc41c784c7098a13241418467088a006c0ab86a0803700d400d83d308be04ac0c580a70f8900b60a686e080031bcc0178001003310540144001806e1bcc00c802f007a1b8401a8017000212d426384c509920a0c233844507a6085420887030d3a006c09e812b00ae07441a1848101ee0792000c02f00321b84063854b005a00bc00c86e106e204b4141800100b500b6201803c80031bcc0008019030200b401780370dc20dc400b838f098a1324233844507a60ee40b087390dfe1a6c00d813d025600cc1028194807b00dc01786f30302000400c802d002e00f437f870d06ae00d40a2403d806e00bc3798017008200d401f803d08221c0a020c0190dc100fe1b58017006a1fc423384c50fea00f420a8700807b0d5c0a240378d42000401b4039832200e40a1403782ae1b92017c1810dd500b60168717002e1bdc1ab870506e20bfc0fc841508220e3c38d871d098e13141418467004200f436886d901860a14021825901e21c4c14387a4805b0bfc17c83df005d00a600b835706a61c0200ec4b5071e0db4387401980021bcc00c86e507be007200cc019078e00a43794019830200040a684830e321c5c1b58131003200b4388836107ce1a2a016c017090e1bda014c2ff05f200ba000c1810182000413a86f3083e069c0aa836107660f6c001c0170dbe1bb437583890d61))) (q (q (ReplayFast.packedGroup 6 0x52023c29d03920faa00ec2a30872007201dc2b505ba013c3f24025852a0092019c1ad044900a61838084802f0a741444015802e0c9c00a8029056a0c3c1d7829d003e05f413b80010de209ca014c017002a007c115800900e5005600b83270456005415a8153061e0ebc14e801f10520004126824b01ba036401483fb059d007e14e832704b6007a00ac017064e005412d82a3003f0e5c1f282670256046200ec2a304b60c9c0238013013a0a2a00ac22b002e0c9c00a85990066007400f80238f3e1e6c3df881103d5007e22687970be9007630582ed0b3900560048327003a007c203840900520a7401180df024607d405080c9002a02040eb4023853a101c2048029064e03b407782db002a0a2409f824f06d1007602d8023003a03bc00a4023853a0ebc040827b04a2205200bc023056a0b44257801704b61f843bc80e504aa0e843e8803b0ed20dcc3a880490f05039624484c9082610343be84cb0f09005e00086f1066d005600a801681bb0414416402384560cb400480e501ba096c193832d04560f9400484350eba1de408c80af053201243bd8769052a0e84250849b00461dd412283ff0f0a0b0c34940e5818210d43ae40dd84560024196843500e700cc3ae4017802e01cc00540c18aca162a05ec3130229005e00b800a816b0c142c5405584260152054c213043a15ea00bc01700c501ae0ff831e809b10bc2c24047854601aa006c31b087e0162003c00d000e0372020c0ff03a6014a01ec46f03fe083c0af81770685001609b8139000900de15c80c0805b081c0864005800a0102007c58d001e00b40d380370d2e0abc33e81b30c5e0ebc21983ea806f06e433e402d801e00f433e804d0d2e011c3088157042600dc1148473040618bc01685fa809b19f42e680470c2210b419080b4808f049c01ec047001e10cc214858d01ca00f4023c2f3001d00f633e8647001e10cc14d8429041e173434b803d0bf6080c1148491089e209434780d305e2115c03287c70d0d01060208340800b01040024039848600e2007c00f0d2900b60df80f6801f02f4054858d0cfa00b434b8431052a0c6419581250c8e08840518129025a18bc0b1804702660c143478111001e197402681ff034a04ee1da84ea8267124c1da87ba825b084c18c8431037211cc247879b084a0ed4099828e824b0c6421880d303fe1972016c67d0b9a00b44028646805b084c2178319035a0cac1ec862f08e6123c3cd842505da0ed434781a301420274016807f018902f62c6867d0bf60c1c10180bd0d2e0a54010c1b9004102f62c68307042610bc02b862f07f20ebc09640a98d2a02a430840b5817a19aa054c67d085e1734092862f015202d2092c67d085e173410080b58c2619aa054c203045617ea042c125010a02a405a83b0825b04b43434135875e125a099c2990d0d0396308864703c21a5a06ac0e50975034e10981af0f321362060c0d50f650106060831901a60104183823504660bd425c8331052613a4099850705d614fc29e85390432017a099c0c101a6010411a823305ea12441018213044d04c604384a2825f0cac04c829f051d046612d8299103904561948101053202bc181803f057a0052020c0f90082157203cc20b00f2046206bc2990ffd00ae15a80af0f6600ac3e340418a3201042a882ed0a1901c6038807f00150106020851f0a1a0bac2a58557046207c412d842b065e1ddc1518562808301042ab82eb0a190106020854a80bf10941da882080830ca415a83110202017c3d18115059a0ff40f9804080bf0ca415a80d501ae04bc25280130016098402f412f86520ad418881010f4a07e4181412b848a0062016c09d005903ae19b829d083a000409680110486097a074c09b0275033e06787b681a703042178544819f0ae400a40c5801e0c92041c4350105030607c855c817710bc11340b985ae108a03ac0e9028901ae12d82df103a0b1c15d82bd07ba04d400c82490029017602e839a80c3096c0304037806e123a02fc32909a1014e109815f040202ea01cc397055609aa016c32b0626005401c81f903e6037c0168114807304040628302806b0a540a34033806600d42cb80d30b8100d606680d10be500ce2f185b1019e194a001c003028500ae001802a8063000c035402f800601d2016c003006900a60018032804f000c018401f800600ba00ec003005900660018028802b000c01340138006007a008c0030039003e001801880170054001c0030266002c097800f01820044196800302aa04aa007c5430016004c008805f065a05540018131026604bc0ac800f07320f1c105817f02b6114c03287610ece1dcc3b581e700a60f6c1ab84950eda112c01c80b909fd017e1968155000604c402f816d01d6057427d81ab033e14ba0aec32d02aa059a0acc00304560564007412b801e150a009c0f902aa150c29d851d0a6a193c285400b8a2e05742a180030016004c06c853502ca000c095875482cf000c0b2c05f02da003a0aec0f902a902f625d87a10f25000e05e81cd0006057421482f702b1057600180bd054e05660ae855a8007000c05e829f02ca0d2c1a281c707661dec3c08561079a05643be404380f60c4c19580990085000e0018165839a02f20b0c32b051d006e10e801a82bb150c218856082ab05542ad40bd82ba02f42ad816507c2) (ReplayFast.packedGroup 6 0x3400a821b00b211642768425076a00a400780eb053a1ff440e810700960292014c03b05d600a203bc03b001a00542b485730b020bac1e1829d022a003a030c015017100ee080801b002a05fc00d800d006e0bac2e2402581d6003a00dc01b0c8a0bb42d7401b801a006c10f831b002a016422c84ed084a0ed4012803b0306003a01dc01502f9009617382ed028d006e006818905d615a2006c01b001a185a00dc03b001a00540308025001e181400d816102e90096030803b001a181401283a305d6035c2ce4061807600340b8801b0c0901161098044809f07fc019403b8aea0036006864d001a013c00a803b01b2003c03b8061060e01f2030c2950636005419884b9089e018403ec1610bc101de18d8633043e0574022863e80c3005431983c3006a168201dc2eb0b5e0036027801503c2003418381730076003c0b086008077013c00a81e100ed0036027805908b213b400a81eb076a0224261840103c20034149806100ee003c1938051094600ec08380a480ef0bac2e94061802a0034149805908b213b40f0821b0636016c030807705da017c3464077802a017c2e5406185ce0bac2e3404f8afe013c2c6807700c2164203bc01508da058405a40618636086c00a84d909da116408f82370526021c00a858d00c21622027c0150b220edc40580e70ad101160ff8076805300a42cd40398bd617b424e85d4805300542df85690052167a00ac0bb009e005421481c30732203a00ac42f00fa00e400a841b00720ebc06b8094807305940488039030a042c03e8095003e0ba40074039812a00de1cb82ab0072090c01b8267008a01c43e34091843a10bc048407d809e01f421480fe8137026c084407d885e18fc05d807d015210a40a080918216199c0868091008e07440af80fb08a20f0a03ec4290282042c05d8667021a010c07b80fd027a01f422a40bb885e1942045c0bb0bb501f631f80f50ccd01be2d985bf00d616da02ec2ad00b900f6175803c80cf0c2401685c900cb01943fb85c4807b16cc01e812b0b3d00f602182d1007a0384037403d839a01f409f803d0b2a16ac07d812c807b01f409f83c7062e029c109806b0b260c1c04581510142123c248879b007a0a5c0a5842500ce12b416983b904da0bd209fc5a500d6168a03ec2b100f904b62da813f02b101f603e812c82a316ac03585a881c303842db81510b9902ce1d781870165043e0d4810e80330a7400c418d8422088a067c32b019d02ce15880b2808306a402040cf8206033a029c1a900a501de218807680170a7c00540bb8c660c2431c40b989d2115405c408b860e0cc425f84990175001604583bb07720754002415383fe034a05cc0b9106905460e884d48177081405d4021852a0c1c101802080af0c64109805702a2186c0a98033053a123c3cd805f0c4d01ae23a822d00d5062e31080f50cc906262c4801f0b190616217867883070464342416983021712047c2eb0c2101b6176860e80c705a4047806d00c5060604d80ae82ff01440074095885e19ca048c42f0be100be18782cb04ee0adc008400b861e0254048802f0272002a0bec79d0cd105ee16883f882f300440be4177803e18320bac3070bb105ce182869282e30c14307416d85da19e20b5c307060a17720b3c2eb0c8d0596217863e82c70bb43224161820201420aec3050c890136026865082b70bac007415988ea16d20aac2b102060cac00c815480a30cdc000802b853200ac028415581320582026c155009a010c2f34155885e01341018154816701f41d7843d016500661df80df00320044125882882af0bb42fc41558656026414f828f076a0c6427541538c5a17dc02bc307085e015a0a8c431060e080c03b404d809a16ca0a7c2e70b910136026814f0b0218cc1e381cf052a10c40dc832d078e10d43c6831901a60a643d6414f85d60362026c04d0b65051e0078145803e1712026c1450b220134081831905d6003c06c8329062a13ac1da829d05da01242b6858a828b050c196866f0c9a036c0d6820d0f26123c3cd868b06320bac212800f076a04620a1c2eb001e007c32b414185620ebc0a040ff855203fa058c67f0cc2071c05881270162010c0ff8143034e192c11284910c6217fc07d80f50cd902c630a81cd0162070432540b181621a620a1c1cd01b505060e683ea8157206423f80aa827f03d42744139849a09e209bc48f014104d6043814e821f057c050847102f100f60d4820301f6113c01e810e818f074406341338352074402941318ff2136a096c099017d04ae3ce85b6824b084c138412384221fea02bc21300ad045622780c88223070c0a040ff838a03fa086c42f0c4903fe1e0819681ef10bc30440858406021427040f5843a05ea077c5ad01db0bb4320405b80b6170a00ec25b003902ee10980ba81a710b406940b1885a02c2042c30701e901ce0398084810306b40404073814e01ca072c1c90269037e20e8150804b10ac01240db809e036a023c1ff008d036600a800e815b084405640c989d211540f587bf076a04c2018c0ed01de00c2050c20f035211ca042c0810c7a06dc30c4081836206ac31140738372139c0d9861c803b0e5c00e826880b70bb4341401380260b8a024c8210001011e10385f0802b01241d780150852011a027c42f009d01260248015009f10ac3404049885e)) (q (ReplayFast.packedGroup 6 0x400280130cc600843284001800a00042f34005801e005400282eb05da003402e800b0d0d003600183f903021a12002c015002200340024011800605a41fc400f80220c640018013002e03640078019028a0bb400f80f10d090066183801500320bb41e1844f09720cc414a869300561a2a00cc0150b4e00d42e9401780260b4417583f90b8a090c00b85d3072e0aac13380d704ba0e9c013802e802f00842df40138ad20bac176800f0b1600ac2c440118002166c17582ed001e17e401585f4800f06043294001800e00040048101002a0bac028865c800f000403e80088003000c000800700f6018c1eb80930189001e0008101002a014400b4001802207fc001801500020c6427583b501d2000400180130442025c09081130186001c079401380120bb4009860e8003004c00881ff00120c4c0808003002a0c6427583b505da005c30783290252028c08c828f0522000413f401782b60022009c0150202004c0288015002200240ff831b024605343354013802a004400481ff06360bb40918668802300340808015009600a2006c2eb001316cc2df81ff0632002405380150b6e01ac007802d09d500260068569000605a42e6400580161732001c01d000a000c0818015001205540124009802600440048003009a00540b580a90c7e0bb405b85dc80230014001832b0206005414e8313002e006406f8010802f000c00980050086002417580ef003e003a002c01b00260024001804d0206005400b805105d6005431d85df0426001200bc01b00260024011801705da190a011c01b001205ac00983190006013400a8023025e0ed402384eb0c7d008e00a857d0ad6084c05b401b8026000c0818043003600cc0ad401b8036000c0098043002a0cb400e800f01b201cc0e78023017a10d438f4023801203b200ec2eb0025006e0018043001215fa00bc00902d60c64001804d002a0a5419884b9089e022c18c8044802716bc004c0030012029c00d8103002a007400d8009014e004c001804d002a005c02382ed05d6003c06c802300ae007c2f9401780360024053821d0632000c026801505da0bac00b800f01b20a6402f8081039e13a427786e3093201540c5401380060024053801b02060054009801d80a2056a009c01500360bb400480a7043a000c026801305d6003c00e83b5023a13bc24c80550047007c338401d853a0cac08187f304ca0072009c01b0012029c001804d05d6003c00b8299017a2084057803f04b6107c1e2837b013a004a00bc3190b32054c02d40118346005c011801104ba0004067807f0271008e13b80d7049a008a00ec017053a0c4c02480dd04c60c0c03882bb02f1002601b801b043a000c0268015007200240978155076a047427484ef089e12641e182ed00aa17aa004c039006e006c0018103002a0bac0078051001203043ae801d0b1100e601b800300860624175801a806f006c10e8003009a040c00a8037060e0bac1e180b7089a1e6c0a482ed0cf6014433b4037806e000c195801b043a0c64026811b002a00ec04c812f053e0a2c1da837d023a0f14277841f09320bb402a82eb007100ee2b781530ae100de0018043063201342c281530b2100ce00a8050803700cc2df8015000601340278491089e006c2cd830700cd00ce18c8003009a00542df81ff0ad204ec09740238002033a00dc0030036029c10e8319009a0054011800f0b7e07fc019848f0f361094016c3b502321712011c003063201340a785bf03fe034c2e980370b89006e00180430ad1003600a806e800b0c1c05b4003803600140018015001a002c047401b800a000c03640058b3e000e001800502c60054006800b000a000c0b340058b5e000e00680050036008c00a802d007a00ec001865c80770054042803d05620f0c22780c90cf900b600a803d0075000e0f88051000204140014023801a001400d8023056201f400a83c3089e03241fc4023802a00f415880228037006c020802d060e005414f8053097a19740f8865680a70054226844f0f3603241d68696808300b400a803b8b9a07c42e2402d860e0bac030844f0b660194016401b860e00540bd829f0046006c064844f097a01f2011c0150b9a17242d982d90191006e02c801507861134176879b075a1a32002c005002a0034011803d0076006a011c015000a003400d8023007717ec005c051020a07f4001c00b0005008e00a859b01ce202c1db86008037055c2cd4005801a006c0118101002a01ec03b803d00760c4c10d831b01fa0f6404f80510c5e1f7c1d185530cba043c05684eb070e010402980e3000901de00a803d01d6173201dc0eb0cf9008e006801b0046005401d82eb00f6040418d80510fee19540ff80d30d2d008e00a81010046012e028867c80470bac2df401b802a003400d8029009601dc1ec83270046123c05081250c3d01de00a800d007a0bb4347404b802a006c014803d0b9a0f6419385a7004604da00dc01b005200ec025807700fb0bb432d4077802a086c18d81ff09d604d41c3404b80960166176865880970c6c0ff80d305da1a3201dc31b0ba6054c2d9402982da16fa00dc01b05d600a40ff85b280530c6c06982e70b8d006e168841a801b006c006859f05d605dc007401b801a00ec00d8633002a17842d783c305d6113c323829d0191006e03b801b0636) (q (ReplayFast.packedGroup 4 0xed40d681b3002600940884001803a004400d80010032073400381d1084e0ed40f680088003002c000800c8037002c0068429003a000c0008019063a10140ed81e90055003e0008018801700a40108011002a001c0ff801d03a2083407e8819001e11543cf801908fa10ec247818d00160e64016400b81960334068802300360c443d1807907e605bc00540298042004400e82170006001440c879f091e1fb4014800a805b0c8406a8401075202aa014c0e50011008600e84290006184c0ff8006803f00a400640018002002400f802680030014014809900020084008801d000e0aa4017802301f6026c01680130266002a017c099011a00c405f402d815e02ca010c015004100a60938003078e00b4014842d00d100b60018213085a071c0058201034e0704009801d022e123c2b3402b842604c2014c003035e004a000c0010161009e0008082804b00043d84023800217fa010c0010b050076000866c80370004348401980021a5200bc0010ba10056000867f054e000433f8323066a0004185867e80270004325401180021a62007c0010cc2031c336400d80021852005c0010c6100260008688800f000433040058002163a001c67f0003003400480150002001400182ed0016001a006c00905d6001432e4001800200140a185b28003) (ReplayFast.packedGroup 2 0x1f2003c0048005002a00340038003000200740058613002d003e004800f000900260048026800707fc001400f8236007c000400b878e036a004c3c70003005c005801d000600340008005000e003c0e88011080a16e421380750852)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12615 : (runProg 6 (evenMask 217) (s12615,get4 s12615 0) p12615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  intro h16 h36 h44 h62 h63 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s12615 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u29 Z1502 29),Z2999,(R (R Z5188 u62 62) u126 126)⟩,⟨(R u102 Z292 102),(R u103 Z2009 103),Z3574,(R (R (R Z5748 u62 62) u96 96) u126 126)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2321 109),(R Z4050 u76 76),Z6392⟩,⟨Z1143,(R u113 Z2615 113),(R (R (R Z4836 u62 62) u90 90) u126 126),(R (R Z7482 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z43 1),(R u93 Z1593 93),(R u63 (R Z3233 u61 61) 63),(R Z5457 u96 96)⟩,⟨(R u103 Z344 103),(R u103 Z2061 103),Z3644,(R (R Z5972 u16 16) u80 80)⟩,⟨(R Z771 u80 80),(R u63 (R u45 Z2398 45) 63),(R (R Z4248 u62 62) u126 126),Z6536⟩,⟨Z1198,(R Z2731 u101 101),(R Z4952 u76 76),Z1198⟩⟩,⟨⟨(R u65 Z115 65),(R Z1736 u36 36),Z3351,(R Z5544 u36 36)⟩,⟨(R Z404 u80 80),(R u44 Z2151 44),Z3767,Z6104⟩,⟨(R Z934 u90 90),(R u49 Z2505 49),(R Z4538 u96 96),Z6660⟩,⟨(R u84 Z1233 84),(R u103 Z2823 103),(R (R Z5014 u36 36) u76 76),(R u84 Z1233 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1800,Z3491,(R (R (R Z5645 u62 62) u90 90) u126 126)⟩,⟨Z512,(R Z2238 u108 108),Z3868,(R (R Z6300 u16 16) u80 80)⟩,⟨(R u29 Z1057 29),(R u113 Z2554 113),(R (R Z4714 u62 62) u126 126),(R (R Z7399 u16 16) u80 80)⟩,⟨Z1375,Z2881,(R (R Z5113 u62 62) u126 126),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u29 Z1508 29),(R u124 Z3033 124),(R (R (R Z5266 u62 62) u96 96) u126 126)⟩,⟨Z308,(R u103 (R Z2024 u101 101) 103),Z3594,(R (R (R Z5781 u36 36) u62 62) u126 126)⟩,⟨(R Z692 u16 16),(R u45 Z2336 45),(R Z4094 u76 76),Z6428⟩,⟨Z1147,(R (R Z2649 u36 36) u60 60),(R (R (R Z4866 u36 36) u62 62) u126 126),Z7552⟩⟩,⟨⟨(R u65 Z65 65),(R Z1630 u16 16),Z3264,(R Z5469 u36 36)⟩,⟨Z356,(R u103 Z2066 103),Z3651,Z6008⟩,⟨Z776,(R u109 Z2421 109),Z4354,Z6568⟩,⟨Z1203,Z2764,(R (R Z4967 u76 76) u91 91),Z1203⟩⟩,⟨⟨(R u65 Z126 65),Z1754,Z3382,Z5577⟩,⟨Z455,Z2182,Z3799,Z6148⟩,⟨(R Z988 u91 91),(R u113 Z2514 113),(R (R (R Z4582 u36 36) u62 62) u126 126),Z6696⟩,⟨(R u84 Z1240 84),Z2846,(R (R (R Z5040 u62 62) u76 76) u126 126),(R u84 Z1240 84)⟩⟩,⟨⟨Z261,(R Z1869 u108 108),Z3500,(R (R (R Z5691 u62 62) u91 91) u126 126)⟩,⟨Z522,(R u44 Z2246 44),Z3882,(R (R Z6316 u16 16) u80 80)⟩,⟨(R u93 Z1082 93),Z2574,(R (R (R Z4749 u62 62) u76 76) u126 126),(R (R Z7422 u16 16) u80 80)⟩,⟨(R u29 Z1469 29),Z2891,(R Z5133 u91 91),(R u29 Z1469 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u29 Z1556 29),(R u124 (R u92 Z3085 92) 124),(R (R Z5301 u62 62) u126 126)⟩,⟨(R u103 Z330 103),(R u103 (R Z2029 u101 101) 103),Z3615,(R (R Z5845 u62 62) u126 126)⟩,⟨(R Z718 u80 80),(R u109 Z2362 109),Z4130,Z6456⟩,⟨Z1167,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R Z4899 u62 62) u126 126),Z7687⟩⟩,⟨⟨Z88,(R u49 (R u1 Z1675 1) 49),Z3284,(R (R Z5501 u62 62) u126 126)⟩,⟨Z365,(R u102 Z2072 102),Z3729,(R (R Z6044 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2459 u16 16),(R (R Z4414 u62 62) u126 126),Z6588⟩,⟨Z1211,(R u102 Z2779 102),(R (R (R Z4981 u36 36) u76 76) u90 90),Z1211⟩⟩,⟨⟨(R u65 Z130 65),Z1762,Z3456,(R (R (R (R Z5606 u62 62) u90 90) u96 96) u126 126)⟩,⟨Z475,Z2189,Z3826,Z6188⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u49 Z2523 49),(R (R Z4667 u62 62) u126 126),(R (R Z7081 u16 16) u80 80)⟩,⟨(R u29 Z1255 29),Z2856,(R (R (R Z5049 u62 62) u76 76) u126 126),(R u29 Z1255 29)⟩⟩,⟨⟨(R u102 Z282 102),(R u102 Z1963 102),Z3531,(R (R Z5710 u36 36) u96 96)⟩,⟨(R (R Z559 u76 76) u91 91),(R u45 Z2297 45),(R Z3974 u76 76),(R (R Z6346 u16 16) u80 80)⟩,⟨Z1107,(R u49 Z2579 49),Z4764,(R (R Z7432 u16 16) u80 80)⟩,⟨(R u93 Z1486 93),(R u113 Z2933 113),(R (R (R Z5146 u62 62) u96 96) u126 126),(R u93 Z1486 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R u29 Z1566 29) 63),(R u124 (R u92 Z3096 92) 124),(R Z5420 u96 96)⟩,⟨(R u103 Z335 103),(R u103 (R u102 Z2057 102) 103),Z3619,(R (R Z5864 u62 62) u126 126)⟩,⟨Z722,(R u63 (R u45 Z2385 45) 63),(R (R Z4183 u62 62) u126 126),Z6480⟩,⟨Z1193,(R u124 (R u84 Z2672 84) 124),(R Z4916 u76 76),Z1193⟩⟩,⟨⟨(R u1 Z100 1),(R u113 (R u65 Z1701 65) 113),Z3324,(R Z5535 u96 96)⟩,⟨(R Z374 u16 16),(R u109 Z2116 109),Z3759,Z6072⟩,⟨Z901,(R (R Z2487 u80 80) u108 108),(R (R Z4471 u91 91) u96 96),Z6616⟩,⟨Z1221,(R u63 Z2802 63),(R (R (R Z5002 u36 36) u76 76) u96 96),Z1221⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z1789 u36 36),Z3465,(R Z5632 u90 90)⟩,⟨(R (R Z506 u76 76) u90 90),Z2230,Z3847,Z6248⟩,⟨(R u92 (R u84 Z1033 84) 92),(R u49 Z2529 49),(R (R Z4688 u62 62) u126 126),(R (R Z7199 u16 16) u80 80)⟩,⟨Z1327,Z2864,(R (R Z5071 u62 62) u126 126),Z1327⟩⟩,⟨⟨Z287,(R u102 (R Z1972 u101 101) 102),Z3546,(R (R (R Z5736 u62 62) u96 96) u126 126)⟩,⟨(R u44 Z580 44),(R u109 Z2316 109),(R Z3998 u90 90),Z6368⟩,⟨Z1117,(R u49 Z2591 49),Z4809,(R (R Z7460 u16 16) u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z2972 u60 60) u62 62),(R (R Z5176 u62 62) u126 126),(R u93 Z1492 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u29 Z1503 29),(R u63 Z3012 63),(R Z5212 u36 36)⟩,⟨(R u102 Z293 102),(R u103 Z2010 103),Z3575,(R Z5770 u36 36)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 (R Z2328 u101 101) 109),(R Z4062 u76 76),Z6396⟩,⟨Z1144,(R u113 Z2617 113),(R Z4854 u96 96),(R (R Z7485 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1627 u16 16) u28 28),(R u63 (R Z3234 u61 61) 63),(R Z5460 u96 96)⟩,⟨(R u103 Z346 103),(R u103 Z2062 103),Z3645,Z5976⟩,⟨(R Z772 u80 80),(R u109 (R u103 Z2410 103) 109),Z4314,Z6540⟩,⟨Z1199,Z2734,(R (R Z4954 u76 76) u91 91),Z1199⟩⟩,⟨⟨(R u65 Z116 65),(R u102 Z1749 102),Z3352,Z5568⟩,⟨(R u65 Z434 65),(R u44 Z2152 44),Z3773,Z6116⟩,⟨(R Z959 u20 20),(R u113 Z2506 113),(R (R (R Z4546 u62 62) u96 96) u126 126),Z6676⟩,⟨(R u84 Z1234 84),(R u103 Z2829 103),(R (R Z5017 u36 36) u76 76),(R u84 Z1234 84)⟩⟩,⟨⟨(R Z244 u101 101),(R u103 Z1808 103),Z3493,(R (R (R Z5648 u62 62) u90 90) u126 126)⟩,⟨Z517,(R Z2239 u108 108),Z3875,(R (R Z6301 u16 16) u80 80)⟩,⟨(R u93 Z1070 93),(R u113 Z2555 113),(R (R Z4715 u62 62) u126 126),(R (R Z7403 u16 16) u80 80)⟩,⟨Z1380,Z2886,(R (R Z5117 u36 36) u90 90),Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u93 Z1534 93),(R u124 Z3079 124),(R Z5270 u36 36)⟩,⟨Z314,(R u103 (R Z2025 u101 101) 103),Z3595,(R (R (R Z5784 u36 36) u62 62) u126 126)⟩,⟨(R Z694 u16 16),(R u109 (R u102 Z2357 102) 109),(R (R (R Z4114 u62 62) u76 76) u126 126),Z6432⟩,⟨Z1148,(R (R Z2650 u20 20) u60 60),(R (R Z4887 u62 62) u126 126),Z7651⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1631 u16 16) u28 28),(R u63 Z3272 63),(R (R (R Z5471 u36 36) u62 62) u126 126)⟩,⟨Z357,(R u102 Z2068 102),Z3663,Z6012⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 (R u103 Z2423 103) 109),(R (R Z4362 u62 62) u126 126),Z6572⟩,⟨Z1204,(R u102 Z2772 102),(R (R Z4968 u76 76) u96 96),Z1204⟩⟩,⟨⟨(R u65 Z127 65),(R u102 Z1755 102),Z3395,(R (R Z5579 u62 62) u126 126)⟩,⟨Z459,(R Z2183 u108 108),Z3800,Z6152⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u113 Z2517 113),(R (R (R Z4583 u36 36) u62 62) u126 126),(R (R Z6792 u16 16) u80 80)⟩,⟨Z1243,Z2847,(R Z5043 u76 76),Z1243⟩⟩,⟨⟨Z275,(R Z1870 u108 108),Z3505,(R (R (R Z5696 u62 62) u91 91) u126 126)⟩,⟨Z531,(R u44 Z2249 44),Z3883,(R (R Z6328 u16 16) u80 80)⟩,⟨(R u93 Z1083 93),(R u49 Z2576 49),Z4754,(R (R Z7428 u16 16) u80 80)⟩,⟨(R u29 Z1477 29),Z2892,(R Z5141 u96 96),(R u29 Z1477 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 (R u29 Z1557 29) 63),(R u124 (R u92 Z3087 92) 124),Z5303⟩,⟨Z332,Z2030,Z3616,(R (R Z5848 u62 62) u126 126)⟩,⟨(R Z719 u80 80),(R u109 (R u102 Z2364 102) 109),(R Z4138 u90 90),Z6460⟩,⟨Z1170,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R Z4909 u76 76) u91 91),Z1170⟩⟩,⟨⟨(R u1 Z89 1),(R u49 (R u1 Z1678 1) 49),(R u124 Z3307 124),(R (R (R Z5519 u62 62) u90 90) u126 126)⟩,⟨Z366,Z2075,Z3735,Z6048⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2482 u108 108),(R Z4442 u90 90),Z6596⟩,⟨Z1215,(R Z2782 u126 126),(R (R (R (R Z4989 u62 62) u76 76) u90 90) u126 126),Z1215⟩⟩,⟨⟨Z141,(R (R Z1786 u36 36) u39 39),Z3460,(R (R Z5610 u36 36) u90 90)⟩,⟨Z478,(R u44 Z2192 44),Z3829,Z6200⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u49 Z2524 49),(R (R Z4685 u62 62) u126 126),(R (R Z7188 u16 16) u80 80)⟩,⟨(R u29 Z1260 29),Z2858,(R (R (R Z5052 u62 62) u76 76) u126 126),(R u29 Z1260 29)⟩⟩,⟨⟨(R u102 Z283 102),(R u102 Z1968 102),Z3536,(R (R (R (R Z5715 u36 36) u62 62) u96 96) u126 126)⟩,⟨(R (R Z562 u76 76) u91 91),(R u45 Z2305 45),Z3978,(R (R Z6348 u16 16) u80 80)⟩,⟨Z1108,(R u49 Z2587 49),(R (R Z4766 u62 62) u126 126),(R (R Z7433 u16 16) u80 80)⟩,⟨(R u93 Z1488 93),Z2946,(R Z5150 u36 36),(R u93 Z1488 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u29 Z1567 29),(R u124 (R Z3099 u108 108) 124),Z5424⟩,⟨(R u103 Z336 103),(R u103 (R u102 Z2058 102) 103),Z3633,Z5938⟩,⟨Z724,(R u45 Z2386 45),(R Z4206 u91 91),Z6484⟩,⟨Z1195,(R u124 (R u84 Z2674 84) 124),(R (R (R Z4919 u62 62) u76 76) u126 126),Z1195⟩⟩,⟨⟨(R u1 Z101 1),(R u113 (R u65 Z1705 65) 113),Z3325,(R Z5536 u96 96)⟩,⟨Z380,(R u109 Z2121 109),Z3762,Z6080⟩,⟨(R Z906 u20 20),(R u49 Z2490 49),(R (R (R Z4506 u62 62) u91 91) u126 126),Z6620⟩,⟨(R Z1224 u20 20),(R u63 Z2805 63),(R (R Z5005 u76 76) u96 96),(R Z1224 u20 20)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R u103 Z1796 103),Z3467,(R (R (R Z5636 u62 62) u90 90) u126 126)⟩,⟨(R (R Z508 u76 76) u90 90),Z2235,Z3854,Z6260⟩,⟨(R u84 Z1038 84),(R u49 Z2531 49),(R (R Z4702 u62 62) u126 126),(R (R Z7200 u16 16) u80 80)⟩,⟨(R Z1328 u28 28),Z2868,(R Z5104 u96 96),(R Z1328 u28 28)⟩⟩,⟨⟨(R u102 Z288 102),(R u102 (R Z1973 u101 101) 102),Z3547,(R Z5739 u96 96)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2317 109),(R Z4006 u96 96),Z6380⟩,⟨Z1137,(R u113 Z2612 113),(R (R Z4811 u62 62) u126 126),(R (R Z7467 u16 16) u80 80)⟩,⟨(R u93 Z1497 93),(R u124 Z2975 124),(R (R Z5181 u62 62) u126 126),(R u93 Z1497 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u29 Z1505 29),(R u63 Z3018 63),(R (R Z5233 u62 62) u126 126)⟩,⟨Z294,(R u103 Z2013 103),Z3589,(R (R (R Z5772 u36 36) u62 62) u126 126)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u45 Z2330 45),(R (R Z4070 u76 76) u90 90),Z6404⟩,⟨Z1145,Z2626,(R (R (R Z4857 u62 62) u96 96) u126 126),(R (R Z7487 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1628 u28 28),(R u63 (R Z3235 u61 61) 63),(R (R (R Z5462 u62 62) u96 96) u126 126)⟩,⟨Z347,(R u103 Z2064 103),Z3647,Z5996⟩,⟨(R Z773 u80 80),(R u109 Z2412 109),(R Z4318 u90 90),Z6556⟩,⟨Z1200,(R Z2757 u38 38),(R (R Z4955 u76 76) u96 96),Z1200⟩⟩,⟨⟨(R u65 Z118 65),(R u102 Z1750 102),Z3357,(R (R Z5570 u62 62) u126 126)⟩,⟨(R u65 Z441 65),Z2170,Z3793,Z6132⟩,⟨(R Z960 u20 20),(R u113 Z2510 113),(R (R (R Z4547 u62 62) u96 96) u126 126),Z6680⟩,⟨Z1237,(R Z2835 u127 127),(R (R (R (R Z5019 u36 36) u62 62) u76 76) u126 126),Z1237⟩⟩,⟨⟨Z247,(R u103 Z1809 103),Z3495,(R (R Z5656 u91 91) u96 96)⟩,⟨Z518,(R Z2240 u108 108),Z3880,(R (R Z6304 u16 16) u80 80)⟩,⟨(R u93 Z1076 93),(R u113 Z2557 113),(R Z4733 u76 76),(R (R Z7410 u16 16) u80 80)⟩,⟨(R Z1383 u28 28),Z2888,(R Z5122 u90 90),(R Z1383 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 Z1554 29),(R u124 (R u92 Z3082 92) 124),(R (R (R Z5275 u36 36) u62 62) u126 126)⟩,⟨(R Z323 u39 39),(R u103 (R Z2026 u101 101) 103),Z3613,Z5839⟩,⟨(R Z695 u16 16),(R u109 Z2359 109),(R (R (R Z4115 u62 62) u76 76) u126 126),Z6436⟩,⟨Z1154,(R (R Z2651 u20 20) u36 36),(R (R Z4892 u62 62) u126 126),Z7666⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1632 u16 16) u28 28),(R u63 Z3273 63),Z5490⟩,⟨Z360,(R u102 Z2069 102),Z3690,Z6016⟩,⟨(R u49 (R u1 Z846 1) 49),Z2435,(R Z4374 u91 91),Z6580⟩,⟨Z1209,Z2773,(R (R Z4969 u36 36) u76 76),Z1209⟩⟩,⟨⟨(R u65 Z128 65),(R u102 Z1756 102),Z3451,(R (R Z5582 u62 62) u126 126)⟩,⟨Z471,(R Z2184 u108 108),Z3813,Z6156⟩,⟨(R u92 (R u84 Z1020 84) 92),(R u113 Z2519 113),(R (R (R Z4584 u36 36) u62 62) u126 126),(R (R Z6902 u16 16) u80 80)⟩,⟨(R u84 Z1246 84),Z2852,(R (R (R Z5045 u62 62) u76 76) u126 126),(R u84 Z1246 84)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z1894 u38 38) u39 39),Z3506,(R (R (R Z5700 u62 62) u91 91) u126 126)⟩,⟨Z551,(R u44 Z2255 44),Z3885,(R (R Z6336 u16 16) u80 80)⟩,⟨Z1095,(R u49 Z2577 49),(R Z4755 u90 90),(R (R Z7430 u16 16) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R u49 Z2895 49),(R Z5142 u96 96),(R (R u29 Z1483 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u29 Z1564 29),(R u124 (R u92 Z3091 92) 124),(R (R Z5305 u62 62) u126 126)⟩,⟨(R u103 Z333 103),Z2050,Z3617,(R (R Z5855 u62 62) u126 126)⟩,⟨(R Z720 u80 80),Z2382,Z4162,Z6464⟩,⟨Z1172,Z2660,(R (R Z4910 u76 76) u96 96),Z1172⟩⟩,⟨⟨(R u1 Z91 1),(R u49 (R u1 Z1679 1) 49),(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R Z5521 u91 91) u96 96)⟩,⟨Z369,(R u109 Z2110 109),Z3756,Z6052⟩,⟨Z883,(R (R Z2483 u80 80) u108 108),(R (R (R Z4462 u62 62) u90 90) u126 126),Z6608⟩,⟨Z1216,Z2787,(R (R (R Z4991 u76 76) u91 91) u96 96),Z1216⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z1787 u36 36) u39 39),Z3462,(R (R Z5611 u36 36) u90 90)⟩,⟨Z492,(R u44 Z2197 44),Z3830,Z6220⟩,⟨(R u92 (R u84 Z1030 84) 92),(R u49 Z2525 49),(R (R Z4686 u62 62) u126 126),(R (R Z7190 u16 16) u80 80)⟩,⟨(R u29 Z1261 29),Z2859,(R Z5062 u96 96),(R u29 Z1261 29)⟩⟩,⟨⟨Z284,(R u102 Z1969 102),Z3540,(R Z5732 u96 96)⟩,⟨(R u44 Z569 44),(R (R u45 Z2312 45) u61 61),Z3990,Z6352⟩,⟨Z1111,(R u49 Z2588 49),(R (R Z4782 u62 62) u126 126),(R (R Z7452 u16 16) u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z2967 u60 60) u62 62),(R (R (R Z5155 u36 36) u62 62) u126 126),(R u93 Z1489 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 (R u29 Z1568 29) 63),(R u109 (R u93 Z3150 93) 109),Z5427⟩,⟨(R u103 Z341 103),(R u103 (R u102 Z2059 102) 103),Z3639,Z5946⟩,⟨(R Z747 u16 16),(R u63 (R u45 Z2394 45) 63),(R (R Z4246 u62 62) u126 126),Z6488⟩,⟨Z1196,(R u49 Z2682 49),(R (R Z4927 u36 36) u76 76),Z1196⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1734 u36 36) u38 38),Z3335,(R Z5538 u96 96)⟩,⟨Z392,(R u109 Z2122 109),Z3763,Z6084⟩,⟨(R Z907 u20 20),(R u49 Z2492 49),(R (R Z4515 u36 36) u96 96),Z6624⟩,⟨(R u84 Z1228 84),(R u103 Z2816 103),(R (R Z5006 u76 76) u96 96),(R u84 Z1228 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u103 Z1797 103),Z3488,(R (R (R Z5641 u62 62) u90 90) u126 126)⟩,⟨(R (R Z509 u76 76) u90 90),(R Z2236 u108 108),Z3861,Z6280⟩,⟨Z1042,(R u49 Z2532 49),(R (R Z4703 u62 62) u126 126),(R (R Z7201 u16 16) u80 80)⟩,⟨(R Z1329 u28 28),Z2871,Z5108,(R Z1329 u28 28)⟩⟩,⟨⟨(R u102 Z289 102),(R u102 (R Z1974 u101 101) 102),Z3564,(R (R (R Z5741 u62 62) u96 96) u126 126)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2318 109),Z4034,Z6384⟩,⟨Z1140,(R u113 Z2613 113),(R Z4815 u96 96),(R (R Z7478 u16 16) u80 80)⟩,⟨(R u93 Z1498 93),(R u124 Z2986 124),Z5183,(R u93 Z1498 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u29 Z1506 29),(R u124 Z3028 124),(R Z5263 u96 96)⟩,⟨Z300,(R u103 Z2022 103),Z3591,(R (R (R Z5777 u36 36) u62 62) u126 126)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u45 Z2333 45),(R (R Z4079 u76 76) u96 96),Z6416⟩,⟨Z1146,Z2628,(R Z4864 u36 36),Z7511⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1629 u16 16) u28 28),(R u63 (R Z3237 u61 61) 63),(R Z5466 u36 36)⟩,⟨Z353,(R u103 Z2065 103),Z3649,Z6000⟩,⟨(R Z774 u80 80),(R u109 (R u103 Z2419 103) 109),(R Z4326 u96 96),Z6560⟩,⟨Z1201,(R u102 Z2763 102),(R (R (R Z4964 u62 62) u76 76) u126 126),Z1201⟩⟩,⟨⟨(R u65 Z125 65),(R u102 Z1751 102),Z3359,(R (R Z5575 u62 62) u126 126)⟩,⟨(R u65 Z447 65),Z2179,Z3794,Z6136⟩,⟨(R u84 Z968 84),(R u113 Z2513 113),(R (R (R Z4548 u62 62) u96 96) u126 126),Z6692⟩,⟨(R u84 Z1239 84),Z2840,(R Z5038 u76 76),(R u84 Z1239 84)⟩⟩,⟨⟨Z255,(R Z1865 u108 108),Z3498,(R (R (R (R Z5661 u62 62) u91 91) u96 96) u126 126)⟩,⟨Z519,(R u44 Z2243 44),Z3881,(R (R Z6312 u16 16) u80 80)⟩,⟨(R u93 Z1077 93),(R u113 Z2558 113),(R (R Z4738 u76 76) u90 90),(R (R Z7411 u16 16) u80 80)⟩,⟨(R u29 Z1468 29),Z2889,(R (R (R Z5125 u62 62) u90 90) u126 126),(R u29 Z1468 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u29 Z1555 29),(R u124 Z3083 124),(R (R Z5296 u62 62) u126 126)⟩,⟨Z329,(R u103 (R Z2027 u101 101) 103),Z3614,(R (R Z5841 u62 62) u126 126)⟩,⟨Z696,(R u109 (R u102 Z2360 102) 109),(R (R (R Z4116 u62 62) u76 76) u126 126),Z6444⟩,⟨Z1155,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z4896 u62 62) u126 126),Z7677⟩⟩,⟨⟨(R u65 Z71 65),(R u49 (R u1 Z1669 1) 49),(R u63 Z3274 63),(R (R Z5497 u62 62) u126 126)⟩,⟨Z363,(R u102 Z2070 102),Z3691,Z6024⟩,⟨(R u113 (R u65 Z866 65) 113),(R u44 Z2452 44),(R Z4378 u96 96),Z6584⟩,⟨Z1210,(R u102 Z2776 102),(R (R (R Z4977 u62 62) u76 76) u126 126),Z1210⟩⟩,⟨⟨(R u65 Z129 65),(R u102 Z1757 102),Z3452,(R (R Z5603 u90 90) u96 96)⟩,⟨Z472,(R Z2185 u108 108),Z3823,Z6160⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u113 Z2521 113),(R (R Z4666 u62 62) u126 126),(R (R Z6945 u16 16) u80 80)⟩,⟨(R Z1251 u96 96),Z2853,(R Z5047 u76 76),(R Z1251 u96 96)⟩⟩,⟨⟨Z281,(R u102 Z1962 102),Z3528,(R (R (R Z5703 u62 62) u91 91) u126 126)⟩,⟨Z556,(R (R u44 (R Z2266 u36 36) 44) u60 60),Z3886,(R (R Z6344 u16 16) u80 80)⟩,⟨Z1096,(R u49 Z2578 49),(R Z4757 u96 96),(R (R Z7431 u16 16) u80 80)⟩,⟨(R u93 Z1484 93),(R u113 Z2927 113),(R Z5143 u96 96),(R u93 Z1484 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u29 Z1565 29),(R u124 (R u92 Z3093 92) 124),(R (R Z5308 u62 62) u126 126)⟩,⟨Z334,(R (R (R Z2053 u36 36) u38 38) u39 39),Z3618,(R (R Z5858 u62 62) u126 126)⟩,⟨(R Z721 u80 80),(R u45 Z2383 45),(R (R Z4182 u62 62) u126 126),Z6472⟩,⟨Z1181,(R u124 Z2671 124),(R (R Z4911 u36 36) u76 76),Z1181⟩⟩,⟨⟨(R u1 Z92 1),(R u113 (R u65 Z1695 65) 113),Z3318,(R Z5527 u91 91)⟩,⟨Z372,(R u109 Z2115 109),Z3758,Z6068⟩,⟨Z900,(R (R Z2486 u80 80) u108 108),(R (R (R Z4464 u62 62) u90 90) u126 126),Z6612⟩,⟨Z1217,(R u63 Z2796 63),(R (R (R (R Z5000 u62 62) u76 76) u91 91) u126 126),Z1217⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z1788 u36 36) u39 39),Z3463,(R (R (R (R Z5615 u36 36) u62 62) u90 90) u126 126)⟩,⟨Z503,(R u44 Z2199 44),Z3843,Z6232⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u49 Z2526 49),(R (R Z4687 u62 62) u126 126),(R (R Z7196 u16 16) u80 80)⟩,⟨Z1315,Z2862,Z5068,Z1315⟩⟩,⟨⟨(R u102 Z286 102),(R u102 (R Z1971 u101 101) 102),Z3545,(R Z5734 u96 96)⟩,⟨(R u44 Z574 44),(R u109 Z2313 109),Z3994,Z6356⟩,⟨Z1116,(R u49 Z2589 49),(R Z4803 u36 36),(R (R Z7453 u16 16) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z2969 u60 60) u62 62),Z5174,(R u93 Z1490 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 (R u29 Z1569 29) 63),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5441 u62 62) u90 90) u126 126)⟩,⟨(R u103 Z342 103),(R u103 (R u102 Z2060 102) 103),Z3642,Z5956⟩,⟨(R Z748 u16 16),(R u45 Z2395 45),(R (R Z4247 u62 62) u126 126),Z6492⟩,⟨Z1197,(R u113 Z2708 113),(R (R (R Z4935 u62 62) u76 76) u126 126),Z1197⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1735 u36 36) u38 38),Z3339,(R (R (R Z5540 u62 62) u96 96) u126 126)⟩,⟨(R Z403 u80 80),Z2136,Z3764,Z6088⟩,⟨Z928,(R u49 Z2495 49),(R Z4531 u96 96),Z6656⟩,⟨Z1231,(R u103 Z2819 103),(R (R (R (R Z5010 u62 62) u76 76) u96 96) u126 126),Z1231⟩⟩,⟨⟨(R Z189 u76 76),Z1799,Z3489,(R Z5643 u90 90)⟩,⟨(R (R Z511 u76 76) u90 90),(R Z2237 u108 108),Z3866,(R (R Z6296 u16 16) u80 80)⟩,⟨(R u29 Z1044 29),(R u113 Z2553 113),(R (R Z4704 u62 62) u126 126),Z7237⟩,⟨(R Z1330 u28 28),Z2875,Z5109,(R Z1330 u28 28)⟩⟩,⟨⟨(R u102 Z291 102),(R u103 Z2008 103),Z3566,(R (R (R Z5745 u62 62) u96 96) u126 126)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u109 Z2320 109),(R (R Z4042 u62 62) u126 126),Z6388⟩,⟨Z1142,(R u113 Z2614 113),(R (R Z4824 u62 62) u126 126),(R (R Z7481 u16 16) u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z2997 u90 90) u126 126),(R (R Z5185 u62 62) u126 126),(R u29 Z1501 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12615 ok12615)
