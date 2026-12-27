import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 7379517376979811090472) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 7305793433487435923464) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 1098987168514900038) (lf 15638012073) (lf 15638012073))) (node (node (lf 22541129293831) (lf 878300894926897196) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664227982) (lf 7084369475098456277038) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050588742) (lf 9530179598) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16443416757)) (node (node (lf 95667176464518) (lf 1144014369366499382) (lf 95667176464518) (lf 95667176464518)) (node (lf 35737953542185) (lf 9371864823832450269238) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426781003799) (lf 8560181045397803286550) (lf 65426781003799) (lf 65426781003799)) (lf 3195139)) (node (node (lf 156136825651220) (lf 8264898028930557345808) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114325175) (lf 828753601303609382) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 114362363281476) (lf 15101321425) (lf 15101321425)) (lf 3473723))) (node (node (node (lf 1335435) (lf 774698305241579536) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 6715398563727063498796) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 1152999579327774732) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 140753058463832) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490069641) (lf 1008900880973979692) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864357) (lf 9371846805035894243374) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 1071934784022446094) (lf 123709085556937) (lf 123709085556937)) (lf 1144050111280365782)) (node (node (lf 114908697043081) (lf 1008911876090257472) (lf 114908697043081) (lf 114908697043081)) (node (lf 499763) (lf 9371900858127027437632) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 108862657576996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293449)) (node (node (lf 352291) (lf 7527055287578597376016) (lf 352291) (lf 352291)) (node (lf 614467) (lf 2097307) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 15838576728) (lf 1892547) (lf 1892547)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 918841536031588368) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 7822239236948668891180) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 135249326424076) (lf 59928551710789) (lf 59928551710789)) (lf 17114718383)) (node (node (lf 5167521805) (lf 1008901980485435427) (lf 5167521805) (lf 5167521805)) (node (lf 9002857885867424759956) (lf 9371765743541136310324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 7305739396888977145876) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088)) (node (node (lf 10182981059645083369476) (lf 954875276826345539) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 9371954907919625748556) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1153049058962374692) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 7896026197850478526480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 140750777180230) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 9002902921859335503928) (lf 15906709733) (lf 15906709733)) (lf 3375445))) (node (node (node (lf 1543626759) (lf 819747502097350696) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 140746884317196) (lf 121509793800333) (lf 121509793800333)) (lf 140753462165712)) (node (node (lf 1140973579) (lf 1008913530995081268) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669479) (lf 8265096207105371308084) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 91269531746326) (lf 134705007206597) (lf 134705007206597)) (lf 1153061708850118878)) (node (node (lf 14429905047) (lf 1144030864524427348) (lf 14429905047) (lf 14429905047)) (node (lf 1548461) (lf 747682759824424974) (lf 1548461) (lf 1548461)) (node (lf 761933) (lf 9002902911963730853926) (lf 761933) (lf 761933)) (lf 3457321)) (node (node (lf 100617059360903) (lf 9371864802941729341456) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 738665111585325064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 891820484265033796) (lf 15638257863) (lf 15638257863)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 10920940896786378440712) (lf 7822284270745919422504) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333810761) (lf 1153029265873731592) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 1153049061244076102) (lf 16040943819) (lf 16040943819))) (node (node (lf 79791760605864921497911300) (lf 864785697394393132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557187603) (lf 8264961095818015064110) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 7231952417295469838350) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 44531361898509) (lf 900827140743299136) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288719541) (lf 9371954895824997842998) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419557713788950) (lf 1044917583902081046) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3318163)) (node (node (lf 19193315342) (lf 6715389541134645952528) (lf 19193315342) (lf 19193315342)) (node (lf 1441187619047702584) (lf 91267720216614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 114362497499206) (lf 17248821457) (lf 17248821457)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 810737552788455440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 8264925065921484406828) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 7305586270103599759372) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906676941)) (node (node (lf 1138699) (lf 1144008871808360492) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 9371864819434403758126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 7305586274501646270484) (lf 14027432081) (lf 14027432081)) (lf 1144050110474928310)) (node (node (lf 1543675923) (lf 1144019866924638272) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 7822338331533634011208) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 129753378816036) (lf 5973401685) (lf 5973401685)) (lf 3457297)) (node (node (lf 1400995) (lf 9371729694952907980816) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 101165472350264) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 2097240) (lf 1925283) (lf 1925283)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 963849490866397200) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 7527136367765052981292) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 8707691942095406694412) (lf 59928551661581) (lf 59928551661581)) (lf 16040960209)) (node (node (lf 5167751181) (lf 1144021519413788718) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 7896071253637961613364) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 891794095985967124) (lf 46734814781461) (lf 46734814781461)) (lf 17248985277)) (node (node (lf 14295408773) (lf 1008918473160097827) (lf 14295408773) (lf 14295408773)) (node (lf 1548349) (lf 9371954913417183887446) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 127554489745446) (lf 1827019) (lf 1827019)) (lf 3490079)) (node (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 127553751547992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 8707800052675719594040) (lf 16443613413) (lf 16443613413)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 900827139132686376) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 9371900847131911159852) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 666610816082149390) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662515)) (node (node (lf 3154255887) (lf 864791188510081078) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 9371954894725486215220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 107762206408726) (lf 990909030104334484) (lf 990909030104334484)) (lf 1148553160883421374)) (node (node (lf 10134659209) (lf 1008923977362178134) (lf 10134659209) (lf 10134659209)) (node (lf 532543) (lf 10403086356) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 9003056034351061729318) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 8486322024707362447522) (lf 8265105194513416765456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 747672310840082440) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8560226106682844512324) (lf 16040911015) (lf 16040911015)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 9371846801737359360040) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 1153030365385375752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 59930162339885) (lf 1107999865461997648) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9731907719) (lf 918841537910636588) (lf 9731907719) (lf 9731907719)) (node (lf 16308936883) (lf 7822284274044454305838) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 7674737325460087685134) (lf 6510223433) (lf 6510223433)) (lf 69826975031351)) (node (node (lf 10035389073414974177288) (lf 954868685058244672) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953526455) (lf 8265042170506912530496) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 9003056025554968707094) (lf 135804116164759) (lf 135804116164759)) (lf 3449251)) (node (node (lf 1581201) (lf 7822194185559232315408) (lf 1581201) (lf 1581201)) (node (lf 175926223011896) (lf 13288824902) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 135253218738246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 864770297789153296) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 7379508371979579588652) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 738667310608580620) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1957999)) (node (node (lf 11476787339) (lf 819750793317302307) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 8265105211006091182126) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 8560027921910960783380) (lf 15101206673) (lf 15101206673)) (lf 7986815065)) (node (node (lf 14161436819) (lf 954873085252239432) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751533025017898) (lf 8265096218100487585864) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 5973385289) (lf 17181212708) (lf 5973385289) (lf 5973385289)) (lf 3277079)) (node (node (lf 88255274378863047984037892) (lf 7527082309176361648144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 107760394633284) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 17181884534) (lf 7852597349) (lf 7852597349)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 1008913528579162128) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 9371810775139363586092) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 891789697939456012) (lf 114912724082885) (lf 114912724082885)) (lf 17248919785)) (node (node (lf 112709673787525) (lf 864790088998453300) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 7822320306140008218676) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1098959680724205588) (lf 64327135043605) (lf 64327135043605)) (lf 140753864720572)) (node (node (lf 3691175955) (lf 1144026463994478659) (lf 3691175955) (lf 3691175955)) (node (lf 4094074925) (lf 140746616168456) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 7231952430489609371686) (lf 1663131) (lf 1663131)) (lf 3260709)) (node (node (lf 88859811120682653817520134) (lf 7527172381168909221904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839069255) (lf 76974940848136) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 1098979471933505592) (lf 16443547813) (lf 16443547813)) (lf 3539287))) (node (node (node (lf 10134610055) (lf 1008898681950724136) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 6715425586424339398702) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747531) (lf 91268994875406) (lf 7449747531) (lf 7449747531)) (lf 1108019665060905138)) (node (node (lf 122887) (lf 963870386754863158) (lf 122887) (lf 122887)) (node (lf 9076653868811560468630) (lf 7896071254737473241142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 127553416003606) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249067233)) (node (node (lf 1515669) (lf 1144037463741677664) (lf 1515669) (lf 1515669)) (node (lf 8523341879) (lf 828747553654112278) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 114361557975096) (lf 17114603743) (lf 17114603743)) (lf 3391797)) (node (node (lf 1384489) (lf 7379472340983537303592) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 108860778528776) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 1153049061109858372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 123156241842243) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 8265105207707556298792) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 1044909887320686600) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 9076843033735778336848) (lf 15906726061) (lf 15906726061))) (node (node (lf 92918464454789) (lf 963864889196724268) (lf 92918464454789) (lf 92918464454789)) (node (lf 8929043885775664726162) (lf 7527172397661583638574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 936826793724870670) (lf 44535388905489) (lf 44535388905489)) (lf 140204310323415)) (node (node (lf 9731956877) (lf 963875879145463872) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 8265060184905422045248) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951430) (lf 8560036937906308562980) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707)) (node (node (lf 15033958544) (lf 6641611572038928285712) (lf 15033958544) (lf 15033958544)) (node (lf 12953559225) (lf 15838961772) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 129756331606096) (lf 1876163) (lf 1876163)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 900827137522073616) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 114358605185036) (lf 13758980235) (lf 13758980235)) (lf 17114718443)) (node (node (lf 1140957195) (lf 864786796906020910) (lf 1140957195) (lf 1140957195)) (node (lf 134702859460757) (lf 7379517383576880857140) (lf 134702859460757) (lf 134702859460757)) (node (lf 102158438002440724053245970) (lf 8560036929110215540756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7852597305)) (node (node (lf 5704425491) (lf 1008916274136809539) (lf 5704425491) (lf 5704425491)) (node (lf 1548443) (lf 7896161338824648720460) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 9076626836764408348708) (lf 1007709) (lf 1007709)) (lf 3440925)) (node (node (lf 125905692598437) (lf 9371756716550672252944) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 936857584546742342) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9076680890955053170744) (lf 7315693605) (lf 7315693605)) (lf 3211601))) (node (node (node (lf 1006706695) (lf 774711505823563816) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 8265042159511796252716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 8560226075896518934540) (lf 130306155323589) (lf 130306155323589)) (lf 1153052362330144976)) (node (node (lf 918828891648401546) (lf 963869282075697204) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 7896125296833490157620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 90170020102166) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1720444884832141374)) (node (node (lf 12282159251) (lf 963886881576763476) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 891797947766325260) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9002839861568947552294) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 127005338443943) (lf 9371846788543219826704) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007083520135) (lf 78074452492296) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 9076843020541638803512) (lf 7449927719) (lf 7449927719)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 1144021519011135528) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 7822230230848925761582) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449698375) (lf 101164599672846) (lf 7449698375) (lf 7449698375)) (lf 16443662517)) (node (node (lf 783705509597364358) (lf 1008906383028650038) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655861) (lf 9371846809433940754486) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 828744800714293270) (lf 65426915254343) (lf 65426915254343)) (lf 2105537)) (node (node (lf 1269907) (lf 7379454313390888255504) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 11007123492) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 134152767569976) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359031)) (node (node (lf 31338833174537) (lf 6715425583125804515368) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 129751499767816) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 9076734941847163109446) (lf 15638257865) (lf 15638257865)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 7822239234749645635624) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 7674728314962298044424) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 140750776631366) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 40133315338247) (lf 819749701120606252) (lf 40133315338247) (lf 40133315338247)) (node (lf 8781505959233624260750) (lf 7527091332868290822190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504246260973486094) (lf 127552879132686) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 1103514964915290292)) (node (node (lf 95667109314694) (lf 1144021519950659638) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 8265096208204882935862) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 9002902903167637831702) (lf 65426780905495) (lf 65426780905495)) (lf 3219847)) (node (node (lf 156136825651212) (lf 9371702673355143708688) (lf 156136825651212) (lf 156136825651212)) (node (lf 17114325167) (lf 882796796832153638) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 13154058308) (lf 17248821471) (lf 17248821471)) (lf 3506491))) (node (node (node (lf 1597579) (lf 878296495001272336) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468488) (lf 7084333445201925619756) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 6051198665889813790732) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941709) (lf 1108019656671527000) (lf 1941709) (lf 1941709))) (node (node (lf 110512261177481) (lf 1008913530458210348) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864341) (lf 7822338317239982850094) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 140747018534926) (lf 14027432137) (lf 14027432137)) (lf 1144050111280365750)) (node (node (lf 14026940557) (lf 1008913531800387648) (lf 14026940557) (lf 14026940557)) (node (lf 499755) (lf 8265105220901695832128) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 114360215797796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 417827) (lf 7822203192758487072784) (lf 417827) (lf 417827)) (node (lf 680003) (lf 882806692436803640) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 15972810840) (lf 1892515) (lf 1892515)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 954852740864573456) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 8264961094718503436332) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 17181016076) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712696983726)) (node (node (lf 42334217707533) (lf 1008901980485607470) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 7379562419573154644020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 828743701202665492) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312)) (node (node (lf 12147925139) (lf 963882481382768716) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 8265105231896812109908) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 8412526040113757855906) (lf 8264961079325340647440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 140750776918086) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1153030368606601272) (lf 16443580645) (lf 16443580645)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 864783498371137576) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 9371864818334892130348) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 1153049057351761932) (lf 130305886822541) (lf 130305886822541)) (lf 140753327947984)) (node (node (lf 1140973575) (lf 1144013272338382900) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418983) (lf 9371900851529957670964) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 7305658333195195957270) (lf 121510330671253) (lf 121510330671253)) (lf 1153061708850118846)) (node (node (lf 118209782145171) (lf 1144030862041055299) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 10403037198) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1153030367398641702) (lf 15101305045) (lf 15101305045)) (lf 3375405)) (node (node (lf 127005875364007) (lf 7896161305839299887120) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1153011673687425032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 8560181070686570725444) (lf 15638257831) (lf 15638257831)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 8265006128515753967656) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 7674737322161552801800) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458493610) (lf 1044949469739286608) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9740205152082650513412) (lf 878307491996762156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92487031301390908245950482) (lf 9371765740242601426990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448841) (lf 828740402667782158) (lf 5436448841) (lf 5436448841)) (lf 8523800663)) (node (node (lf 44531361898505) (lf 918839888039215168) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107974313) (lf 7527172407557188288576) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104419007622332438) (lf 1098960780235833366) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326211)) (node (node (lf 19193643030) (lf 7084324422609508073488) (lf 19193643030) (lf 19193643030)) (node (lf 1441187619047702584) (lf 12349300792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 13288276038) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193))) (node (node (node (lf 1089541) (lf 810727102260609040) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 9371729710346070769708) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 7674521151578461880332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676909)) (node (node (lf 1006739467) (lf 1144021519279570988) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 7896161322331974303790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 675621313871790100) (lf 15101206729) (lf 15101206729)) (lf 7986913385)) (node (node (lf 3422740499) (lf 1144021520621748288) (lf 3422740499) (lf 3422740499)) (node (lf 1007679) (lf 7896125307828606435400) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 130852890460196) (lf 6510288983) (lf 6510288983)) (lf 3195157)) (node (node (lf 1466531) (lf 6715425569931664982032) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 891820488761327684) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 134155988795496) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 963877532305375248) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 7822284272944942678060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 9076626823570268815372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248936169)) (node (node (lf 95117487743115) (lf 819754099167117364) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796951) (lf 8265006135112823734324) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610181) (lf 8560181044298291658772) (lf 64327403610181) (lf 64327403610181)) (lf 17248919741)) (node (node (lf 14295670933) (lf 1008918477656555596) (lf 14295670933) (lf 14295670933)) (node (lf 4362575925) (lf 1269883) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 134151559610406) (lf 1826971) (lf 1826971)) (lf 3522847)) (node (node (lf 1368103) (lf 7822284257551779889168) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 17181139032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 9002947957855609290808) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 918841537642201128) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 8265105209906579554348) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 8559955861018387841038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880275)) (node (node (lf 3154239499) (lf 954863187500105782) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 108861718052886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105599)) (node (node (lf 1237129) (lf 1144031961552699459) (lf 1237129) (lf 1237129)) (node (lf 8523358271) (lf 828747553519894548) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 1153049059096592422) (lf 1810645) (lf 1810645)) (lf 3506479)) (node (node (lf 8486285992611741450374) (lf 9371909838938003128336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 1153012773199069192) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1153035866970128452) (lf 16577781959) (lf 16577781959)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 8265060171711282511912) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 936823495189987336) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 140751447720016) (lf 1941739) (lf 1941739))) (node (node (lf 11342520455) (lf 954857689941966892) (lf 11342520455) (lf 11342520455)) (node (lf 12282388627) (lf 7896071250339426730030) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 891790797451083790) (lf 5436416017) (lf 5436416017)) (lf 140204310421719)) (node (node (lf 1225023080250851340) (lf 954868679756505152) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12416639145) (lf 9371846814931498893376) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 91270471270436) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 1843345) (lf 7895981161854204739600) (lf 1843345) (lf 1843345)) (node (lf 12953575609) (lf 13959913552) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 17181491270) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 91268860657676) (lf 1663051) (lf 1663051)) (lf 8523735147)) (node (node (lf 13624270987) (lf 819750800632234030) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 9371909855430677545006) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 91269397528596) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986815033)) (node (node (lf 7748434236364146507923) (lf 963880282359513160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 9371900862525073948744) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 7231952429390097743908) (lf 6510288969) (lf 6510288969)) (lf 3293463)) (node (node (lf 88255274414891845003001860) (lf 7822230214356251344912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 1044942876092203076) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 7305793459875714990136) (lf 7047258181) (lf 7047258181)) (lf 3408207))) (node (node (node (lf 13221798021) (lf 1144003925214478352) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 7527172396562072010796) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 8560181039900245147660) (lf 130305886871749) (lf 130305886871749)) (lf 15906709713)) (node (node (lf 112711552868493) (lf 918833285130903604) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 7896107282434980642868) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 140747421188116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140753327849660)) (node (node (lf 3691175943) (lf 1144026468625399884) (lf 3691175943) (lf 3691175943)) (node (lf 499765) (lf 738675560435449868) (lf 499765) (lf 499765)) (node (lf 999920077649821850) (lf 7305739406784581795878) (lf 999920077649821850) (lf 999920077649821850)) (lf 3309861)) (node (node (lf 88859811120685952352403462) (lf 7822320286348798918672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 7305541231908302716936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1107986671322464312) (lf 15369543845) (lf 15369543845)) (lf 3211609))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 7084360467899201519662) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449747527) (lf 747675609374965774) (lf 7449747527) (lf 7449747527)) (lf 2007157)) (node (node (lf 385039) (lf 963870381587324982) (lf 385039) (lf 385039)) (node (lf 1515577) (lf 8265006136212335362102) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 135249997512726) (lf 1761367) (lf 1761367)) (lf 17249067201)) (node (node (lf 12416360585) (lf 6641584550441164013584) (lf 12416360585) (lf 12416360585)) (node (lf 516143) (lf 85222218203158) (lf 516143) (lf 516143)) (node (lf 17114587351) (lf 12348751928) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 31338833174565) (lf 7527046293573482151976) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 114358336749576) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 936857580050448454) (lf 1908841) (lf 1908841)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 756694357259911184) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 9371909852132142661672) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 140746615881736) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 1071984262045827160) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342520453) (lf 963877534184423468) (lf 11342520453) (lf 11342520453)) (node (lf 1482805) (lf 7822320302841473335342) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 8560226076996030562318) (lf 53331750395921) (lf 53331750395921)) (lf 140204310323383)) (node (node (lf 9731956873) (lf 963877535526600768) (lf 9731956873) (lf 9731956873)) (node (lf 12953526441) (lf 9371864829330008408128) (lf 12953526441) (lf 12953526441)) (node (lf 999917328870719638) (lf 9002758795676143108132) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761)) (node (node (lf 1335331) (lf 6715398548333900709904) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 15973179502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 135253889826896) (lf 1876131) (lf 1876131)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 918813493921341456) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 9371756731943835041836) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 9395961868) (lf 15772246155) (lf 15772246155)) (lf 16040943791)) (node (node (lf 3020005387) (lf 864786790463569966) (lf 3020005387) (lf 3020005387)) (node (lf 134702322458773) (lf 7822239241346715402292) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 101165002326036) (lf 14430150867) (lf 14430150867)) (lf 7852466233)) (node (node (lf 3556941829) (lf 1008916280780783688) (lf 3556941829) (lf 3556941829)) (node (lf 1564851) (lf 8265096220299510841420) (lf 1564851) (lf 1564851)) (node (lf 1007699) (lf 8560181053094384680996) (lf 1007699) (lf 1007699)) (lf 3473693)) (node (node (lf 99517145063557) (lf 7084369458605781860368) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 108862053744710) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1153029269094957112) (lf 7852564549) (lf 7852564549)) (lf 3277139))) (node (node (node (lf 1543577607) (lf 878296496611885096) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 9371846803936382615596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 1153035863212032012) (lf 114912724033677) (lf 114912724033677)) (lf 140753462198504)) (node (node (lf 918828891447050372) (lf 1008905279020367907) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 8265060178308352278580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 7305649325995941199894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1720444884832075838)) (node (node (lf 14429642899) (lf 1008922875703066708) (lf 14429642899) (lf 14429642899)) (node (lf 1581245) (lf 85221547114508) (lf 1581245) (lf 1581245)) (node (lf 794717) (lf 1153029267886997542) (lf 794717) (lf 794717)) (lf 3309863)) (node (node (lf 100616656707719) (lf 7822338300747308433424) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023044231) (lf 6124994647185017716744) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1153049060304551992) (lf 6912794663) (lf 6912794663)) (lf 3473755))) (node (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 7896017207143898185774) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5033746447) (lf 107761669537806) (lf 5033746447) (lf 5033746447)) (lf 134706483601589)) (node (node (lf 79174434898054) (lf 1008906378532118582) (lf 79174434898054) (lf 79174434898054)) (node (lf 35737953558569) (lf 7822338321638029361206) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 1153029266813255702) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441)) (node (node (lf 1269899) (lf 7527028265980833103888) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 828752499644497956) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802136) (lf 135252279214136) (lf 193520556802136) (lf 193520556802136)) (lf 3424567)) (node (node (lf 57728185999399) (lf 7084360464600666636328) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 134149546344456) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 1153035867104346182) (lf 15638257833) (lf 15638257833)) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 8264961092519480180776) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 882780299661443080) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 8781695123058330501190) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740061023700435124228) (lf 878301994438541356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 7822239238048180518958) (lf 1466419) (lf 1466419)) (node (lf 1504262754050588686) (lf 129751902421006) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 2023543)) (node (node (lf 1187857) (lf 900825489529700416) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 9371900852629469298742) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419557713788998) (lf 936831191771381782) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3260675)) (node (node (lf 1279072875734794252) (lf 6420241635954756255760) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1581121) (lf 891803996086911014) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 127556503011396) (lf 15101305041) (lf 15101305041)) (lf 3522875))) (node (node (node (lf 1335443) (lf 783705504496336912) (lf 1335443) (lf 1335443)) (node (lf 1044936279962452104) (lf 7822203208151649861676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035209) (lf 81373255860236) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941677) (lf 9076897090125446414440) (lf 1941677) (lf 1941677))) (node (node (lf 13490266249) (lf 1144008871808172067) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 7896125293534955274286) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 1153049057485979662) (lf 114912724066449) (lf 114912724066449)) (lf 1144050111280234678)) (node (node (lf 14026940553) (lf 1144019866924613667) (lf 14026940553) (lf 14026940553)) (node (lf 1007677) (lf 9371909865326282195008) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 11006574628) (lf 53332287348821) (lf 53332287348821)) (lf 3375377)) (node (node (lf 1351843) (lf 7895990169053459496976) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 891813891691561016) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 16375513176) (lf 1990891) (lf 1990891)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 954842291477438480) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 9371765739143089799212) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 7231952416195958210572) (lf 44535388872717) (lf 44535388872717)) (lf 16040960233)) (node (node (lf 3020005381) (lf 1008913530592428078) (lf 3020005381) (lf 3020005381)) (node (lf 9002857884217955877012) (lf 7527136372163099492404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1153022669609173012) (lf 16309182611) (lf 16309182611)) (lf 1040507)) (node (node (lf 14295408787) (lf 963882476215304259) (lf 14295408787) (lf 14295408787)) (node (lf 1400987) (lf 9371909876321398472788) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 114360350015526) (lf 1810587) (lf 1810587)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 9371765723749927010320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 114359611883600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 936849883469054008) (lf 15638241477) (lf 15638241477)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 864783491928686632) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 81373390077966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986896979)) (node (node (lf 3154255887) (lf 1144013269854871604) (lf 3154255887) (lf 3154255887)) (node (lf 135802505322663) (lf 8265105214304626065460) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 747680007421476886) (lf 134704470204565) (lf 134704470204565)) (lf 1153061708849987774)) (node (node (lf 963870385950048390) (lf 1008923975214694486) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 828747553117241358) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1044926379995103270) (lf 15101305037) (lf 15101305037)) (lf 3391789)) (node (node (lf 127005875298439) (lf 8265096187314162008080) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575395639430) (lf 91268592222216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1153030369411907652) (lf 16577847527) (lf 16577847527)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 7896107275837910876200) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 891787498916200456) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1071971067906162768) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152083120300038) (lf 900827139401121836) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282405043) (lf 7379562416274619760686) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 9076626824669780443150) (lf 6510223437) (lf 6510223437)) (lf 8523800631)) (node (node (lf 44531361882121) (lf 918839882200670272) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 7822320312737077985344) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1107967979624792086) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 19193643022) (lf 7379472327789397770256) (lf 19193643022) (lf 19193643022)) (node (lf 175926223028284) (lf 12349038648) (lf 175926223028284) (lf 175926223028284)) (node (lf 827459) (lf 127556637229126) (lf 827459) (lf 827459)) (lf 3440961))) (node (node (node (lf 872488965) (lf 819744752043212816) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 6715425585324827770924) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 675616915825278988) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 130307497500845)) (node (node (lf 9597722763) (lf 810743593928343587) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 8265096203806836424750) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085524113) (lf 8559964871516177481748) (lf 123709085524113) (lf 123709085524113)) (lf 7986913369)) (node (node (lf 5570224147) (lf 918844288233209928) (lf 5570224147) (lf 5570224147)) (node (lf 417835) (lf 9371864833728054919240) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 134151425392676) (lf 5973401673) (lf 5973401673)) (lf 3277077)) (node (node (lf 1351717) (lf 7084360451406527102992) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 936856485035114564) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 135255500439656) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 1008895936393117712) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 7896071249239915102252) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 1153022669072302092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040927441)) (node (node (lf 112709673787531) (lf 878301994975412276) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 9371810779537410097204) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 1153030366190682132) (lf 48933972254741) (lf 48933972254741)) (lf 140753864851676)) (node (node (lf 954862087049461892) (lf 1008918473160097859) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 10402988040) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 135251071254566) (lf 1728715) (lf 1728715)) (lf 3178789)) (node (node (lf 30239724216359) (lf 7896071233846752313360) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 17180876888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 9076734934150581715000) (lf 15906676901) (lf 15906676901)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 963862690173468712) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 9371909854331165917228) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 82472901722126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880243)) (node (node (lf 122891) (lf 954863182198366262) (lf 122891) (lf 122891)) (node (lf 9076626847213796245654) (lf 7527136373262611120182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 114359276273686) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249067233)) (node (node (lf 1515671) (lf 1144031966183538774) (lf 1515671) (lf 1515671)) (node (lf 4228309039) (lf 140747421474836) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 107764488110136) (lf 1810637) (lf 1810637)) (lf 3195187)) (node (node (lf 8486322021408760414342) (lf 9371954874934276915216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 101164197019656) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1044942872669519940) (lf 16577781927) (lf 16577781927)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 8265096200508301541416) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 8560226073697495678984) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 8781695128555888640080) (lf 15906726093) (lf 15906726093))) (node (node (lf 13490004103) (lf 954857684640227372) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 8265006131814288850990) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 8560181040999756775438) (lf 6510223377) (lf 6510223377)) (lf 140204310421687)) (node (node (lf 1225023080250851336) (lf 954870336271843392) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106115288703145) (lf 7822338327135587500096) (lf 106115288703145) (lf 106115288703145)) (node (lf 122609976533143) (lf 7305658340891777351716) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 1843393) (lf 8264916043329066860560) (lf 1843393) (lf 1843393)) (node (lf 141300197744825) (lf 1269848) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 13959364688) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 900809545336029200) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 7822230229749414133804) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 101164465455116) (lf 630859) (lf 630859)) (lf 8523735143)) (node (node (lf 7453250302387237781643) (lf 878301994572759086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 9371954891426951331886) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 7305658332095684329492) (lf 5839167571) (lf 5839167571)) (lf 7986683961)) (node (node (lf 1220629) (lf 963880277192015939) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 9371909869724328706120) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565960) (lf 7305739405685070168100) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3375389)) (node (node (lf 99517413531813) (lf 7896017190651223769104) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 140750642962500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8707746009480191049784) (lf 7047258149) (lf 7047258149)) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 1143993478645571600) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 7822320301741961707564) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9076689873965052117004) (lf 112713566560397) (lf 112713566560397)) (lf 17248919761)) (node (node (lf 774698310208405636) (lf 954862087988478004) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633258007) (lf 8265042163909842763828) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 9003056024455457079316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134156258083004)) (node (node (lf 5838921751) (lf 963886879429279828) (lf 5838921751) (lf 5838921751)) (node (lf 499757) (lf 10403020812) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 828753596807315494) (lf 1810525) (lf 1810525)) (lf 3326245)) (node (node (lf 100617059377319) (lf 7896107262643771342864) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 7674476113383164837896) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 140749837107256) (lf 7047274567) (lf 7047274567)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 1144006675268616232) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 7379508373079091216430) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436399631) (lf 8560036925811680657422) (lf 5436399631) (lf 5436399631)) (lf 7852433461)) (node (node (lf 96216999387275) (lf 963877534855512118) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953558581) (lf 9371810780636921724982) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254355) (lf 7231952421693516349462) (lf 65426915254355) (lf 65426915254355)) (lf 141304358772929)) (node (node (lf 1515657) (lf 6715371526736136437776) (lf 1515657) (lf 1515657)) (node (lf 8523341871) (lf 1107970730551590934) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 127555697705016) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 22542605918217) (lf 8264916056523206393896) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 9127526408) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 8560226107782356140102) (lf 7047028777) (lf 7047028777)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 878294295977984016) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 9371954888128416448552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147913) (lf 1153049057083326472) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 1099005860212703320) (lf 1941733) (lf 1941733))) (node (node (lf 13490004101) (lf 1008900880973791267) (lf 13490004101) (lf 13490004101)) (node (lf 29140480991253) (lf 7896107279136445759534) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 9076734911060837531662) (lf 53331750363153) (lf 53331750363153)) (lf 140204310192311)) (node (node (lf 14026940559) (lf 1008911876090232867) (lf 14026940559) (lf 14026940559)) (node (lf 864792845495992488) (lf 7896161332227578953792) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108007568553951382) (lf 1153012775078117412) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 565315) (lf 16375832692) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 17181573200) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 918823943845543952) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 130851279847436) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114718439)) (node (node (lf 5167489035) (lf 918841538044854318) (lf 5167489035) (lf 5167489035)) (node (lf 6936804533563976614036) (lf 7896026217641687826484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 134150351650836) (lf 16309199059) (lf 16309199059)) (lf 7047159865)) (node (node (lf 5704425477) (lf 1144024264971190339) (lf 5704425477) (lf 5704425477)) (node (lf 1564843) (lf 8265105227498765598796) (lf 1564843) (lf 1564843)) (node (lf 1558312547454173258) (lf 1044925280483475492) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3490077)) (node (node (lf 99517413499013) (lf 7379517363785671557136) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 108859906261062) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 891813887195267128) (lf 7852564517) (lf 7852564517)) (lf 3293523))) (node (node (node (lf 2617319431) (lf 783718705078321192) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 1044912086343942156) (lf 130306155323533) (lf 130306155323533)) (lf 130857723298000)) (node (node (lf 918828891648401540) (lf 1008905283517022260) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107957927) (lf 9371864822732938641460) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 738672808166719510) (lf 134704470319301) (lf 134704470319301)) (lf 14093884496544902529086)) (node (node (lf 12282159239) (lf 1008922871206674499) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 76974069055500) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 891803991590617126) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 127005875314855) (lf 7896125277042280857616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789314) (lf 7305586267904576503816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 9076897063737167347768) (lf 16040927463) (lf 16040927463)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 878297596391964716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 8264952088618760306734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449698319) (lf 108861181181966) (lf 7449698319) (lf 7449698319)) (lf 16443547861)) (node (node (lf 783705509597364358) (lf 1008913531129298998) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543159) (lf 7896125297933001785398) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 7674737329858134196246) (lf 65426915254295) (lf 65426915254295)) (lf 17248821441)) (node (node (lf 156134677839884) (lf 7822176171160722800656) (lf 156134677839884) (lf 156134677839884)) (node (lf 17114341567) (lf 1044925281758674980) (lf 17114341567) (lf 17114341567)) (node (lf 193520556802128) (lf 17181376568) (lf 193520556802128) (lf 193520556802128)) (lf 3359035)) (node (node (lf 57727112241161) (lf 7822230227550390878248) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 135249057988616) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 1044943972181147718) (lf 15638241481) (lf 15638241481)) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 10920940896786378440740) (lf 9371765736944066543656) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259970569) (lf 8560172030501967134728) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 9003056051943247773766) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205138888510980100) (lf 864785690750451747) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 7896026214343152943150) (lf 3691421747) (lf 3691421747)) (node (lf 1504262753647902734) (lf 17181032462) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 8523800691)) (node (node (lf 9346855575561) (lf 900825483422752832) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543145) (lf 8265105215404137693238) (lf 4362543145) (lf 4362543145)) (node (lf 12617969311018801217558) (lf 9076734915458884042774) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3293443)) (node (node (lf 157234323701774) (lf 6641602564839673528336) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 91269867700262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821469) (lf 17181474884) (lf 17248821469) (lf 17248821469)) (lf 3350935))) (node (node (node (lf 1597587) (lf 878297594512916496) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 7895990184446622285868) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 82472767504396) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906480301)) (node (node (lf 7379454313395251101828) (lf 1144008874291871788) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93089501971846011145191444) (lf 8265060175009817395246) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 82473304375316) (lf 15101206733) (lf 15101206733)) (lf 1112522164304265398)) (node (node (lf 936828446616682632) (lf 1144019869408149568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516147) (lf 9371954901322555981888) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 127554355527716) (lf 48934106603593) (lf 48934106603593)) (lf 3408145)) (node (node (lf 1368227) (lf 8264925050528321617936) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 936849887965347896) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 16509747288) (lf 1925315) (lf 1925315)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 963859940119330832) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 7379562415175108132908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 7674674273965792755724) (lf 59928820162573) (lf 59928820162573)) (lf 17248936173)) (node (node (lf 5167489029) (lf 1144009973803499566) (lf 5167489029) (lf 5167489029)) (node (lf 9002857885867424645268) (lf 7822284277342989189172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1153029266679037972) (lf 1744981) (lf 1744981)) (lf 17248985325)) (node (node (lf 12147925125) (lf 963882483530252364) (lf 12147925125) (lf 12147925125)) (node (lf 855787295240175770) (lf 9371954912317672259668) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827027) (lf 11140792358) (lf 1827027) (lf 1827027)) (lf 3473695)) (node (node (lf 8412526037914533249156) (lf 7379562399781945344016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 114357464399952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 8560226100085774745656) (lf 15638241445) (lf 15638241445)) (lf 3490133))) (node (node (node (lf 4765048839) (lf 900812295390167080) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 8265096202707324796972) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 7305577264003856629774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896691)) (node (node (lf 139279) (lf 864791194952532022) (lf 139279) (lf 139279)) (node (lf 7010591510958326464662) (lf 9371909858729212428340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 101165136543766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153061708313116862)) (node (node (lf 1237141) (lf 1008923970718318659) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 747682760227078164) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 140748629147686) (lf 1843421) (lf 1843421)) (lf 3457325)) (node (node (lf 6715398561535624495238) (lf 9371900831738748370960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 7305658325498614562824) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 936856480538820676) (lf 16040911047) (lf 16040911047)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 8265042157312772997160) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 8560181037701221892104) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564993069) (lf 1098992666073038928) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9740205152083120300036) (lf 918828892922937388) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12148170899) (lf 7527136368864564609070) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 1153022669206519822) (lf 5436448785) (lf 5436448785)) (lf 7986667575)) (node (node (lf 1224988445433233416) (lf 918841539252813888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288719529) (lf 7896107289032050409536) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 140747555405846) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 157234323701774) (lf 7527046280379342618640) (lf 157234323701774) (lf 157234323701774)) (node (lf 175926223028280) (lf 13154607172) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 129755660517446) (lf 843843) (lf 843843)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 864780748316999696) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 7084360466799689891884) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 90169349013516) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906480301)) (node (node (lf 13624254603) (lf 810743601377476654) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 9371900848231422787630) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 90169885884436) (lf 14027399313) (lf 14027399313)) (lf 7986913337)) (node (node (lf 12013707411) (lf 954873077803057219) (lf 12013707411) (lf 12013707411)) (node (lf 1007667) (lf 7896161336625625464904) (lf 1007667) (lf 1007667)) (node (lf 6510288981) (lf 135250937036836) (lf 6510288981) (lf 6510288981)) (lf 3211543)) (node (node (lf 29140078370853) (lf 7379508356586416799760) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 107762542116932) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 17181769832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539277))) (node (node (node (lf 11074183301) (lf 1008885487811190800) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8265006130714777223212) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 7674737324360576057356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248936145)) (node (node (lf 95117487743109) (lf 864790095440904244) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508519) (lf 7527172400960118521908) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 1044916484390453268) (lf 64327403610133) (lf 64327403610133)) (lf 140753864851644)) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 74775045799944) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 17181229094) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 88859811084653856798556166) (lf 9371810759746200797200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 140753058619496) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1044936275599753272) (lf 16443547845) (lf 16443547845)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 1008898686447255592) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 9371954890327439704108) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 90169483231246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16309182643)) (node (node (lf 3154239495) (lf 954870335600754742) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 10067050518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249067201)) (node (node (lf 1220745) (lf 1144037459110920259) (lf 1220745) (lf 1220745)) (node (lf 516151) (lf 10403102742) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 108863999754296) (lf 15101321431) (lf 15101321431)) (lf 3375413)) (node (node (lf 8486322024707295297670) (lf 6715389554328785485864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 107761266884616) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 140750642413636) (lf 15503777959) (lf 15503777959)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 92369916026920) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 9371900844932887904296) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 1153035862943596552) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 9003056057440805912656) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907717) (lf 954870334929666092) (lf 9731907717) (lf 9731907717)) (node (lf 16308920467) (lf 9371810776238875213870) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 1153030365788028942) (lf 53331750395977) (lf 53331750395977)) (lf 135805995245751)) (node (node (lf 79724190736521) (lf 963875884313002048) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526453) (lf 7896125303430559924288) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 747687704002871332) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 15101075601) (lf 9371720687753653223440) (lf 15101075601) (lf 15101075601)) (node (lf 17248559295) (lf 15570526312) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 127557308317776) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 900799095143686160) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 7896017206044386557996) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 108861046964236) (lf 15772262603) (lf 15772262603)) (lf 8523735087)) (node (node (lf 1155085) (lf 864786790262095907) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 7084369478396991160372) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718215763) (lf 747678907909849108) (lf 7718215763) (lf 7718215763)) (lf 7852597337)) (node (node (lf 3556941843) (lf 963880284506996808) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 9371954905720602493000) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 9002839860469435924516) (lf 761939) (lf 761939)) (lf 3391773)) (node (node (lf 95119098552453) (lf 8264952072126085890064) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 140750642700356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 8781532985775163473976) (lf 7315693637) (lf 7315693637)) (lf 3539279))) (node (node (node (lf 1105927) (lf 1144021517400522768) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 7896107278036934131756) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 936825694213242892) (lf 130305886871693) (lf 130305886871693)) (lf 17248886993)) (node (node (lf 918813498284261508) (lf 954862082686738484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633159703) (lf 9371846808334429126708) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974708232082422267924) (lf 1153049057888632852) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2089087)) (node (node (lf 10256777044238822162438) (lf 963886874261880899) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 828747552983023628) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 8560118003799113007142) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 96218610196615) (lf 8265042144118633463824) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 630578720528236552) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 9003056044246666379320) (lf 7047274535) (lf 7047274535)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 1144006672785104936) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 7527082325669036064814) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747471) (lf 1153012773601722382) (lf 7449747471) (lf 7449747471)) (lf 16443662549)) (node (node (lf 96216999387271) (lf 1008906378532012067) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772813353) (lf 8265042165009354391606) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106587159) (lf 7305739397988488773654) (lf 48934106587159) (lf 48934106587159)) (lf 2105569)) (node (node (lf 101165137297544) (lf 7084306408210998558736) (lf 101165137297544) (lf 101165137297544)) (node (lf 1040447) (lf 747687708499165220) (lf 1040447) (lf 1040447)) (node (lf 1585320401323098192) (lf 129754720993336) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522869)) (node (node (lf 57727112241189) (lf 8264925063722461151272) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 127552476479496) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 8781587036667273412678) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 774708755769425936) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 6641611587432091074604) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035269) (lf 78074720927756) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 1108013059601662040) (lf 15906676941) (lf 15906676941))) (node (node (lf 11342585993) (lf 1008900885470511148) (lf 11342585993) (lf 11342585993)) (node (lf 31339638464533) (lf 8265042160611307880494) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632368042000) (lf 1044913185855569934) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 135805189939383)) (node (node (lf 9731940489) (lf 1008911880586788928) (lf 9731940489) (lf 9731940489)) (node (lf 516157) (lf 8265096213702441074752) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 101166076067876) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260681)) (node (node (lf 319523) (lf 7379481334988652527632) (lf 319523) (lf 319523)) (node (lf 581699) (lf 16510050422) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 15570108504) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 918813493921603600) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 7527091331768779194412) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 3020038157) (lf 963877534318641198) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 7231952420594004721684) (lf 14295916691) (lf 14295916691)) (lf 1693418338862825528)) (node (node (lf 5704687637) (lf 1144024269602144328) (lf 5704687637) (lf 5704687637)) (node (lf 1564827) (lf 9371909871923351961676) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9003056033251550101540) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 125906229502117) (lf 7527091316375616405520) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 1044943975603830854) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560181064089500958776) (lf 6778560549) (lf 6778560549)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 878297596123529256) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 7896125292435443646508) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 1107962482066653196) (lf 130306960629957) (lf 130306960629957)) (lf 140753462198480)) (node (node (lf 1171471) (lf 1008905279020490804) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 7896161325630509187124) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 8560027923010472411158) (lf 117112149942421) (lf 117112149942421)) (lf 141304358953199)) (node (node (lf 14429642887) (lf 1008922877850550356) (lf 14429642887) (lf 14429642887)) (node (lf 1548469) (lf 1044920335097200652) (lf 1548469) (lf 1548469)) (node (lf 761941) (lf 8560181054193896308774) (lf 761941) (lf 761941)) (lf 3375401)) (node (node (lf 127004935774343) (lf 8265060158517142978576) (lf 127004935774343) (lf 127004935774343)) (node (lf 963880284776317062) (lf 90169080578056) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 7674737355146901635140) (lf 16577798375) (lf 16577798375)) (lf 3539291))) (node (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 9371756733043346669614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449665551) (lf 114358739402766) (lf 7449665551) (lf 7449665551)) (lf 16443547829)) (node (node (lf 95667176464522) (lf 1144014371850010678) (lf 95667176464522) (lf 95667176464522)) (node (lf 3825655849) (lf 8265060179407863906358) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 891795195497594902) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 156136825323532) (lf 7895963147455695224848) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819292335) (lf 11141341222) (lf 12819292335) (lf 12819292335)) (node (lf 193520556769360) (lf 108864805060676) (lf 193520556769360) (lf 193520556769360)) (lf 3391803)) (node (node (lf 31338833158153) (lf 8264952085320225423400) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 17180983304) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 1071965570348023878) (lf 15638241449) (lf 15638241449)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p25306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2a786c5ed1e19144e03d8e888a1b144c2864ef980c63be23bec56909d51cc6405877d06611c7e39887f90e3d3a0e33386a083f313ec1cf81f90bb63c641668f0887c30e9c2f0841d07c113c60d38e8289db13b42a084f09e370d6412c43cb874a0f2a78cc5bb07a53c5e2a685490a313c562f182151e27108c0464f11859a0742230c3a5009a1182787c66d068d1e8e09481568b7716ec3d1446188c60f2222ac46108aa154a286c50d0aa50b8e17182e5068d07b60d381ec811f178420a808d8b8a180a000c08d0002023a786c2e103d93c2e72d87429d9f08d41a347979d9e1e5a784c19f0bb60742109c5e304253c1e02881768fef1c8c3c387f70bed16ee3f0875a8a43152423244cb873a16ec26583b68a3f147c2a385209d2f01ec74b4f0589761472781c6670b9e16ba780c4cd076d1c8639081568eaf0e943ab4efd85ae3bf2390c2c70f410bbe3f0872085db0bb419d82ee9dff170c3014ec7833a3b1a77ec19f1df7175c03181d087bb0e9c1ee4ef9833e04a416681d102ae1d663ac82c78ff21cc2161c2c7066a0b0a77bce3303153a0e03d8e829deb14fc1c086e49de7069402581c09de30da475c47678ff61d9a70bc5d30391383e26f85529b970dfc1734dc59b8a383c6e58e0a9c1f37146e34dcb8d76385a0d8c19d006e09040d84dc59b96383c35c8dc49b971af435b8dca9ddf199c7724eed815a03e2354c6670d051a96352859f0d5107be0d385ed03dd3bae1bd8e8e9dd30e942b1856507991e1640a83310f2a1e12773c2db101e1dee3ff877a9dcb179436f86a29dc7096c131822f01ad3b8605680d69dbf05ec06b4edd897a19c276dc0ad01f5388e0d4822f005137766ee86b90d6e374a6eecddd0d7a388a76cc28d068d3b5e35786ad1b9d3b560d385e90b5d3b4e080871a9da30ce42a94ecf900a1c723cec79d10061c6a3fec22d04f11f163ff87c48cd716bc33585528e231c443fe43b5873a0ed2766c8030f393b2e0ce81b09d930e742d983ff07693b1e14f85b5007606ca058c22d016203e2762c6810da1037621a85590895036606c800f01b93ae675c857a9d8715a41dc84669d8315cc34e86e49d7f0dcc079818c9d7b19f433b85ae9d7715f475cc38d1d6f1fac3f687908deb0df42b886f50dca17941ad85670da618146764eb58ae21bd4759c37d0dcd3a662848d6f9cfa1d12678c56d0da533b636886d30cce17242d74ce980a20f1a381c01f003203ea380c00b0e061c02653c57d0db6145e40487e289c30e0c37444198b8a0f12109c1a705be084c0f640838b6a06c2002c4e100b6001402f8cea81030e04371400589c2043402d8ced00ba0014270805b19c100162f784e100b6017402f80571d3210642098cf119de33a4270805b034e020404180570d7a1ac46738cf305c207b40028171194d1386086805f0a2e35bc6c444dd89ba13842a94eb18aea06626b7c51700be05b46b78d8b0d7a363432b8d929d5f02c413780f89c330a541a34dcd8ad211aa0c4c719031136b614682e88a2f05b428b810d00ba015c6a28d431a8e106435e8d489b37366c6e28dc70d6237326cdcd9b1c161ad470c4d9b8d7a1acc70845178a2e04346cd43e5874e05841f2451780ae17bc1d383e50a2e015c20c816d1b5a3abc6b986b31b4d3abe35886bd1af53ab61d281a500a600a2755c6bd1abd3aa625d85528e5720143954ea788263a82752c5d300a60f223ccc7e10f311d3e402874e8eab199c353441988321c262f08ea0825f04bc1a340058b66001c0028001099a1af41db8ce70f32082c3848cd90ea602fc0d8470d8e1a1d5205ac17b0169366e02d805d00be015c6c48ced1a8a0e9c0b685ef1b3635c2751c0b301f536b66ba8d9f0d6a36b21efc3a707bd3a861d383e09d3333ac1d38e989d3f04140cc4e97874e3a5a6cdc3e50a2e365435a8d9a9d23007c0b247419d221d0274ec63104fd3a6e2418e458e261d1a38cc7190e811ed672287b49d3333ac6708e978bde0f8274ac1a703dd3a4e379839a9d23202c3f14149828a05240144e8f845a09fa746c56909d13a2e1d383e49d130e9c2f783e49cf3069c2f781ee8f63188c73c477790161ec2396c7f90e591c5e38b87769d0f159c1af86d29d0b20143cb4e838bde07b2740c7e30f97202c3e54e7f9cb61f92389c7130f691d9640387648e331c643f1857c8f9f1fb43e74e7d8e221f3273dc7990fc21d4a73cc56d08d939de1ac8e668fa71e5c40287d29ceb1dcc3ff87388e6f1f94387c70f0e6e0602739c36b06ea2a32738c22d04f539be2c986a29cdb17943514e6b85e20d041414e69835206ac1a34e67845a097a732c30315ad398e1b0862f0da9398603480a7001e03ea72fc7130e52044a72ec78b1cb7201c39b4e59836a0d7412c4771900e1dc272bc3a90756154a72ac529096a1352729c28d1c9d39460738e3e9c9f08b41ae83469c9b0a1c16d47578b9e0f2a080c8030ead03fe07f80170201392e3c483889c932054723c3890f271c5c3c94e458ff620423b4c7fb0ed1390e25d84ea9c8301a407d4e3f86d238f61c68e3b831a38e63c48e3790161d0271ac18d1c67204c3a4c7ed0e91202640588089c630d7412d4e2f871a38b6404880b0f111c5638a873c872302fc0c181130e6e201c393438f87220c7c1c74e2b8ab60d3c0c04e2986d2062a713c43708c9) (q (ReplayFast.packedGroup 6 0x159c37d4ffd8bda07a27fdc4c302653fe61ad86d29fef01cc0f34ff582c20baa7f9c3770db53fc61a881af060a0ab237dc6fb0da51e16362868d050e1e1436c4e9d81e6063a3b5c0df1d3909b63b5826c838717340e1476b8e921daa7f7c32d05513fb614382f905513fae2ab852f0aed3fa60e185d10b9a1b527f3c22904913f9621a844c9fc707846e546178c42185c2d74fe186d63eea7efc36b0db13ef61b08fbc9fb3033c7ec4fdd845a0e0c13f4fdb836a0af27ecc0cb00513f5e2a4846a8f930aac38bc7170f913f56342814f05d93f4e2a6846a9fa3072c16c418f86de0554347818f05b63f3e3bd87449f7b159c7de4fcd8b9e0f227e5c5e903d13f26320838304f601cc13f4fc790121b6a7e2c1ad1f413f0e25f81329f8307d46a44fbf8e7e1f22400c79310013ef637b8fb09f771a2c36c4fb984b217340e34fb7836a0afa7dac4bb0a353ece03980289f6318943694faf8c4e034c12f44859c8a121271ac3771c6a1b627d6c5eb07b93eae369860d08993ea631b86da8f6b1b6c3da84849f4f0d0412d4fa58976139a7d1c33d04b53e8605b825c8f771eec4094f9f8d221b627cec3711f371a3436c4f999f26112a7cbc3510aba03247cac13f03093e4e3d6873a8f9f1f3c4094f918bd63cc27c7c5d103853e3621e85529f1713ac27380510fb93e2602781c09f0f053c34282ea9f0b075413c4be78e26120a2e3c5c703852f7603c83de97b71ca43a3479d8f3a2f74033806517b52f763ce8be700c62f723cec05b00ba017c671408b80ba0fe42ed808b0f3a0f4a792c683051a3c92780c75305de0006000808a81fb02b408c80fc9ca701d47294797805e3c7c3cb8f009f07193421445b18b6217da7c0c7310ec609227a8c02f080a3d427bac5d31ee93dfe00681c68cd30d1c33482989e9b174c0298f4c85bf01dc16f81ec9efb013c2e882bb038d3dee28a8e8a9ef3174c02983cc9eef1e2c1c54f218b4a16543414005805a01647904001800a00027bac05307951fde3fb80888e5b1cb40d94f7382323b6a7b7c5b31edd3dc62e2841f08b51fee02887fa88b7013422d4f6f876e0ed42ae84b5089a3d3e3d687be841f083c7a74f638b8a3d8a7b6c0790e113b4e2ec802d020e3b4a7b5c14b05813da621b860a9ecf0a34175472d8e5a05027b2c5d900ba042c769c26901123b4c0e74f63882a0f227b0c5ef03d53d7e2e881c69ebb0a341bf82ea9eb714fc28e4f5986ba399a7abc0d308d13d560a58e429ea7056c0994f51899a0eda7a7c5e30b8e3d360f681eb038e1e0c0e24f4b8ba6071a7a4c33d04bd3d1e2e981c487c301bc1f04f2b825202ac01a8f1d873e3cac78e4751808a0702396c72d0ea111be02e81fd1e3d11a6234854308dd3d16313865c9e871fcc742848f1d913c760328f1c9e831cfc0c1433186f20e6a125c24b0ece0cc279fc57b0f021f9279ec28d05793cee2f681ea9e730a5476e4f37846a16ba79ac5670d993c460318f109e5f1ef439a4f038ac613a23efc0390fbd3b5e19982f09d6b011c735c5c50791202e2ef8602900f02bc06b472b8e561cba402c21500da029a401c5df1d051f6e3ed8d1e8fff15a4274854d08cd1fee27287568ff301bc1ef47f1887202d23f6c37f1cd51fae1a082f08fc316cc2fb47df888a3b223eec5cb07911f6e69381fb1a250f8e2f783e287230d541c841f980ce07e222dc3a508b51f5e1d28f028fab1aac76b4083833a020a37ac6f51d69037624680dc836706740d941d3833e074a1e9c39f07a5073e0cf81ce8dbb1b1436e46d98d8a1b6236dc6c50db51e562018f2e8e971e543a5473f8f2a1cfa3ddc7ed0f751f1e3f687ea8f0f1fb43e3470b8f0e1c2a391c7870e451dfe3f0877e8e0f1f8438347338fc21cca3d6c7fb0f591e9e3fd87a68ec31fec3b047298ff61ca23b9c7ff0ee51e0640387808e0b201c38247ab900e1eaa3dec80b0f791de640587788edb1fe43b6428b900a0a2a37fc8030dfd16463f885908a7b1f7c29e47bf8fb614f23dec7d50a791eee3ee853c8f031f5c29e44b98f7e12e23bfc7bd09711db63dd84b886631e0419847058efe0cc2145c76d0515002e382800a8dff1bfc00547078e0e002a385c70b00153c262f383dc9c2f019c78445b9834a385a0d8c5b903613b1e1008ec699d30e946744419874a1062757c0731d5d04ce0bc8132847306a411c41eb834e07aa0f4c1a703d110f61d4843c839306940e441c7834a071a0e1c1a5038507160d281c483cf069c0f343c7874a0f1a1e6c3a507990f8e1d383e2853306ac14c41c1834a07021e4c3a507910f161d283c4842701dc1094ec187023b0273cc07b1cf13a961d28ea49cc715b4731445b88b60f22799c341067a0ba2131c4bb0a31097612e833704c53bee20b8ea08eb3018c0cf87a30eb23bea780c4031e013cc60378ea09e5f00f47804e538bce3a82230c5cb08c11e0e1bf8e528e7b1cf419887ed0f05084603682111e191d763c3875c9e2307ec7884f2d887211aa791c5e51e453cae380879e9e1b069c7864f2989a61f943e1c8070f853c061ce85b31e013c9e72e83869e3b0e7c78e4e0f89c6383a1dbc39d076d07460cf81d09e23067c2eb8f109e4b0d7c1a34f238dbe1a82790c10701111c7e02d8f1f0e3e1e8a78fc02f01153c7627d83d28fb314143e6c53d0f9a1ffc3ec4f1980ea) (ReplayFast.packedGroup 6 0x2cbc402806d023e0002597cb81165e2d9608f809100012d5e5d48b6b16e205e42a585450a9e05ec211841d09d22e8c28d8ba512ab133427d895912aa02540144b2f96e2018c0cf8ba916d6152c2a780a700d201bc5b2851b174a13ec2ed8b2f05c211845d38b5707e23caa597cba916d615142a784e9174613341f58b2e977f2efc5e4c00d008200025dfcb9702ea07c45df8b7f03f62e2a5dfc17902f6069c0368211005200041d3811f1766109c0534bb388ba3b7a396c62701a916f62de82a50e592e861a2833902f6035c06c804b04b52dd60bc817b034e01ec0144b5380e6040a4f9c1550d222dd24f8c407081e2eba40bc07b1ec11fce3b3878e8e472dfc0fe8b968b6f0d3c2dac3691d7e132e71b8e4a88df0c5c1cd408b89f6022a20fc5db1df102e600083450a960cfc2a78b5501722d8c0838b4d00d601b40378b6f04f22e445ca851b09f605d40fccb7f16de0cfc1a18b8b05ce0b340728a868173015c034807500e601c45a68b9116fe2dbc016819f0bb62e541fc81f9171602e40b88f1d02522da2109c41f04260fb42018bba883f2eac5d983f7175d084e1098bbe85c3172c0238421083d084e1f58bc8842305e40bd83a5008e00a20d9c9d101922632042c031005a2d4a02dc0c91309010e38e80848073181476a400184262e5c5ca80010d7a2e2a01bc3a5074e10b2000c00104262e5c01c8b950086132c0b68b6f02f205ec0ba8171169a2da402d8129006e00a41d283a7172210b427d8936806f2d545a6802d172e0d1419c81a50336069c12c8b7916fe08840fb846f10b2205c0d9400196aa084c5cb8039172a010c265816d16de0d140bc83390a9605ec8148029034a066c0d3825916f22dfc01b81f700c605d40b88b4d04422da40008859102e04a40d9c71d01761c02021cb9504262e5c5aa803900862dfc0d986b1173d06ce2d9802b042217b45a6840f03662e3c170816d16dd132e1f3840308122e3c5c983b78b96107a021c043081e100c5a68047171d010e1db85d70b662d542fb802b0fe61fd474282ef008600045a643b783ee07f45bc8045169906ce78681f1041600045bc871d1d0a1d3c26583b703662e74263829b0b921aa2170c05b081e16cc01580130a960cfc029805116f22da41018f1f0e3a1d3c0d982a5173a1ac45cf866705c21b1c3eb86a30c0a1b9a021c04700862e3c3ca8b688b6716cc2da8b8f00a62de2223c1bd04b1107e22c83c887ab11fc5b14213807201563288ba080730d1419c825f00722e645aa8055171e011c5a68b9504260f9c1fc840f083d084e0238b4d00a22da45ca805316f20904015854b0a9e111c0f8820303fe07d41ea8b9717162dfc78682130bc62e7c28e8b6f03da13f4532813f061a28da223cf0103610f560238b4d00a62de402885450a9e0efc27589f1040607d45cb8b7f0bc63bfa02acb55173200e401585510a8a153c1d685b7089211b402a824116f201140278b4d16d22e5427484051ea213343cd8b290e4602fc000808703e2017c02e805b17222dfc5b78e8907aa05840f6441f9d5a2e5a02ac5450aa20eb42368b551732112401c8339068a097c02a804f16d20eb42a2854f083e2e5202ac5450aa20eb42368b551732112401c802b06720d1412f844700aa05c45a68b79089216dc5c581ff036227cc3a982250f320ed41f383ef1d5b1c245c8444796f2010c5b48447053e05d45c5444786720d0c2234891931a0304529488f80b60212223ca3302ea0af220fc4e9099a2972051c0fb04fd00e601c841f06720d1412f855102f20cfc2a2817b17322d545cd8b790146090423683a50052069c13d8b7f207e09a40818b62883f0ce41a2825f0aa205e42a2817b17322d5401c8b790482028c235846d074a00a40d385a316fe107c0f8904303622e443a685db00ce04040e78265020603cc5b1441f834e2dfc42c81f70c9a2e5a051cb79048205e40bd888f088e11245c98b8f074a00a40d3859b16fe0f24210841f169a08840fa885880732d545cc8339068a097c2a881790a8a05ec0d28ead208e00a42368b8f03e20e9c22485b700722e4444880bf1082412449683b501461e6c5a68723208141261f683ef172e08645a6504782f205ec823442b814618042155047838a06942cc8028a08b0da41c5488f82f205ec44788910051410e7508417082a0882820c05f011140fe0bc817b10fa21ec0144ec58ad60d7c762503d8bde01ec7a6503b8192060a81cc1d50626088a81bc14b063205da30fc6150c3e16ba814c3ab074e146a7c9c48d0ab203240c18f93205140d62e585c909cd40ce3bd878c8c1318242a950318352069c13c50118946188c2b684bb077240442738e271d7940be362855b0f0140b625d84e8a05708cc13f50298ab23f92813c61d0c2616ba812c6790cfe16ba811cf9d0a2e15ea2cfc59f0b261a0a810c43108521784745501f8ab6403280ec55b201a406e73f857aa033125480bc55b202b4034809ce7f0af915fe0738495031a1d042bf50118bf20f54213500f8a9a152428e4323831a09363a0857a848f09341918246a01b0d5405f8182a017075413e4fe7869a3f9a140c31303b6087213ec281067a09f2804c62308c9401e25a87bca00b1bc4800c64120013fd634e8ff495730c0c17e8ab8a0070754799cf3304f540061c186e69fff0e2471686d88df7))) (q (q (ReplayFast.packedGroup 6 0x39c71e4e89877211a2742c2c316aa13b273dc35d06820ac412c4e4b9c6e3afa6eec0e51c7d37460e682fb1a85329e1a08337068a2eaa5e4c2910ce12efe1b2838c9777227c45185ae97730a3c0144bb386ba393c73482910b5d2de62b483b916f2139a136cebf06e609b25c3c7ad170d2e4634d8b90975f09ec5d3827e975739a479b8346974b0d9c5d24ba780e607b25d2c36515112e8e1488346973b03940c6418782aa061a5cdc1cf1675098613082c4855f0d741574b9980da079a5cbc3b908c92e56073818c972706f412e42af84b60abc1a34b8b8c022e2a5c8c6950b5d2e3e0ea8b8b814a088a5c3c48f1fc92e1625e84e697070da40c64b81836a0ed415e4b758c022dd25bfc15503152de62a6846496ef0ee42764261868209825bac0a516e306d41124b6f845a096a5b5c63b0c7e16ba5b4c6c5194d2cbe2b68b2e810708340414b6786aa3e4a5b2c3811fe90a060498280911f00bc4474b6386ba3eda3bfc3a30efd1db61d1876c89730e8c25c428b83460a2a3fac3550fe92d861b88f9e96b7179c7bd46b39bba1aac35986b11ba102262e6808896af0e9c5ba4b5580a63d1a37dc35b0df52d2e2118eb487c701ec1f145b980a616e2597c45908a23b4436949f186ee38dc40487df03161a140a7851c900b3fbc12147f58ac240ea3f0c5610716397481d47df86ee1b623cdc35f02961a04160479983aa372a3cbc565094e162a3a7c34d070d1c8e2af900c8e3b38dc404818b05a21b620e7c561039d1c363798eb28bef156c2bd45bf96b6154a2d9ce99031504560c68bdb022916c62bd845d8a2e1b621eac37f1f090ede21a855d0a790ed61a08335036a096a056c27b04fe02b47d942bf86ba3e9c15f42e186fa0b84588856706fa0e0c5468ebf0e8e1ca41708b110ae2271c37883b501ca162c2448112876b0df44e382e116221bc42b8858b06fa129c177c0c116150b861be8eb0842718bc67841cf8182060a045c3830c821b8a044c04b04ae0722042c45308be154a041c06d0bda3d3202fcbd9190607f4638405598de31c40fa8bd8806705e40bd8032805b01c40814005800a00b45a6404d8636087201fc03f17762ee41fe8baa807f00fc5d783f1175900fe1f583e9178900b65b28bc9173201341f3805500023b7c01f84630059015604a804d9732152c2a7804d000202e4037806b0a3601545cb8b9116de2e5402f84fb13a9017e10982e117260fcc2048bba80ab01340008b990c8a01bc02a404d979201345cc405982d6147201fc17b04ae0352016cb79171e00fc0164057807e16fc765405597222e6c03483d4809b05ec06a862701ad00b60fc8b9902f6035c06a843f0476095c5bc85bf076a39ec7654005973201545cc8005005a0f9c2308722805b00b45cb4033834a012c014402d800a00b4006804d009207e45c78b691ee62d8c02c8797172900b60168033074e00140fc8b9916ea017c042808300ae073c044405782f205ec02b805d005206945bb4083800a00b402f808500660e9c5ba807f03f206b411082ef011201640414085973205ec08280d5010a39ec045408381060222177cb99039f1c74742808a810705e40bd805700ba00a45b081191035017e01983a716ea00b400281f902f6036c76f823b020a017c041875305de022402e805902322d8202fcb9902f6036c12b8b78805b00140168b98806700140fc8b9902f62e4402f85d5006600b4044871d05de3a143a787f5010a022c06d85b30bed022e21f845d08c62e4c7648b8e810b07e45cc823b04ae020c5bc402d82f600b2019c05f173205ec0828085005600cc06b8463171d021608281f9173205ec04280d71766035421f8463172608ec12b8b8f1d922de43cd870d0105021608285d5169602dc0fc804d009616cc5c78b79010a036411d80830e9a1d4c766879907a60ed421a848f1edd02160268b8f0baa07e45cc845d17263d0c3f0402d805600cc0188b8f16f2118c12b80da800b0004042807316fe0214002802d000201c40fc8b9116de022c5ca4085800a02145c8402d805a2d52042cb6316ae2e62002c005000201ec2d88075001a07e45cc8649039e02145bf41cf88260eda042cb9b010a000402b80b9039e1d6c17780890e4727c45cb41cf8bb2073c1348b628b63000403a807b00ae07e45cc80050c9216c45cd8b8f16fe2d8c5cb8b55080e3b4a2d8c4130e450016000807500f601e400d81f917322dfc5b18b9716aa2dbc5c985d7005a10347b2800517361c7438d82ef0c0a179c74281010fea1f7c77e8b8f173e1f5c2d88b9c8e47116475241f9973207c402a81f90e462cbc402800100f601540fc872303e22cbc402800100e62e445b18b5788fe11d45cd864917252cbe5cb820316f107e60fc8b4c92b32e5c1028b8a900b012c402495596fe2de40fa8b4c900b173412b81c483f305ac0b781f9177d10762ef8f1283f32f240ba81f10a96153c59781f90846107428d880517222dbc2a7854509d22e540bd817900da069c01484fb12b22da42668b8e900b152c2a7851b02ea0cfc1a182e716de20141668b95172213ec04a817902f623c447a8028900b153c2a284e902f205ec5b38b87170a25545c141f983e205d45e48b2f16ca2014053806900de2dfc5b7854b0a9e146c0ba8343067e0b9c1a282cd04f22e545c88b6309f607e44e04b2f96ae) (ReplayFast.packedGroup 6 0x3f461b882f9050e1f7c71a8785101e037c113877b1fa209e2879c6670d4543c61bd90ef86360e6a876c60d1ff143ae18d8c7aa1d30d6c368505b8702416a873c379061e0e6a872c13f0cea0aaa867c673219d438e333859f0d450a7614e8242a1c30dfc0ea830f21c21d2440987df1fe61a143188f32a1c30c3c1bb90af0316037c0a790dda1ba0f5286fce37210d43761a08798a1131e2c84450db85261e6286cc3670e9d3b9e1b886911dce2d82385c13702761c2a86bc1e104f143561498346a1a738dc85750d19c6e20247a683410ed5433e0d682a89d13128c74450cd86a6157c09f81808ed70ddc3b54b7f86de2dfa7a5c0531e950a9e39c8773054d3f3e0aa82db1f9e062a865d0cb157e0c0457950cb85ee0bec56550c986f60e6a863ce750555431612f825b2187012c7af50c18042004c06b50bf87560e9427350bd8096012415e50bb8d1a1a3c5a450b985761e22122c34d048909261248e9ea16f008c00a80d48e3b0dc438e8734a16b0ddc0c550b386be1a042b586d4a1633c2c39150af86ee0632124c24908df0dec1af86f908dd42b684c8045057942ae23b86daa1530d941c34e4184f609f41198e40a14f072c852c63101be09f2851c4bb1d1b0ee474650a19c921b6a84fc1a9034e09ea374c5730dd142766bb8d1f048230d284dc27f04f601cc76d503181f640c284cc2bd1da2071284bc1d904f942561b886910db93b7e25d85690772139a16ac3710fbe0b540c54ea984fe09e42f481ec821b15a4754410b9dbe0434083810b1871424e72d900c8493092418b8e9ea1231f3c282508f8986154a846ce2d21170d341c64f859296253c0144f4d86ee38dc4048f4c9da30af42e882c09d6b204c36e4b9b81ca38d25c3c56d170d09261248e9e970f188c36a42bb90121f7a124c35f1d6a1be476286cf1fca183415d8f8506aa02fc1148b9b1da2092215dceb506be1be436885550d9e18347f28ec5057628a455380bf17362e1c39d508986d60e327d4c3751f51099e1b688090ef2099c3984eb59d6a3a7a7d1cfa304850e462478390a10b392c39a4eb5a10a3ad434083570df23f941b9905117370d543918b9a9d6b42143408357155a02fc391873b0e5242243778fe501ce3ad455350898e461cd471b8ab5210f0ddc5ca45098d1e12d429481550a1142161ab8f8598f60aec1ab86f914520dcc1cd83791f09420e2f686a2a0b30a345b24f8594de41647198f84a1033b44121507f82ce0af26a4c2011a9141f62e485c30cb141ee31c8f689fdf0dbc7f750738a7e13a2837c0bf183d044e24781129fef1a3c7e0c4b50b65044e07481129ddb3bb40068ee097cb2f946938fc117ed2f965f281fd0406344a7d1c1ad20dd3d46034806d04f139b60ae8fe299e30d04159825a85773a7c1ae82bb062a06d437c86251f460e6a646c35d055e096c2a282b50da932165ff8d4f03ea34c25f2cbdf03ee2f9215dc31706ba0aec641c37b0df20e6a15dc35d057631ee1be8e9297330d7433f862b0d9d0aee5cc82ba88831a140a78f5085770d7408286f90c4a3b147f2839b0d9e0cf41b1837904b6097c5448b09037a0aec7bc80e5173a3b84632874b190a110463d4b99820a0dbc5cc89f7143a2e743a4881310de21cc1ae86f90c4a3f941cd86cf1ff20cf433c867f0a861a3436e863120f52e661648c8d039607a47fb8b990bc6320a646c2c906ba041437c862519e21b4c1cd86cf0a860cf433c867f04b6097c0d281bd01ae3b84011907305fe41ec7368c8ca0f7197c32d860b0b5e17e425950798d1638d2839c1cd20e536c6351868d1b613bde1bb8ef71fe541de3458b0698ff153c2a5851a97b30a341734b4d82d60872086cbd9183e043463f495992b22d32646cab50d1a039c6464c8381ce320a76fcbd917a204245f94c8397b23b7c1028c82a0eb17ec2d7507381ca31c2838cc7918da0b346384beb8d1a38d25f1cbe317d541be09a82bca0db01a4053800f01f141ae1bb8b6102aa3bda834c3751f75419e1588346a0cb18dc36e506386f63a4a830cfcb1ffa1b8a79dc06d1e75417e03681eca0bb0e343c488091f5101de7fe8e7903ce01dc28f4be397c607dc60e5053826a414a82dc69d0dd141665ce8a28a0af08b41af86250daa0ad412d44418d8a2c0c57f855d0992110429e50558d0a1f7a387c70f0f15414e05b817ca0a33c2c5ce426784ce1b727cdc38f0f1220241b58f9a9ed318547b4504f82960b0a826c6850c621b72825c1b504b94126313825ca08f089c1215041972a039c72f426b839a08a4135503f81ca321a81dcead039d40a678581ce9feb395c6764fef9e162e527f3ce4b0f111f861a787e09fcb188c6784fb7869e073a7d9c78910123e727cfc16502ed3e4e1b48b949f0b3e745214f6f9d2e147a7b2c7891ec338dc5ca4f519dee1f7a7a6c7df1f0e062a7a3c307071d3d160d58bb89e8708b41c1864101162ebc2f68e708ed73fcc3b5818c9e6f14fc7eb4f2b8c4e3b82723c71d1c8d3c7e03480a69e3b06342498e5f9cbe1d1a789c4b30cbd3c061c38e3903150cb60da821e84cf0cb413382d89dfb05e41478e4e9dbf31e47fb8d429dab03941b9818c9da73f9c768c7670e753ace1838eb29d9b128c7a24ecb814a10ba764c3b920593ad624781129d670bf45024ead9cba0e3274cc569172d2e3e3008b8e9c7b)) (q (ReplayFast.packedGroup 6 0xfc4601520787fa0fac60551fd88020fd46f04da7880a369a7edc28d06ba3f6a8c4c30d231142fe0d081a30e093e669018bcb895e47f25e2cbc50b122f2a6f5c0c11f312ed62b490be88570e9c1d2842a975b2eb42c4858517692eb61d28deb175a4802902c36b0715480e428824911c148062c185871cad47fe24483a7074a10a424a848d014221028fec3a5074e02842144bb5874a2ed42c08e569b4f0e9c1d2840b07f2377a677cda70a0633ba7c1cf830c0541ce25d90731f692fbe8cb8bee9ed71a047b54fcd89d23f3427551fb8bd61f5a81ec05316ae40f28fcc0e712e92ae655c8aeb05f22b0a47ac9030d1623d28fbc5e50c8508360368045041a029a8fac4b1094e03643278c42a3e7173c8e64eb586ea3afc31b87491d6947c61b48ebaa3df039c24a915ea1870ad486151e78a7e3ed28f2d1e523ce30428f6c343067e0b9a8f5d1eb23da380c1fa8e12a3db0fe42058dfaa3d7306c60b83f11821477e8ef8dfb1bca0ff470142a1854247a626789fca3cf37942028e02a3cb479460d83ef1bdd47961f583f91811477e8ef8def07d2384a8efc3cf07e2477a8f1c1f31a9d370e6e183eb1b7547861fe83f11bc9477e6f583eb1bf547767568e2aa20b14942fb4d63a20a0e1a6adcd6307d6356a273c54d0a86139a8edc56f1f6947662b184e723af151c2c551d5823e11a28e9c56909cd474673f85788a431594290858aa39f0d6c36751cd8ac6390a869d0d3071d3dae146830d1ed5472e31186eb0d9947261ad86f91fc9471e3458e10a38b0e0c37151c3835e348a8e0c5e107b93ffe1b58ffea37f0d2c1818e48a37b18a433e86d4a3770ddc7dd51b9869643f28dbc0f3090946d6295857aa32f465c20383fb1afd3dfe0f481e70b263dfa5c7c313171d061e1b78186a1b70c4c86d4b5b80f22d6a84fc345000a183419c825e815b427c056480586a220123c2c3710f0946ce1b88a80a3570d3c8d5429782f20a5a7e3cfc70af546568ca916f190330141ff8c1884d332041348d46a3630d540c151af802e003406d51ad94a2408c51e51ab9e4e060a7a9c1431ea535165f981f51a89456e072915aa3531f942be51a7802e003406a51a5a2d615f28d1c37716d108de11b860aa32f36141f78d8c840b367c5fa82051ae52fde602919718312fbe5fb8bef07da2fc28d0c3550301117622e857c9f8f3f1c3f15199834a46625d7c341051a2eba7d3c0d7037a3e9c85e467b852219ea8cfc4071bcd467631290b2a3370d3c0c15195a32a37b41f78dfca33306a412d519787da30328cac3fb080e37828c9c5590aae2c520ffcd7317ea07fc69251919eea11a28c7c60d00093d4e2618f52a31b1c543fa518b8bc619728c4c16117b1127624e849b0a5e2ca28c3c5c50795461671c908a9ba733e46e982d71aa933c61ae8cf0a3070d7c81286d4a30334946a381f517e945fe2b68464a2e706948b9517d8a662c3a068c0d100513d4e1478f52a2f70da41c6517993362dfc4d24edda17a035a33dc67b1db945de19d8edca2eb1f0c2695173834e08728b8ce5b0fe945be6f98e0b07f6304a2e5c5cb078945b60378045014d45ae3a0818a849b09340c54be986d238ea5f0d16b17c207dc1018be897c32f840fe8d16a2d734f460c81f51ac945a6295852f1639459e147814302654596038807317b12ee67348bb9068d0cb618c832ca2c71f1c2be4da38a5e14cc4e9426984d2368a034c07100d205da8b0cda118760904692515f86d245762be87410319132e265818ca2b70dcc19151599a8e0b3467751578a6614bc586515586d20c8a8a9c5ab0b421a9a3b5c8091c6e08b41bf876aa2a30064006814ca29f1fd472e908a9c930dac7248fbaa29b16ac2cc8682a2972d540e190ed9de611a20fcc54521da07e28a4c56b1d7a1b428a3c6752245451614390f69d5f0c0489c42dd868e0b7413c4ca583ba088a171ceaf05c5328e6518ca50d7a323a8a1c5cd039145062dc81c90b9a1192865d0cb140a27fc17a8a0aa27f3d7c0e385cd0d9d44f60ba8be4a277003c00680fa8cd7395c33546a98d521b9289cc1af1a3d44de7c781c30d9944d6188839aa2670c640dd809b043919b633682989f9f0dbc7e751318ad61b4a7cac3530abe3e5286dc15921b53b9e0aa8ee6a25f0d4c7e84b9d86ea2e72868c37f21a144b67c781c30d9d44ae6128c2f054a30fa894c2872245449e1a582aaa14f1b7485790a705b143de11483510e09110606f90f685d30dfc0ea83770f3211041745125869e3942109c361042540ce1438365215240cc16c5029a0522e52818c021003640c283ac5ff20e9448e1a991229e4b173c7925123a18e43327f7cfef039d44861ac90eea23f0db439ec2870e79447634e8f04a237189486286cea2333e6c55f5117a22e2b2c17e8abea22f0c0c17c8af2a22b0a5417442a9850e0aa2850c36b214141de3469076852f0a5c1a35113803e004406b51119c6e20243b5510f869643fa886c34f0719099e1438266a0770d3c81d510b8c02196a884c6850a3d441e72d90cca20b397486650899cb64222881c1a5034e087a863c13f218d440602080d684cf1b143468266a1a7434c3c450ff86d643f6181838aa1f7188c3664fd18d1a3f4287ace37101242bc7f980df21e943e61d283a9216e1ec284dc337213543de0a786850c621fb287ac6310505) (ReplayFast.packedGroup 6 0x9c2ad878b0f22396c3e38e2b026a00da419c6eb20023b0475f88be88572efc45a8367071907ae013834f0ab607e4279852b236a1f943f78e5b0f861e4c7158183039e1fd45df8135016e1bac2cc8ec506be10ac31286d320963d6429f81eb22a63d2437241eb8b4200740f58381051a0c34173814f1c5110ae00a88851046225c146830d096a0b0484c86730856134c1d7888c8b331bac2d385991101169e1b0842d0c4a44c48a64599860641121ccc73d042643e2104c2fd071d07e671b87e30e86396c013855b1c5604d43758036838b3b044a3805f891a15f201bc027070a15d41d383a5033215f42bd91e10a5e21ac5e58930804f009c0c88209004f009c2d38eb1003a008c07d80e7003a07141d383a5007e017c42f88691d7e1d0c72d901f10b60d6463d8175062200dc214864d03f10716379837d0c82022c610827d1e1a0cdc63d405f8b4216641d3801d074a07ac0e28c7b02ea0c440fc8f8300bd07162d0801d03d6166400a8359073207146378c7903e631c240ece5b203d169e2d387b10c02029401b47b1807e24222d3c35b21d508e65a682e683f31bcc1be870d0dc615cc8a9402790660d6c87585a1003a1ec401381ed0c82317c13e402786fa0d6c63d86f3103a07e401180152392035c18b85a70b32009c00a85ab0046071c14c83470472189412e47b186b60c4463d44ef8abe19d472a442d86c2189436743a986c23ec20b9c027003a0054011817312460d3c277920310a20c0c1d48f85039e396c3c5836908590ea6901817312460d3c46483a9074a1ec487c80b7042605f43758e5b12e21e2c87f473d895219162b68c8e89df00fc5e5893a89ab43347df84d4885b05cc1c3892284db08a4079826c82e721cc1ac873d0c8a16641d38027002a0e94277814d02e60c6c01f88fd038e24ec5da8bcb085a10a43298ee289df21cc32288e1119213bc65e88fd8b3216ac34188c58ad6228e37c86251ff121ce39e8bad0c8a0c6c43944ef874a0eac339867509de257a439c599002a072445188c511c2168400e887303d606bc68981cd062223f239ec35b0c8a1cf437c86250d9e3fe42b5914c8e7b228c5d688c504520d6c32288e106a61be48e48c7b0736253c4b8836306f21fd4362873d11f93086320827e975b1be41bd835b175a43bc4394bad86b61be432288e11192166400a802303e2071c8e490c9129e2dbc45180db035e03240b88c2296df18945b74645853619125b1c6f91d8925a640086c286630c24198491b86be0b02277c56b09dd10ae257842a922b0a1c17c868f1f9d232609a886b12be04fc01f8f99127521ae1d283ab0ffb15ac27443b5876a2d8a3a6c92d01922232396c14f221119160c892028a2f126c2be421b8a2e15da104c03f1796242208dc1930ffa12ac00a83a9074a008c08d856508ca1cb4233411b8ffa046c0ca83a7074a12ac214816f12d2245400a816b0436246c29488330046035c48780c1091e315a08dc7fd095620e43fe84ab119230842b387fd09560dac1d383a508521d3430085f30b4200747de86f7191e331c3228bad023609f40e581ed06fe09fc1a083370da245340b790ad05e6082442d87e110d508261a7836b00fe42b4179838b0f1e1d84104411b8236317a5d6c7fd074e0e942558bad0851331e37b87fd074e0e9425584290b3216ac36986cd02de0d7c4b48682991f0ea41d2900898430ea41d285671f7a22ac1b4914f2012254a464c7fd074e0e9425584290e9a180400e80230ace1bdc2c581030ade0d3c6108879119203cc1838175191d30861b58e2f17833eec36d8637117d2eb60b789689073159c2b886ed0b151d363a687fd807e3ef437b8193111a0074011883901f642dc07380bf18411d361d383a50956109a2c3ccef1b15086e1d383ab042b15bc28d41b19b1e34841208c3680af0dec3fe403f80ae08541f881b1007e0e946c0403f80ae08541fb81b1074a361432b803e842b06c41d383a51afd06c602b83eb07fa482401f805708060fac1d386571b1900fe2c383e7003a00540d88bad0b0e05d402b874d1782015c2c383a7074a00fc10a8de502d605bc66684cd0a66086a10ac1f1074e0e941f583f71be205ac0b7821519f6331c20f8d5a97830e9c1d28dc292d30e941d58f028e9b14b402b421b874e0e944af907312d106c61d383a523bd015e1d2920b00ae2f02092c567024315bc2c54057824a161c6d3821b042a482c0f88d731a8e015c3a681011c2e05ac8ac4057874a04942c38da71b06086469291a51b4207c402b81b1047630ec09090b69b4f482c1d28da698bf007401180fa985b317c2818c2ca34b194c32a8e21074a482c1f68dee824b005400e858707ce029c1d383a51b1604945e04da79b3e0fb46c14bc19b2a0fa46c14bad824a029a2c3c3a5074e2eb48cb85870cae47925d6c5871b4e195c5d68bc09b4f0e941d391e4975b0e9c1d28bad17ef0fac1fb8c06978b0d5c63d45879b4e161a5e0c3a7074a2fda5d6cc010806303a2c3c3a7074a161c6028c0d07d2304a2c3c3a7074a47f41d383a51bce0fbc6f9458186de469201fc587074e0e942c0803f091216245e283eb178116061d383a9074a0eac90091df0b0a16042a94587874e0ea41d283ab175a12248ef85870b0600fc2a95209874e36226d3cda7074e0e94904520b874e362a904d2071802)))) (q (q (ReplayFast.packedGroup 6 0xd1a024c37b1dfa08b41ab839b009202b4325837b045a25b4718835705620d1c01989fb00923bf4056839b0c9e27e24fdc07500f609e24fcc22d12da38c41ab837b05620d1c019854513f215442328f51037e0124217814b079527e61bd822d12da38c41ab82b1068e05ec0c88fa692e3465c8ca920717ee30024b6c37b045a0d5c0248efd015a191c1cd495f802e003406b495382aa0be4347836f1c99253e2948ff6928f0a3418682c0927f0d9c8a7493b846a3da249bc531075e157426d493193e21e223a0d0870e821ba2496c2cb0dc924ae34c86930b5d248e07f8c1e82e708b40b9490f845a3a3c0b9c2791cce05cc12c470f869e1c3c1cc490981ce434a481c5730dc123f61af86d091eb15c42b386e505961b9a477d1b71d7d13562af813f09a90b4616882cd1a99027667982cf19c1025604e8095005123863408e4285971794369860510a10a2e30285e70b5d04ae09582cb05161cbc0ab48cd8aae15ea464c15902ba034245fd16b0af102be30380af0879005600a9182917b00547a248b5802a2ee2455c0152291226e00a8bb2912f00545d5488d802a329a445c015172102b600a80ac806700540194039802a00e230bc0150c2d21f600a8b6a829300540a44879802a409a439c0152021187e00a861e90d70054812485f802a3f6242dc0151c45215e00a8ebc8deb005437a4851802a33b22d7c0150b5d00a600a802890973a842ce843c88eb212c65084751bfd212e2398477192521060378efa904f011c1e345d78bae3be2411c01522e641d23edc5df0d411ec64fc82fd13f51d362c986a08dd312542be458186d20d3c2ad8ead03050e9e00a837f045a0a343c18efd02f6427c85e802922ca435a1d2c37d0dd10cc61a083370579091e0d7824681a3005406680d082e700542e68038823700540198000804f2c645a08adb237e2cf200ac11b02e6009c00a43218ab61d3201fc3210715005608d81730b020e9c1d2801506621ec401f852f0c8a24c439a886b026a38aa3d8c581023605cc1d2855b06d61d361a78eb88c933ea47198ebe8bef0c347ae43318b020e9408d817306623f7c40987c70c9217dc08d852b02e519261d2811b02e6160400a836b126e14cc32485b0866300542c083a506d6046c0b9874d126e14cc198857f10950cc63a6811b02e60e942c08015126e14cc42f836b0c9215ec8aa824d0fc6037c0a7880917820dfc198474d8d160e9239ec2f321a1005608d801517960662324c11b0ab605ca1d2c3a510ae16041b4811b0c9205ca1d2c581023605cc2ad834f0e7a028408d81730b020e9c1d28429091247c239ec03f127d1cb624881f88c9316041a7855b092a3aea2d5c36b221916863c982088b0316045e580150f61160600a811b03310cc63f787930fca396c3f1880906623a3c2d085ab0d42005439e88730b0209fc7ef834110be0bac17983988c8b38dc4048e290e5a3f7a2d3c5710dc10e661a7920486130e0437340a386f2028a101c37d10a107b61bd8e70804714bc8114015802a008c31291c90df210b447e835903220c5c7d38f490735028e1848f66803b2f8c0fa82031ad500560ca81730ab6064400a8489032a05cc00e882321f2216c420401d802a12240ca8173003a009c2d3401d802a12240ca81730afa1f9472d87e31c6e028c0c88b9d07320dec71b90af01be0cc42d0801d222209f41a081ed06223d322d3d01511550eae3ed83ab03e635221ccc827201a21f2051c01d0b42028c2d383791d2a06440ca831b002a1be41cc8b8b0965169e18d86f906b60e6a051c31b06f60644198801d00461be48648337014500568e4819502e619142d388791b3219243228651007e005401180db0e9a316a43cc60d06621be432f424184823662322c6f90c8a3672324c3310df21982322c19523fe05ca2cccd451a450eae6a181f71ae90cc6198811b02e50cc61d583310c6216621d5c6450756169e246849112590eae5e58645092a123442043318662009c32289530756192c01383a7074a169c213893e8b4f0e9c1d284971b2e36041f68d888757009c3228953091a3674198c0270c8a222c198892b0b4e19242ad83ab0fca1fbc72d87930b020da4495834f03060e2c05b8307209621e22c0c9530fea22aa1d5c4890af90cc62d3864f0c92156c24480270c62468c19885a10b561a8c1988903074e0eac2c0814f02aa3fe44b6853f0a450cc61ab83308b4f191432780270b4e222e31884890b31169e4a980150046169c06d88ab0192310a442c1af185d1916322864f073122063aa86e490e7222c3fa890e90d302dc093485f91ea1a34347896c90b7404c3fa485186b63a4a419ce5f031916662ad91a288570da488641f98ab60d3c8f841eb8706308201bc0df0912457a013c02703f2156c1a780370dd60e640f5853f20023afc45e41eb8dd60e6400a802303d61b4c31280db085507ae19c81ea8857007400081eb804e395c2b9894706d214ac75c41c59d6e0e2a01bc1eb087e009c1a7855b002a008c3758851177e10ac2d3859901b61fd40648e5b0fca00dc0e28171119a0c0c626442b90a21bac0f5843f004e0d3c2ad81f9085620cc76081c5113645c43f24833887e0054011802703f20d3c0f588510856036c3758ec5177e221447780c90a5e3182215c35f0dd61894369853f200220cc21548518dd6) (q (ReplayFast.packedGroup 6 0xa1c48a86c08dd314bc46646c1a28e1a9c4ad86bf8ab60e2c8d587890f2202dc71b87c7031a15f406f8489024d1a9e2b584eb0976259444c855b07161f843c889430f8e2ddc2bd8533126518160c98829105a0a1c48a9147108e473442143a58062047c00083a5105d15e68218fb4874b0bcc0d38013034a0c4c04f831902da05c44738221119e0a1c48a9147122e244425d84ed0efa13ac7b191e685a30d2c1a6887e854b32ac68582a519b900c608f8319006108e68118926806308e4082811f05e600040b681710062233c4738287228e24440cc88e7119e168c2d68563122a245c2b784bb1f6a3c1427486a312b220e2018c1a7034a047c11c8175044205c40b682f303e20b440828013004203542f983a509e600c444188f9017e310c61d8bd1184a309c2c4871f081630e2018c2090f161e3472d87110af2181425d8031113e15bc8e6851d0ce61a1435f4031834e069405f8bd1185e30cc6128c2700620b5c09485bd0d7d18162cd85ad034a1a0c44988d5017e44aa2bcd0cd0e4621fa1d2c1050026008406a85a30b5a1a9c1d2888311e202fc61d8c4109fa309a1d2c1a704121e2471b8b7f113202fc6198c4105ae309a168c11f04720bcc168838f103a1e2a168c8830412156c3c887c70dd108f62b986a284730c4c08f4169892a15e208fc1a703560694881917302de27cc0b580a505a2047c11c82ed0f32181419983810d0a0af40b483a50036008407c838106c6422c3c488090fbe231c47180e5060631e20b4c81f10a620a41a687df1c5a43fa08fc16b0be6069c11e882d103e20d41b282fd069a047c42685331aaa33e416b8168823f20b417e836502d6047c6738155108e1d3c41e84a70d811d3e3f0881e8d8315bc2d185ad0aca1e5c32886f108d61a8c807423d847a220c1b28f6504110b4e32b8dd4847b0d340b5816f034e069408f86c106ca0bf4673874f171a347c6a18c3505a61e2411e87308d8306ac0d280bf186a30ec18186bb119630fc62186c905790b468b9816b0b4606944f9816f000216b40d582d111ce1b04818833307060af435189271716233a360c8e7117220bc0d3801b004203e4072907085a327cc417917302d6069c0d581a504720bb43cc83810d0a22e40728e35124d05a61c588010d81013685c8398800305a4026800106f20df419985a30b5a06ac0d286a305a20c5c83f42d1834e0c5c04ec87b05a2027467342d185ae0b446a1487b9af60b446794169809a00041bc8333035606940b48861062a0af40b79172872f069c0d28d3123c635f20b4c16906f216b41be85a30d4606946978d31072a347c35a8d2482d305a40f98397062e35f20b4c5ad06fa0de42d186a3034e353c6a683951a861ad46a3404d80020dec1bc837d034e006c0d2802110f6238c45388ff118e22bc43a804d06362e4407c885301ca31bc6388c79059a31b414f816918c922be0d381a5039a06bc689487b80020dec00d8021032203e41bc837d0b4616b443d86a307260e5c4578b8b207e20b2457c0130042035443f882901ca41ba43dc00106f621ec457837906f622cc1be85a30b5a0694351868d05f22e5c0d7885d06362e2a5cbc3931a712e4604f804c92c3238c33a896097171a3417c8d7a96d714cc8114b6586a208a43c244a389462e5a000c1a903560d6c000411f8026008408f80d4969b069c0d28c3317a207d46174001868e064400041ff834a07fa50dcd2d1a9607d45fd4a119a3e2fb40fa8d42809b069c0d2804c8003004c00d802101aa00024fdc1a903560d648cc918f068d27e63178361233127ce04f917292e30bd41c7496d8f160e624acc5a300363a9a44dc0130042035410990c090b3159c3cb84a70c463f5a302c5a3034e16b40d582e705da0e0435045cd9d42147a24ecbe9071d0e9634281a703562d940b088a71b962e6c43d434386660b9a159c0bf10b10ac630982b10dce14fc2a486d3066e182a158c333067a1b4c2a1860a8103222c04042058d32240a0f6c2f5225105ce3408f54815b07546d6404993da1a344e14033832205cc84f837b1dfa08b41ab8343217a02b41cd804905820af40da864b00663d444fd81a5074e3bbc5cf8959040a31ec0f68a070d1e286a102c54b0a9e14620f6ceef0c62152c2a78ef71fe6053c40985230e9207b44f9908712e907b6843897e82e70dec77e822d06ae39a45d1817303da38c40df804b10fa02b20f6c37b06ae0e6c024817304ae0b0c1168ba30b9200e432382b11ee500e613f803904f105ce3c1837b045a0d5c5d18e691eb2396412c85cd02e60acc10281bd0b9a0dec10781ed0c0a177444d42b3851613c40f6420586f60d5c11682591cb206f47278173117a1e0c75480f5040a06540b580a71cd2037c1598f590b9a2e8c1cd8c7b10fa3b3432a861703da17b428f8dc5074a156c24a849d06de0c8c5f5852b13d5127624689be874b09244f689c3217638d2102c37b06ae08b412c81bd1dfa39643c181731d52393c45e80f505663d642e68ba300920e6c4b68039174e13c42f683a50caa10bc4fc82050dfa189c1e4897109da28046d1849d1b89280612489d6874b0e947cf49f98caa037c4fc8627079225c24fcca1117d628024b6c37b06ae3d641cd864703d905ce1ab822d06f62e8c02482b100d205ca158ceeb00e607b2024c22d06ae0dec0248e7b213e) (ReplayFast.packedGroup 6 0xeac0f885a30b362dbc0508602802700c401783970002006c0128013034a0084365835f06c220a406a881f06024272017c031034a06a40d3802500360eac1cb865104b60174017800110523abc40f405d805e0e5c00081a5003606ac15e8135069e00c437b836923ba2132017c001034e00940d2801b075607c42d1859b0c0602841838b6e800300040c8802f00ba00040d38025034a006c1d5839703e2168c2cd81ab057a052c30186f90dee0284488891f0a5e07fa02ec35f066622cc017c8cf0002069c01281a500360eac0f885a30b36180c050830516dd000600d801300420004018882f172e27e406b4001804a004c01080011112035441780bf0471006e0ba801b034a06a401281f1072e01743288e310026008408080d5005e0bcc1ca803103350e56009802101aa009444486c1105d066e41a881e8203168c2cd801b004a07c402e86030142064c0b681a5034e0e5c32b8599020a0f9c0d486511c6200bc17985a9033616b4080891f10322eec1aa836907121f8444f878b093e021c72d87b9171a256c8cd8181016e02ec062813908d21c04047879c820300bc1cb802503e201742d186510b36180c050885d02e206940d386570b320bcc2978101069e0da435f410192221234433890a810f052c433405d804a069c0d28846805f0e5c1ca88b2803705d40d28171004a006c1cb86f9119e224c44481af195e069c68981f1063a0b2437589270062168c2cd8be517be192c301805d005e34ac1f380870bb21c6c080863703a5006e0b883970dee0bcc1cb838f0f1220240ba885d02da06940d3802503e22f941c2831d0ca21bac00d8a1b0d9225843568fde8d93168c0d385ad035615ac27586d509760ccc3c6401b870a0e5c01281f1034a069c0ba8be51126168c2cd8603063a195c32889550026006c2d680210d921a0c734837f0332219c06d885290cf128c2a68e8c90c718dc136485d804a069c0d2918090a7040c093471f8ada43ea1cbc397004916f6267803b0b79009638f88930049206e2b78e8a831f037c0c7471f8e3e218c44980008e3f1c7c43a834f06d2069c1c687891c6e20242bc864910b91c7e375871f10de156c018881b069e0da4778852b0a6621b44338ec10142214c353471f80621c7a5cbc1a9034a3c6c0004b9186be1a0a5c6c55b0abe256a2a5c33f0a961b9a4a5c3010fc1227e44f87e112952e2e0648ed30fe9007600e8be31a3a07f46a04b7781ce127241ec8091c6e20f40c5487b870621ea421c1cd18ed20f67ea87de906b00c41c7878b0f22396c3e387f5107a2164311884d106a3a243748842906b206c2d1859b034e069441a86030a662f825b7c1a7034a2842027cb55009e13b25a6cfcb1ffa1b82022c223008a087a4fdc2931ff5083e03d820e8b7b04a42de49f38a92151c76190531d1917062e185c10d9925a60bc885f213d25967a58468921f0dfc116827903c20d84487885f02f24352487c36106fe08b484f8e19121d256618181c4929f0d3c4a1c55b1de124ce2978ef0925b15cc4964241848230e247cc34b11f1128e2b484a290b31bdc42c48e18ad623822f9c36f0be513be09f84ee925b058488e41218ac60482158c6eb0561245e1ac90c8920b158c7d248ff86be3daa446c56d2379115e19e888c815f115c05742dd86fe0b7247cc2f5206523d619d8bae91e30bf47cd44e18ae6138449d892a91d715cc49586e491cf15cc338c35b06fa239a14ac2950ce1239e377892d0e19238e868878891bb1bac7f241c5838a15ea46ac6ed11e9232e1b08fae918f034c824423d847a411245cc561235522ce4fd8000915f0bd41439126914f0d3c1b481f9071a042471d489b869e04fc8ee489986c22dba018c03111270d843129198872f069c0d28c8502ea0e5a441c17109d121fe2af813f06061c3a159c353039d08e60d381a5185e30cc0f98c348063000474f86f7020a226c7de8883034e069401882b3047221fa159cc4d072e0aca441cfbd020a1bdc44d82f300620e5c43fc2b3188521ee2b886e690c30c1c3f0485385fa2182423d13d075520b61b4903a903b0d3c2b0818090031494126478d8d420bc23a7c2fb07150c9e8a38e5b064e3dda38fc19310351b0605f8b4c815b0c2c05643a584121e2471b8b7e823f15c408f42d18ae2401211ec7891c6e20242bc423982ea321208fc6f10f2d009608f8313047a08e41d282d1023e168c3aa8319004917ce0aa894e804b009400d816506d20bcc0ba81930d4e25942f988f88d4f0d3c35f45f38d1e055448a8d0d0a56237211ec2d1047a047a2bcd0af214a3fca11ec5a30b36069c00d85ad034a0c4c18c816d02e21a0c2b584bb09d2410c2d185ad1f6a08f428f4239874a0b4408f80010b46166c0d3801b0b5a0694189831902da05c40ba819311ce233c3418221123e24542b5855b122e12ec27482390be615cc2bc45f391ce168c2d68db1124d08e648f88e70c02241429986eb04710e960188001105e0b44339811f05e6069c00981a5004203541898175105a08842f98601106a0e94426853312d208221d2c3650dee21643a7883c85a30e94018811f05e60c4c18c817102ea0b42302c56d23950b46302836905a200040cc86c111ba232c1c58f010f2205543e386a70dd22352360c3690d8223e42ad838b0f161e4472d87c7219a46d435388ea8d83))) (q (q (ReplayFast.packedGroup 6 0x1b4a0dfc4990d3a23ec3498699073a0e84141895d0abe06fc7728639074e0ac446f835f1732017436f88a10d9e15b41aa860d129a03242278f410f5d0ac62af8353050e19d417c813f0f9221e2130c28705f2451a0dfc499050625742af869d11f615cc3868921069e214c1b282b10a8615b44a6820923561f843c580b71142396c866818111be04d40df82310c32182a0dfc3610d320e9c02e862b037e0982158c4990ae61c3449088530506257434e88fb0d320ac41d38365093208243c58e5b219a237c00a86290c5622843f0894c89c318e4158428389321a7447d85730b4624841b288530ad612ec349869905061b7c772833906c218244508029074e1f84366862912990a0e24c85730d0a1a7447d85a31242214c1a790450f1238dc1b2856b1d7e063446180df070605cc7ee88df114223e43f081cb129a0a0c2708337111921e61ce83a3027e136242bc85711bd21d61d183a10d8a1ef2439c09b21b6024c009486f846208bc7c6486d8b921a0a36fc6df0595217e297891290bb14ac2978956906f20dc36d485784920644427485389320bcc17e830311f6416446f484d8c7a0812417c6eb1d8120a617e830311e623fc46c47d987460e8479f47d18606237a357c96309430e741d185570dd2128430b87e50d5e45d230bc3a3074215ec30b87e3064a1ef23dcc62f1cc613947ab461787460e840e2832b1e7d168e2b585a289ab108c6fe44a187460e7c2828e811199126626a8195032620c424c89290942241c24987d105a222ea24cc499032a1f641cf84d50942241c29686168933126426a87b88fb3126426a84a1120e246429686c507460e7c1d0868b0fb1120672284808fa30dcc4264499832a135424c89290fa2064c418882f1226157c37ac3a3073e0e8441480e706561bd2417c92d105e23a23e8c19509aa126449487d1023e24323e8c19509aa128424589068933065426a8825121a1b1426a84a1120e064c41884990ac21f42428cff3106f11dc85748258ade20923e8c39d07460e8406087d0906b10dc00d482f86de20a226ac4a109aa4494428482b8dee3b1226dd1a707bd135641784db09aa14c429684a7032620ac42247b38ade3c1226ac4d5105e136c1b48193108a129c08f88550f6620ae42486f70241135641784db032615941d186f71fca188c1af86cd09aa20aa26dc4db106a20be249885e904b1bdc3cb43dd87ba0f7c2c9800d079120661e4890489b720642b886f1200212840c984da903f1bc41ee8fad10a5136e26d882f06d22094245884c89b7136c41b48198942206442e893d0dee215c090896b06d214b42458829178e207a42bc85d094212c442b485d8d8a0e8c1d0856110b921ae37b858a8f6714b43d9485790ae24f242fc3691051215e4178854903320641b5885f032621142508857125d217e2ae86c507460e8442ec7bd0e6a3edc40f4857893220a607388289033128449e8819105f126441748538c7a169a395c72b02ad21460c98836909b03cc414483f867e0ce41cb4835832620fa410c383072d1efe1df902c89ab19cc26a47b78cea13523d9c3a3073e187e34590911f75136e247882e895b1eb422744a18956187c25088390f7d12861cf83a10f6e20e43768489094212b441a80e7107e136c412838310f60e5c3188361090220848b887b2906b0da4414482f873a0e847db85611bd520a61cf83a11d3606323dbc3690c3e1edc40cc19310a91f5e71380288f6f1edc30f80e7172a1d0c3a38e5b0e261f5c4a886f70f2e3f9431188590a920d7c74c80b711ca3e544b147b78c3e0e7c1d08489095a21540738e9b1729187e37b8819073e0e8430f8489094212b43db883e8c3f20a441783770d8a2e543a1855f0c3d20be4178213105204142b3858b0ade15242a38377032a20d444a8913108f46145ca483587723a34761816f234e4082417c8190ace162c2b7894512820654762890d237e234a414c1930ace162c2a488190d8a0e8c1d0883f1fca188c1af8e9910562114866855f1e5d206640c86c5103f0e8c1d081931f7a20842b08f2f0fe9206607386c5215e1d0c2b0861e8faf0e7c1d0848f09051ede07384830f6e1d2c85747d19e9e112a3e7ce370e921e2440990450d6a3f7a3dfc19512511ee60ca89188f3b02840bb478d8872052237acbe70f7d141e1d1839f02aa141c3e8874b16fd16ce347836f02aa16ca30bc6170f9e46ea365c381072d136e079839f0742122424187b70e963afa26bc4d70a6e136a364c1b90bfe0892360c37f03aa09ec11e834105e60ba2356c28d123519c628b866b9cfe0aca30fc3a107461e0230bc5370d1614122e5cf2702f9116622c85ca861f0dfc18790028b5f189c73b45178ab2145a2d6ca0115a90006000890e8b5300044b445a3800219c22cdc00111cd166600088ea89c3000427040818002020204ac0010129127e00088c88517000414543a7800224aa165c00105950e5e00088d4872b00041d340d18002034211cc00123f5005600080148423000433541ff800222aa0d5c001111506a60008ff4834f000430b41a5800221f20cdc0010421052600081488203000443c40d7800221ca06ac0010c3d0176000886a8063000442f402f80021f5a014c00110ad009600086f480430004428401b800216ba009c0290003009400083070026069c01281a50036) (ReplayFast.packedGroup 6 0x42bc0fc86da864b27ac04389b506b60dec1a986f921920c447e889c085631be4192408793d6021c4f4835f0562264c1bb839d0dee3f941cf439d86ae1bf419240878ab615d44f582b113260d541bb839d0df227348a78ef113ba14bc299862313c6021c4ea439f93ba453c4e6439d83320d5c192c31721910b2e37c819885630ddc01989cd069e0e343c48e37101242bc36d81f91f7a27a20fcc47703f100ce18b8032851715841bb88b90e3a466a0fec33d1e9907d63a1880d0fbe42d4342814f014506fe37583a8821302dc8d540078b421fba001c1f5021206fc2ad80030fb20c942bd87e51cb6060409a87c9000e1fbc3c9832b097615ac5e684eb0d02239487e839e800f06fc2ad80030fb21bac5e64003821207d425d856b0006001c2b98141206a0024368867703fa240c10282b083fb0b2c1458518801315cc00441418ae612ec2b586cd0da619f4004c3330672166430486e6800f07d40018ec50ad604240df87c911ca14cc49e8007026a3b244a880091ff21b4c49483610606186445440098f92113a003c7c91d8a23941a9856b037e156c1ce83a30742060439a8e5b0f7a1e2c1958bb716da43f427290e91251000e37583e3021207d40fe81bf0f92156c2998003127a035c2be848d12a1000e1b481f5098e042427981bf0ab6002400380030fc61f943f78e371cb61e4c714818121fa2efc395814087c71bac3e4839f8df224a20fec56b0f920d3c1a981fd0dde05cc47241fd8ad605cc46841f5837e156c0fe83e303ea0c941a7839e87c707f40df855b06560da41cfc39f0fb107d60fe81f50dd610421cfc1bf10be1bbc20841f5837e156c12681fd03ea07f40df814f0ab615ec3f28e5b030204d424c81990dd606fc2ad857b0fca1f0c3e4839d074624a44b186170c26134c17988e50ce60d7c4a3890105f621dc04f817683eb1f24377819103e907f60df855b03fa2f343ec41fd837e156c0fe83a1074614f43c983e308560e7a1f1c19107c50e7e42f81be865f173c1e241fd821206fc1f1819110be10447608105073e2f0c1ce8bb7065e0cac0df80070006163c2c685330a5e24bc47680a1082a082417e8b51179e1e2435887f70ef207f416c44118f921ebc0df43e38dea1b7a0fac6f510a904260df855b073a0e8c084885d0fb215ec19287e50fde396c3e18793030204d431581f507c612b448c89570c2e2efc26982f311e619cc35643e3837e156c3ec83250af61f9472d8181026a0cac126814f0fde1e4c3e187e30f960e8c1cf85070a0a1a141f1891311da185c87e838105e63d9c46b43e3837e156c1ce83a30942184c26988e911a219cc1af894683eb06fc42e87c912521abc4b54109837e156c31581f512320d3c1b48829071646ac30b87890f2214cc71b87c7126a06342be81091092028435f41f58c5606fc2ad852b0a0e1f64195832503ea3ae447441f58c5606fc29585070ab61f641958325236a1fbc3c987d10fca396c0c08135073e0e8c3f187cb0a0a09340a783230fce1c443f487a711fe211487e81f501ce20c20fac8ff037e0e741cf83e305e60c4c432884f03ea241c2fa84110d86125c3398605121907d61ce839f01422e245de8bb1169e07d40fe84151e962df2427c39f0a262ef21f1c685073e0bb43ce83e30dd62f0a422c325065606fc2ad8eb911a11f463e48929120243f447f88e48deb06fc2ad86f48c5706fc2ad862b0deb125437a462b837e1f242ad862b0a561f643e8819110a91f463778bcc8f9306fc2ad83a3074240bc40687430fca21442be444f837e156c1ce83a10c1a189422747af8a5e258a36fc1bf0a5e211234ec56b00521b32315c191109112b64ab861311b1113e45480c90fea12b439d41bf8932113c49081bf12de0d3c1b5862b05e63c041cc90a1029e1e243188e37101221d48578fdf1f76157c2b080df0d0a1a344b3895d129a23ec28f8ebf11861a4e3f680d71d2d18ae24c844f124218ac4388307037e25bc1a7836b1e020e64850814f0f1218c440488751fbe3eec2af85610d0a1a344b3895d129a23ec41e851f1d2e205c2f78edf127600a2315c499037e25bc3158649118518ae24c862b11f6075424c844f124206fc4b7834f05d208f414687d08c5712642278921037e23c44b7444f832212644278499089e15848e4894c889f12641d083a3037e25bc362853d0e96421a0dfc499089e25740df89670a5212643158921089e257430988568c571264227895d0abe06fc4b3839d07460d3c1b485290be623ec1c0861311be0d7c146830d0c561cd43e0818109a604d433989468c570e8c1cf8e370f96062c7c385048c270e8c3db45c986b61bbc368444f893215ac315892106b61bbc3688ec50cee237c24c86ef06b61b447fc85c90c1a06fc4b3839d07424724451861302022534450863d0ac20324040844f11f61ea43bc89528c5712640df89670c561a4c47d868f0dd63b1446f8699850e3f3a349c4990c5606fc4b386990a5a24e43498e3709321bac1b48ebf172a230c427808b0c8212bc34d86950202197a34cc499037e259c1d1839f0d3238dc3e585050d0a3afc46186eb01151a6631586938f120e3a315c49906060bf446f88ff11f518662b080c906d246aa2d1c4c1179106fe3758499037e15cc372837d12420e0c46188530b6d0ac6373854b066606a42a982838c0e)) (q (ReplayFast.packedGroup 6 0x1675888c5000917a6052860110ed007607989a8800b3ac4451853f0a82001400e855b0e3a15ec3f18e3713e215ca2d7c643221515ce75f89a8820f1acc70e401d9d6200141ac85730de61c3463d8ec1020e0c6c44f85af085a17442e1801d12fa25d41308b9912e516be2b98ec116990b7e66781fb196d015e34b9114800b3ac442e86130c7200142d780191ee601d42f440058c723ac442e8613000a1b0c3c6891706f608b41ac8eeb00ae18fc16f809d09e2147c787908282f317a403a913b1ee605e22f4c91702da0d6404e803306f608b428f87030cd9006648b837b045a0d6477580570bd20b7c019809d1d5213c428f80190cdb19b463f83468d8744ec361803302f118e63098eb110ba0d6487841078c72041a44fc35902ea31ea0f4c1e91f96178c32d42a38546133c55d45d783f6175a309c85d0c2521d643a851e8b0317fc00d42af86b20abc1cd410786fa1662071cbf1020e30da070c0e301c2160244ac6d30d9e15ac2cf48778636088a3e8c1e310ed02e611683590fa1001600280b90c1a2e82449c36f22b9223625d87fc91170d04099885a911318bc7318f7d04b921f62b9905a90f7165c737487984be197411891f690ef1a7c176487589821a8a438c3311cb1219e035806f1f69069e2b581a70daa182c0144865868208c4175885f8d2e006a14ac4c1052901f61eb807c90bb1be475848579d2e3e44176416382c627ea14ac69705291f4673b87d104b521566a78daf03ee34c228ccf6d0a3105e611683591f7239da097c179025d07be73c81ef0a3d214e14b861a909f4214866484989c20e9c00d863d1205211e207840318052116079915c908714bc59041738ad605ca3c6c57320011c763c6871c90630d745c04829874e240a03cc4bb0a3201e47824821875a11a23fbc56d00291fb68668e5b0fca1ba2241c435091a120a141c2fd235506a614181a88fd32c848668acc8fcf2c348668ac28fb317fc32e47d180963b822d0c49b0b411f2e0bc908e8f930c645ba47c79d7e267217dc36923710bd617d82f512e50bee18082fb13551ebe2978a908f4f06d4718478d8a5e19244d140dd816e03723aac36b0fc6391c3f7472b891a276a38ec52f13cd1c2e2a08f5a8c5b0a34178461b8c5a186c00d46698c86196a2f8c36b06ea46ca1edc3c123a5077e1ed81df0be10e4e0b085f682bf057c1c945a58c4a399a28bc43d0b4a1674351439382b6004a1bcc3d708510bd617a8974803f141c087835b0c4a10b4334809d003e399c86490c3113102761bc9134803f1c2c08788a30ad6141c109855b004a0e4c0128507042619a438586a5021e10b4312835b062e33c41cd833d04be257c76e81e7003e059404e8afd013a145c543470b821e228c29f8507085a0df4101870d0dca18f418887548cd3043c451856b0a0e1894109855b06b600948739121067a0df412d81b5072719a424d83928cd32bf456c826116710e4e1c9857c8c130dbc2c8c3532051141e37c810e895b14bc19143938fc61f944048e5b05661c2c573431587260c5433443498356022a087c199004a3ef437b84ad0c46129c7f2834906be043c42c811f0a4202dc1dc871d0a0e0da42c886088a0f141c51b8a650e86396c7ca471d949a2c7459290b1210d043e0cc86f7095a129c42c8fbd234e0f7c05b811f1fca0d7c012871d06d21cac3c6810f23d62b4c357c0e70d5d043e05b802500fe039c087478d9ec21c92395cb3501ce3c7238ecb25161e039c1bb8f1c8c131e9c53644ad8f1a00940cc8fbd0c1212b41b4871d108e1caa256cb17095a2c923d3cae7064e2d123c6c02503323ef430480d905a2039c491472b895a297a38ecb3f14da030c2479040864f0c0c19387228e3307843f644a39d12128c43391a70f191c462978a648b231644845470b9f3a2af214ec76506960d9c114829d21ed1c1e09486fe8e030d3472846ff82ae1bf6163800a8deb2c943468af08dbf0d4c0c146db869e377228bced51c6e1f8c28b46c392be3b6a357c30321a51ab61d7844a8c5702dc79b43bb877611a230bc5810b19184e07f80e7190d182606080bf14bd168638c8ed4895b123c07384ac8b23437c3c4400380061c2a005c0030015163e00186fe8b1b000c2c8458180061c1a2a5c0030e01141e8438a6c8a0b10cc23544d3a15e2f6c08844ad9cbe42ba250c5891bdd12661d684d2889f189c744442b8c624282208c8a70b010e5e1b08396854f1fd409f8287035e0bdc15343e3891a0e8e21a8ebf01e618dc24243a18f1608221cec36b069a4172171d1070fc9021e0d2827e804b0b8c4e6834f06d200941b08087073a20844d2839f9fce0e321cec19905c7009404386ef073a0b8c4d2439d804a021c377839c85c719042a583831ce23f74045835922420b8c7a1439d84ca0d641be9121073625fc07f831101e627048308842804b00944e68993010e0c944d282d103310c961b491851d7d00964c98087004a27a42ad802513d247244ee87f51cfe017a043c9eb010e19244d242d586ee1b1471b880905aa1cc2027c1c11f1e013a174c28d06160ba2043c087136a27ac1bb8353073a27a419289cd071a1e243c58e5b219a278c1bb88090db618c47de86f71326453c4ee86231fca24ec253865906660cdc34e85e321e90e7604389b506a627ac1bb8325139a0e343c48e371012) (ReplayFast.packedGroup 6 0x24c41a5829b237e4224491429185222d1c10b8a1c875f0ea42b5829b085a3c8431288a685230a6c7908673013e0c4c36486830cce3bd45a385af027e433459b87390a620ebc3e284d6834700fc2b082c906960d84312836905221b1418188b9208a1c3c42e80b7017a031c3c4813704be38dc11390af0e6201840d1854b0e5e46fc0ab431586d222e482280b70f1207f412f42918dd60d2c55a83030b6900e619d8341052200e201fc315109a186449a8a4314720d3c17e886114de10ac01f4861825e1bac5358ec50be6299a145c28b157d186614d91170c32290c4308a6f113b0d2c897803f04ea08f2430c12f122a29aa30cc29b222e1862293c4e10116400429f8020862b21341a783690a4e218418a8a39061a0ba4471830713e908d62fb8bd91fc61a140f186dd0c6209fc8158235028601744a348618d8a15841a7836911d222748df910f060621743c4870f117238dc4048435027604dc09f80bd215e1f7c3de80610d0e002a293c34906d229bc49f8ae911fe2d1c0568861143902b6186828d06fe2e3c0ea80ad0f322cdc8c48685029e149c5a4493f94de23a61b482ae91c7238c1c5484d909a23a455a8a2906d6453a490c36b055e28a20c2c7890f161cc472d8765050a0612474c84d127e1924537412b8d8a202439887df0d0e04aa426c6eb109a23a45448a29124229f4495cec50c2e2ab42f98ab092432a2406487f50e6a38dc5bf8ab11092051c55648e9909a23a452186eb124228e4762861714ce17cc5354921922a29ac424884f14cd212627086eb109123a64268ba511d1244648886e09093233c4248599074e19dc8bb48e984520d3427086eb11d20d7c3f08b8b12360bcc759860d035a027c36782250bf60172474d1170fc1213627086eb1d8208dc47986c3109a245c5588a7d12422ab2426ca3914d61edc53346c389c21bac34e80290c3a24ac080469b91d23afa30bc6eb109a1b0a11bc4e10dd6185c77a869b046d23de56d90cd16750e7e1a78369073d085e1a7821687430d3c0d081a311ee1c141d04953879e10ba0fec34103f9010e0218bf892a30d4c872494d86a63e5433a90c6928b2c8c4a0cf951f7e13ba49ec0f50025236648f89fe828f051c73a8f94915f0d8446c4147827e22ba021c54b0085050e0a18147002522be33a88ae919f12ec46749398626437249ac369229d21c60da831910e1223e5568a7d0606433472e838e8b1f054c2c7888e925f0324527492b83563ce23dbc4b50a521eda494c30713fd249e0d081a30e61248e5a190cd15c924862778fbf1f2d06f60de8012923f0c1c1c446ad8aba10d424586ac8973157416e4003800612e2488c5df0cb506167d1818491cb158c27547bb91ca2dfa01fc3690d1a0bf471a8fdf01be203c40a827d0ef61e4c0e5803f05b11d3e1b3874e8e7b03ac2a246358ac20dac45c80c7017a0e6438787890c6738dc4048545a0d2244225bc47f186d112e33c8100862b1fd439a836b0e7a1f82180c1010da50b7636284b50f763eea157c3030fc1099e1338788842f43341808f26817308b41bd83590df2228c31285a5042e10b4864854501720abc88990c505ba0c521d8c6330c6a11dc25b83b10895246e06490810fe924667d9910e86931bac1a44917a10a1fd23c2c3530f09244e2b0919a922342d485787df025203bc34686fe921f16246e3490d86c21b5485990c49217037c5f549079bd2382c2028c149207179c74b827c920310c42f0842891f7094419845278a4e3f0247cc5f31629185e37584e10c2e23ce2c988f2846f1a540d58101046d23ce31e808091db3ea454748eb937e02fc51f48e99c724362473c35918f50d26270864120020d2429f861d0b82196a453cef5114e06aa472c7491026425246fceb700bd236612d90cf0da9229e2e885c3114d227e18f81ce8b532dfc51e44478fea26421c1c3831dfa08b41ae81eb1f9203d42d48031088e22d2386c42d1146138402e853f0c7a1c32309c48d0c251e0e119889e872b1e0c1ca854520ad235e3fa898a91ab1fd451348d38c4a1972468c9e12032298a467c56b206a0502466c3370da506ee0dd8224858b017416248c98062169243ec63110f9230e31f9096913f0dfc76c471b895e18fc44f458f8b1e1c6a3f5c0f501ee004a0b1c1d50fd60f52097c6eb0f1900061bf822d06c2169400080cf019603dc009812f02c5085e1ad90c906f608b421688990b4a189446190c5042e2282461c625191922ee00081190b4915de2998576916712348e848ab96aa3e24274437586ea1b148a248a99cfe017a453c25d1143048c331411d823a09a244fc5f90cc11db602e8bc880171db4005405b8182016a43bc0c10192265a3dfc56b0f7d05e624a8178803b039c00e405f8ab2017a3ecc6210fb121263758848856f0adc83344d5882e13522d2c3610b49007e002801e841f2d5c10740ad86fe02b242ec3691e010e561ae8394908b0d8431286d48e3b0d3c778470381e60c8a361c6eb09c20d7c30b805d0a821b3c30e8101074e2f22336c55b069e071231cc48d09222c2a30bc35f00ba1b421d9c7f514a10ec61d983b10c2d0afe312828d0f4e06d4185833d04620afc175869f00b9184e1b9884488770d9c845423786be19fc367421b84363ea20bcc48d1391006621d8236800b3ac41ac800510ba00cc87881790031))))) (q (q (q (ReplayFast.packedGroup 6 0x12a407582078c461bac27088dd0d3a0ccc31e86e30bbe1962075c027222e081c0758207004e246454440eb8d8a0da41a883890f1642fc3c48e371c92099c87b828901d5081e1428ab48383229c01f8919122a21344248b3c809f15ac4184027853a015c2b58027152a013c31184a90556282c0d782070382090e2dc90ec840f15ac366865f0cfa19dc0d241c1941612a4311856b0382127c0778717012203dc0f08be50c9609f20e0cd231416188c2348e89162217d4693864b011e34ac23981b0809f0d0c013829d152a015c58c8561019207045058305009d045e07a902a809f2c6421a84c7009e282c1cc8a0b035e2c641bf83511a5234c468f8c2f0c22183c8d785050ebe1d8c3b78243100a089c08b81cb1e1a081c3558d2e822f09e413d81170c962f92282c377123a1b1440487bd1f761f7c59186870d1205842c68cd9025a1dfa1ccc1af0c1a070c1238d310ec61b1c32888091a5a349c35587de8383171c3fa402786860a7402b83510ad60c0c01386230a0a12a418183510732013442e90a10f121a140a786311c6e03bc857871701be00340e087190a4627da282c4a90c460da42b58313073221743c4814f107a03bc0ed8716804f0d0c181829d00ae1b0c2b58861007e443c0138771009a1d3c3c784bb1426072c3b088ab035e081c3588d2486870a7402b86c306a215ac5938ab5109a0da4181837f0c4612a41558a1d035e0e1c3c4878b1c6e1d940c6818b01be053c0778717012207840938279016e411a155c4a9013e0c4c0ea90db2072087438b85ff001a072214ec0570d86218c1424293866a0d0a077c293028a3f0a075c351215e0a7485a80ef01d6031437f428592222c9a02bc19100ad051e143894c80af015c88b814715962afc570828514fa0aac7cd8ae885571bac3c685f315c90a1688b869b1595051e1a88057222e051c1428b1f164e2bcc33a813f050e1a3415582bb0edd0a160a38057050a136688789190f16441c5814285961209845a3414780ae445c3758285028e2c7c54a8af30f1a0a1c29c8b22828f0a1402b8147025e16ba0a3c4e10dd6136431184a90c0a23742cf833311b602dc0a38b03122a2d0a0a3c1470f6e2c1a26cc03f115d0a161a88057222e08a41428b1f15e619d42af813f06de0a1c155894d0ede1dd405b892f0e621e1c58c853b09b2188c2548820850b445c34d41a38b3e0ccc46d405783462b2c570855f069a0b241b4828515d218d453e850515ca015c26b88d910ba46ac3c580bb21a6396c030859880af0dfc04f831303aa40e436080570bfe0692282c369069a1a2c29491bb1f8238d440a814f01be1e4c49c88d8850b1bac270834914fa245c56d826d0952181431888e88347244c0d186230a0a0a1458f8a95164e18648668a0b0b8f058c39a4285850a0c0c25483510732223c85087890f1618c471b81631cb6197485790cd0b8e2854291c47723850a165a38ab5060619d43db861922462d2450e828502c20c4c3cc45058dd60d247608aad0f6e2ac20d1c1a3109a21842828b1f163219d47cb813f0e721dcc3e28ff1126e282c5c78b108a0b00fc43f8b3a83471bac1a48ec103450bc60b08f3708d211ac017854d05d60bc42918313102d13be2af894109de12d405b87c10a0a1ef2489c9130c920dcc1a88b27168e0c0c6b1491384ca1bac27083811d8223cc0d186230952181446d80b71222251458f491186061a6a474d07d0101236e79b8469005e1b920d1c8af03462c7c4978944915f2cec3db8b3c914f2bcc01f8afe90e3282c01f8a1290c32a544908aa6909b2c9c01f8b4084cf0d4413390d89063188c25487168fe71bac0a046c38dd6138447986c282c70ddc0b1477183aa1d3a0b1ce37101242bc85a80df029e402c82681628e9f0d3c11e471781a20f0a382ca39237e29aa341ca4f125e3e02314c4a516f1186633a813f219a39d47f8453989de1c5c4a843c388d211ac1e1843900250a7672d91b102fa14e414e45a38cf2168a1edc67d07b51666866855f11b646ac0c080c5027304e437f44d7860624a218ac6290fed0916114843b0fe609120b1c37f02c50a0618687a7036a20c4140822f02850afe01f81a305520afc5448a7d233a2ab42f98ab10c2e23c455a42bf8d060d8431286eb09c20ea4216853f0ad60afc02e863d12210afe1a78abf15c23afc2f987431c6e2b9472d878912261d3c05b84d713fd0aa615f86190b32192415442bf8b320da41a783610c4a1a0c55a8a7d086a0c3418a84b9060e2ac44fb8161057d1a0e31a864906d20d3c75f87431c6e396c3c4881d1226247c09a80b710e2287231ac64915d1166631286eb09c20e0411b83a9085a29f429f8ef5086a1b9c0d586310b31186655688ff14f90aa6574919d168d0a465b882310cf2208a0c3c5091ade061a0d1c29b007e068c88b8291085a19cc1d4856b0c4a0aa42d7caad04c22a22154c34b109e2c0c75f87431cb61dc44898fc5055116662e18663091223ba26bc25d04be06e419e859885230a6c0d19117052200fa215c7710e0a089c45742918dd62e941a583610c4a22e482280b70f121e2c12e825f1cb61dc40d68227219a0a4436282d5074218d4544429196122d1c154856b0ce621120d1c03f03460a421d7c1ab128217447d04291875214fc2b5829b085a15043128361112a0da41d78291221e) (q (ReplayFast.packedGroup 6 0x6445934147804e18941b086eb085a0ea429f856b200206445798b1f152a03cc0c38b230c2e042405b813b95e62c7c88b81471595042612e825f0ba20cf435440ad804e00040c88b270d86138411b86250dd62c7c565842d07523b0477a83af16450006000802706c202b4069862f1cce23745848ab501d70bf42db40ad80020da41c28027015a2d045848561057e0bf408485a4815b0e1401386eb085a0ea4339853f0ad6400415f8aff167617cc0f68b3d0c2e2b6a000c34f004e0d8405680eb01a618bc731856d1f5e12a446e800106820cf41188ab505e205842da869f05e60baa075c027000204ec4178b40815b0d3c0138361015a034c31788dd1cce2ad42da8303060e18d48258a1c815b02b4075813b870a0afa075c8bb004d02b65a086c3046e22bc56d403f81e62a52013c02706be00fc46e91c9015a293c53780eb11e2290a075c0ad007e009c1af8b870c4612a433988dd14de42cc53391c9149e0dac2af813b14d60c340b0818f0c9228a2056c0ad004e0d7c01f8b870cf219fc3398623216612a48e480eb163e0ddc2af813b1646192454a81a5127619743fb85df0bc60e4c13e890b15e503ae07584f3015a009c01f8623216606140a988f11605054e013835f007e02b4362836b0c460e840e18355170e19e433f84a911e2054c544891f0716069450282f31276197404f882283870d54114843b0f120b540a94185815a009c01f862321660c340b0818f030a19245564185804e00fc1868161031e0b2427980ad0c9206120c7c35f170e19e433f8623034a1f4449d87f6830b0dac1aa88c1071a054e2af83550f121e2c71b8e5b215e42d48cd818100c2031405d813881d702b41b580eb20ee42343ef40eb804e0c34056836b004e00fc31190b301d62d0c3458fbb009a20541838793142a10ec1748aac81d7157c056836b06aa009c1af803f170e19cc254862301d604ec55882e911c60c1c50c413b8a5212d47dd82dd101a10cc3e1849922fd03ae1b583550d8a08a421d90890f121e2c0c281811c6e202485f80c501761512056c02706be00fc46e862321662d1c2af91c9164e15b45c386790cfe12a41b480ad16120bf410491ab0f1202dc71b846b086e0c940c687f701d6037c0d2918b04f902b6013835f007e237431190b3168e157c8e48b27170e19cc254828d061a02b45a48f5302c204ec05b80d123363f8c72d8ab50f1610ea09dd1c906be237459386230ada11ac21b83250fee1f4455a40ad86d212a429484b502760c1c50e80ad064a2ad209dc55f23560e3c05b878b08d21f0c24c403f827629840c8803f149d04ee0c8813a82a30d7c47a82c4827704ec0c78af303862c9c3468b190d8a0dbc48e8027125e15843fa87350e761cfc71b88090f5a2dfc0c590af0dba2c8c0a9815102e62c7c21a80ed07620eda0e1c02706be1bac30b8ec516462c7c0c380df01e62a5404586410383149c2f6827c831f04ec58c8027061a08dc5938377051a0d7c3fa87351c6e20240c590af029e037c7258a9506fe08d209dc18f114e0bf47cd803f05fa0da4013813b109a3b1430b8b3b0be62cf20c7c369004e00fc4a4834d06be23fc1868237167621342af86c5031e0c1c50982e9154e08a4844843b030a06043c480c5017618ca0c7c36912920d341c591ab0e1e013442e8789018a02ec342814f1c6e20242a28f5d154d04ee37587e1168103ae55a8a890dd624aa02bc2171425009e0c8802700ae12a451c8a4f06060d2c0758a6f1232443c382804d2142290c3c4878b02c21a143188e371cb642bc86680df14ce147c3248693145103ae3758605040e19cc53381ed0f6e290c7608a6a80af293c01f8a60804f06440138acb00ae03ac254820715d204ec88b91188277009c02b8acb01d612a4103863514fa2ba431183550ad60aac26b885d047a053c0f080ef009d03ae565803f15b5009e0c880268087028404b87dc804f009c88b805701d62474579836f050e063c31184a9040e2c9c3468b65152a1e1436c8ee7101e2c8c3bd84bb01ae0b6c16c83db0396010c18e8a0b04860eac0d7880b1a71010e0a8815306de1a3425486230db2203472d822b040e0d4408281f1013e010c0be81c10276163c5fe41c186de1a3436c88130e9244bc857833301be2e1c46190f2808708ac062823f0085063e01380eb15e60a1c02b911706a215ac58c80c90382099c18e8871035e070c0c7884d0d1a092c35284bb1156347a125cd391de6312a0c7c56b0dd623340c741c3863a015c58c80c915e60dbc88b860d03862dec1258227050a063e42481eb031e2c8a133cb1915e60a1c133860d04f60a16426868d06de1fd439a8e3710121de4853427b8dd61384320869d0bf6196a133c267109a1a3458c836f086a03242b087f50e6a1cec71b88090f5a42bc36e84770899099e42489151645070602b80eb004e445c54a8af3050e0dbc0e0860d04ce21343468375101a4192133c7f31d3a2c8a0e0c22916320a1c1b78351122a2c8c424884d0d8a1a0a075c057004e0704254820701d6188c88b8267063a090c89c8a05113a2872133c35104ce0da41c48789101238dc026857910ba1a1483b81d903ae053c06b85cc84cf027c254820706d22c241d28b49071e12ec3c483db1c6e063406f88c3024e02dc2e581350efa19dc01481a5127503ae02b80270382) (ReplayFast.packedGroup 6 0x974113822f11120ad40508127005a05da03ec02702d20d7c46e86491649009e145802702d101de14881da804f0d7c31181e1170e19fc7a9855b0e3a0aac00f8faf01a6032c12e802710b612a411782510246222403b8f75056a057c048806900f90aae30b82918c923afc71b8789087614bc534428b82d2185c1b981e1050a155c2978702850b1924590422783e2007a0edc373064106de1b9870282d305a40c880a314e60da40db80a314e6089c0b4834f0ab60da44568a7b027229e41428a7f0d8a23c4538816103b629dc02f8435091a1f8c3f287bd22be117471b8e5b0cca03c40768e29030604b4063800a83b703bc1b0818f1f5e013c0ed8056850b028c456813914f2212453d4139869e156c1b4852f0dd245540e2824d0fca03c407682fd1cb604e40c1422782d2028c113819114e5089e1b481b70146287c4568a7b044e29e41428a77051322a43fa428581460da406b8a750a660c82113c3690ab614bc37491550cda09343f2806105fa396c05d4169814626641138a1f003e0a14539855b02d21f8c71b880916fe29c418891bb11ce29fa142c0a31332089c50f801f0a560da42bf422781461c04539855b203e396c3f2816914f6089c2cd874114fd089e051856d0ad629dc53c849b1fd507f60c8801e814707f4051819116c64724295852f003e268c55182271449028e0c88b630df24724144855b0af61f9472d87e3101238dc1ab80a3050a027400f8b7f23762a2a142c28523760a42144c55b0af61f8c71b86f9046e185c3869179203a289c5bf8a208147156c2bd87e51cb61f8c71b84f3000a0a141bb90230b6242bc85a868500c2053c0518a85116202ec51041fd83fa0a2c144852b0a5e2aac12188ff156623c4543428b82e60a2c3d742a99c6e202441b428b8c2e05cc2978aaf0ab614bc0b9853315360a2c05088f1150a0c340b08177026a38ac387829d8e6a1ad415d428ba3de268a0fec1fd05150a662ad81de8517253c145429191aa2a92145ca9305161f8c8da91050ab22a440f08a8e851738dc4048b7f23762a0411b8a9683fb253c30b817306be3d4c27988b715222a5c2ab86e906ee408c191824d0fc61f9454080611cb61eac18681fd051602ec51186251f5e097c7188a8f1ef202dc01881470d5a2a3205dc355236202ec09cc181006a04e2145c005133a407451142898a562a4a143c30d02c21a7c17685ef0a3d0a164d4901d145509ee1af8fe484a30944127846882d314ac0b442678cde0a62022c21f008a450a125d169077e08fa121c6eb1d8908fe295917c846b1a2c37a41df8a56077a118c52f203908ae2488576844f126c80b42178a6619b20f8c0d30c4e464446341e186be07820f6c0d107750796248916e83c31a045c341df8d1616c20e1c5330a5e2cca0dbc52b0641069e45987f4831f12a4069862712ca231a0c3c4a9229505962348dcd078220d2067c153019d057619a8ed680230044006816482a7054c423890682a70ff4204840b180d04ee60a916f07ee302a067cc81182500fe02883c8804f033c5c94001804e0d84312803f1cc6231c7d784a904623d5c000919d00ba3dd42fc8ecd0bce02842174001804e00fc463862509523d5c02980d306c23ebc11782271cc6174473391c90002071c04f812701be2d4c081807100ae445c8698acb0f0a2bca02bc33d06820c4c173403f8322009c00086c5007e467402b88990b4a0e547bc80b702762c6458f8af30ac21a3421a815316463d4c464814716221ab415d87a882a712d43e685088277009c01f8057072a032c75985a5016e00041b588f10275051e04884af06f1015e02b80010c922a52091c33d061a05847a9918910ca079442d40cb8c4a1e9c04f831905220ed202bc05700020afc4788afe80af00041b58027007e467414d862505020aa44a48aa71676284c1a7891f0abe0c1c3c491ab0e1e434c71b8809006a1cf201fc0270c4a0004362803f0b4a02dc45d911700ae15ac0658acb15e61a341a98371050e048c3ef40cb80020dac09d80cb00020dac01386250d8a0d2c143842b12d904ee45c8afe80af009c01f88bb0b4a02dc09d800100ae032e1458ada80af1364000403f807e009c31280cb015a08c42b58845005200041bb8057152a2c6421a80f30c6e3ea43da88110912122c3898b11090e02842fc895280af032c26b82bf0b6e2a9a01fc05715962c7c0a380b71f2a1cd471b803e828f009c02b8acb163e04fc33a80cb14160c141a9862504ba06b415687750e2a051a02bc00106d6032c15f8adb00ae2cea091c42b1019032e0ae8123004e057406780cb02a618940008361007e1d0c3a48e5b1026051c2b58185108a07847f9868520ee18c40af8f050cba152428f85e1005208c40d3415d804e18941b0825f045e08c412e81b70372054c000803f0e861d2472d8813028e061400d85fb03c23fcc34290770c62057c0ef84bb0292222a0a9c027031e0574000803f0e861d2472d8813028e41540a9403f800242bc0e1803e82bb05740c3415386260bb4077815283c300043ef88130e92070c75a8a9483870afc75f8aa6831f009c312836104be009c04f83130d9208c40c781850002051c0fe8734831f006c4118ca4828f051c15f88f6830f056401841858ad619dc422415383b600c20a3cb1f219a2b2a056c56b121900060568001028e))) (q (q (ReplayFast.packedGroup 6 0xc5e1f39156860b13cc8b442e78a5e061a148cebf00be2a3a0edc05f10a22c6a0e2cebf1525061e0d1855b000e15ec3f28e5b038a2b1c52586df03d602dc254824b1412061c0d78d24838b068c2ad857b0fca396c00381c50346156c2bd87e51cb6001c8668a2f236202dc00384a90346156c2bd87e51cb6049c6ca80a109221f9a0e2c1eb0521068e0d182e7069e156c1b48303038a1afc05081da85cf001c1828a34855b0d3c2ad8369000e19b42bd82f30fc61d548688a2c83470c5c173894f03460bac1b482ad064a0abc55141a38ab60da40d191b906330c643c442eb86d20bac3c491b885d70d3c2ad82ea86331e44154916285d70da471b818d05d647c20d1c4a9129e0b9c00382ad064a156c1b48aaf060646ac31186eb11ba181427080b703450ab605d834f05590c5e0038305129e0c5c5718319064a05a218cc34f06d223c42998abb15a22e3c05089fd060e1afa18bc325017605a2182c52f129d0bae40490aa85cf0da444d42d58a562b7a15ac0a110d246c2158c1eb14960a468668a2e83d71fd415a8b15027e2b1205dc1eb066e02ea125c09f024d090e4cb849b14c507b62ad8007132e298c51d866b0af9070643b89e0836f341c70884fb1bf105fe00891af1d22036a0b9c4570c1504e61a6891e800f0a6c00380a3004e156c29581b6813314ac38140438ab614ac8da901d0fca45c44df4007813204e41a783690562001c0a586812166078474284ed05e6010c35f4151813e40da09cc00711fe02641588191000e04e408d855b0322052c2b5835f0d023b1485981e104860bac32386510d4a19ec08081510afa15ec31c80a1085e10c427584f107b2092c25f893d04f905463f187e51012396c3fa8343162d026600382b10272048c04f831906be3b1485982430f36191c328861d0d4a0cec08b8098827305cc003412fa36a2c5a091c319051a075486d8e6d2266004c07a823307a9046e51e8037149900564048f9d002900de2958388806b2bd41b7906b02aa2004590401582fe2912003c007002a046c0978015000e046c295846f006e0b6c1cc88f10069046e2958710806b29a44528138800f0054237855b0af61f8c71b8007025e08dc4a783aa800f156c2bd87ef0f261f9472d87e31c6e0a6c237835f024606841b4834f22aa38a4715919b071e001c030814f026a04a401a80ab05e6046c0a881df148906865288a4d02570ddc0ef41238ab615ec3f787930fca396c3f18e37053611bc2798037235a0da41a791551c5238ac8cd838f000e018409480350156046e0ab872f0a96068409588a4806f0d7c1868143128e19e41468ed11e7a39b41bf81610fa2046a00ac1c1002a07b41aa83af06be156c01b82ad0f9e38a4857814f01be0ac4148829d02460e8457d429d86d21fd414e87e083db0d5400a81c1075e0d7c2ad803703da0ab620883690386279c05086bf060e0bf41c68b8f071500de32086eb238a149c2f685df006d07060e0801483db0d541d8878922f5070629783ae82a30a341bf89470bee0ab417340bb8c821bac0e091c4802b0054158846f0ab60c5c59080bb22ae0ddc0ef8b1d1ea605441448b1481770ddc2d8824d20461a140a785f715dd005600a83170a5e02ea0a8c4af0c460a4405a80f703da004a05dc3770ab611bc2bd85b1049a1f8c342814f101217dc11a84f31f3a02ea00ac31708de210c2ad846f06be40742bd89cf0fca396c8d891a1062a0ecc05b81350c460b54254856d170e037c234801508d619cc33c8323075a2d5421b81a506de0c140a88af5164a1a7c1c943b3939e0a4418a43178ab60d7c46e812f046e0c5c8b4857b0fca396c3fa8aed11f22c5a1d8c55b0eaa15f4154c36905510e86050830d028605da05dc55b0af61f9472d83550646093403080bb074224921d7c35512850eae2d48a4c87431b1485f43579d2e191218bc357062e418a1bcc55b06f10ac61af82b11d61076e29781da873314bc520438d8a5e285a1c5c52f16090e261b781550b6614dc1264379892a039c8ae43758a5e2bba01bc27d006e19820a1c28d1cda050c1b8c17b0f05046e08d889686872c6c5b08aec8643111c4ed431587662c6a182c557220a12d479442f191ae2722175c6d10caa1b5216dc52f14950b6606088ea83c73f1c2d88323088209320ecc1e30c5905fe3a08988819b156c80d817e816b08cc07a8439019a02d20ebc4f120be17b428f4099844608940eb811b0132088c00988bd116a07647678457098a1db216ac5930b2a0c52162c56923a6139c23284bd01a90afe1fa8dfc837715047e94099813206ea15dcd050a0637ca00ac35f0c462e1c2b6867f0cf2069449d865d0bf6005215ac3550ab60602156c1e31d050aae43a851a852312a41af8623170e19fc33c81a5127609f432e85e300b907f611987f080ef18f43014027804e07f403b428b81a6113a03bc077004e05a40c891c9004a156c76a85a10e86424c52f407780ee09460af8168844f18042174077804e06440b4802700ee4724002864911a1076e2998a5480ef0c5c5e2402782d2057c03b802702d22c5c1a7855b064a297c8ce89331671057e2ac861280ef01dc1cf8168824714bc2998b2880ef05cc03b407d8c2605a203bc02702d2464c30b81b70a5e0a12013c02702d201f408784a903c20d7c5c388dd0c4601dc7d780d30196) (ReplayFast.packedGroup 6 0x19c40124043818a000c1ad80b50ad6005437786d30b9219dc1be80f7006e001c02186c3020218f42fc86e30bda17a48968071091a12544c740718ab615f43f18e3710aa2dfc4f74043818a000c1ad80b50ad6005437786d30b9219dc1be80f70aea12cc080863d0dc6177c330401580060d6c01b80f70ab6031407a86f90086263c324805f130a1f8c00a83112191010e1bb8378806f406405a80c501ee000c2b586f91ff2183401b835b000e00942cd804316ce19244d889a106f644bc04e89be80872d9c4f040378ab614ac8da803700e21f8c02188090d8646ec46840f7a392000a078c2411a4502d605a80f1018a26440038a35000647243388a5c81e314bc078800281eb090c0f640b5a032000c06280b52392156c1908e5b0fca1cac2be40f18df236a205ac0c501e20d4429780b481e3000c8e48007046214bc07840b58aae04fc05a40f180e226c206bc2e3220903160c88002816b1cdc2bd40718ab2069a01ac0351649013e295895880170ccc84d40038ab6046400180df000e013c005817922ba15f40c4832b06ee0dbc3f187e501ae1ddc72d82f10562405c097400b8016046402780710006037c2b584e10dd6212436180c5023603d407b90010292151c05a823f09d61c6c01440b58ab60c8c2bd836f0fca45c4576400b8232013c038855b0006037c06b800b0d8a03d407b814906ee42bc71a915d064638dc3a4874b0c721f8c409805f1fe611c429e84f5162e3e740788aec80e3013c08c855b0006037c00382b10e6a396c71b87e5215e06342bd80d706de0a441a48374809f15d40cc81190006001c05a84a90ab6037c3118097040e061c02780f700e201d40d081c5221238d20c3c55b017603bc1a98187215e38d43a18685046a396c0ad81830c563c120c3c1a311262bd2077cacd15862dac55b40b58232000c06f8007016a03bc0ac818d0e86396c3f48649025902d6254800703f202d42ad81e3030d07e62b686230ab60ddc8578e3506461d0c3a4868522ae45a416d8e5b102646c47f980b70c6211ac234865d082a3c5a0f1c7ed1641061e5638acd06ee12b205ac641016905661bb8373152d04be5248a3d086a120c496878109fe2932096c169219a2a42077c4a9040e03ba08cc34f0006037c71f40f181761efc00940ef8952188c37584e111ba1814199859f0232236a05dc15901dd02d631186eb0cbd000e2ba80030331024639a8e5b04a246a2001c0030122061c05a80bb018b2124361811b0ab6031402f812e818b1f8c3f28e371cb63afc3fa8a8e80fb01f456240bb8176000a05ac003030e12a4103400b81ae078c3248289151d000e2ad80b50122061c263800701ae1b141bb800b110e2924517805f091a10d41a981df0fc61f948ae845d0f7a38dc72d80f101da1a1c85a8181025a000a005c35506ee1b142ad81f90afa457422e8b690fc61f9407880ed08fa38dc4938e5b205e42d48d886650a0204b4062800a83f3156c24482510c721cd415a40d7862a22a458d40b58122061c05a80970ab612a40d081e301ae07ae3248a8c83c7192451140d78c92124406b8168838b06841bb823f0af61f8c71b88091f7607120d0ca9706862c4a05ac091030e02d42ad81f914a20ddc0d081eb148e14cc24888bf0b6246b40a786851ede078a0fcc4a9000e07e406b84a90c46025c0d1837706aa156c2b4849103be2c3c25d82510e6a46c40c080b7026a1ffc093846b1e6e1df40b58437201e08e428d42519c6e202442841f98ab602d4566837703be2b240f58ac30a66124445f8fc7204616c4191814f0c6211fc55b86850d2637ca0d1c4911625035e1aa855b000e15f43f28e5b2362060405b8127034605d414f8d70812f12a405083b9120215a431187d70c5102460c38091012e035c0fc815f02d20a2402f87ef0f2625c43618a2083f30e7c1b48169060619b429588491549035e04b809106d207e406b825083f309ac0fc83250c92298a0fcc34f06d22aa44a783030f9e42840fc818c84d7001c0b48a33073a2b7206bc0d700bd08f654c86491659025e05d809681af1fbc3c991b8812f025c04884af0142049c05b836901ae085e1a583030d7d035e003855b23361cd472d87e50afa017c1548adc812f024410b809701ae14cc5298a5b11be443a04bc34f0ab60da439682af06d22cb40ef8303221e025c5954217800e085c5188a3b0a660ab210bc94f0a662b5c14e8ace8123061c2548207012104ce2ad834281af0da4181866c8123061c0488369000e04cc05080d70d4e192418183251475035e0b4894f05d614ac06b8ab28267085c324855b0265085e2ad836902d2085c18c910e842f05a45508303042d04ce1a1832514b502462548187016a024405083b903d610a44808513058a09f431d80288123156c25480b50122396c3f2857d069e1e2c8228735000e12441548e64812f1e241ab823c8123156c715919b026a02dc12581270122025c0b5801301de12fc099833b06823aa20f5c0a107721294851842907ae05220d1cd23024e027c3a84187800e068c2ad818705ce292c1358b15115207aa135ca4b000e12a418b8a9106e60c1458e82851d7e03cc3a187471cb61da48d880b704962824135826d10fa2bba1a1c37301e612448ae431789522b1c18b8b0d0142049c05b86df0e6a396c71b88090fca15f442880bb1641)) (q (ReplayFast.packedGroup 6 0xc4ff40f580062812077c003141503760018a1281af000c4c040cf8006283a066c003154d032e00189ec818f000c59b40bd8006275a051c003153d02860018a58813f08040fd8d1a813335a469f81f31bad025e44f8b9481231bc4760408b8f4e3cac72c400180060002040c0030326000203ec07d020e1acc6eb86b51c4901f633987d50d66387c35d8dd880ef000c56a8af712322cda03ac0cf02a601d448384011bd901d6206919e80bb000c58889d712122cda019c00316220c0c56a402d8006269c75a89ec8047008c6ba86bb1b3d008e35c86b71ae5007e0739078800f000c12440059cfa11e428540038006008c003802d00663ac2001c023000a00b405c8002800b156c00f80051cb61f948da4005805a000c2d280b7000a156c00f8183063e077a002c05d000a26e42088acc80bb007c295802d0006156c2bd87e51cb61b7c05b85a4803f000c011801e805b008c03a802d00ba01dc462800280ef001408c816900fa0a640028411152d00b60018075003e23148ce864906e601dc00289cf005a26e203ec9a9237e267203cd1c9033101d62ad8003003e01d403c812b02d2001406b8aae80f3000c00f80778ab614ac8ad40758006007c03a816901ae268a03ac003003e156c03a837303bd01d61b980030c4a0d8400f800513ce441429280d70fde09344dc879302aa271414089831e8e273c37c809c80e30d74186837102860a3479e8e6d0379001601180051d61017600f8002800b017401186f3000a000a02ec11b000d001602e800480d306bc618406181822922013cc9d193213e46484005800a009a02fd0010a9214fc04586950c8203d406a907b0cb611b42e2808080bb0d6404e4057869642a2027c94b035e0ca40a4403586a20a9a014c60d0489009e1be86f906b6228c312842d0a7e225444040238322000c014805700ba013c0018027045a232c01480a10ab612bc2d28899117602dc7bc80230f92018402f8069006a45a481140699ea6063202fc55b15ea2bb457783750d8a0ddc21a805f1e7e132406640618ab60da4353919b05fa0c1c0488a068047156c0308acd156e008c56340618ab60da4353919b05fa0244560404f80520284027805d03c6009c2ad80030b4a02dc04886de80bb000c0138029045a12bc44c8185031206e430081a511a5009e01480270006015e25780dc809f0da410b402d86a6156c027402783220184014855b0006017402b8027005a01f202ec06102d204642ad805d0132009a02ec02900c201740b480030c4a0d8425780a10ab600b403480b704be0974093822f1ef2037c0819155028e14bc16a405d82d2156c001828b233a15ac422805d016e01f4034d0852335018601480a10232085c3f68061050a2a42030c00300520a6c016855b0ad6211402e80b70dbe1cd472d8e3710121f940ed857c80bb18941b084af0142097c12e8127045e040c0068075044e3d7a02bc1190a56077c19180f3152d00b61b084af012e2e1c0c78f210b3e180432188d28053000c016805d005100b60148003032200b41b086eb037e3f942b5806100d21fb4297816900ae0dcc55c866d158501a654d815f1651018637581bf0ad614fc21684e10c4a0d8411b8ef5021206ac2e188a0805b00a4016800300bb0e0c1b086250dd62254097402d832200b202bc23700b900b62ad802d00ad017631284e10dd610b4065805d00ee07a431e811c80af00a429980030ab60d8431286eb037e10b47f2853f0ad6042405b857b0fca396c8cd86df00f900b61a180a2805306440148003005a08b42ad85a51176232c05b805716262be41b4828280af0ddc2ad805711e21a3431c845c80af156c5758091233500b60c880290ab600b45898aa1069e0da4079815f22aa132c59681c30606078456b402d805239cc001862506c2156c03088c701a612a40988f571e6e232c3dc81e1030a3d2c1178165049617ec0818b53005a234c038806900f2015c31882f31f8e068c1a7823e80c339cc0f5823d00c20f8c0b4406191e2156c0ef834f0d8a0c0c88791ab0e1e21742658789017a031c09b80610f46249c37e40298322000c014822d1196000c014855b04561f9472d87ab0ab618942d288bb016e1b7c8cd80ef2166455c04f902316361ab4590409f95de1ab45764029805204cc0b4402980060a6c096818f01a612a412586270262373421c810300ea10dc04f8361170e00a42fd81a0834717c4850823f1f8d068629981e4825b000c31281910ab604b4299857b0fc61fbc404879305f6068a096c00306a6156c24b857d0fca396c0c180b704ba3a942ad857d0fde1e4c299812d05f60682096c3530ab615f43f28e5b030204d43f78793221e086c2ad812d111a07120d1c8ed163503761b0862509c21bac0df86cf0cbe198c29f85c30c7a180402e801b218a199c19e86e480ef0d8431286eb0d9e198c32f85c300ed017e246805f22ba1f9406f87ab01ba049a0c6c1471191062631280ac82870c340a14187820a0b620bcc569078505661bf8f3282930d5448d40158a920052098c4a903e104be375852682371bac386411986d2056207bc35b190503d62ce88f28173472405c40c582d229f2013c29b004d02d6098826680e3399c43c4043869e0c9a01bc361223500562a181a8800702d42b580f7000600dc00380150b3603140218a5f146e) (ReplayFast.packedGroup 6 0x5543dd87430e8a00143c040338006001c0c98132800f065402a4003800600cc08f8006806700cc07740078086001c02e899f06ce00cc4ec80030de227441c285671f7a263406b87e10c1a0c0c369835f135d017603880b900ba000c7de8fb70e761ca40608043006602840898aa08143000c2b883810dda20e403bd1f50dcd01c61a7836505fa0e1c3c58e5b1f6e01760628043a24a00cc001804303262762021c2d1000500ce1a780030dee010c2b3800706d60e14019835f1d8a07143698679020201744e889d3086a23c4324855d05ba02e44cf810f05d206a40ed897880bb0dac71e403380063ef4021800706d6033402e800706d60c0c88788b900661e2202ecacf205226ba021c0031f7a1bdc13d84a7006a001c1c2810f00e246fc38089ae806703d44e840078326000e0008003017a01dc003802d0d86010c0b24007800202f400383850066017203bc001017a000c03b86af018d01de0508369070a00041b08003069602f400381bf11ba00cc2aa856b1e4e054a038ca47146246fc52b405780ee10fc36b805701721a3483587df021e204c2b784bb0e9242d40a787b30a3621ec2f590f3040d015e03b80c301461e2402b8071221e3ef4523407181461e2439a8071131a26bc4e38f4712f207c409a881c80e3039471a86850d16043c0b087b280af015c546882d133d015e061837f00ae033c4168ac300e2291a067c2c9131a03dc4d7405780ee028c3c48057221e271a02bc07700ae028e1bb8e37101242d436c91bb029e1a143d9810e80ef030c36b80a1000602f414d805502660bec1a580771bba1e243b580a2818710fc8b887430f16046408d8003017a0d448878ed5018604cc051837b0ad6033c8708fd10171033e1ad8003053608ec0678fe901b2221208dc001023345c43c58743101a046485a814f06ee46ec36c86850d1a1ecc05c8197161e0bec21d813915a62a740918a0c82331fd439d8767019245c43a190b5029e20341bb91bb0db23fcc342868d0c621ecc05c810f004a07d437d8ed515a6183454e8247061e2832083d029138d03de1ca80b880e33bf403840f59c6e3e4a077c0ef1626031c0c9834f1ca22762077c195018d03a60ca8193138d03762a091d681af271c4c689d11716267a066c1b31121031636d8a98817302e406240cb886a23ba062c0c515d606540b440c5a24a26f205cc19302d102b61e491f3078d01e63ab85cf005e137421b83c880af1cd415940558322012e016804983320b2c01bc35b013900d637b8124805b00b408280350196001c02483610c4a012c37c88c50172473c01b81e9067a0e6c0b8817500aa0d4c02b8185025e041c0e680c101ca30cc7768c7080ab041402b807900aa06140c18149018204fc0728c251dda319202ac1cd196604dc0e68105018230cc8618eed01ca015203cc0f501ae037202bc189028e0312025c02d000e012c1a9834f0255012e01680350196001c02581a7020e03d406e80ef00ae073a025c035005a032c00381a7020a0124312804b04ba16940748f4b1efe0c746bb8d6d08920332025c1a70c4a0d844af91130096226412d81e7045e440418e8a108097069c31283611e96012c1278f5f038e44fc05685970b261bac0a686a3063a32ec6bd8d6d1af2134403c40e9863a30d2024ce9f000e012408481310c120462024c0070092041406c86f906b644b40748885030a04bc1aa8fee81d3001c06e80f50c12041a06bc36d20a2073a065c02d23923a7a03cc143029100d6016810500f200b4003810503321be41ad831b01ee080c1cd833d006a2314312825f085a257c44a8f211d2a190c2f48f12806b04140cc831b01b2012408280ff183e30d4074803480930414024403583120be4062402d800206e401a88c50172057c0d0802d109e04b2016c0010172046c01640358002047401a846f000206848e48917031d00d6000811d2392063c1ad86f9034604b41a880cb01ae06bc01a815f0ad61b44339821b1fd9032e1a880012392063c1ad86f9063643c40d082030452032c3fa86c5223d01260608217021100b6024802c83cb240c798413b827607ac0f281ed181908ae2cb874c844f159c000421ba31a1dd210bc0bf0192063a0e0c23b017e07020d9c23b017e06ca103c0511031018605f806080a3241402891cc83ff17ec2c0418d899a06320a3c261028d054e1a78fb7030204de097813f02a5033609b80cd1ba2060a0fcc0471e0d015e72e805683e30c2c7ed41ed83d60fcc60c41eb8276079420483f1181d0796206840b057d04ee09d916f081e0fe46fa41e39ab207dc04c41e19b6a37242228c4883bf0d1443741db829e0c1c42e41d98a5212d430f41c58ace23f20e1c5110a2e154a0dec4a70cc501ce03980fa82871a340a141b9810206620d5c423008e0f2a0c6c4030f2a1f4c0c641a986fe1a7c0ec41418976159c2b7883f0282233c2a9860700120e9c0ff85a70bce098a001c0030b5901260018048834f000c86541a38006270a0d0c003134d063e00189de831b000c29a418980062a220c2c003157d060e0018afe82d3000c57b416580062cc20afc00313c9054e0018b3a8293000c581414780062ab20a1c003168d04de0018b188267000c5884131800628e2097c00315b504b600189b68257000c565411d8006265208cc003148504260018a60820f)))) (q (q (ReplayFast.packedGroup 6 0x40c6f38c030236377a081c1890006040c6f94189981603dc60941098212292201fc03f1c1e164c0b280171d4105ee0bd801282cb16541e0843c8283048c03b8d8a823b015c2c481650282046c08e8e208283304470480ef1c0504fe0a0813f01fa04dc6c54185896601562558055095e12ac0cc4183836e0aec27e84f919f905fe627811918b105f660e8137181105a60b4817d1936041c64a417d81d2046464841699932324c0898c9e82cb306c60e8119182100de37c803682c7058c5f9811b1b11058e083812717e1057e37b80b882b720e405c410d8ade04320aac0dd042904260aa8a6302120bf41818a3f046e28ca084c10916ee263a0aac5ab0212263c3c48e3706d62e520a9c0a30f1104260c9810882a312ac01a4143832a012a05bc077192d01a6025806910b202dc0a989cb009615bc0128069094e15247de8623234e054474c8f7307be048c03b814282a701a4025856f004a250402e89ac80d3054c4e4804b0ade00942b889cf086a0ddc03484b9139501a60258561086a034c7de898b0192012c7de898b135a1bdc2b780250ae2273c34583770d8a14fc36f8eb5122a1cd44ce89bb1c6e1ef40b1818b12ee44dc27b806882a7012c7de80d882a3012c2c18571139e15bc012868b1d6a267431d863f0d3904462a0870b1f22085204bc0c101ce123c08887250e4e38dc72d8096809b25dc0268982829f313c62b84fb1855053662a84fd1851052602383c7028f158c7e640f181e2458408381b0828b30ec61384fb186d01e62b780791f69050e23a8df2828336146c680f71b3d04fe6c181191afd04ee1f383d2800710140014139880e000a09bc403000504ce24980028263122c001412f8a62000a096c401000504ae1ff8002824f102c00141238a5a000a08ec3fb0005046e1fc800282330fdc001411787ea000a089c3f30005041e1f8800282070fbc00140fd87da000a07bc3eb000503d61f4800281df103c00140e98812000a072c5f50005017e379805e818721dc06140db86d6076206bc6ed028100562a88014817b15ac05e405d80ba02e2069c82b017103462e281aa819f071405c40cd8de2169a063c7f9238201d2062c5c5007d01e62b1856f0f6612ec8e685eb09d23a84006807881670ff400140af9e0a12ec28c40898da62e4436640878a0e3fe408740858b0e13ec27c8cf280a733ac2c384fd1b2100c602985d300f617bc74b8841082602140438e79018e049c04483cd015e02ec01840af810e39e42dc85d300a602241e685ef018e40f403d83e502a102260298b571d2e104c04285ef1082031c093807b041e034c06884630b72197404484c31d15022622a8b5b22cd021e04280531d2e104c81e85d30bde21040ea8087016602bc044804b1dd20314323858a8113174c02983cd024e022412b8151029623840bf40af8ba6014c74b8413010a021c05983cd207a082c2f78841018e049c0448257007202bc20985ef1082049c1e681d502fe40da057c413024e2d5c05780db022e0ccc0668e0f09ba0b02066c515206d031e02580c50ba6014c7748e970826162c05ac6f7009502ce2f7884100f6118c229845f024e07f402580cf0025021e06385d300a6083c5ab8e97207a082c059827504e217bc420807b010e0adc0bb80b9019a143c745408784ea09c481e81d5010a014c5ab807b0ba607241298347016a03340258031052e021a066cb571dd203140c98455100e154a063c5d300a63a5c04284130bde2104093804b1dd2031443540b388261972042c0531d2e104c10780cd04ee19742f78f19018e3de422f903d019a09bc139805316ae082c2e985ef1082021406b8547016603940e4825510a5039614782b71ff5035e22f84530aa6130430d85b9056e05da067ce8b018a1f2a066c0cf018e3de4066856d0c4e014c5ab8f7908a614342f785b90b460352067c5ef1e3103362e98e97018e3de4066856d082617bc78c8e790bde01ec07e81bb1e6e11ac28e843710bd033673c85ef00f60f92042c50f0a2a0212063c0c709be035c02980cd028a02ce5ab807b00261fac059804b018a154a066c07b00a62d5c06b80c709ca40f4105820f020617bc03d8e8b0166143403e40c7a07a082c2f7884102ee014c5ab85ef01ae01ec06780cd018d033e81e820b00a63a5c2f7807b019e39e43f5815b1d15035e0298e97207a082c2f7807b0ac6138c02580d70fd63a2c0ad879c81af40f410585ef1d2e138c2b1804b1cf2033e3ce81611e31031e2758f7b018d033625d8f18818f3a8c26e40c58bde01ec40d40c38382298a05fc4bb1e2e154a05ec677170901d603a8431000502e6000804a8143089c2b3804a80ef0f4400140718c023b2a02ec35f0dee3f9202bc42f0276000a019c1e1188a110c623400597de000e00180070266001458986ed006615c441c819301d20b84177839700ed00ce00180070266001408f8b12800b000c00381330dee000c00380050066015c5858377138e04cc1098a4706aa02fc84387430e92396c409817d026a010c7dd8b0e808715bc25d8121165e2232002c007000600145878133104a000c00381330ace0ddc0198b0b0dee0ea45238355020d001600380030066271c0028743210d00160038003161a001405c8033138e157c72d900d0fce291c3458e3501ca0e545464005896a157c362869116fe) (q (ReplayFast.packedGroup 6 0x2466308c4d0d7a318a045c093013600d406780a5000205d4040807f004a054c32980b1091201fc1b7809101be045201cc62111f606d41ae808b065a0af401c81ee81630094244800b01ce2c042698ca3030e02c4045417d81ee37d20b8c12b023204dc6ef416581b60aaa02cc0eb1f22016200bc0170445058e07584dc82c3058408380b31afd05866c480f71b0105760ae81611c1a04646fb416181d2044c6ff415d9c3638140838e1482ab362c6ca80f51b0504ae0958de71bc2044c6f6412b825637cc07e8e0a825703d40958dfc8173282458e82ff00022bba024c049017100de01b80b882a73a1c05c415182a202e20a4c2150171051e0a380b88287052405c407980f202e209ec8e50171033606680b881bb037405c40ad815a02e201ac035017104e610380b8826b06f405c4125921e02e2090c4a10171047e16880b8823b047c05c4111824202e2086c859017103fe8fa80b881e7148405c40efa3b202e2075c56f017103962b180b881b71bc405c40d7894e02e206ac58b0171033e2c480b88147161405c409f8b0602e204ec5650171026605c85890139022608e80b8810b058c5fa81171b1501465f98d9501de058c8e08d968093159c435403789860852018c5fd0ca2192c00c8210802f00c411240039b52361c0018bfe802b021404f8098800b36ac0028da4800300dc0008198800b1af46bc40018002162401b4001806e065c0248037033200dc00081610f66476c02889050d3e3a5c00a8ea123da005c00284510219001648291cd00a215bc002404980020a540b08049011205d442b851f0d3e028a044c037000202243298f348113022404e40a382023cd204ec09d0146128409c8e20814703bc0018df0813b05f460d408988b23cd201bc15f024a00da025d1db0171010e093810701663002017ce010d7237f2016c6bb1c0d00a63258651003207fa010cdbf01a236ca002cce9079205947074001800a1bdc00082cb000b00dc0b0856f000a3c147da86970d3e3a5c750800d002a0a4c0144015897605c40218146800b00b40b08015061a0c4c790859f1dfe008428f802f000900862b3859f1e4215bc74b80210a3a0574260886d0da5008675080170ace15bc01083390112143200ac02d02c205dc3fd804b000a01d474b858505da1a7c750915105722f6419f80150a1902263cb843c80970224025865302a9012e74b87090bc20bb48a88697009502262b780890e123a1c8a840898b86147c28d86970a820222016c56f02c204442c5817510ae147c8ed8697005a17043298088805b05840ba88570a3e1a7c34b91db022200b406a80890b9e04fa016c16102ea215c28f869f0d2e476c0c9856f0222162c760804b020200a47de8f21066a19a43cc8e610122328c016805e8123039c651404b86be00a637b80ea804b00940a189c8804b033c1a780911362012c1af88f1137e0094179830712f623fc17489db1342157c8448181026a1bdc7de8f3d1d0e263c0d68028804b033c04889b111e226fc1a78369070a20ec0258fff1c92411424e8685004a1e2471b88090146276c2af870f235604f405583930a8a2682048c1431392012c04e89db10fe1edc13089e1004a02444df409d82862724025809d019f278400588390095032e3458982816b097402fc0b50286017c01280cb1322012c2b3898b0ade162c067800b132d033e025887f11e2261c4c48e87019e0a1c22540cb9316012c762898701ae265c04ec153221d017e02f81431315017e02f898700960d7c1d289890d96265c3628fe1101a23fc4c884b501b6157c83c847b0f01017e181805f13121a3c34c405fa37e1edc4cb86c31321016e02581951316263c21a84890016030c02f89890746016c1bf887303aa08cc72082790c62037c2428b8280bf012c0ca88f1131500b601680c900bd00b60cb800b00be030c073802d139223c44df809d0c9e193406583d5046621ca065c19700aa25ec0728dae813b065c073805f0016030c01689c9131e23c44df837f201625ec01681971392015413e820d02ea05bc13f83311d5e26c202fc197030a47d406c805503ca12dc61e402d832a0662005c0cb05a200b40cb80cb05a2061432081b90de6027419b800b00bd032e02a8007032e032c08780770172207c05b80e701fe048c64940cb8172024405b84a701963e4c71b878901e61b6c1048a8281e702dc41680ca81d7159c18040cb8172024400384a701962a3c540836f0c2e164453940cb81ce001c05c84a709120dcc7de8061106502de0038197017215c425386f1016e18c4373830906660d8c0658fbd000e02e425386f1032e122407980eb00b6158421a919b0e761eb42b38faa81e71f1c78582f081d70d3c0cb89171312068c75f40cb939226844df8ebf069e38dc3c482fd070d02de0038197017203fc2b884a70de2015406580910612207c08780eb01e602da075cfbd0912065c0d091f4819712240cb80b9094e001c07581a9034247d42c280cb01721bc42b886e706661b842448055032e129c0758435034e0814270802083533ef405c41a7821e45e403b848081d727244d080eb137d068e71b8789177d0686065805a81e703cc4d041998096065e2588000832303540ee8044831f01dc6fe4037806e06e2042c1e31a6d014e04280528317361c6c980f71b5106261668d0e8207) (ReplayFast.packedGroup 6 0x23c44c14061830e23c40304063897a199c09e405b9e5a01cc08540598142057c2e0405184ba06c402f404b8b9e0cbc1e4800f001a0f744258162807f17ac7d6803f1d420034056403f807e33a2021c0a1010d00e601c8c56807b0214028403b8076384c60d81171c0500ee01d8127023637ea01dcc11020e305a01ccc510226317201bc13302620092017c08b025500b60b08154804305ac029400b813a0084328800b0282021a010c019013a0354075802100ee048c701402b813a11a423386510a920352010c0210c4603ca010c65123aa141a005c00b0033040c02181030032301407a8c0c8033040c08b812d1bc1005600d81a502e5004e040816b0032002c018804b0a3e052401b854f098200540108013005602540168d5d09aa075c79d82e504661ae47928e00805b0064005816b010200c4025802b006e02540098021002a0524260854f01a2147c75581d71e760b941198f250d7a00b2015c01300420054005816b01020064018804b01a2011c0b780011eea1d5c0eb8d151ac2338c6ae8d5f196a08042de401380420054005816b01020064018804b01a2011c0ba816f002600ac0178f1f1eea1d5c161803b023231d468c8d69053e133c01c403b99ca35946398d170252067401d829f1d8e08043a980e112e500ae65b86bd1971004e010816b010200640058031029213042a7851f0096034401b804702de13cc041806d03ae3cec17280a700260b2411980a91e4a00f435e84f300561aec66a402b80561aec69f402b80561aec688403d807a34246678d3d00570194094802a807b00f435c8cd0807b175401e86b91a1500f6032805a80571e8c0ce803b0df90086005803d002a002c0b58081003200c402580d102ea00040eb8d551aa604646ab401582d6020400c800b0062012c06881750056008400a8151020e04640928dda802b0544010802b001605ac04080190062012c068804702ea05bc279800102323c7c7ba8757058600546568cdf1a220a7c0f991e8802b0b0c0e582cd00b207cc00a82a319610166166841f12ea039c63540218056002c0b58081003200c402580d1008e05d40b784f3004200bc0008f1f1eea1d5c161805900c6332c69d8e0703e616f2031c2cd03f61d644ba80e718cd01666548d0119b6340c0fd82a0805f00f40054021805605ac0408019001600c40258047075a05d40b78cc119ee00840a88f750eae34d46e081f70b7900ae0408019001600c40b5817502de00ac0178dbc8063011c0378417014d00be02380eb09e600c4053886700de03443ab802e8063105c26a8cff0bae3322015c00b008e00640b5817502de0f3c02580d1005633e468481fb006200f62108034806333e41e7804b000e00047ba8757054a0b0c3d8402b801605ac1e7804b01a2176c03381cb008e00640b7808109e600c4166803d0276000478f8f7500b2107c01581f31a79016616f91f918d100f616681cb0f421e94163875d02ae074409482de806305d46b9400b82d605d40058031006a033c031807f007a016407e8d0f059a0b4c6e74059807a05d40b5800b0136018c03f80a5006a025c1668b7300b233fa04bc03d02ea05ac005809b00c601fc0528035175201646de403d80fe018c01a80cf0062002c0b5817502de13cc20d8037012a02a401e8cff059a36f201ec19f00ce176c09d879f0312330c67c803d0252152a03fc035019e026c0058d6680b3028c02c4063806a033c04d800b1ace00d4067800b02d6018c687405980b21432031c19f006a033c04d8031001605bc00c8175010213cc03180b10002334c09480ab02ae1ccc3ad807f1cc203b46458f11193d01fe03f80d70c9a398413e82691336025c54140b180c6067c01a8031001605ac0ba816f09e6106c2128037012a02a40558cc31992333c2ed813b0b763c42055c03d0e0d02966e982cd059e343204dc01902d6075c0a8800080b704a4390813a8063002c6c1402b83f6107a005c01902d605d40b7808109e6002c018800109e2016c04d8cbf19ea354401582d71f2236e2015c06322da34cc0ce812900de029c0208c4500561e8c39787330a961d6c0558c8920da394c1328db70bb2074a04dc00702de00644468031000213cc09780a480b700c40b78137013600d40678cd7006205bc00c800100b6223400384f3099a029605c830705fa280a04dc3e10015016e00583e1006204dc059816f02ea13cc092805a8063002c20d80348017002c0188055084d016e6ed8cc5031a36ea018c16b006e002c04a81490a9e15342a0851f01d6177c212803101a9002e0b5800100b605242a080eb0a3e026c06a85df00160aaa04dc51f0bbe03ac0b2405b80b6033c045c08b01d205c2045c08b020e02cc6f1408b82fa37a202dc16b0292150407580d500b6022c09b8e0880330064022c0d7006900e607389b2803300d406780a50002024c04d816b01d600e42ff85fb0ca6193475080370556004c00c8828807300e401a80a3019e05bc052809b015a2234000809302d605d4005804501623a842cf807c808b06a4075851f0556438c2f680450d9902c605180a50126026c058805902f6143202cc54d00b102c62618058807300d4067803902a5022e07e80f71c41016e6f28121023237c201cc08b006a033c0b780a501360004049816b02ea0204329803901b2024406080c900b5))) (q (q (ReplayFast.packedGroup 5 0x648278e830bda087a00cc0130012004402b80930006047400086a5017605e4313819102de018a009c00b0022015c02380810792173c01b8dc48023000c0058011021a3a92008c013002200240408003043a0074078825d00320304084809d00b5007600986510075006604080f10169004e00580010102043c5a580d1023a05ac0b7801300a5004600580090006006400e82191e2a004200ec03902fe041c0748c528033006400e8c4f02362f5200ec127020e2f4a00ccc5718a2045c5eb4011801600240008081021e000c10e821f1696034408e816b02de053c0098011185a3142008c1070299002e00080c700590026000800b018e00240408003001600bc0158036801700240408037001600240008081023a00440238f1f014e01ac036801902d200740b7802705da04cc032402784560f2c03186a10bca11dc0ae401d8102011c053806d021e0074091818e803b044c0748d5d03f636f200cc0110102011c053806b00160004087841d00a5004600580010079002e000808100623eb4047807d0ff62f740bb40098012002c0008fad011e366a005c003000202040878009021a00040058057008e05ac0b783c90306050c11580db01b9002e04080011cd60234007800d03f2177c2f185dd002203340ac80f9003a009a004c0010102043c063802f003205ac0c185df00b2180a001c009008200040408003001600bc0b78175005203644af83c90286029c2cb85cf01ba1f64791807c8053002c001802f08c2057c09a400b801201040059187000600b2005c00900820204005895f22022d2c053816f0ffa037425e802880170024000811d001600d40b780128017000c0408463001500d6004816b0006020400080e500a6021a00ec081003a048c8e3401380c61f6a004c001007a000e00080030102136a001c001000602044af83de8007189c0008f0923821972000c0450006054400981510002020401a8009000e012c424803f00c2030a025c0350222012c08f80b6809700d4004808100be0094064803f82a2020401a800901b2044425d8003000203ac07f806f00e63c14057816d012100d606780348013039425d800302a23a94000808101d6077c004813d0272059c2c9851b1e0a3a8401f895f06720962004c0eb097603940ef81111d4a1fec2e7814708b6003c12c83390012012c05f81c300f101ce3fd8147001e0394879859d0bd6177c21e84dd0b7e2d6408c8b5e80df12ec072800302a204f47c580c50cb5004e1e28593078e00347508151000610644138088800705440018013013200d2001c01302a200d432b800280cf0bd44dd897705ee26b2032c97512ee) (ReplayFast.packedGroup 4 0x34217851304421fd439a88091fc226e40278982801b03240ba8090801706a402f800302be0094003805502b600143fa8735101238dc06c80c900120ef402480690a92037405085f9001a059c275867700163f842b9400d800600940d480d9000a017c0648009082a0512005c10100290026069800300aa057c06e815b0142001c00080ef0ffa02f4441816f02ce408403a842912021804401807b02020bb40338032800b000c0038055009201a40d4805f02b6036401280c9086a15843fa873510123f844f3852916ba401a001c0030102000400286530086002c001800501ae002404086531d4a3dc400091c100ee0142005c003000a035c0048e6b001e020400680fb1ee22d2c00091c100ee038c63e4009800a000400191c10cae062a002c0010006035c00287f907ba0262002c13f0006022406b80470792173c0ba80230009000e0008003001205d400591c100ea04341ee400b801200040ba803c8013001c004800b002200048e087f9002d0046009801100ae00040408021021d004e005801100ae011c009811d000208ac1e580130012004402b80930006047400086a5017605e431386150016114c02383c1013a066c0408019041a45040a5828d00c6006c2f28661003a0b040b58292803b027c26e401980260024008811d0002)) (q (ReplayFast.packedGroup 3 0x140038b1b0ac206a452880e70721003604e80090006001c0008005020a0154006832b06ee06a4311805d09462b342778b20801b003439a8e3700022e54002400d80120034000800506aa1c8c0048003000e00040028055009227cc00f8b20801b001c00681a914a10036000800b803e0012004c34f0002394400240018002001c040810e800b0204000800300aa001c0af81a90092056c02f8069000a0434311871f00ba469c251859f1d16002400580cb12e60c0c026400b869a0c1c72489e70f6e26e2004c00300aa01c2002c00302be001c02a804900d206a402f815b0002009406c800501a6032400485b90016) (ReplayFast.packedGroup 0 0x3000201540ad4001801a0024000800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25306 : (runProg 6 (evenMask 217) (s25306,get4 s25306 0) p25306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h79 h80 h88 h103 h108 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,Z5353,Z1004,Z1004⟩,⟨Z1831,Z6839,Z1831,Z1831⟩,⟨(R u120 Z2673 120),(R Z7779 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z147,Z4320,Z147,Z147⟩,⟨(R Z1199 u88 88),Z5521,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R (R Z7111 u24 24) u88 88) u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u126 Z2991 126)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4511,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1424,Z5679,Z1424,Z1424⟩,⟨Z2205,Z7364,Z2205,Z2205⟩,Z3319⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4794,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z6406,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2470 80),(R (R Z7644 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3991,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),Z5419,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1857,(R Z6900 u64 64),Z1857,Z1857⟩,⟨(R u120 Z2773 120),(R (R Z7822 u64 64) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z185 76),Z4351,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1322,Z5550,Z1322,Z1322⟩,⟨Z2067,(R Z7154 u108 108),Z2067,Z2067⟩,(R Z3046 u124 124)⟩,⟨⟨Z392,Z4535,Z392,Z392⟩,⟨(R u29 Z1469 29),Z5737,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),(R (R Z7503 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4817,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5447,Z1114,Z1114⟩,⟨Z1930,(R (R Z6980 u24 24) u88 88),Z1930,Z1930⟩,(R u120 Z2822 120)⟩,⟨⟨(R u14 Z262 14),Z4401,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1356,Z5597,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z7239,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z483 u12 12),Z4595,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),Z5810,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z7556 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨Z930,Z4843,Z930,Z930⟩,⟨Z1755,(R Z6598 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7702,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4266,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5476,Z1146,Z1146⟩,⟨Z1968,(R (R Z7021 u64 64) u108 108),Z1968,Z1968⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u15 Z302 15),Z4452,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1395,Z5633,Z1395,Z1395⟩,⟨Z2179,(R (R Z7320 u24 24) u88 88),Z2179,Z2179⟩,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z548 76),Z4670,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6118,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7602,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3512⟩,⟨⟨Z979,Z4875,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z6799 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7734 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1014 u24 24),Z5366,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1835,(R Z6847 u64 64),Z1835,Z1835⟩,⟨(R u113 Z2719 113),(R Z7786 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z164,Z4326,Z164,Z164⟩,⟨(R u29 Z1260 29),Z5527,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,Z7118,Z2030,Z2030⟩,(R u60 Z3004 60)⟩,⟨⟨Z357,Z4516,Z357,Z357⟩,⟨Z1440,Z5701,Z1440,Z1440⟩,⟨(R Z2212 u47 47),(R Z7377 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3326⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4801,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6423 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2481 80),(R (R Z7652 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3998,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z5426,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z6923,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z2777 126)⟩,⟨⟨Z194,Z4367,Z194,Z194⟩,⟨Z1329,Z5558,Z1329,Z1329⟩,⟨(R u120 Z2072 120),Z7179,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4551,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z5754,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2245 60),(R (R Z7507 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4825,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6506 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),Z5455,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z6987,Z1943,Z1943⟩,(R u120 Z2869 120)⟩,⟨⟨(R u14 Z267 14),Z4420,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1360,Z5602,Z1360,Z1360⟩,⟨Z2145,(R Z7258 u108 108),Z2145,Z2145⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z500 76),Z4601,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1500,Z5856,Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465⟩,⟨⟨Z934,Z4850,Z934,Z934⟩,⟨Z1761,(R Z6630 u108 108),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z7707,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4276,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5493,Z1167,Z1167⟩,⟨Z1973,(R Z7046 u108 108),Z1973,Z1973⟩,(R u113 Z2928 113)⟩,⟨⟨(R u39 Z310 39),Z4471,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1408,Z5646,Z1408,Z1408⟩,⟨(R Z2184 u108 108),(R (R Z7333 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z593 76),Z4676,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z6186 u24 24) u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2360 109),Z7620,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩,⟨⟨Z984,Z4889,Z984,Z984⟩,⟨Z1819,(R Z6811 u108 108),Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z7742,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5381,Z1023,Z1023⟩,⟨Z1839,(R Z6855 u64 64),Z1839,Z1839⟩,⟨Z2753,(R Z7801 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u76 Z172 76),Z4336,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1287 93),Z5535,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2035 39),Z7137,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3018⟩,⟨⟨(R Z375 u16 16),Z4526,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u76 Z1445 76),Z5712,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2231,Z7385,Z2231,Z2231⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4806,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6458 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7658 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z5433,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),(R Z6952 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2787⟩,⟨⟨(R u65 Z232 65),Z4373,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨(R u120 Z2076 120),Z7209,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z452 65),Z4564,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5769,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u60 Z2256 60),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3427⟩,⟨⟨Z906,Z4829,Z906,Z906⟩,⟨Z1729,(R Z6543 u108 108),Z1729,Z1729⟩,⟨(R u49 Z2524 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5463,Z1128,Z1128⟩,⟨Z1951,(R Z7002 u108 108),Z1951,Z1951⟩,(R u120 Z2877 120)⟩,⟨⟨Z286,Z4427,Z286,Z286⟩,⟨Z1370,Z5610,Z1370,Z1370⟩,⟨Z2156,(R Z7275 u108 108),Z2156,Z2156⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u15 Z524 15),Z4619,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1505 29),(R Z6027 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z7578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩,⟨⟨Z960,Z4859,Z960,Z960⟩,⟨(R u39 Z1770 39),(R (R Z6719 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),(R Z7715 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4295,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z5509,Z1187,Z1187⟩,⟨(R u39 Z1980 39),(R (R Z7095 u24 24) u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4490,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1412,Z5657,Z1412,Z1412⟩,⟨(R Z2188 u108 108),(R (R Z7337 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4708,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1566 29),Z6250,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),(R (R Z7635 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3564⟩,⟨⟨Z989,Z5317,Z989,Z989⟩,⟨Z1823,(R (R Z6820 u24 24) u88 88),Z1823,Z1823⟩,⟨Z2626,(R Z7758 u64 64),Z2626,Z2626⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5403,Z1031,Z1031⟩,⟨Z1850,(R Z6863 u108 108),Z1850,Z1850⟩,⟨(R u126 Z2769 126),Z7806,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z179,Z4346,Z179,Z179⟩,⟨Z1304,Z5542,Z1304,Z1304⟩,⟨Z2043,(R Z7145 u108 108),Z2043,Z2043⟩,Z3042⟩,⟨⟨(R u80 Z381 80),Z4531,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u76 Z1453 76),Z5720,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2236 u108 108),Z7495,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4813,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u80 Z1644 80),(R (R Z6474 u24 24) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2509 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z5438,Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R (R Z6974 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u14 Z249 14),Z4378,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1352,Z5588,Z1352,Z1352⟩,⟨Z2107,Z7221,Z2107,Z2107⟩,(R u60 Z3067 60)⟩,⟨⟨(R u14 Z466 14),Z4571,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1487 93),Z5796,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z7520,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩,⟨⟨Z922,Z4837,Z922,Z922⟩,⟨Z1749,Z6570,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z7695,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4254,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),Z5468,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,Z7010,Z1962,Z1962⟩,(R u120 Z2887 120)⟩,⟨⟨(R Z297 u78 78),Z4447,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1382,Z5619,Z1382,Z1382⟩,⟨Z2161,(R (R Z7308 u24 24) u88 88),Z2161,Z2161⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u76 Z541 76),Z4652,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),Z6066,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z7585,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨Z969,Z4867,Z969,Z969⟩,⟨Z1801,(R (R Z6736 u24 24) u88 88),Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z7721,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4312,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z5514,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1989 39),(R (R Z7107 u24 24) u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z347 u79 79),Z4494,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u60 Z1417 60),Z5671,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2197,(R Z7346 u108 108),Z2197,Z2197⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4789,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z6354 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7640 u24 24) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3572⟩,⟨⟨Z997,Z5340,Z997,Z997⟩,⟨Z1827,(R (R Z6824 u24 24) u88 88),Z1827,Z1827⟩,⟨(R u120 Z2660 120),Z7774,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1005,Z5356,Z1005,Z1005⟩,⟨Z1832,Z6840,Z1832,Z1832⟩,⟨(R Z2678 u124 124),(R (R Z7781 u64 64) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z148,Z4322,Z148,Z148⟩,⟨Z1200,Z5523,Z1200,Z1200⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7112 u24 24) u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4512,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1426 60),Z5688,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,Z7367,Z2209,Z2209⟩,Z3320⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4798,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z6410,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u88 88),Z5420,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1860,Z6903,Z1860,Z1860⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7830 u108 108),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z186,Z4352,Z186,Z186⟩,⟨Z1323,Z5552,Z1323,Z1323⟩,⟨(R u120 Z2068 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z394 80),Z4536,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1470 29),Z5738,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,(R (R Z7504 u24 24) u88 88),Z2241,Z2241⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4819,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),Z5449,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1936,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1936,Z1936⟩,(R Z2839 u103 103)⟩,⟨⟨Z263,Z4403,Z263,Z263⟩,⟨Z1357,Z5598,Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R Z7241 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4598,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨Z931,Z4844,Z931,Z931⟩,⟨Z1756,(R Z6599 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7704 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4270,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),Z5480,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R Z7026 u64 64),Z1969,Z1969⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u15 Z305 15),Z4466,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1401,Z5637,Z1401,Z1401⟩,⟨Z2180,Z7323,Z2180,Z2180⟩,(R Z3259 u125 125)⟩,⟨⟨Z554,Z4671,Z554,Z554⟩,⟨Z1553,(R (R Z6122 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z7604 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3527⟩,⟨⟨Z980,Z4883,Z980,Z980⟩,⟨Z1815,(R Z6805 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z7735,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1017,Z5368,Z1017,Z1017⟩,⟨Z1836,Z6848,Z1836,Z1836⟩,⟨(R Z2731 u125 125),(R Z7797 u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z165 u12 12),Z4328,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1278,Z5531,Z1278,Z1278⟩,⟨(R u39 Z2031 39),(R Z7121 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u60 Z3005 60)⟩,⟨⟨Z360,Z4518,Z360,Z360⟩,⟨Z1441,Z5708,Z1441,Z1441⟩,⟨(R Z2215 u47 47),(R Z7380 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3327⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4802,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6450 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2482 u108 108),(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3999,Z35,Z35⟩,⟨(R u29 Z1050 29),Z5430,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z6924,Z1867,Z1867⟩,(R u126 Z2778 126)⟩,⟨⟨(R u1 Z195 1),Z4368,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z5566,Z1330,Z1330⟩,⟨(R u120 Z2073 120),(R Z7181 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z420 1),Z4552,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1476 29),Z5755,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),(R (R Z7508 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4826,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1120,Z5457,Z1120,Z1120⟩,⟨Z1946,Z6990,Z1946,Z1946⟩,(R u120 Z2871 120)⟩,⟨⟨Z276,Z4422,Z276,Z276⟩,⟨Z1363,Z5603,Z1363,Z1363⟩,⟨Z2150,Z7259,Z2150,Z2150⟩,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z501 76),Z4602,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1501 29),(R (R Z5907 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3467⟩,⟨⟨Z936,Z4852,Z936,Z936⟩,⟨Z1762,(R (R Z6650 u64 64) u108 108),Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z7709,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4280,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),Z5494,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,Z7047,Z1974,Z1974⟩,(R u113 Z2933 113)⟩,⟨⟨(R u15 Z314 15),Z4486,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1409,Z5653,Z1409,Z1409⟩,⟨(R Z2185 u108 108),(R (R Z7334 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4691,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1557 29),Z6190,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7622 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3542⟩,⟨⟨Z985,Z4893,Z985,Z985⟩,⟨Z1820,(R Z6817 u64 64),Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R Z7747 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1024,Z5385,Z1024,Z1024⟩,⟨Z1845,(R Z6856 u108 108),Z1845,Z1845⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7802 u64 64) u108 108),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u76 Z175 76),Z4342,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1292 93),Z5536,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2037 39),(R Z7138 u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3037⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4527,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u76 Z1447 76),Z5716,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2232,(R (R Z7489 u24 24) u88 88),Z2232,Z2232⟩,Z3335⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4807,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1638 80),(R (R Z6462 u24 24) u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z5434,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R Z6959 u24 24) u88 88),Z1871,Z1871⟩,(R u39 Z2801 39)⟩,⟨⟨(R u65 Z233 65),Z4374,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,Z5576,Z1342,Z1342⟩,⟨(R Z2078 u103 103),(R (R Z7215 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u60 Z3061 60)⟩,⟨⟨Z455,Z4566,Z455,Z455⟩,⟨(R u93 Z1484 93),Z5773,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2259 60),Z7512,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3428⟩,⟨⟨Z907,Z4831,Z907,Z907⟩,⟨Z1730,Z6546,Z1730,Z1730⟩,⟨(R u49 Z2525 49),Z7688,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5464,Z1138,Z1138⟩,⟨Z1956,Z7003,Z1956,Z1956⟩,(R u120 Z2878 120)⟩,⟨⟨Z289,Z4435,Z289,Z289⟩,⟨Z1374,Z5611,Z1374,Z1374⟩,⟨Z2157,(R (R Z7277 u64 64) u108 108),Z2157,Z2157⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u15 Z529 15),Z4620,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6046,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7579,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3495⟩,⟨⟨Z962,Z4861,Z962,Z962⟩,⟨Z1789,Z6722,Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z7716 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,Z5510,Z1191,Z1191⟩,⟨(R u39 Z1983 39),(R Z7100 u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2946⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4491,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨Z2189,(R (R Z7341 u24 24) u88 88),Z2189,Z2189⟩,(R u120 Z3299 120)⟩,⟨⟨(R u76 Z605 76),Z4786,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6266 u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3566⟩,⟨⟨Z991,Z5318,Z991,Z991⟩,⟨Z1824,(R (R Z6821 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2628,(R Z7769 u108 108),Z2628,Z2628⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,Z5407,Z1035,Z1035⟩,⟨Z1851,(R (R Z6868 u64 64) u108 108),Z1851,Z1851⟩,⟨Z2770,(R Z7819 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z181 76),Z4348,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1307,Z5544,Z1307,Z1307⟩,⟨Z2045,Z7146,Z2045,Z2045⟩,Z3043⟩,⟨⟨(R u80 Z384 80),Z4532,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u76 Z1456 76),Z5724,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2237 u108 108),Z7498,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩,⟨⟨Z830,Z4814,Z830,Z830⟩,⟨(R Z1654 u88 88),(R (R Z6478 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5442,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u14 Z255 14),Z4379,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1353,Z5591,Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R (R Z7227 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u14 Z476 14),Z4572,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1489 93),Z5797,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2307 45),Z7533,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3455⟩,⟨⟨Z923,Z4838,Z923,Z923⟩,⟨Z1751,(R Z6574 u108 108),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R Z7696 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4256,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z5472,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1963,(R Z7015 u64 64),Z1963,Z1963⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R Z298 u78 78),Z4449,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,Z5620,Z1383,Z1383⟩,⟨Z2162,Z7311,Z2162,Z2162⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4654,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6074 u108 108),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7596 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3505⟩,⟨⟨Z970,Z4869,Z970,Z970⟩,⟨Z1811,Z6766,Z1811,Z1811⟩,⟨(R u49 Z2591 49),(R Z7722 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z5515,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1990 39),(R (R Z7108 u24 24) u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2982⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4495,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1418,Z5673,Z1418,Z1418⟩,⟨Z2198,(R Z7361 u64 64),Z2198,Z2198⟩,(R u126 Z3306 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4790,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z6359,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7641 u24 24) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3575⟩,⟨⟨Z998,Z5341,Z998,Z998⟩,⟨Z1828,(R (R Z6826 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u120 Z2661 120),(R Z7775 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1009,Z5358,Z1009,Z1009⟩,⟨Z1833,(R Z6841 u108 108),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7783,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z162 u12 12),Z4324,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1254,Z5525,Z1254,Z1254⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7113 u24 24) u88 88),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z2999⟩,⟨⟨Z353,Z4514,Z353,Z353⟩,⟨(R u60 Z1428 60),Z5692,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2210 u47 47),(R Z7370 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3323⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4799,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1606,Z6414,Z1606,Z1606⟩,⟨(R u80 Z2476 80),(R (R Z7646 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u88 88),Z5424,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1863,(R (R Z6905 u24 24) u88 88),Z1863,Z1863⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7840,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u76 Z187 76),Z4365,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1327,Z5553,Z1327,Z1327⟩,⟨Z2069,(R Z7162 u64 64),Z2069,Z2069⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 Z397 80),Z4549,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1472 29),Z5742,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,(R (R (R Z7505 u24 24) u88 88) u108 108),Z2243,Z2243⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4820,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),Z5453,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1937,Z6982,Z1937,Z1937⟩,(R u120 Z2867 120)⟩,⟨⟨(R u14 Z264 14),Z4404,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1358,Z5599,Z1358,Z1358⟩,⟨(R u109 Z2128 109),(R Z7247 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u76 Z489 76),Z4599,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1496 93),Z5842,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R (R Z7570 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3463⟩,⟨⟨Z932,Z4848,Z932,Z932⟩,⟨Z1759,(R Z6602 u108 108),Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z7705 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4271,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5488,Z1148,Z1148⟩,⟨Z1971,(R (R Z7041 u24 24) u88 88),Z1971,Z1971⟩,(R u49 Z2907 49)⟩,⟨⟨(R u15 Z308 15),Z4467,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,Z5638,Z1404,Z1404⟩,⟨Z2182,(R Z7325 u108 108),Z2182,Z2182⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z564 u79 79),Z4674,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1554 29),Z6126,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z7612 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3528⟩,⟨⟨Z982,Z4884,Z982,Z982⟩,⟨(R Z1817 u103 103),(R (R Z6806 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R Z7740 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z5376,Z1018,Z1018⟩,⟨Z1837,(R Z6849 u108 108),Z1837,Z1837⟩,⟨Z2734,(R Z7799 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z166 u12 12),Z4332,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1281 93),Z5532,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2032 39),Z7126,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u60 Z3006 60)⟩,⟨⟨Z366,Z4519,Z366,Z366⟩,⟨(R u76 Z1442 76),Z5710,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2229,(R Z7381 u108 108),Z2229,Z2229⟩,Z3328⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4803,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6451 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2493 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5431,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),(R Z6925 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2779⟩,⟨⟨(R u65 Z221 65),Z4369,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z5567,Z1333,Z1333⟩,⟨Z2074,Z7182,Z2074,Z2074⟩,(R u60 Z3055 60)⟩,⟨⟨(R u1 Z421 1),Z4556,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1477 29),Z5760,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),(R (R Z7509 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3417⟩,⟨⟨Z883,Z4827,Z883,Z883⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),Z5458,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,(R Z6991 u64 64),Z1948,Z1948⟩,(R u120 Z2872 120)⟩,⟨⟨Z277,Z4424,Z277,Z277⟩,⟨Z1368,Z5607,Z1368,Z1368⟩,⟨Z2151,(R Z7264 u64 64),Z2151,Z2151⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R Z510 u78 78),Z4603,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1502 29),(R (R Z5982 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3488⟩,⟨⟨Z941,Z4853,Z941,Z941⟩,⟨Z1763,(R (R Z6651 u64 64) u108 108),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z7710,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4290,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z5498,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,(R (R Z7056 u24 24) u88 88),Z1975,Z1975⟩,(R u113 Z2934 113)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4487,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1410,Z5654,Z1410,Z1410⟩,⟨(R Z2186 u108 108),(R (R Z7335 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4692,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1564 29),(R Z6231 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7633 u24 24) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3555⟩,⟨⟨Z986,Z4897,Z986,Z986⟩,⟨Z1821,(R (R Z6818 u24 24) u88 88),Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z7748 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z5398,Z1025,Z1025⟩,⟨Z1847,Z6857,Z1847,Z1847⟩,⟨(R u120 Z2763 120),Z7804,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4343,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),Z5537,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2039 39),Z7139,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3038⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4528,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1450,Z5718,Z1450,Z1450⟩,⟨Z2233,Z7492,Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4808,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1639,(R (R (R Z6466 u24 24) u88 88) u108 108),Z1639,Z1639⟩,⟨(R u113 Z2507 113),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z5436,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6971 u24 24) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u39 Z2804 39)⟩,⟨⟨Z244,Z4376,Z244,Z244⟩,⟨Z1348,Z5580,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z7218,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3062 60)⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5778,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2264 u12 12),Z7513,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3451⟩,⟨⟨Z920,Z4832,Z920,Z920⟩,⟨Z1735,(R Z6566 u64 64),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z7692,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,⟨Z1139,Z5466,Z1139,Z1139⟩,⟨Z1957,Z7007,Z1957,Z1957⟩,(R u120 Z2880 120)⟩,⟨⟨(R Z294 u78 78),Z4442,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨Z2159,Z7280,Z2159,Z2159⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u15 Z531 15),Z4650,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6054 u24 24) u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,(R Z7581 u108 108),Z2329,Z2329⟩,Z3496⟩,⟨⟨Z967,Z4862,Z967,Z967⟩,⟨Z1799,Z6723,Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4310,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,Z5511,Z1192,Z1192⟩,⟨(R u39 Z1984 39),Z7101,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 Z2962 60)⟩,⟨⟨Z329,Z4492,Z329,Z329⟩,⟨Z1414,Z5662,Z1414,Z1414⟩,⟨Z2192,Z7343,Z2192,Z2192⟩,Z3300⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4787,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1568 29),Z6286,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R (R Z7637 u24 24) u88 88),Z2435,Z2435⟩,Z3569⟩,⟨⟨Z992,Z5322,Z992,Z992⟩,⟨Z1825,(R (R (R Z6822 u24 24) u88 88) u108 108),Z1825,Z1825⟩,⟨(R u60 Z2648 60),Z7770,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),Z5411,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1854,(R Z6873 u64 64),Z1854,Z1854⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7820 u108 108),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u76 Z182 76),Z4349,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1315,Z5545,Z1315,Z1315⟩,⟨Z2048,Z7150,Z2048,Z2048⟩,Z3044⟩,⟨⟨(R u80 Z388 80),Z4533,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1461 u124 124),Z5732,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2238 u108 108),(R Z7500 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4815,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6482 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5443,Z1101,Z1101⟩,⟨(R Z1920 u103 103),(R (R Z6978 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2818 120)⟩,⟨⟨(R u14 Z256 14),Z4388,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1354,Z5592,Z1354,Z1354⟩,⟨(R u109 Z2115 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u14 Z477 14),Z4587,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1490 93),Z5802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7546 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3456⟩,⟨⟨Z926,Z4839,Z926,Z926⟩,⟨Z1752,(R Z6575 u108 108),Z1752,Z1752⟩,⟨(R u49 Z2531 49),(R Z7698 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4258,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z5474,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1966,(R Z7016 u108 108),Z1966,Z1966⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z299 u78 78),Z4450,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1388,Z5624,Z1388,Z1388⟩,⟨Z2170,(R Z7313 u108 108),Z2170,Z2170⟩,(R Z3237 u47 47)⟩,⟨⟨(R u76 Z546 76),Z4655,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1531 93),(R Z6075 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R Z7598 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨Z971,Z4870,Z971,Z971⟩,⟨(R Z1812 u103 103),Z6770,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z7730,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3739⟩⟩,⟨⟨⟨Z139,Z4316,Z139,Z139⟩,⟨(R Z1197 u88 88),Z5516,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1993 39),(R (R Z7109 u24 24) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z349 u103 103),Z4496,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u60 Z1420 60),Z5674,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2199,Z7362,Z2199,Z2199⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4792,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),Z6379,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7642 u24 24) u64 64) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z999,Z5345,Z999,Z999⟩,⟨Z1829,(R (R Z6827 u24 24) u88 88),Z1829,Z1829⟩,⟨(R u120 Z2666 120),(R Z7776 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1011 u24 24),Z5362,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z7784,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z163 u12 12),Z4325,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1255 29),Z5526,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u60 Z3000 60)⟩,⟨⟨Z354,Z4515,Z354,Z354⟩,⟨(R u60 Z1431 60),Z5693,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2211 u47 47),Z7375,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3325⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4800,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6422 u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2477 80),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z5425,Z1042,Z1042⟩,⟨(R Z1865 u108 108),(R (R Z6920 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2776 120)⟩,⟨⟨Z190,Z4366,Z190,Z190⟩,⟨Z1328,Z5554,Z1328,Z1328⟩,⟨(R u120 Z2070 120),(R (R Z7176 u24 24) u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z402 u88 88),Z4550,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1473 29),Z5746,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,(R (R Z7506 u24 24) u88 88),Z2244,Z2244⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4821,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6502,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),Z5454,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,Z6984,Z1940,Z1940⟩,(R u120 Z2868 120)⟩,⟨⟨(R u14 Z265 14),Z4418,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1359,Z5601,Z1359,Z1359⟩,⟨Z2136,(R Z7256 u64 64),Z2136,Z2136⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z499 76),Z4600,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5846,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2318 109),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3464⟩,⟨⟨Z933,Z4849,Z933,Z933⟩,⟨Z1760,(R Z6603 u108 108),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z7706,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4274,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,Z5489,Z1161,Z1161⟩,⟨Z1972,Z7044,Z1972,Z1972⟩,(R u113 Z2921 113)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4470,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1407,Z5642,Z1407,Z1407⟩,⟨(R Z2183 u108 108),(R (R Z7332 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4675,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),Z6182,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7617 u64 64) u108 108),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3531⟩,⟨⟨Z983,Z4888,Z983,Z983⟩,⟨Z1818,Z6809,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z7741 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,Z5377,Z1019,Z1019⟩,⟨Z1838,Z6850,Z1838,Z1838⟩,⟨Z2744,(R Z7800 u108 108),Z2744,Z2744⟩⟩,⟨⟨(R Z167 u12 12),Z4334,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1286 93),Z5533,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2034 39),(R Z7127 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4520,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1444,Z5711,Z1444,Z1444⟩,⟨Z2230,(R (R Z7382 u64 64) u108 108),Z2230,Z2230⟩,Z3331⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4804,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6454 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u108 108),(R (R Z6947 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u65 Z227 65),Z4370,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z5571,Z1335,Z1335⟩,⟨(R u120 Z2075 120),(R (R Z7203 u24 24) u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z440 65),Z4563,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1479 29),Z5768,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2254 60),(R (R Z7510 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3424⟩,⟨⟨Z894,Z4828,Z894,Z894⟩,⟨Z1723,(R Z6542 u108 108),Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5459,Z1127,Z1127⟩,⟨Z1949,Z7001,Z1949,Z1949⟩,(R u120 Z2874 120)⟩,⟨⟨Z285,Z4426,Z285,Z285⟩,⟨Z1369,Z5608,Z1369,Z1369⟩,⟨Z2152,(R Z7272 u108 108),Z2152,Z2152⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6003 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨Z959,Z4858,Z959,Z959⟩,⟨Z1765,(R Z6671 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z7712 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4294,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z5502,Z1186,Z1186⟩,⟨Z1976,(R (R Z7083 u24 24) u88 88),Z1976,Z1976⟩,(R u113 Z2939 113)⟩,⟨⟨(R u15 Z317 15),Z4488,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1411,Z5656,Z1411,Z1411⟩,⟨Z2187,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2187,Z2187⟩,(R u126 Z3294 126)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4707,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z6246 u24 24) u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2409 109),(R (R Z7634 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3563⟩,⟨⟨Z988,Z5315,Z988,Z988⟩,⟨Z1822,(R (R Z6819 u24 24) u88 88),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3911,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,Z5402,Z1030,Z1030⟩,⟨Z1848,(R Z6862 u64 64),Z1848,Z1848⟩,⟨(R u120 Z2764 120),Z7805,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z178 76),Z4344,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1299 93),Z5541,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,(R Z7144 u64 64),Z2041,Z2041⟩,Z3041⟩,⟨⟨Z380,Z4530,Z380,Z380⟩,⟨(R u76 Z1451 76),Z5719,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2235,(R Z7494 u108 108),Z2235,Z2235⟩,Z3339⟩,⟨⟨(R u80 Z823 80),Z4812,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u80 Z1642 80),(R (R Z6470 u24 24) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2508 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4011,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),Z5437,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),(R (R Z6973 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u39 Z2807 39)⟩,⟨⟨Z247,Z4377,Z247,Z247⟩,⟨Z1350,Z5587,Z1350,Z1350⟩,⟨(R u45 Z2089 45),(R Z7220 u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u14 Z465 14),Z4568,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1486 93),Z5782,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z7519,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3452⟩,⟨⟨Z921,Z4833,Z921,Z921⟩,⟨Z1736,(R Z6567 u64 64),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z7693,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,⟨Z1140,Z5467,Z1140,Z1140⟩,⟨Z1960,(R Z7009 u108 108),Z1960,Z1960⟩,(R u120 Z2883 120)⟩,⟨⟨(R Z295 u78 78),Z4443,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1380,Z5616,Z1380,Z1380⟩,⟨Z2160,(R Z7282 u64 64),Z2160,Z2160⟩,Z3211⟩,⟨⟨(R Z536 u12 12),Z4651,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),Z6058,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z7582,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩,⟨⟨Z968,Z4863,Z968,Z968⟩,⟨Z1800,(R Z6724 u108 108),Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z7720,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4311,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z5512,Z1193,Z1193⟩,⟨(R u39 Z1987 39),(R Z7106 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u126 Z2978 126)⟩,⟨⟨Z332,Z4493,Z332,Z332⟩,⟨Z1415,Z5667,Z1415,Z1415⟩,⟨Z2193,Z7344,Z2193,Z2193⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4788,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6350,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7638 u24 24) u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3570⟩,⟨⟨Z993,Z5335,Z993,Z993⟩,⟨Z1826,(R (R Z6823 u24 24) u88 88),Z1826,Z1826⟩,⟨(R Z2651 u56 56),Z7772,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),Z5418,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1856,(R (R Z6889 u24 24) u88 88),Z1856,Z1856⟩,⟨(R u120 Z2772 120),(R Z7821 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z184 76),Z4350,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1321,Z5546,Z1321,Z1321⟩,⟨(R Z2056 u56 56),(R Z7152 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3045⟩,⟨⟨(R u80 Z390 80),Z4534,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1468 29),Z5733,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),(R (R Z7501 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4816,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6486 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5445,Z1105,Z1105⟩,⟨Z1924,(R (R Z6979 u24 24) u88 88),Z1924,Z1924⟩,(R u120 Z2820 120)⟩,⟨⟨(R u14 Z261 14),Z4400,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z7238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u14 Z478 14),Z4588,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1491 93),Z5806,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z7554,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨Z927,Z4840,Z927,Z927⟩,⟨Z1753,Z6578,Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z7699,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4260,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z5475,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,(R Z7020 u108 108),Z1967,Z1967⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z300,Z4451,Z300,Z300⟩,⟨Z1394,Z5632,Z1394,Z1394⟩,⟨Z2171,Z7314,Z2171,Z2171⟩,Z3242⟩,⟨⟨(R u76 Z547 76),Z4656,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6078,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7599,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3508⟩,⟨⟨Z972,Z4871,Z972,Z972⟩,⟨(R Z1813 u103 103),(R (R Z6794 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z7733,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3741⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨(R Z1198 u88 88),Z5520,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z7110 u24 24) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u126 Z2990 126)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4510,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u60 Z1422 60),Z5675,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2204,(R Z7363 u108 108),Z2204,Z2204⟩,Z3317⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4793,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6402 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7643 u24 24) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3591⟩,⟨⟨Z1003,Z5347,Z1003,Z1003⟩,⟨Z1830,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1830,Z1830⟩,⟨(R u120 Z2667 120),(R Z7778 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25306 ok25306)
