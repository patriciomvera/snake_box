import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 8707709976289488486564) (lf 7822230222052832739358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972369429) (lf 136354475212896) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 11811323912) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476787339) (lf 1144006672785104936) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 123156577386536) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 936833944174329870) (lf 15101305045) (lf 15101305045)) (node (lf 9150697582724241866934) (lf 936845488912203788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704687637) (lf 954873077803057219) (lf 5704687637) (lf 5704687637)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 140754334023716) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 1108015258624950294) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 7822194185559232315408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249747652) (lf 131953610063926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579047833768) (lf 1044943975603830854) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506491) (lf 1098992670099800144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 7822320294045380313118) (lf 131403519221927) (lf 131403519221927)) (node (lf 65426915254343) (lf 137999715434504) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 1098969576328445960) (lf 16443662547) (lf 16443662547))) (node (node (lf 774698310208405636) (lf 1116987276527599660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499305) (lf 98967589650476) (lf 1499305) (lf 1499305)) (node (lf 1826975) (lf 11812429844) (lf 1826975) (lf 1826975)) (node (lf 17249018103) (lf 882783596853772302) (lf 17249018103) (lf 17249018103))) (node (node (lf 156136825651220) (lf 963886874261880899) (lf 156136825651220) (lf 156136825651220)) (node (lf 117111478853765) (lf 900818886352961588) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1098969578946330662) (lf 7047274567) (lf 7047274567)) (node (lf 3260687) (lf 7674728330355460833316) (lf 3260687) (lf 3260687))) (node (node (lf 1333088032240467976) (lf 1008885487811166224) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129757137633420) (lf 1080981565829988416) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906726061) (lf 1130534362313244752) (lf 15906726061) (lf 15906726061)) (node (lf 3162439) (lf 140753998577782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 954852740864573456) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849705) (lf 131951999451166) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348809) (lf 138004547862536) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641074869) (lf 1044942872669356040) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 96217938911367) (lf 12080930868) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564851) (lf 9371846803936382615596) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 137999849668630) (lf 876645) (lf 876645)) (node (lf 1720444884832141406) (lf 140749300678670) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 319523) (lf 1117010368419266646) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 129754184245356) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 936845490657034278) (lf 3522845) (lf 3522845))) (node (node (lf 7181017131) (lf 9150548910053085855760) (lf 7181017131) (lf 7181017131)) (node (lf 62127843385361) (lf 9371900862525073948744) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 1130533264412213352) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391835) (lf 1044943972181147718) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541129293831) (lf 1116982328389730334) (lf 22541129293831) (lf 22541129293831)) (node (lf 12148170899) (lf 1008898681950699560) (lf 12148170899) (lf 12148170899)) (node (lf 1007711) (lf 882790748511567884) (lf 1007711) (lf 1007711)) (node (lf 140204444672243) (lf 1099005860212703240) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114908697059469) (lf 109964249595968) (lf 114908697059469) (lf 114908697059469)) (node (lf 499765) (lf 139649520484396) (lf 499765) (lf 499765)) (node (lf 1892515) (lf 882795697320525860) (lf 1892515) (lf 1892515)) (node (lf 141304291852528) (lf 891803990382395414) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 95119098552453) (lf 16644595832) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852101) (lf 1116992771199598646) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803303) (lf 138001863344196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 1062957276011003972) (lf 3309863) (lf 3309863))) (node (node (lf 97318390292645) (lf 774706001621647390) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 123159530176596) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 1099009161364930670) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211625) (lf 1153055658985029712) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 8707709976289488437388) (lf 9150395795362336374814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135043605) (lf 139654083887216) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 127550328324104) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3020005387) (lf 810742501865848876) (lf 3020005387) (lf 3020005387)) (node (lf 65424633159703) (lf 136350717116456) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 1071953477733564428) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836371463) (lf 963880284506996808) (lf 47830836371463) (lf 47830836371463)) (node (lf 1614019) (lf 116559910174766) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 882796796832153638) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 9002758795676143108132) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 9150368766067990708240) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906513093) (lf 963880277192015936) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 130853695766616) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 7896161313535881281566) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 16845766664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 108863462883336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603766799) (lf 13087637548) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711590057) (lf 100067101294636) (lf 16711590057) (lf 16711590057)) (node (lf 12986944728738600517712) (lf 138001997414420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16712114409) (lf 1044913185855029262) (lf 16712114409) (lf 16712114409))) (node (node (lf 157232243326990) (lf 1080980466318344227) (lf 157232243326990) (lf 157232243326990)) (node (lf 15369543813) (lf 1080962874132135988) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 140754334040102) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 8707800041680603316260) (lf 3178773) (lf 3178773))) (node (node (lf 11342766245) (lf 7822320286348798918672) (lf 11342766245) (lf 11342766245)) (node (lf 16040730767) (lf 1117015860944044096) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 127553751547992) (lf 15906676909) (lf 15906676909)) (node (lf 3293511) (lf 1153030369411907652) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 1116982327450206224) (lf 1543577607) (lf 1543577607)) (node (lf 132503030833297) (lf 139648580960286) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 138005084798984) (lf 66526963769429) (lf 66526963769429)) (node (lf 1117027414004367540) (lf 1044943972181000200) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 6420178585566483398790) (lf 963870386754863158) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 10402594838) (lf 843811) (lf 843811)) (node (lf 141304358953151) (lf 9076861011850404134926) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 9150593965840568942644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 134152231018612) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490079) (lf 936839987864404006) (lf 3490079) (lf 3490079))) (node (node (lf 15772000427) (lf 9371954874934276915216) (lf 15772000427) (lf 15772000427)) (node (lf 1513271052884049936) (lf 8855446071655795523656) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114718443) (lf 1130537662458789992) (lf 17114718443) (lf 17114718443)) (node (lf 3375457) (lf 1153055658313941062) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133315338245) (lf 1144021518340046878) (lf 40133315338245) (lf 40133315338245)) (node (lf 16308920467) (lf 7822320299542938452008) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 1044920335097200652) (lf 2056413) (lf 2056413)) (node (lf 140204444672183) (lf 140753326931976) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11879456909) (lf 117658683621440) (lf 11879456909) (lf 11879456909)) (node (lf 12819292335) (lf 819750793988456494) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130517866685792292) (lf 1990851) (lf 1990851)) (node (lf 141303889133792) (lf 108863462883350) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 8265042165009354391606) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 1071964473856475204) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391789) (lf 140750643134532) (lf 3391789) (lf 3391789))) (node (node (lf 130303739125925) (lf 9150359766565317345310) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353737) (lf 136353669906516) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792527921232) (lf 140754334629998) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3178861) (lf 1099008059235991640) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3309943) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 7822239229252087496734) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364932) (lf 85221680726024) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8892402629997261095088) (lf 1098968476816801800) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887652990688889487364) (lf 94562496806956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16577388723) (lf 95669054717996) (lf 16577388723) (lf 16577388723)) (node (lf 8523603999) (lf 1098963530759962638) (lf 8523603999) (lf 8523603999)) (node (lf 1693419988264583272) (lf 1153035863212032012) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777044239291965458) (lf 1117002671837872200) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11953940565910847266882) (lf 9150593962542034059310) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676901) (lf 91269867700262) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 936845490522816548) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 98965710602256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906513037) (lf 13422362688) (lf 15906513037) (lf 15906513037)) (node (lf 1941613) (lf 140750777180230) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 1062977067220303976) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 756694357259911184) (lf 1409392645) (lf 1409392645)) (node (lf 8781442908838841073806) (lf 9371900839435329765406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108007568553951430) (lf 138001997414408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 64329148440629) (lf 129754184122376) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9961448974183116652550) (lf 963877534318641198) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1007677) (lf 1080958476085624876) (lf 1007677) (lf 1007677)) (node (lf 1585320401323098192) (lf 138004547862548) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1040507) (lf 7674584203072756809742) (lf 1040507) (lf 1040507))) (node (node (lf 14966579343) (lf 14228414548) (lf 14966579343) (lf 14966579343)) (node (lf 12027664485213765386246) (lf 8265042163909842763828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 138001998282822) (lf 16040927463) (lf 16040927463)) (node (lf 3211543) (lf 1153035864822644772) (lf 3211543) (lf 3211543))) (node (node (lf 11879653541) (lf 109960827043856) (lf 11879653541) (lf 11879653541)) (node (lf 130856783577286) (lf 1144046255204073536) (lf 130856783577286) (lf 130856783577286)) (node (lf 69826438324271) (lf 130852286480472) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244369) (lf 1044942872669519940) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 1144003925214478352) (lf 2617368583) (lf 2617368583)) (node (lf 8855234388183685070992) (lf 6715425583125804515368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12691900407449987498068) (lf 17181925384) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023543) (lf 1044949469739221000) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 1116992771199516707) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056363) (lf 117659287601196) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 138004547862550) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106302) (lf 114361021104148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 15033172003) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 131953475846196) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 17181311131) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 9003056034351061729318) (lf 3227941) (lf 3227941))) (node (node (lf 8633859947400709554314) (lf 9372062961325334003728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1974481) (lf 131954818023496) (lf 1974481) (lf 1974481)) (node (lf 140203773452463) (lf 140754334580840) (lf 140203773452463) (lf 140203773452463)) (node (lf 3514795) (lf 140751447720016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 92369916002344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987297813) (lf 109962437656616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1107970729880502284) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 96766418649100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1204243) (lf 131948912074816) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 954858784151830574) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1062939682415673380) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 135251742343190) (lf 3219847) (lf 3219847))) (node (node (lf 8412526037914533249156) (lf 6715371526736136437776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 8265096208204882935862) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 1107993270875504708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 1062958375522631750) (lf 3391797) (lf 3391797))) (node (node (lf 130304007577765) (lf 7379481342685233922078) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 76967290437640) (lf 132507192107185) (lf 132507192107185)) (node (lf 3309933) (lf 9076861061328427384936) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 1360147563759878158) (lf 963857187447767070) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1098999269653364932) (lf 10402054152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1990771) (lf 891803990382395400) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 963877534184423468) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974220161190) (lf 7896017206044386557996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827031) (lf 10402054164) (lf 1827031) (lf 1827031)) (node (lf 141303956300021) (lf 1153055654421626892) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1269907) (lf 1144024264971190339) (lf 1269907) (lf 1269907)) (node (lf 11953940565910645915652) (lf 136351119769646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041038983332) (lf 1062940781927301158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 1071953479344177188) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 100065222246416) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137731780) (lf 1080980466318344256) (lf 129757137731780) (lf 129757137731780)) (node (lf 1639371844329750572) (lf 1044949473161969744) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3227973) (lf 1108015262517346412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 89619861864464) (lf 4630683653) (lf 4630683653)) (node (lf 97318524526761) (lf 9371909846634584522782) (lf 97318524526761) (lf 97318524526761)) (node (lf 135254830145734) (lf 16845045768) (lf 135254830145734) (lf 135254830145734)) (node (lf 136905641320661) (lf 17181310984) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 900818886352863267) (lf 11745239183) (lf 11745239183)) (node (lf 1548467) (lf 7822320301741961707564) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 135250333057044) (lf 17248821469) (lf 17248821469)) (node (lf 2056435) (lf 936845489046421518) (lf 2056435) (lf 2056435))) (node (node (lf 1843345) (lf 1008923977362178134) (lf 1843345) (lf 1843345)) (node (lf 14430052551) (lf 8855392017465150701620) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 16845766744) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 1153049058962374692) (lf 3375389) (lf 3375389))) (node (node (lf 1044931881915957412) (lf 9150539902853831098384) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130856783495310) (lf 8265096218100487585864) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503584176538450182190) (lf 138005219033176) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3178841) (lf 936857580050448454) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4765048839) (lf 86865915412510) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 819747495453573160) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 66528440148023) (lf 127550328864776) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1225023080250851336) (lf 12214362166) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362575925) (lf 9150666019036560490540) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 747687708499165220) (lf 1876131) (lf 1876131)) (node (lf 141304358969585) (lf 1108015258624950292) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88255274378863047984037892) (lf 16107462768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 954863182198341686) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1130512371275055172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162407) (lf 1153051258119880742) (lf 3162407) (lf 3162407))) (node (node (lf 59926403915789) (lf 9150341752166807830558) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 139651399532616) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1108015261108060268) (lf 1974385) (lf 1974385)) (node (lf 3228003) (lf 9003074071839315427408) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1138699) (lf 1116985074618007587) (lf 1138699) (lf 1138699)) (node (lf 12685058213) (lf 9150548923247225389096) (lf 12685058213) (lf 12685058213)) (node (lf 1810525) (lf 1130494775464869902) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1153011673955860492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3556941843) (lf 548928) (lf 3556941843) (lf 3556941843)) (node (lf 21475369020) (lf 11677466670) (lf 21475369020) (lf 21475369020)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 114355115524118) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199943) (lf 9150341744470226436112) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035271) (lf 9371900852629469298742) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 936857584546742342) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 114361021169744) (lf 3424567) (lf 3424567))) (node (node (lf 103915460010125) (lf 9150368773764572102686) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 136353804124246) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 140746883694600) (lf 141303419363505) (lf 141303419363505)) (node (lf 3244399) (lf 1153052362329145452) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 7896017198347805163550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610181) (lf 139653010145376) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347121) (lf 91262015422472) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 765696608578928779) (lf 783720904101576748) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 30239992635415) (lf 9371954888128416448552) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843421) (lf 85221681332238) (lf 1843421) (lf 1843421)) (node (lf 9372063017957162926262) (lf 96766419206156) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10182981059645083369476) (lf 954873085252239432) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 96768164585510) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 792724804888477732) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 94567664025616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839325892) (lf 9372026953419035902006) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150666052578913616040) (lf 1130531063107223622) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522875) (lf 1107999869354557520) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 105015240155279) (lf 7896107270340352737310) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 91269867290632) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 1107976775717404680) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 11543085091) (lf 1171471) (lf 1171471)) (node (lf 16711606441) (lf 819749694476828716) (lf 16711606441) (lf 16711606441)) (node (lf 17114587295) (lf 11812167700) (lf 17114587295) (lf 17114587295)) (node (lf 16712130793) (lf 891790796242731022) (lf 16712130793) (lf 16712130793))) (node (node (lf 156136825651212) (lf 963886881576763476) (lf 156136825651212) (lf 156136825651212)) (node (lf 125907571875973) (lf 954862082686713908) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535)) (node (lf 3326223) (lf 7674737337554715590692) (lf 3326223) (lf 3326223))) (node (node (lf 1333122667058085896) (lf 1116971880478670864) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14966988999) (lf 1117010363385823296) (lf 14966988999) (lf 14966988999)) (node (lf 16175177957) (lf 1130537660848177232) (lf 16175177957) (lf 16175177957)) (node (lf 3211591) (lf 7674737355146901635140) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107763146522757) (lf 963859940119330832) (lf 107763146522757) (lf 107763146522757)) (node (lf 132503030849681) (lf 9372026940224896368670) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526963769431) (lf 130852286480392) (lf 66526963769431) (lf 66526963769431)) (node (lf 134705544077493) (lf 140750642249736) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 12080144436) (lf 10671480967) (lf 10671480967)) (node (lf 1564843) (lf 7896161321232462676012) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 11812429846) (lf 942181) (lf 942181)) (node (lf 1720444884832075870) (lf 891790797451083790) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 352291) (lf 14362001443) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 8855401024664405458996) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 138004548419692) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 96768164036646) (lf 3359007) (lf 3359007))) (node (node (lf 7181033515) (lf 117657408552976) (lf 7181033515) (lf 7181033515)) (node (lf 62128917192721) (lf 8855401035659521736776) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 1071984265065775208) (lf 17114734831) (lf 17114734831)) (node (lf 3490139) (lf 140750776631366) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133315338247) (lf 10940039198) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308936883) (lf 1116985074618204200) (lf 16308936883) (lf 16308936883)) (node (lf 12765696389844770111562) (lf 1130512367516958732) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775538391) (lf 1108013059601661960) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11879456911) (lf 116559171977280) (lf 11879456911) (lf 11879456911)) (node (lf 499757) (lf 7822230230848925761582) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891)) (node (lf 141304291852512) (lf 936839987327189014) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 125905692598437) (lf 1144050657881211000) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 12214337590) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1044942876092203076) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 1071964475265761348) (lf 3326247) (lf 3326247))) (node (node (lf 97318390292621) (lf 7822194193255813709854) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 9150666041026793046100) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171752) (lf 1130537662861443182) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3228009) (lf 1099005860212703320) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 139654620758136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 96768029392904) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140957189) (lf 819749701120606252) (lf 1140957189) (lf 1140957189)) (node (lf 1396180759362289702) (lf 783720897457799212) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510338079) (lf 1130533258372415502) (lf 6510338079) (lf 6510338079)) (node (lf 66528440393817) (lf 1098975075497836556) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832447049751) (lf 1008916278633300040) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1130511269750145062) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1153012775078117412) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027366541) (lf 1008916274136809536) (lf 14027366541) (lf 14027366541)) (node (lf 15906726059) (lf 1130534361642156102) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 134152230699096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 8855392005370522796062) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 107762541953032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 114361021104136) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 1144008874291871788) (lf 25840603750411) (lf 25840603750411)) (node (lf 2039989) (lf 9371765739143089799212) (lf 2039989) (lf 2039989)) (node (lf 1585320401457348696) (lf 10402594836) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249018089) (lf 1071934784021905422) (lf 17249018089) (lf 17249018089))) (node (node (lf 157236471259158) (lf 1117009266760155220) (lf 157236471259158) (lf 157236471259158)) (node (lf 8412670170696942895236) (lf 1116991671687970868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 107763951951940) (lf 7986798663) (lf 7986798663)) (node (lf 3195157) (lf 8781587017975575740452) (lf 3195157) (lf 3195157))) (node (node (lf 11879653543) (lf 7896107262643771342864) (lf 11879653543) (lf 11879653543)) (node (lf 14966907023) (lf 15033172032) (lf 14966907023) (lf 14966907023)) (node (lf 1080994218402152620) (lf 138004279394392) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342663) (lf 936856480538820676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (node (lf 132503030800529) (lf 7379472340983537303592) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426865737) (lf 135250333057032) (lf 66526426865737) (lf 66526426865737)) (node (lf 9150688575524852891828) (lf 1098987168514752520) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1187857) (lf 963870381587324982) (lf 1187857) (lf 1187857)) (node (lf 1466523) (lf 9371900847131911159852) (lf 1466523) (lf 1466523)) (node (lf 876579) (lf 127553751547926) (lf 876579) (lf 876579)) (node (lf 141304358887615) (lf 1153055654555844622) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400995) (lf 1144031961552699427) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 138005085290612) (lf 57731139051561) (lf 57731139051561)) (node (lf 3522847) (lf 8560226090190170095654) (lf 3522847) (lf 3522847))) (node (node (lf 11745452171) (lf 9150666003643397701648) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078722576) (lf 9150593976835685220424) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203773485231) (lf 1108013062084804712) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408225) (lf 1044949469739286608) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926016521) (lf 774711505823563816) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 7896107275837910876200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 136905775440087) (lf 1108019656671526920) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 114910844559501) (lf 117653516083264) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819292319) (lf 8264961095818015064110) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 90170356072484) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 114361021104150) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 6198817656675055681552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 8855337975369133785142) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 1130534361507938372) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 936857585956028486) (lf 3457325) (lf 3457325))) (node (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 9372062998708729348180) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107241) (lf 1130538762775740532) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195245) (lf 1108015258624950360) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960574963908) (lf 137998238859272) (lf 120960574963908) (lf 120960574963908)) (node (lf 9445818464107209818288) (lf 140748494503944) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95117487743115) (lf 954857689941966892) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819292327) (lf 810742495222071340) (lf 12819292327) (lf 12819292327)) (node (lf 15101321431) (lf 1130537656418992142) (lf 15101321431) (lf 15101321431)) (node (lf 1693419988264583256) (lf 1153049057351761932) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044238822162438) (lf 13423108168) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11953868501719538221060) (lf 123156980039726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547845) (lf 137999850078246) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 96768029818916) (lf 3326217) (lf 3326217))) (node (node (lf 8486322021408760414342) (lf 819734301314039824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906611397) (lf 1144024264971190336) (lf 15906611397) (lf 15906611397)) (node (lf 62129722662957) (lf 140754334302278) (lf 62129722662957) (lf 62129722662957)) (node (lf 3547567) (lf 1071984266475061352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651726) (lf 8855401012569777553438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122060220809414) (lf 114359611817992) (lf 122060220809414) (lf 122060220809414)) (node (lf 66528306044981) (lf 130853695766536) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 417835) (lf 1116987273641459756) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 130852286480404) (lf 15101321425) (lf 15101321425)) (node (lf 1007731) (lf 1153011674090078222) (lf 1007731) (lf 1007731))) (node (node (lf 999903581552459918) (lf 14227767363) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736542807803314182) (lf 8855337974269622157364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 114361021718608) (lf 16577798375) (lf 16577798375)) (node (lf 3277079) (lf 1044925280483475492) (lf 3277079) (lf 3277079))) (node (node (lf 128104984289445) (lf 9371846788543219826704) (lf 128104984289445) (lf 128104984289445)) (node (lf 122059750949006) (lf 16643981376) (lf 122059750949006) (lf 122059750949006)) (node (lf 13503584177088541573222) (lf 138004682096728) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3539285) (lf 140750642413636) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764852231) (lf 756694358199435294) (lf 4764852231) (lf 4764852231)) (node (lf 1080961229026328720) (lf 8264952085320225423400) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900403601495457864) (lf 698136016963354636) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440377399) (lf 1098992666072973320) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 44531361882121) (lf 1116992774085738550) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056347) (lf 9371909854331165917228) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 134150821412886) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 11811880980) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078338053) (lf 15033720928) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 136351522422836) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 17181311099) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 9076843010646034153510) (lf 3260709) (lf 3260709))) (node (node (lf 1417261) (lf 139647641436176) (lf 1417261) (lf 1417261)) (node (lf 1712273) (lf 9372026963314640552008) (lf 1712273) (lf 1712273)) (node (lf 16040911023) (lf 1071986464089030764) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 9003056057440805912656) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205152082650513412) (lf 900812289283219496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363716799950764785700) (lf 9371846801737359360040) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2056403) (lf 85221680775182) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 96766418665484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675923) (lf 136350381572160) (lf 1543675923) (lf 1543675923)) (node (lf 17114325151) (lf 963865983540789294) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130533259848810532) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 17181310998) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 756683906530738192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 8855392018564662329398) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803241) (lf 1130538759554515012) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 1071965574777389126) (lf 3424565) (lf 3424565))) (node (node (lf 103915728511117) (lf 7822203200455068467230) (lf 103915728511117) (lf 103915728511117)) (node (lf 16309199059) (lf 9150666042126304673878) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 96766418583560) (lf 141303419363561) (lf 141303419363561)) (node (lf 3342701) (lf 1153052362060709992) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 97318524510375) (lf 1116979577060065310) (lf 97318524510375) (lf 97318524510375)) (node (lf 134155184283844) (lf 16844505096) (lf 134155184283844) (lf 134155184283844)) (node (lf 7986913395) (lf 936839987327189000) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940485) (lf 1008900885470511148) (lf 9731940485) (lf 9731940485)) (node (lf 12282405033) (lf 8264952087519248678956) (lf 12282405033) (lf 12282405033)) (node (lf 17114587351) (lf 90170355646484) (lf 17114587351) (lf 17114587351)) (node (lf 136905775554793) (lf 78066802130958) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 14295834821) (lf 139649654702126) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 1130533259983028262) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1098975077108449316) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241189) (lf 9371765723749927010320) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960239304844) (lf 1117009263874179136) (lf 120960239304844) (lf 120960239304844)) (node (lf 1639371844329701420) (lf 1130531063778312272) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3260741) (lf 1108016362028974190) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 79169334018064) (lf 4630814725) (lf 4630814725)) (node (lf 97318524526737) (lf 9150593953745941037086) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287348821) (lf 127553751547912) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320629) (lf 891820483057057800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 96217938911371) (lf 954862087988478004) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 7896107278036934131756) (lf 1548459) (lf 1548459)) (node (lf 17248821457) (lf 17181925396) (lf 17248821457) (lf 17248821457)) (node (lf 2056427) (lf 96766553423886) (lf 2056427) (lf 2056427))) (node (node (lf 15033680016) (lf 1080981571400237142) (lf 15033680016) (lf 15033680016)) (node (lf 15503794375) (lf 9150539922645040398388) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 127555161251944) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 9076861023945032040484) (lf 3391773) (lf 3391773))) (node (node (lf 1400875) (lf 116557896908816) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8855392028460266979400) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 17181139032) (lf 16175194347) (lf 16175194347)) (node (lf 3211609) (lf 8560226107782356140102) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208351879) (lf 900809546275553310) (lf 11208351879) (lf 11208351879)) (node (lf 3557187603) (lf 8264961092519480180776) (lf 3557187603) (lf 3557187603)) (node (lf 761939) (lf 96767426265100) (lf 761939) (lf 761939)) (node (lf 69826975260727) (lf 134148203937800) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225023080250834952) (lf 1144021519950659638) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 1130494776941264932) (lf 1925351) (lf 1925351)) (node (lf 141304358969569) (lf 96768029392918) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274414891845003001860) (lf 16107044931) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 963870381587300406) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 936856485035114564) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211559) (lf 891820490170613828) (lf 3211559) (lf 3211559))) (node (node (lf 11068316684945203691532) (lf 92369580261406) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16175079633) (lf 9150548947436481200212) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946281) (lf 1108015258960576620) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309923) (lf 9076861048134287851600) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006739467) (lf 1116985074618228776) (lf 1006739467) (lf 1006739467)) (node (lf 16443220149) (lf 117659019165736) (lf 16443220149) (lf 16443220149)) (node (lf 6510321749) (lf 96767426281486) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363734) (lf 792724803277864972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5704425491) (lf 1597504) (lf 5704425491) (lf 5704425491)) (node (lf 21475369020) (lf 8265042160611307880494) (lf 21475369020) (lf 21475369020)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1107999865461932054) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 92368640737296) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 117659958689846) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063144) (lf 1130517868967493702) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 1044949474571255888) (lf 3359035) (lf 3359035))) (node (node (lf 130304812884133) (lf 95668115193886) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 139652339056726) (lf 16309182611) (lf 16309182611)) (node (lf 132507191877809) (lf 96766552817672) (lf 132507191877809) (lf 132507191877809)) (node (lf 3285391) (lf 9076897092324469669996) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 8707709976289488486540) (lf 8264952079822667284510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 136355548954736) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 11811340296) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 878297596391964716) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 9150666016837537234984) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810645) (lf 1044920335231418382) (lf 1810645) (lf 1810645)) (node (lf 9372058511608756486326) (lf 1044931879969292300) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327059) (lf 963880282359513160) (lf 30238650327059) (lf 30238650327059)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 96768164323366) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 7822203192758487072784) (lf 100617059377319) (lf 100617059377319)) (node (lf 127557309112518) (lf 136351656640566) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925227) (lf 1062958374113345606) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 140751448440912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 109961766567966) (lf 131404458762415) (lf 131404458762415)) (node (lf 65426915254295) (lf 137999849668616) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 140748628738056) (lf 16577880243) (lf 16577880243))) (node (node (lf 17043571204107) (lf 11544059948) (lf 17043571204107) (lf 17043571204107)) (node (lf 2039991) (lf 7822239236948668891180) (lf 2039991) (lf 2039991)) (node (lf 1843297) (lf 16845766676) (lf 1843297) (lf 1843297)) (node (lf 141303956283625) (lf 936826793187524622) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 1008922875703066708) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 963869282075672628) (lf 15369674949) (lf 15369674949)) (node (lf 7986864231) (lf 1130538757541249062) (lf 7986864231) (lf 7986864231)) (node (lf 3408145) (lf 936838888352776228) (lf 3408145) (lf 3408145))) (node (node (lf 1333122667058069512) (lf 9664200720) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 16040730823) (lf 14362001472) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 140751448268880) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227975) (lf 891820484265033796) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 1105927) (lf 1105927)) (node (lf 97318390276241) (lf 136350046027806) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426882121) (lf 138004682096648) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117027414004498644) (lf 936857579513495560) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11745222791) (lf 100059853537315) (lf 11745222791) (lf 11745222791)) (node (lf 1564827) (lf 8855392013067104190508) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 107762541953046) (lf 827459) (lf 827459)) (node (lf 14093884496544902529118) (lf 1153035863346249742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 417827) (lf 14362632278) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 117659824472116) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 130853696135278) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 1044931881714122790) (lf 3408159) (lf 3408159))) (node (node (lf 11745468587) (lf 9150593946049359642640) (lf 11745468587) (lf 11745468587)) (node (lf 1513271053890756680) (lf 117661166649416) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735727) (lf 1130534363923857512) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539291) (lf 1153049061244076102) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134925950983) (lf 10603749406) (lf 40134925950983) (lf 40134925950983)) (node (lf 12282388627) (lf 11274813480) (lf 12282388627) (lf 12282388627)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037)) (node (lf 140204444672231) (lf 140753058463752) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14026940559) (lf 116553870237760) (lf 14026940559) (lf 14026940559)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315)) (node (lf 141304291786976) (lf 1044926379994693654) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 125905424130181) (lf 17046986878) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120437257) (lf 1144014369366474806) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 1130531062973005892) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457321) (lf 1098986073030033476) (lf 3457321) (lf 3457321))) (node (node (lf 130304007577771) (lf 7895981169550786134046) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399313) (lf 131955623329876) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792662171728) (lf 1108016360619688046) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3309929) (lf 1108013059601662040) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 9371756724247253647390) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 129752774959212) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419117745) (lf 936838887815544840) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3020038157) (lf 94562295316515) (lf 3020038157) (lf 3020038157)) (node (lf 1396180759362289686) (lf 7379481350381815316524) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8523604055) (lf 1071941932995690510) (lf 8523604055) (lf 8523604055)) (node (lf 66528440295513) (lf 1107982274752593932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256632915856606773254) (lf 1117002669690388552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130512369261789222) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 882802294994272292) (lf 3227913) (lf 3227913))) (node (node (lf 6715398561535624495238) (lf 810727102059282448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611409) (lf 1080973869248479296) (lf 15906611409) (lf 15906611409)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 135251742343256) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 92369916026920) (lf 2483101701) (lf 2483101701)) (node (lf 7010555477762724118670) (lf 9150539910550412492830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116164807) (lf 138001863180296) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159701) (lf 11811880968) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 25840603750407) (lf 95668450885678) (lf 25840603750407) (lf 25840603750407)) (node (lf 2039977) (lf 954857684640202796) (lf 2039977) (lf 2039977)) (node (lf 1585320401457348688) (lf 127553751547924) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153058410315284712) (lf 1107963581577740302) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 157236471259150) (lf 1117009263874179139) (lf 157236471259150) (lf 157236471259150)) (node (lf 1630279) (lf 12080119860) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 138001864065092) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077))) (node (node (lf 128104984289447) (lf 8265042144118633463824) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040648847) (lf 1117024657037197376) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 129752774836312) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 8560226106682844512324) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764803079) (lf 9664225296) (lf 4764803079) (lf 4764803079)) (node (lf 797232803100295312) (lf 8264925063722461151272) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769417) (lf 138005219033096) (lf 66526963769417) (lf 66526963769417)) (node (lf 1103514964915290292) (lf 140750776483848) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9346855575561) (lf 963877534855512118) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056371) (lf 8855401020266358947884) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 138004279394326) (lf 942147) (lf 942147)) (node (lf 141304358756543) (lf 96768029392916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1466531) (lf 1144031966183538774) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 135251742646390) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 1153035864956862502) (lf 3178789) (lf 3178789))) (node (node (lf 15772016811) (lf 131951059927056) (lf 15772016811) (lf 15772016811)) (node (lf 1712329) (lf 123158724870216) (lf 1712329) (lf 1712329)) (node (lf 16040943791) (lf 1130538761970434152) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 1098992666073038928) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061023700435124228) (lf 783718705078321192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 8265042157312772997160) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 1071941932861472780) (lf 1827027) (lf 1827027)) (node (lf 136905775308983) (lf 140753863868424) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14027202705) (lf 123156241842240) (lf 14027202705) (lf 14027202705)) (node (lf 17114325175) (lf 8855256906177794457646) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1044925283906158628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 11811880982) (lf 3187075) (lf 3187075))) (node (node (lf 8412526040113757855906) (lf 7379409277394614468624) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333810761) (lf 109963377180726) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899561) (lf 1098986071620747332) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 108863463030854) (lf 3359023) (lf 3359023))) (node (node (lf 103915728511141) (lf 9371720695450234617886) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178546321) (lf 139652204838996) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363565) (lf 140754334679156) (lf 141303419363565) (lf 141303419363565)) (node (lf 3244397) (lf 140753863868504) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 1360112928808026126) (lf 900806791725056030) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 134155184283858) (lf 10402037768) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445818464106941382832) (lf 96768163627016) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9731940491) (lf 963864884028997667) (lf 9731940491) (lf 9731940491)) (node (lf 16577454263) (lf 7379508371979579588652) (lf 16577454263) (lf 16577454263)) (node (lf 1843423) (lf 1130538755930636302) (lf 1843423) (lf 1843423)) (node (lf 1693419988264484952) (lf 9076861010750892507148) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256777044239291965446) (lf 13422362691) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11953940559313576148996) (lf 9150666020136072118318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 1044926383417786406) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 1044931881579905060) (lf 3178765) (lf 3178765))) (node (node (lf 8486322024707295297670) (lf 7822239221555506102288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832672909) (lf 963886874261880896) (lf 14832672909) (lf 14832672909)) (node (lf 1639371844329750628) (lf 114359611883600) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178821) (lf 140753059053672) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 810737552788455440) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 9150548917749667250206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135254830145746) (lf 138002668584968) (lf 135254830145746) (lf 135254830145746)) (node (lf 66528305913909) (lf 134152230699016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 11677491246) (lf 9731956871) (lf 9731956871)) (node (lf 1414197357230571562) (lf 11543248940) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 17248821471) (lf 138004682096660) (lf 17248821471) (lf 17248821471)) (node (lf 1007723) (lf 1153012773601722382) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 14228676692) (lf 1302673) (lf 1302673)) (node (lf 98531217821732469624815622) (lf 109963242962996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 138002669371472) (lf 15638257863) (lf 15638257863)) (node (lf 3293463) (lf 9003056033251550101540) (lf 3293463) (lf 3293463))) (node (node (lf 15637749925) (lf 8265096187314162008080) (lf 15637749925) (lf 15637749925)) (node (lf 130855843971214) (lf 1144050653250650176) (lf 130855843971214) (lf 130855843971214)) (node (lf 110621361578709332567834670) (lf 134150821412952) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3359063) (lf 1153049061109858372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617434119) (lf 774708756708950046) (lf 2617434119) (lf 2617434119)) (node (lf 1080961229026295952) (lf 9150395800859894513704) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691900407449987498056) (lf 85221546557452) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69827109511255) (lf 1107999865461932040) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1224988445433233416) (lf 1116999922186387510) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9224227824150015983770) (lf 9150593961442522431532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 135250333057046) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 17181310996) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894341157) (lf 15033172035) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 139650057355316) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820872) (lf 17181925552) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 1153049059096592422) (lf 3309861) (lf 3309861))) (node (node (lf 59926403964965) (lf 756691603112132638) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 136352864600136) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383)) (node (lf 3162467) (lf 9076843033735778336848) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740205152083120300038) (lf 1080956280485314600) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11363716799950764785684) (lf 8265096200508301541416) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728667) (lf 738675560569667598) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 792723703766220812) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161436819) (lf 524323) (lf 14161436819) (lf 14161436819)) (node (lf 1144019320927797406) (lf 1008901980485582894) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047258181) (lf 1071946881670430756) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 936857579513495574) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9150539923744552026166) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 140750642962500) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359031) (lf 1107994371796418630) (lf 3359031) (lf 3359031))) (node (node (lf 130304812916909) (lf 7895990176750040891422) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 76971719622664) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162479) (lf 1153055660595642472) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 105015240155303) (lf 10603724830) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 90170355646472) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 91265370996744) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11611021453) (lf 1008913530458210348) (lf 11611021453) (lf 11611021453)) (node (lf 1499317) (lf 8855247897879028072492) (lf 1499317) (lf 1499317)) (node (lf 14967038111) (lf 91269867290644) (lf 14967038111) (lf 14967038111)) (node (lf 16712130805) (lf 747675606019391502) (lf 16712130805) (lf 16712130805))) (node (node (lf 6241296397) (lf 963886874261880867) (lf 6241296397) (lf 6241296397)) (node (lf 15369576645) (lf 8264961099116549947444) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167)) (node (lf 3211535) (lf 1107982276363206692) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241161) (lf 900799095143661584) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756332327052) (lf 14227767360) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177963) (lf 1062963871671484496) (lf 16175177963) (lf 16175177963)) (node (lf 3293509) (lf 140753461706862) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 900799095143686160) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849709) (lf 123155906297886) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603593) (lf 138004279394312) (lf 48934106603593) (lf 48934106603593)) (node (lf 134706483601589) (lf 936856480001851400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671480971) (lf 963869282075574307) (lf 10671480971) (lf 10671480971)) (node (lf 1548443) (lf 8855337969871575646252) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942032) (lf 90170355646486) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 1044931880103510030) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 1117010366271782998) (lf 1335331) (lf 1335331)) (node (lf 13490512007) (lf 116560312827956) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 138004279984232) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 882802295128490022) (lf 3440925) (lf 3440925))) (node (node (lf 3154485291) (lf 9371900831738748370960) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 9150539933640156676168) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 17181925464) (lf 132507192090799) (lf 132507192090799)) (node (lf 3277145) (lf 9076734941847163109446) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355835527) (lf 900827138461597726) (lf 13355835527) (lf 13355835527)) (node (lf 7717953587) (lf 9150404808059149271080) (lf 7717953587) (lf 7717953587)) (node (lf 1007709) (lf 96766419492876) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 135247849783304) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731956877) (lf 109962102112320) (lf 9731956877) (lf 9731956877)) (node (lf 532541) (lf 9372026947921477763116) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 96768030367780) (lf 1990887) (lf 1990887)) (node (lf 141304358904033) (lf 936838887815544854) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88255274414894044026257412) (lf 16644333688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 1008906378532094006) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487591464) (lf 1130517868833275972) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227943) (lf 936856486444400708) (lf 3227943) (lf 3227943))) (node (node (lf 11068532865973856059428) (lf 6420241643651337650206) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206673) (lf 117661971955796) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946257) (lf 1130538762238869612) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342691) (lf 1153051260938453072) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597722763) (lf 11275624488) (lf 9597722763) (lf 9597722763)) (node (lf 16443154597) (lf 8855446054063609479208) (lf 16443154597) (lf 16443154597)) (node (lf 794717) (lf 138000521609230) (lf 794717) (lf 794717)) (node (lf 9372063017957968363702) (lf 1153012773467504652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3556941829) (lf 139648916504640) (lf 3556941829) (lf 3556941829)) (node (lf 21475369020) (lf 8855337970971087274030) (lf 21475369020) (lf 21475369020)) (node (lf 7315693605) (lf 1130538757407031332) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 140751447654422) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 9371702673355143708688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747652) (lf 9150593966940080570422) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8855486620552901755048) (lf 108862053744710) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 1062963873080770640) (lf 3391803) (lf 3391803))) (node (node (lf 130303739076749) (lf 810734798640676894) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929188018558074372242) (lf 9150666047623862812768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 140747017928712) (lf 141303419347177) (lf 141303419347177)) (node (lf 3309935) (lf 1153056760375722092) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548871) (lf 3539315) (lf 548871) (lf 548871)) (node (lf 8707709974640019669132) (lf 8855247890182446678046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 9372063014101892137072) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419314385) (lf 108856348950536) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1140957195) (lf 810742494416699427) (lf 1140957195) (lf 1140957195)) (node (lf 65424633258007) (lf 131952670539816) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 1130531059349127182) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 1062946278478807052) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371475) (lf 963880277192015939) (lf 47830836371475) (lf 47830836371475)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138000521805862) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 747687704002871332) (lf 3383707) (lf 3383707))) (node (node (lf 100616656707719) (lf 8264925050528321617936) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557309112516) (lf 954873077803057216) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 127555160834136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 9371846796239801221150) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426780905495) (lf 11812429832) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 107763951239176) (lf 16309182643) (lf 16309182643))) (node (node (lf 17043571204103) (lf 11543273516) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482921) (lf 8855256905078282829868) (lf 1482921) (lf 1482921)) (node (lf 12986944728738600517712) (lf 107762541953044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018101) (lf 78071231332366) (lf 17249018101) (lf 17249018101))) (node (node (lf 52228882882575) (lf 1008922877850550356) (lf 52228882882575) (lf 52228882882575)) (node (lf 14295801989) (lf 1008905279020466228) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 140748629696550) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 8560226089090658467876) (lf 3457297) (lf 3457297))) (node (node (lf 97318121824421) (lf 1143993478645547024) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027382927) (lf 1144031961552699456) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 140754334384208) (lf 16175177901) (lf 16175177901)) (node (lf 3260743) (lf 8560181070686570725444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 1008895936393117712) (lf 1006706695) (lf 1006706695)) (node (lf 132503030833321) (lf 9372062969021915398174) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287332425) (lf 134150821412872) (lf 53332287332425) (lf 53332287332425)) (node (lf 1117027414004498612) (lf 108857557303304) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745353871) (lf 100066497396790) (lf 11745353871) (lf 11745353871)) (node (lf 2056383) (lf 9150539918246993887276) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 138001863180310) (lf 827427) (lf 827427)) (node (lf 141304358953199) (lf 1153049057485979662) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 9371909858729212428340) (lf 15503777927) (lf 15503777927)) (node (lf 62129454227529) (lf 138004682637422) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440927) (lf 140749300875302) (lf 3440927) (lf 3440927))) (node (node (lf 11611234443) (lf 123154966773776) (lf 11611234443) (lf 11611234443)) (node (lf 1513262256791027728) (lf 9371909869724328706120) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194287) (lf 1099005862830047336) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 9076861042636729712710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541129293829) (lf 13087522846) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308953267) (lf 1144006672785080360) (lf 16308953267) (lf 16308953267)) (node (lf 1810643) (lf 85221547114508) (lf 1810643) (lf 1810643)) (node (lf 140204444672215) (lf 1108015258624950280) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114910844559503) (lf 117653516058659) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685050028) (lf 98967723868206) (lf 12685050028) (lf 12685050028)) (node (lf 1925283) (lf 936838892849070116) (lf 1925283) (lf 1925283)) (node (lf 1157564758855909600) (lf 107763951239190) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 7896107283534492270646) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 1130533261996294212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375405) (lf 1107993272284790852) (lf 3375405) (lf 3375405))) (node (node (lf 95119232770189) (lf 8855211861385427648542) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 9372026969911710318676) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662138960) (lf 1130538762373087342) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3342697) (lf 140753058463832) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 819741997895434270) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206597) (lf 85221546491912) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107210014928) (lf 90165859352584) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3020005381) (lf 94568939257900) (lf 3020005381) (lf 3020005381)) (node (lf 12282388647) (lf 7895990184446622285868) (lf 12282388647) (lf 12282388647)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 66528306077785) (lf 140749300662284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10256777031044682629126) (lf 1117002666804314179) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130517866820010022) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 891809494249029668) (lf 3260681) (lf 3260681))) (node (node (lf 8486322024707362447522) (lf 8264952072126085890064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832771213) (lf 1117002666804314176) (lf 14832771213) (lf 14832771213)) (node (lf 1126030764565946538) (lf 1130538759688732742) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3506497) (lf 17181311064) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 123156241842243) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651750) (lf 116558836432926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068487) (lf 108862053597192) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306159669) (lf 127555160834056) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9961376916589078724614) (lf 954858784151683107) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 136351657132200) (lf 963864884029161516) (lf 136351657132200) (lf 136351657132200)) (node (lf 1585320401457315920) (lf 138004279394324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056315) (lf 792723703900438542) (lf 2056315) (lf 2056315))) (node (node (lf 12819095695) (lf 1117009268907638868) (lf 12819095695) (lf 12819095695)) (node (lf 12027736550504451858498) (lf 1144013269854847028) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 108863463579718) (lf 6912794663) (lf 6912794663)) (node (lf 3162391) (lf 9076734923155465437220) (lf 3162391) (lf 3162391))) (node (node (lf 15637749927) (lf 9150485859658302554128) (lf 15637749927) (lf 15637749927)) (node (lf 16040845455) (lf 16107044928) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574767) (lf 138004547862616) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211601) (lf 1153035866970128452) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (node (lf 1080961229026328744) (lf 95668786282536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12691792317210438565960) (lf 17181138952) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1117027413064843444) (lf 114355115524104) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 44531361898509) (lf 1008906383028650038) (lf 44531361898509) (lf 44531361898509)) (node (lf 1400987) (lf 9150548925446248644652) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 129752774836246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 936838887815544852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 1117015863829921888) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9150666023434607001652) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 138005219508342) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 1044926379995103270) (lf 3195173) (lf 3195173))) (node (node (lf 15771984011) (lf 136349106503696) (lf 15771984011) (lf 15771984011)) (node (lf 1843409) (lf 9150666034429723279432) (lf 1843409) (lf 1843409)) (node (lf 17114718439) (lf 140753058881640) (lf 17114718439) (lf 17114718439)) (node (lf 3490145) (lf 1107999865461997648) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205138888510980100) (lf 819747502097350696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 9150485872852442087464) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056415) (lf 1098963530625744908) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 792711609138135052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936845489248256140) (lf 131952334995520) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12819226783) (lf 100067235512366) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130531060825522212) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 127555160834070) (lf 3195139) (lf 3195139))) (node (node (lf 8412490009117514285188) (lf 86871082516496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 9371846809433940754486) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 1130537660042870852) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457327) (lf 1044943977013116998) (lf 3457327) (lf 3457327))) (node (node (lf 97318390243469) (lf 783713200876404766) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 140754334695542) (lf 132507192107217) (lf 132507192107217)) (node (lf 3260781) (lf 9003074085033454960744) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1360147563759878182) (lf 954849988058808350) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 134154714497220) (lf 16844488712) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445818463007429755056) (lf 882796790993436680) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11610988683) (lf 963864889196724268) (lf 11610988683) (lf 11610988683)) (node (lf 16577388711) (lf 7822230229749414133804) (lf 16577388711) (lf 16577388711)) (node (lf 17114603743) (lf 140747018821646) (lf 17114603743) (lf 17114603743)) (node (lf 1693419988130267224) (lf 1153051256375050252) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302683) (lf 13423370312) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 131953073193006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1130531060959739942) (lf 15369543845) (lf 15369543845)) (node (lf 3195149) (lf 1062946280089419812) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 8264961079325340647440) (lf 1384489) (lf 1384489)) (node (lf 15906414733) (lf 1008922871206674496) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 138002668650576) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195205) (lf 1071986465498316908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135254360342726) (lf 10402594824) (lf 135254360342726) (lf 135254360342726)) (node (lf 112434528969722038816768052) (lf 135251742343176) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671497359) (lf 98966985769012) (lf 10671497359) (lf 10671497359)) (node (lf 1564861) (lf 1144008871808335916) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 134150821412884) (lf 15101305041) (lf 15101305041)) (node (lf 2089211) (lf 882802293517877262) (lf 2089211) (lf 2089211))) (node (node (lf 1843359) (lf 1144030862041055267) (lf 1843359) (lf 1843359)) (node (lf 12027736550504384708614) (lf 9371846808334429126708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 11812429912) (lf 15638257831) (lf 15638257831)) (node (lf 3326231) (lf 9076843009546522525732) (lf 3326231) (lf 3326231))) (node (node (lf 15637815465) (lf 8855391997673941401616) (lf 15637815465) (lf 15637815465)) (node (lf 130856783577230) (lf 17046683712) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503521126143666995246) (lf 138005084799064) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3424599) (lf 9076861041537218084932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 89620801388574) (lf 4764917767) (lf 4764917767)) (node (lf 1080961228892078224) (lf 98967321215016) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691900407449987481672) (lf 137998104690700) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69827109511223) (lf 140751447654408) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1225023080250851340) (lf 12215148598) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 17181925398) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 140751447654420) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88253503491431971867082756) (lf 15033983072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874311) (lf 900819985864589366) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 891820488761327684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 9076861025044543668262) (lf 3326245) (lf 3326245))) (node (node (lf 33538124849165) (lf 7379454321087469649950) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948553) (lf 9372062992111659581512) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017710) (lf 1130537662727225452) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3195235) (lf 1153049061915164752) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740205152083120300036) (lf 1080956277062393896) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12148170917) (lf 116559507521576) (lf 12148170917) (lf 12148170917)) (node (lf 1126021967398977690) (lf 747682759824424974) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 140204310323383) (lf 7674584201973245181964) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 115460667555987) (lf 1335360) (lf 115460667555987) (lf 115460667555987)) (node (lf 21475369020) (lf 1116988373153087534) (lf 21475369020) (lf 21475369020)) (node (lf 7047258149) (lf 1130534359360454692) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 140750776483862) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 8264898028930557345808) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 116560447045686) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 140754334285892) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408183) (lf 140750777352262) (lf 3408183) (lf 3408183))) (node (node (lf 130304007577741) (lf 8855220868584682405918) (lf 130304007577741) (lf 130304007577741)) (node (lf 16309215443) (lf 9372026971011221946454) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 1107962482066030600) (lf 132507192074417) (lf 132507192074417)) (node (lf 3211631) (lf 9076870070726705397868) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 1144001175226941470) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 90168208162824) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577896691) (lf 1044926379994693640) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 1080958479508570156) (lf 11610988677) (lf 11610988677)) (node (lf 16711606453) (lf 9150395803058917769260) (lf 16711606453) (lf 16711606453)) (node (lf 2089183) (lf 137999849668628) (lf 2089183) (lf 2089183)) (node (lf 141303956300009) (lf 96766552883214) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 156134677839884) (lf 963886879429279828) (lf 156134677839884) (lf 156134677839884)) (node (lf 13490495621) (lf 100067638165556) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 1130534359494672422) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 140749300858916) (lf 3244303) (lf 3244303))) (node (node (lf 57727112224777) (lf 954842291477413904) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137731724) (lf 1144030862041055296) (lf 129757137731724) (lf 129757137731724)) (node (lf 132507057873069) (lf 1130533262801600592) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342661) (lf 140753864360052) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 954842291477176336) (lf 13221601413) (lf 13221601413)) (node (lf 97318524493969) (lf 9150666011339979096094) (lf 97318524493969) (lf 97318524493969)) (node (lf 66526426882133) (lf 129752774836232) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641205973) (lf 107758045659144) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222795) (lf 1116991674574110772) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 109962706092076) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 91269867290646) (lf 843877) (lf 843877)) (node (lf 1720444884832141422) (lf 1098975075632054286) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 303139) (lf 1117010363385823299) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9371900851529957670964) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 129754184507500) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 891809494383247398) (lf 3490077) (lf 3490077))) (node (node (lf 3020251147) (lf 8855401004873196158992) (lf 3020251147) (lf 3020251147)) (node (lf 53331750363153) (lf 116561655005256) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 1062977065811017832) (lf 16175194343) (lf 16175194343)) (node (lf 3342681) (lf 1153035867104346182) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13356032135) (lf 954852741804097566) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 954855485616947240) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 138000521592844) (lf 778323) (lf 778323)) (node (lf 113038991888536552793096246) (lf 17180590088) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 97316511015053) (lf 109955995164736) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 136350985551916) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 138000521789476) (lf 1892547) (lf 1892547)) (node (lf 141303956250849) (lf 1044925280483049494) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 99517413531813) (lf 16643981379) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1080963973643763766) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 107762542116932) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260711) (lf 107763951403076) (lf 3260711) (lf 3260711))) (node (node (lf 11068532865973856059404) (lf 6641602572536254922782) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16174948497) (lf 9150593983432754987092) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913489) (lf 140753327317100) (lf 62129856913489) (lf 62129856913489)) (node (lf 3178857) (lf 1153052360450097232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11476770955) (lf 1144006675268616232) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574692) (lf 9150593959243499175976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 882790748645785614) (lf 761941) (lf 761941)) (node (lf 9372063017957968232630) (lf 891809492638416908) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5704425477) (lf 954873083104755784) (lf 5704425477) (lf 5704425477)) (node (lf 2621505) (lf 109962840309806) (lf 2621505) (lf 2621505)) (node (lf 7852564549) (lf 140748495478820) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 135247849783318) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 774698305040252944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362699792580) (lf 123157516910646) (lf 114362699792580) (lf 114362699792580)) (node (lf 9150634525732254580904) (lf 138001997561926) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473723) (lf 1071971072335528016) (lf 3473723) (lf 3473723))) (node (node (lf 6936768500368374268044) (lf 7379508364282998194206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 131956428636256) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 91262015406088) (lf 132507057856721) (lf 132507057856721)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p32464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a0f1c1f303c60b5289fcf230a423c84706836b005e011476e913d86023c947678423080a0cd418b913ba08a1e8a89cc7c70ec144de3ad9135903a1e5c18a513382820604885817f05023cbc10585390d8e42fc898c4e30bad44be1cb8f21005e0c52896c4f11e5213d4895c3971e4144a6278855aa24f156c892d0910fbd448e2d584e30c89448618084ff08060c5a88fc1ad1e214476389911b8f0a1eac199511986060cc288bc3030f4e0cc221cc26d0c9510de21b846d087144561f88434a227187c28984eca223101418b501d86124072887c0490226000c039510d805e01ca885c28921f1442601680291ced441e1818335021e441687687a6a20714ac2138334a1b7436c02691018fca01cc87fc7c70e2143f628386a90afd43ee027807b001543e60a090f2a1ef1d7438fc80d0e3d43d68558072a1e7148c02a8180a1e3187c34e8680a1df1d7c876c7fb0e6543ae804812aa1d3126419c8430a087017c82150e7893a10d2872c49f0b861b3a82bc2f120ad438e1bd85090af1438659690df85b20b6c5504e89828e00f40b54e8589163b8a327ce851d02177c74446498c9e1354324476b900a1daa86ec6351739436e290855aa1b306f410c50d78a2e05ca86ac07d0141434e30f8646a1a3187c2898646a19f0a5414882d4a19b13ac01250cb89a2134c2eb50c98f0a1f9a863c50f206d431640d87a10665056609f803303b20562861c07d0191430635b86e28d07187c325467f8cfe137434148279efa3dfc2ed8f7a832b05242a081948f0720ac15a87930f05205e14688270ef3205c3bc50bf8a721b1c33e50bd886619ea85dc3f30c5142e60a581c70049428602690a0a16f1b2c37350b5803613b2859c52f06670c0c1994225844a1b2c2eb50b18606016419a50af8ea620263fd8808a15b052429e84eca157406438450a9892a0eca853c9910c6a26ea852c81d0e15428e80c87dea1430c0c199909f80e242763d0881b0e11426e1b883571861426627686b90c4611da84bc5310af5425615a878710461dea40ac2dd05f51bfe37f8814a1270c0418a509190361e82847c46b0735423609f81588c431ae4310508b860213d41b183148e331c643a846218c4211da83fc4f506ce156a835c49d02653bde25182f30da93b8e75384aa9d5b121418d839a9d571adc24d86790da53aa62568ea785fa1ede3e787d10f1d10ae21587b70e8d3a961fc83a708653a8e38586f180161bc43774ea1895a1b0c74fd0070f913a7617886d68eaf1ef4387440f89ee0562031c04900c601340258ee11dd2011c751821f01a63bd4065840f1dee183412a440f8092018c026804b1dc206ac774406381a601240258047008a018c7758ee31d4a05242a1875680c7012402580471d3a018c0248047074e0e9475540638a860524022840f00c61d5e0d5819080c7103c0248047008a087c03186870eae061474d8ea9052e3ab43468ea69d37182c1bc858080c7103c10f806100c60124023907f030a3a9c14b82a51d5a3a6c537852506f20dd47548ea1080a41aa207c049009a011c74f440d881a103c23b5089894a04ea843c1490a6e06b40c844c38cbe130c2ad50858a0e15ea835c007000241aa841c485073d420620286f10f2e0c5a36bc6b70dad41fe024804d008e01140a48543032606ac74f5077861241da83ec309028e0104012507b87e211da83cc4df09a241de1e6832aa0eb181c7bb4c8f890a11da405c81d0e551fd640d87f48df31be44054c8d991e323423b50738f8e1e7280fc60b203d3a761d38e9ca0e312ec09d474f903a1d3a3abc1490a8606ac0c946fd8dfa1d5a837c0250107046c041506d819604ea10ec21d04360b52827d04f062d41ae27a855b20720c5a3dec7fb0f793e6e28e851f1f353a96752821f1dc5419624183cf0735416e1d390648e87416c3a150698b5a08ca383c7430e0e419e3e484ac9d3f3ba41d38e9ea0cb0e9411950638d6e065429e85410dad41860a48194a0bf175482ec0c70465416e41187c8a0b3121420950578d6e127c2ea86d4a0ab05242a18194a07f169c81f505389060f841cd505187e210623ccc7990e33203438c504f820641363cd904b8ff61cb23f6c80d0fd9412630f8644a08f2ffc2d38ad6a08b20743cb50438a86064a820c7ed101a1e623dac8230f6940fe1f1839ca07b1cec3e54769903e1da23dbc6ff0f6d40ee3ce87c70ea91dce3cb881d0f751cf63b988170e791b4635b86d0a0731e5c40e87e0a06f16242d55035838a08ba819c5330af1160e268867c8b0316042688582904314e433e48018bce2084411880090070c9c20d47018e02200a818c299059208da817c14b029a0b52816c1c504091d663ac881b0f2940ae3c4873b903e1cea0afc15f05ca07fa814c2db157d1dc640f8770a04f0c3423b5025813e059c103502384be071417282d4a0430964146501f836e095280ec5130655406e3a6901990361d6280bc08501ad1f5680082fe8f230be4382c7050f211bb637687d5099d1dbe402876ea02b0bc4370476d90461db2809c3f10829404617e900f825a40363c3900b90461d0a804c8290e931f443a4500790462082802c2e50401400e17e90019042208c3c3470385ba0bf4046878f02461c0c39f4725811a048c06b873b103e1c927ffc47d05ba0482258c48b025512be2588459095d) (ReplayFast.packedGroup 6 0x1cb629581970fae460479083010a6a086c7828f1100ce01840658ce919ce45f47948f2522ca1e743cd87c70ff61f6c3b087fd0e5a467475885b50af6095c2838f2d08064524157826d1d9e44ac76e514985220a540f145b5828217642fb8f2b0a52084c2c39149030616d414091a2a33b032c8ce51a38d7a19f28cecf2523023c840a08ce919ce467410582271e5614a40c18281055e09b47678edd01e61014081519d8a6a430c12a824d025e0eb430481e31dee0a448c1c6250cf91f5e295821b00ce01843eb8f22a27b14242bd47d79e0a14bc1818f110282065c7928ecf1dba03cc211913d066a3c843d187a90f4e142440e87c70ff61f5c3cb87fd0e66044c1408289225e3cbc7948533229215ec8bc867ca26b03cc089512b81e6040a10dc52b032e032c0a485370322064c1748f11043633a4673828f05aa07cc8b682569e6344cc79585370292065c0c8820b1e46460c7988527233a3ca288fc7fd0b6d14ae295804b008e44d478250f5836e45b42c0452ba23e3cbc2958f051dba44fc2968141051243d40c0452ba27e14ac8958f22a283033489acf1122123ac2895cf1100e606b48c08f21060244d43855109843e421a295c52b228200bc8959108a343137c8cfc4e1004914ae026911f1e5e3ca42958f051dba452e18182892206455489cd1390f51450688f8f2f009a45048a5452ba23e3cbc295804d065a14dc7889087035a44cc1058f311e5646763d485870f8e1ff42db85d922d315ec2c0850906fd452e2958332a23f447c782914b1e4645a4185853319d2339c01791091e420ddc1a4842d085e466e1ca8476a2d33c940259168a2e714248b95199885a11da8b4d16900e5452e88f8f050096452c0259197a27e01ca8cac49908ed445e39987fb222d464e8599141a2821e828a7c4091e59447e8a78f231e4a447c8c08f211dba0c04017804900e61c2c40e879722420c5c79683ff2313141c824514f829214cc026911f03260a0476e918900e6000c792842302261ccc3fd87a7229d462602687130f0a1eac8a7cf111e6344cc79584c78a4e0cca198c81d0f2e448203bcf270662457c8a7819709de3c4403b8535230215ec790860109f63ca203bc077229e3cc47828f11032e131c791511ba2361d8a263cf2f009613bc26384bf22ea14c47958f25228e1ea43e38761232645b48c451939e5e45861448edc80ef453c7988f050096065c27784c5097e14cc8be857f1e5213e427d8f2d1e420ddc7928f2300ee43c420e916106693cc68a785371e623c928a7d15f229d464633084eca31f01348a3514fa31e01d48a7518f9e5213ec790914f2317459c8c0514f9e4601347928001098a12fc38987850f560cd42118edc86633c9c8a78330a2ff0ddc2be514fa2be453a8b5c04922fd453e8a78505032e462c29a916aa31b1e14409518ba29e45f479781971e46013478886010b023c941bf91470f42206c384806f072e44228c4c1830416084c758918781c609528c2c81d0fae133a8c1c505032e45aa8bec505032e14cc8b551778292064a8a7d15f229d1be637c879ca29f453c29a81971e4a4604790802f23063c1402591770af6141c8be8f2ca307453c79285351e61460629a83770a1215fa798c149032e0644788821f1d62011c79885090a0e3c84796917f805e45f68909157a14a01ba798d1571e6145ee2c09177a2da3c428a7d15f1e46453c2998f2f009a3c948a391618f42206c384917aa29f3ca479281971e2201348bb91611e0a14bc03b8141009a453c8bdd13f00dd45e635e85d90bee3cac2c385b2a29f0c0c3858713103a1e143eb87ab2292453c19a4077850201dc76e51779e5e451c3d0881b0e1201bc0178f210a1245d203bc04d0606108c03b8334a2eb15ec8b6c6091e61452626a86190af6133c2fb9148a2c3013418181490a6e064c76e8281052e3cbc881842700ef1e843d3881b0ff61c24399806f0006044a03ad1610a6a14148b6400180ea000403b517386ee15e28b8c297032545be180802f062d45b68b3857aa2d715ec8b0c5fd1e610cc679383311e4a4584782804b00ea457c8b4d1690e1620743cb916b22ce29ba8b4c70b103a1e5c8b4916b86ee459479051698a6a1a1c8b28f210a1215fc8b3c1b71e214596180802f22c70c5c2028ecea2c33c9429a8149035e3b740c9804905020a5c03a8f2f0e12109440d872f022603cc767515f8d563cc28aec73b0e89456e0e682d4a14b42943cb5159805e44828abc537035a18242bd5155828214bc0c051538a5642828a8c303028214bc0c083350502453e20e8680a29b1ea489c817ea2971c4c3c287ab216545262c38f2a94f30a9453c43319e46013479280750e261e143d583311db9451e181852b08420cd2198c30308460cc2899c221210d420670690811e52032c8998197033a01ac7888f05228e017c791852106063b74022801b003a33a47928423066a1ea43e387e50aaa1a1c346868f1e5e3cb4798861f0a820a5c85f818f2226086c2c751478bb2176c12a82211e5544ce899914586e63c92899cf29008a451402f8f051dba148c767802b00e61c4c38887850f8e1f9c3b0855b0ab21a1c2ec85db1e5644cc7985145a27e3c8c290804522874474039514190361c24039513f80563b3a840cf211c1a0dac022913f00be3c140ce802f060201cc7928ecf2102)) (q (ReplayFast.packedGroup 6 0x413c7678079032e3834001819d1e0a131402f84c31e5e3c943468edd084a0dcc78881490a86147c821828119ce33a40c991350ffa1cdc79087850f7e204c88f84530cbe3cb41ff86190a2609ec326472b841602c2388c149052e15040c744c59dba131476746ef89420ec20c9c14903260644147821c898b000c7068f2300f206747828149032e3c44262805b0dde3cbc14b854122ca063a377c0031c1a01e40ce8f0500b63ac41af83032206109c3d19137103a03343cb90811ced131670680f300063c8c1af830300f206747828149032e3c442618f2f2206109c3d387fb0e66044c14091630325130e0a48f2680f3383400191451c1a130c782804b1d9e3b747888e0d1e4a29ac3d084c31e0a1cac001852322e23c848a487130f0a1f9c2ad841d22523ca41cb8e7702821c443e3876102fe082c262870910361cbc385881d0dde00ac079800b021e43ec03c81251d6201748bcc0e301911cae00186870d1a1a3c7978f2d1dba1cac76744c38f4229ac20e8f251e2238340d584c28e57000c015914901e61c2c40e87970e5629e479091118a2641241ff90d104da040a53cc30109ea44423d0ca6b083a38340018f230606148402683350f42206c384919694d73b745358f0522f23834792804914f2465a8bad02b05ed29e600185230e261c443c287c70fce1d842ad910b09e63cbc8ba8f2c94d73c9478880030a8a06ac53c8f23070a108c53551799e4a383476e80030d1a3cbc3478f2d22e63c14025919722eb000c8b98f050a461c4c38887850f8e1eac3b090f9050243c429f8f2321eb0c0c87a51738a820a5c8785171805e440483f516da26219ea8b5c141042605fa8b4c409062f0c0418b5167828206028b2c2210769458e0c6853d043e0ed28a6c141098e084c8a651618a424472897c6c70cf544b60668070a1033834001912d225e42028afc50d2091443e29083328987000c1b9814920860a042618edd0f0a1c4c39b910e8987204c3f3800305020a5c797851f0d1a130a8a7c0492292019c89a4a798006052482182971e5e1a342128a78a29300ac03940bf817e009287ac423066943260a482972085413e0248edc9e4f15048b84ea18e2643242ac47f9a1921c4a3fbc5d51d391fae852807280073c9c8af8002885f10bc8cc400380063c9c3f5834b22f51fae8b38f2687570eac23b47a9890a1052004c00901611e762448ea08ef720743f5475f89fe102431b471b816216d640d871a868320343fc42958b6e1d8c3c287fe8523208c3bd82b480cf1ccc3fd870e80073c9c03380450f52017c02e8f051dba3834758814105221a1c35186a91e4a3cbc79682890a5a109430d865f101e204c3fd87850ebe1c3c39b81830226045400180a900dd0a4602e8eb11c1a3b7402f8f050a6a01147928f11036e460479090f506820a447978289084a45d418084ef00ee3b3a148c301036e0a443008f2909f645943ce8797103a1f1c3ad87f70fb616d2148c1b719d2339c2bd84d5209e1a0406580cd05220a5473b81e304ad450629a9172a27f03cc20280390205447e20384528f533c9c3d48066a20f0b9413f4f2b892a12f2408c61f0cf51ea67918f2b1e0a14bc70691070d0e1a8c3548f251e5e3cb48c784210c361ea43e3881122c2197a883cf2b1e0a011476e8e0d1e4614bc1818f2508460cd43d0881b0e12447c3d387fb0e661e8c40e872b1d9e00ac079811305020a2479782af04da040c1ff8407220e4124796511f832e465a883c5090a0e453c7904f2b808a016c795472d8e5a131a795cedd1c1a3c8c79586870d461aa47928f2f1e5a108c8c787a110361ee422984071d9d3cae7588edd035e14dc7918f2522d2108c2ec913f1e2217dc3008f2b1e523b3c29384c70b0e03cc3d491070f8e02a488f513f9dba383479284231d9e44de015912b80de1c4c3c287ab2231413e28485071e4245ac796406780ce383220dc1492085105e20b846708353cc637c86368ffb03cc202811308a61cdc3c287be8f4b19b421b432b86120caa396c0b10e3e1e92295c5330af513e615d822c80ef00e420280f3062e044c3ca807590361cba033cf2700ee1cb429a806709de01d43548f2d09f213fc7948f2106ee3c440db852a80eb1cb403380751e5213ec8c58f208e5b457c3968f311e0a3c8c0268f250ffa3cbc8a384210f4e3b3c76e87fb01e60a2439981128ffb3c440cb804d00ce13bc26284bf0a6645f42bd8f2909f23cb430f8edd08460cd43d487a70f8e1fec3fe87331dba14cc8bc8ecf0cfa03cc1408112a083082c2db4f319e461cb4788804d1e611cb6791913f009a019c25f914280cf457c033452b8c0215f210dc797080a20743dd845680cf032c295819700c2019c10d8e77019a45047888eb11e0a050439691811e423c94180904f05024524797852d2082082c89b8182a0830c0412a86011e520c54820912aa29305040cb917d22ca3ca43ce87c70fe21d84895820b044e060c2948f2aa257095412685d90bee074c79587d78b0e165a396c21b1cee14ac8a08f050282019c0308f230a5e0c0c7928ecf1dba108c07983350f46207437780870015086e295806700c2065c065821b1e221f5c3968f251e0a3cbc29691811e420c040a0904f050244ac10581830eb620743cb9162a09f0c04157826d1e4a3b3c76e80f3080a413a895d16d04a9) (ReplayFast.packedGroup 6 0x3f1c185805f0836064c0c8881b05020aec105841d01621c84876811301e241ba8ebce6706ba3faa8e8ce670052065c6ee8dd923ae3f1c8e88ec9008e0334037870b0e121c5c2da91dd1fe206740cf8f571f323cec8efc05f0a86064c0b5c1ed04f205aa8eece67019a01ec02391dd1e7606647ab8f9900be1cac84351dd9cce00a40cb850b02de074c04851d19cce00a40cb91db1fe247447cc8fdb1d9e034c7ab819900963cec037850b0e1605c4822827d1ff647747fec6ab1ff947768c08fb722423faa8edc05d032e399c0ce8f571f32087c8ecc5430321475e0cb8e671bba37648e68fdb239e3b248e88ff1033a067c7ab8f991e76016c10f818d03220a3c14984d123ab05c40b7827923a7078416a51d1832e399c6ee8dd91f32039c7678f5703323cec285817102de07b40f0827705aa088c80f51cf805203348e251cd8a4e013401480d3043b470c199415d832e3fdc7338ddd1bb2087479d819f033200b47f88f571f323b3c29b8ec9239a074c0f9819300be3f1c8d680530f4641143a791c5019603447ed860b04aa06248e7857b055e13bc136815ca39f46b43548feb1ff644848d551ad9cce0d641a991aca38b011c8e251cd9cce087479d8f99033e3fc40cb91cb81d2095c8e4c6091ff9471e075860b04ad08760cb8e67043a3d5c0ce8f991fe207bc8db421d832e37746ec8f9903f307e40f7816f1d12134426982770326087400b818f03a20a4c16a51c580a6470e84e806e83f309e40fc51c18e2a02428dfc3332276424a8dec51502e146ee2328434a37302741ce51b78a1605ba8dac74f0fc215628d9c3f1232946c63cf86fd02b546be202831683f307e40b551ad9fb646ae1c58fb68de714c437951a98a2e05c28d3c60b0af9469628b816ea33b108c7f5519981e601ec0188079860601e43e2481f80720c04079881f227d465e24c8430a31f1d3c0ad4753a0961d4a8c6c03b09ee15643f0904521251e663cc8090a317148c0ce817e8eef1c2c384874f2032056c846817f22ce0b7c13781bd0dea1ddc146517d809606748a449c19382271421d89b8a2f7169c3085171873645b623283b0a29708ac29e906099cf08ac673504fa09e435a87ac3fb0c4a03da3e2c05721e9197e30d91210cbe1f143cd41eb83d6162c8a5516589561dfc3e551638bbe3c628afc1cd09d9455623683b6a2a311c41d9514d894204ca8a5c07f03a145163e39139a072155289bc5310a0a17ac2bd512f8a0a15ea894c40508a5449e2fb9096a2474114889c039080a0c4a888c5070a661a6c2bd51098bf20952881d1470842440a882c73b1ffd440e3d387bd08a9086e10d87c6a1f7188c3d050f78902104a879d0ef1e31041e08386f084f70ccc2ef827aa1df187c34c87a0a1cb424477b43118ee60c4286dc4830731435e01a908aa17b13fc18b50bb9e26109478e481189420bac099455d8aba02c238fc5330d4615fa379c5f30af1157e299869b1021157638f86f2897f157c25f855ca16701ec37850818a1e0e7a835c4a30265418e6718ce508ed40c61749030a0ab14142f5857ca09f40e4821c4f50ab1408e29d83489e4b44e47924f2f88da0eca796c0b121ee05fa794c22119cf14f40c8482388ca0eca40fd04b001520762a18348903714d41a4480f8d324442406c05922a1201e2a090bc832706ac0c9480586be436a392c2e30e490c5618083149007149c8a647fb8292418a3eec30922251f6e02c914a8fb30c0c88142258bf20892207c13f081d1f4636e8baa8f9f1214401415d827e05720abc13f02ad056e09f815a86230c04188431386020c4a18cc3010631060e0a0818282fb05040be433586060cd20bfc14102fd1afe35886be8d8b1ac436246c18d621b0219bc303066d1b0e35886c28f8f0d9c67347938d32457a3a5c7930e951d063c987408f031f443c047858fa21f3a37dc7850df51c8e3c287228e271e1438946f78f8e1bda39ac7c70e691d9640287648e4f2014393477f903e1dfa37ac81f0de91dd641187748f8b1fec40747b1901a1ec238bc81d0e2d1bae40d86ea8c3b201c30e44cf8fba133a3e1c7db099d1f063ec84ce88c71f1423147818f86118a3bfc7c108c50ad63c082b48efb1dfc15a46f58efa0ad2005c6f500151bce379800a8dd71bac00546f78dee002a37dc6fb00153c9e2869122898f138c2d5405380a6131a792c05922a93c8e1ae918e9e43051c86b4f118d7242ea0acc4fd02b13c1635b90e49def01648594edd822e41aa07bc11901ed18a635c862883a3052c0e846cf8d6e1b3a369c6b70da51b5635b86d4832305240c8418f8292063a0b9c14702e505c60a3817082db051c0b6416f828e05ba0c6c1490319163e35d858e86930c2c1a4426b829a09aa1fec30d07f905ae0a3816a8267045c09947f7893e1fda767c05b22113aae1768eaa9d631adc77b473380be4152197c5210606449c197420986ce1cca0c0c523028213140c0420384060aec1044e778bb61552706c055028244d487790f294f30d9c53c4ce989320eda673c03914f129ae28f84c52215204e17490228e7f1cfc15a87d10f011d8e3c287628ffb0a3c16a4315806a0c523f3c1250666441408647a18a7244ba3cbc5390d8e45b239bc49b1d391cce01c907f207229e2397c65f231a1cda262d0a30ab509ee892855880f31bc43d140039c1a))) (q (q (ReplayFast.packedGroup 6 0x3fc489981ad0bee017c7e38f010446069c38490911f8e399c7648047233a4462111ce6706960d4c111857c8e5701947648e670e56069c1b8835f1fb60e947e341a79cce011c0fc8e95034e3cec3a9c02d00e5069e73381a703de00f40b78517221a3eda395ce671d92011c733870921220194110853d0356064402f8fc706be443a032c0651e0107e60148047225903c6031800080cb1d4c73381f91d2a00a4032804900e61f9c79d80f11fe21c2c82281f91d2a1cac7ed90d71f6e01047338ff700ca1d4c024914309e63fec277827d02e206c47cc5169836209f40b8472b8e563e62889c04106551cae38485b5212240643f38f3b1cce01243a981f91d2a01947fb91691d92014c03d80cd02ae3f1c7ab91130a86069c3958190a2d31c2484887531fee03c47f8851d074e0ccc7e347e79cce01243a981f91d2a3fdc0788ff10a3a019427b91431fb61f9c7e3911d00ca1d4c73381f91d2a01240148072a28700a428e80d30bbe3a8675080708fcf399c0fc8e950fce03c47f884f71cce01243a981f91d2a00a47fb851d00ca01c4385870921fe1d3c2da87e5081e15640e98f990bb20e9c764807b0162082c07682528ea7399c07887531fe1444e0788ff11fee399c02f805d1eae446c76447e7819a1f9a0fcc0f11fe2399c0fc875386e63faa13dc75302b507e673381f900923c020fcc0f11fe207e479d84f722263fdc28e80651cce01cc385870921fe1d3c80c87e5081e15640e985d90bbe3e647ed80eb04f63a6c7ab427b81e23fc4733918b0416094a0fcd11300ca399c13d8ec9008e01cc13d8ec903f23e6213dc0dd007a09ea0fcce67008e00f40788ff11fee1c2480c81f91eae446e109918aa227399c862c02b1db13a6e0d5825683f337746ec81a703f109ee86a81ef1f31094628e827a81e303c47cc41ed8a0e1a942bc41578a5200a406681ec81e306dc0ab8e951cce03c47ed82511fd60dbc1ce85091fee47347e38535239215f2078c0f11fd5064e1a9833281e3399c0c98e6702ae3a540148e9b00ca03c47db85092226146c29a91431f8d03c673381571d2a00a474d80650fd603c479d850302ae0c5474a425181e23cec86282511fb543161a58e6702ae3a540148e9b00ca3fdc06980710e16411480f91691f6d407e281909284a30d2c0788f3b02ae3a5474d8ff706f60de47db8fc70a06149c8628795062903c673381571d2a00a403280f104a2146c29a8fc71d36450c73342518a1609447ed860b0afa09447ed80f11cce055c74a80291d3601947fb83791f8e149c8a1425184a2055c1dd839c84a303c4128850b02ae3a540328ff71cce407c8898fdb01a6446c8b4c3771f8e41be293906ea23715f41248974a227182c843c37b0af9407e285804102e203c40ab8e9500ca399c28d85351f8e41bc7ed837b203d41be01480d32141407e30582ab0b0103c628580f08e3714d42be42518a16399c0ab8e95005205bc00682511eae03c438d42518a1605bc0208ff70a523edc0ab8e951d36019480f8709203205fc10582131d920e7430580e704a1407e733802900e601b41b28353019a3f6c3f38fc69d37399c02580471eae3b3c76447219cce064e07883690445055e76c819302ae182c07582571e0207bc79d81d31cce00ac7f580650e4203cc3548ffb0a02101c138908d0ea71d4c08147219cce01240ab81930c1601947fb8e9b0b023f1c1a5852700e642743e241939fee06b47ab85291cce012c0d98f3b005a055c032819302fe084c76483a71f8e46b48c941939cce00b43b090ff00e63fac1b491aa82af06dc7ed87211fee399c6ee8dd9239607bc0f98f3b005a055c7ab85371d9e064c7648fc701a247120abce671fb61c848e581ef1e7600b40e980651fee012c29480731cce012c016870b0e121d3c80c908d02ae459c280826d05023fec35482ae8327017c0c947219cce0d9407882238a123eda10ec529009603440f6c21300e20576855817e80cb3fdc7338ddd1bb2065c032800d004e05747f8821d03da3a5401f803d1f6e3cec76c81990a063d5c7cc85371d9e064c76481f3008e471c7ed80d100de1c2c82291af1fd508767cc8223043a3eda111c1970a1203c210ece6706d23faa0f6cf9902ba3fc4013800d1cce1c6c7ab81990a523cec0208fb71db21c847e381ed0e363d5c3908fc70a52399c025821c83db399c0cc8f3b00823edc285804b004e00440cb8ddd1bb2032c06980cd1fb63b24305901f04ae082c11181c502ce07b416a906f09ba09ac140911b030541be2bd86a91fd63fec890879521221f1478047219cce1c8406980cd1fb61f9e1d38ec88e43399c025806f0e1641148898fea8e37399c76790871d92082c023807b019a01bc38d870882bb009c006800f032e399c0ce851d033e3d5c7cc8f3b008200f47db8ed91d2a0dac0ae8fc71e02399c02680f3239a473c7ed8ec9043e039c0c680c905021f9a0aec4f51cce0dac0cf8f3b1f3206747ab81971bba37648ed85431d92064c02380cd03da09e4037816d0e16145482291691ff501960cb8ff71cce37746ec815d1d2a47440328f3b0e423fc40ce835f1eae3e648ef8fc68e43019479d850b032e3e64078cfeb0696399c1ae836f1f8e3f6c29a91a680cb399c032806b06963a540cb8ddd1bb2067c0cc8ff11eae3e640a485371d9e3b24780807b23ae) (ReplayFast.packedGroup 6 0x206a0c8c2cf057a08140eb8d3f18b6481c6958c270082337401382cf058a34dc525835d06de0dcc6978d331a760e9c29a905b18f6011c0668223032e06640c88d029497309c6508d37008233740ec802708e211d48f28197033e06645258d3b1a06130c29b8d4d086a330c8bb84251586040414e8a98a3cb47940ac4a4b984e010466e846b08ea0c8420a8a4b033e066469d8d030a6e43f2903c46b061e0e82902c3691a6d480e024806c8eab0d2c000422382b2088c3aa51e58eaa43fc0785087a10e35e41b78d7ca10f0d641ae8d94910b30ac0208c1c9107122c8f24855809244d20ebc88503ad20ce08d81171065075e0eb82bd059e081408c82c508d6046c08b8d3f18b6351466e81d9073e0e841848025029208bc6818883042631ec419c3d30191075e15e82cf040a0464235811b1a7e316c4428cdd03b20e7c1d08309004a05246819087032e075c0ac8d2f0e9a14bc02c901902fe045c42a83a907a631ec0548832a10f052468184e109b221ac0cd8d3b0bea421a442c11908d6046c83e83a083af11ac0eb48838232046c44288830049480613e816c935f111c22489ae8b3b16742d184eca3ff0c341858432a3fb0bec3bcc7790f1547ee35d8476a3f3190420b51f787c60c7c1c351f586360e623bfc4890d6211f43bf51f387e2104a119c1cb046547c62448e071d3e12aa8f7c48709122e9a8f6c47d23a947ae23e91d5207a12aa8f4c47d23aa40f425651e78ac60cfc1be51e5825a478e3a184aaa3c3401c805911f025a16b405183b8a3bf0fc48eec49923b70ce421951d787a20eda8eac2e3011a048a8e9c36506c63992855cfaf1c860dc47da4235a156459a0efc2db03bd08c611a82c30461474624c8434a3971b643338f04a393199c3fb51c780ba0d228e2c6dd235b17148ce51ab8c923e7a8d3c6510da5467617886d4a3270be480086c0a2ff1db410a514b8a82063a899c3f901ed063602d818ca263106c1da512d8b5e447e24886c2a22702140ed510f8a2205ba862c4dd226142f631183fca0d3028c834476785221d9c0ee50a58a2205b284ec17704293ff62d786be84e709641394e078912381a0efc1bd03bd3fee1ef85c701720eda7f5c0b30105169633886770b3f16942cf84ec9e031234780409981323faa7fbc1c5047602e42ea82f104653fc62d786c29fd7024c0124fdb8a1e0caa7e3c17505151d1e3bc87469f6f14f40c74f998b8a0bc4117805b04653d5e80386c29e8b0fd407b4f3b83323d123d9c7410f653c0632a86c09dc307fc28881709db3153c2f44ecf87e210ca349c6350d253b260bb828a9d2b0d1421b4e678d82402409647818f0220a270cc65d0d81381e32b86c09c0709641484ddd8a1605b26eccdd91bba016402b8e029bbb376470c80551c0d3766024804b009a3b82673c04b06ba14bc039909d06691a96284917e856b141c352411d855a15e2032ce67218a019408e83ad1f8e399c1d48fdb06b23e646ec811d1d9e3d5c67382b500ca399c1d691931f8d339e032811d19ce399a6ecc11d00ca399c6ec8ce7809a339a6ecc11d00ca339c73390c51cce3fc41af8521223a37626edc05b2295376615a80731ccd1df627b802d0e161c243a79019081e056c8c582df037a1dba078c0f100e51dbe291804b2316459c12c82190ede1df2352c5310be61a942bd4ce7875a3f1a3f5c7eb224129e60159149214a29e23bbc68f223d1cae20490bc856b04740328e67032e1c847ab8199056a3cea390c05b19cd0ad60cb80651cce06747f88f990a161caa106c4f7005a148c023870b0e121d3c80c840f02b6462c8b3825905be0834148876703bd075e1d2839e82d700ac1b491ae824f1e1c17e411d9cce3b64015816b1eae3b2402387211fe206742918f991fd60dcc8be870b0e1243fc822874f20321f9453c918b1f6e082c6ee85590bb23c0476c87211fe23e640b58f571fd6399c1b9917d00561c2c8228a791f6e37743908ff11f3203a474a816b1eae3b2473380471fd60dcc8be87092032462c106802b0e16411453c8fb721fe1f94291819d1bb6156c3478ffb0a2604746ec8f3a823b01ec291870b0e9e0504207815b0eee075c13780f305220ad43788787026a0c1418382f910b2047409387809e03095412981b103a6103c79d4ddd89de13dc2798f3b1ff6376602091689027145c88947e78bea438a390c16b1eae399c4098f3b033200ac76480470fce01cc7cc81b70e411f9e3f381b71f311f9e7cc87e70e431c847f547e780ca17dc38490910e1641140b58f570fce3bdc7e347e79fd6399c0158dd909de14243f34dd980ca14c484b857d0d520ddc7fd91211f6d204e032850b036a3e64395c5f70e551f9e8d78fb68f3306444099176844743fc036416b82d63e620d3c029214105ae032853d1d92399c6ee8dd90442069c0cb8191031e005c00682230bee3fc40cf8f3b05260a3c0b582d503c216340e8422380ca088429e81970322017c7e3818f1cce37746ec87e709a6175c24f82ed0da63c047f882230a16142479d8fb7005a0a3c884824f0196074c0f18e9500f61e6480f4f0180ca088429e8197032200340c78e671bba37640cf8f3b051e05ac8e9824e8fcf0194110853d032e0644006818f1cce37746ec87e71fe2067c79d8293051e47523f3c19700ca1cae7fe9096834f019429e8ec90e56)) (q (ReplayFast.packedGroup 6 0x16c2908d3f0f8a1eac389806f019603346358c5880a7067c6758cf119c2326c1b9819f032e11c423584750f8e10143ca879b21221ef465e8cfb09861c4402f805b0442418c69f80531b8532f61b9868d08a6109465e4d158c06095a635c11b18d533d668e819919e933fe67f81991a4d33c668a8cf118751d7e33c82988df31be43af4d3f990a067c63a4d199996067c65e4d159a3234540cc8cec9a3306740cf8cd899e3308c0cd8c1c999f180429b921c9913046c08b821f019131ae0fb80a0987f14440fe816e8a571a8c295471b8c02141438d4c0d83e2443a43ac51522d109ee280827104f5037e69f80df1b3a03b48388dde8e5b406c846420d809a1e54848819281bf30fc9168875061248bc635803f199e36b468c8c3f0e5a34fc06f8c89008e03449198cf1005a3034038821d041a374c6df853b0bee06dc3524dad8232046c0a4805f004936161bb86f2999f037c23883bb076521d61dd846b07311cb60cb80df246633c41dd8471033234fc68c805f1e520eda06fc3bb08d6037c396839881bf48bc6358d3f01be48cc67883bb10ea30fc02d8d190332361461f923319e200b46678ce71b5921d6238811b022e032411383b08e5b48bc635803f06120eec69f80df246a48cc67881190236045c02e80c9004a1cb4113821f047a08e46e98d190d4a36fc0cd85df10e948d6235811b014200fc1cc5233a45e31ac1dd9235246607bc69f5235836234fa919c03d08d646941cc45ef843e016c79485eea4630664038522f877611ac042839ea45b0dbc6d64f2d842614a4796522b869601ba912c491025943e60ce90f892eb13c40ce85588bdf11c48a183b081cb25d408b85ef01ca48922f7c9750bde03c402e880ea453403417d52239a760d7c697497592ea045c911922587b604ea911c3df12e947661b583731abd450e02f91d8a10f0dc427b819f22851dae3b5878c9b8733d40cf8dc298cb421c63280cd019e30ca632cc0f01a23192843cc1118a6034c64049758bde48922f8c117027517be4ba85f10bda17bc238846b022e12f4077813a92eb17c403c80f10bd617bc02e805b184e489c1c29087244625d2913cd03033a34ea911c5ef244603c2912c471076d488e05a80eea44330bc1ad8c36a43f313c838c11720e1482629e9208a43b14142be521b8cce10c2673c42319cd48660158c5480f303c462d807918f603346134079808a017402d8c271a5e340c6618029028214bc69b835d010e01e40798ca0a42f13dc8da521586160ec2909c5fd0af5484616782c50236045c06483ad045d483e2d683b0a41b35a4659872b24023782904c149035e44a2733c4911ccd44a628282cb08ea162489b84ed0d521a8c3144cab8e56456465547198e32024284fc02d0052316283ec01509d929ae026909f1e4520b6385806c901f11c41d84793875a03ba341c46b08ea311c6278c4b08261e4a0ebc04d066906462c490ac81e303c40eb8d3b032234dc341920d1986046408d8c2719420124079880f004a0c241858d2f0706108c484480f98b6309c0148d3b059e0af40a3813d029207fc66e8d030372066c8be886b105a203a078cc5b03ae34ec0c88d370d06483466182cf02320af4238811b23fe00940a3813d029207fc66e8d030066066c02a8c2703723284078886b105a03cc407c70b01121bc2341cd3703ae34ec62d819108e211d45358d030d0635346618435101e0d2c1ad881d1a5d203e212868d101e309c89181190236067c66e907d1a5632840b587732251203e891920923411a0e89180270a82309c1b986831a56203c6614a6b94d6330a906c36706da470e69583891a6529ae5358373184d29ae8e185232246316c235847514d63534904855b0d1e35246a8879324170c9c2095209804e1f9487f80f1184d29ae3468a6aa387067461346838986065c0d480f119ba1c2c822874f22420c5c0ad8d4907fe09b4286869d0d05203e02483732246009c0098471058a010466e8ca1033e03cc8a4870b21fe202c3a787e502b609c46a491a11a9a1a7430f8297101e1f7433e85890da9468628f868d0ab51f668e187d8a24713d427b8d2b00823372866c0491985292e08c811b09d24332111c0cb0791075e08c846b0236075c111802506120e6c62d811b0232075c1118025061234ac01a830b1a5e13a439681910a0a17fc69b834f1496337428190930f2a40648488c271e463534351857b032e06bc4068d029497292c0da857a949734dc1858d2f061234ac238846b08ea1aa43518d490822353421884030842248a111c191028e0af416781ff09ce141411185aa8e5b046408d91a083af064462d81d72246065c3968a4aa3cb470c791472d984e34ac69b83690e5920ce1b4870b0e12411484891591e46352434d8d4c8e5b17fc282872d079a15f2396c2cf058a14c429b85351a8a340c1178d2f009647944198c7b00f6084c3965207809a0da43858709208a42448ac91471a92187c6a6512383ae34ac69b8c2706d2009c62d8ca101e2448c3854a4ba11e075e0c8804119ba309c65081d71495479608d8117019603340648c7a9497309c0138d37063e292c29b85350a66340c6978d4d0842339a525c5051aa217f43558578844717f46a841d788e211d40cb81991a06130c29b91771a9a330c14080491a6e10d4212913521da1e9c7918d2f06ee) (q (ReplayFast.packedGroup 6 0xde408e921c81cb037c072814f072e232a0a7c14f1a75069e0a3803d0049053e0a780e51a660e4406f414f81ca069c629814f007e014c6958ca10dfa31ec0238a791a6d1bf602980df075a351428e85df20862d6c3f0414f98a6069c18580e500a6037c6d686fd029e30fc08c811b008a012c012814719b1053e0728c530dfa069c1858dad00a6053c0dc8c0d00e2011c62a46fd81be046c06580a10dfa40ec4df4c5598aa01c2606cc0d01bd315608c811b008a012c0128c7701ba20c2629c0e5034a037a0d3c0e500a6037c697804d034e069461fc071181b1c2c5add045137f0e441cb8d33211634aa37ec05301be074c0fe840f19b9069e02680df034a032c02980df0236069c1c880a1072e34cc0e981fd1a56422c66e879f0dfa103a0d3c03f1a56448c29091be834b00bc1cb8d2a81cb03c40d2805b1a0603949118d3b034e148c03c8053214234ba0d3c02918b506960728d2f01e2011403c80531a760d7c29081a70a420d7c0298c53223a06924a5c4f5212524762c486c70bda175a465cd3b06d634aa3bbc52902fe084c63d40e581e2017402f804500a6037c07283a5071235146958d0318f634ec62d836b02ad069603881f92431039616280f100ba0b3c02f822d0036014c06f8d0318f634ec62d8cc31a66148c0148371043a07e46a2870b0e1243fc2c4853b208a40643f290d7221634ac6a687dd1a9213cc2ac85d90bae1b1c6a8405381be065c02980e5184e489c3bb873501e2017c0d247779a76067c66e41a5984e03940cb92231a5e34ec866819f0a42337419987350f5601e462d8713005201ba0b6c3cd076503960b681970a0a069439a80e50a5505b60b682c508e214c436b87771aa217f437047778d5635423b3c0eb1aa11cd601e8c3e834b069407340eb8a0a03aa0d2c53702db14140cb8d5101d71aac90940e79a0633740cc8c2680a7037c02981a501d6039c67f873508e21ddc29a816d0b5a0ec430086ab058a11c439a816d0b5a1b5c3b34777834a03ac07386010a0a065c2bd86ab19fd039e162873502da16b40758601032e0b3c60681f1007a05ac12b824f046e039c847476789761b9a0b6c6010a0a065c23882c508d605b42c48531226e487435586d30bae16ac11383cd03ee0ecc1bb839a8df314c40a38c0d002a44a20b6c0eb034a14140cb8cf51b62379460681f102d632cc013816d1ad2480413683691bc2483430d868b0df103ae0cb84710bde333c44a87350eae03aa39ac1970a0a180429540eb8e6a065c44a8d89199e03ac6d885ef08d611c423a8c8d069606943b3909f0eed2256794801d24111dde0238c6d1bca03348f247678a0a180429b857b181a07c4006816d053e45da39ac4710b5a065c66785ef0e6a1d5e1bc83b68e6b065c2f7875681d71cd4075839706fd1d5e23885ad07711cd6635803f07220dfa0d2c6010a0a065c0d2853709fe15ea0d2c6010a0a306460a80f3186e308c02a81410a8a065c23882c5059611d429584350532312c2968289084a044c46587310e6a1d845ad818305ba0bdc105878d04aa1d9407180e9034a30446078037216513fe3558c4e82d70104606405381be065c029814f0a2230340f89201004e01040b6826d02d613fc4428c3b186e305427a8367235e1e6c825913f183113fe3ab84ff1996067465f47579b52067468844ff8eae32b46e38d6309fe1dda3abc19d23b2327469087671a1105ae06f80530a22065c0f8816d04da48046068041082e009c006803d029e11c416284750bde130c79486d7086a24740b58757190a320c6398c9118fe47643b3c76722b105ae6658cc51932332466a8cd30d1a13d40b584050c363cc240fc8090c6d1d5e02387571b52357c6338db523b203348ab8caa8eaf1d5c2128dcb1ae232e427a877782d61d9e826913e8eaf1d5c0a18145112a252c17186b10ecd1d5e3bb8cb90eae31c23bbc047082e045c3bb8cad196e329c62a91d90a3e1a348ac84030cbe0c0403d879f1452041437d47778eae31a46378c6123b21a348ac861b0df11d5e02380cd00f6207c6b18d6d23b21ddc3ab806e923b11c423a8435004e221461b8c15181e30646088c4b060244fc20280f300f6013c2128729123a1baa029c19708e233c40298c1d187604fc63a85ef137e316479480ed076d316667880531876307409f8c75137e065c2f7805f01da45424dfc197183217bc608804f186e31640cb8c37183211c423a84c31e52312c21a8c43084a313c3019071137e177c61945ef8bde016c65e4c75819631d4608805b191131d6065819718ea07dc68a8c4e98eb028c065921f18c93166006805f18d630bc9108c0f0a42466460a405399e234640298c59001a016c69f8c75019603346358c6898eb33c468c80531b52316402f8d8108460d74676802d009244aa62cc19719e234640298ced005a36a4024847108ea130c6e5843518b231d4384806f06960d7440e8d8098eb10940248197212216d403a8f231b02450c20d820b043e0a0469f80098012044a62cccf11a32014c0658c891a7e03340688c6907223662029c19f19d633c40298373032e11c423a8c9b001a00fc2618f2918b210d46e18c7519c6450c40e821f06ea0eda63ad1cd239e000c63a8cbd81ce322264dc049033e33ac6788053193600ac184837302920464238846b08ea046c6d6802520c6) (ReplayFast.packedGroup 6 0x1a92623c36922b11cae01c872a981b12846064c438082469240ec05f103930fe0208f209857401c24886c11847194421a4c1d891a386260cc3cf076d305624187da98230b6c17b4c0f88fe4752606c2ef018e04ca5adc3b108ee29e629f842d069129ae24484aa937f42041cd49ab8dd2415a4b6c48708fa12aa48ec5c50db23ac2402c483100910ae215812a850b401c35f82850521232e1ed83b6913f028c09648958956221674f86c0907b128c17986d29067190420a480f8b863ac2332c5cf0cca1b3a406c3cf073d20161e784bc8fb70f6c25e47778dba12f23b3c05b03291a0e34183b68eaf172427647078e0e04b238dc3d1073d1a0e861805d076114ae332919089ff0bcc83544c5872611da1c8c50d0321075e01784f50a4201cc402870b0e1241148488317087e075a128c04b2315088e27a91590d1e44e20fec4f11ced06ce242907a834f00ec2818316834b12148d941578232046c0d3414f8a3e1a242ad40df84e2056a022c0df000201143018c4e820f01641284045808a053c0838c3b18560d9c61b4107808a037c0a78c3b07121312022c14f1876041c621851d00a6037c08c811b03fa30cc2ef81b30a56311c27985590fc21f8c3a787b102ae30ac18481a5183a011427f8025113e0e5c607808d079101162ef851d0ab21f7c80c800d008a09446178dad00ba308c8b58c10834b000406f81b102d5055e0a78c3b00a6177c28e84f30ab21f8c3d887e1208a037c0d2904f183a303c1c8822302ad06ce0a78c3b0002014c06f81f10366485c60e452b989e037c621814f187630cc2ef851d00a614ac25f87e10e9e06cc35386828df312943724683979e3c9c2f7c31b070d14ae06f8c370c56053c61d80530d0e1a34625868321a20e5c136827d181e307401984f7236a056a1c8c0270a5507f606f81071886053c61d81fd072113fe01385ef02b50e460a78c3b0a3a1f8461b814f1876000402980df0722156c83f84f709e630744428875188d0e4661b868f0d1a0e2434141a5807641142954107829e30ec02980df0b120694625851f072213fc0838c470d1213cc2ad87e103fb41141c481fc820f000402980df0a1a16ac0e981f1071230740838c2a89ff0e440a78c3b034a312c06f85890002014c27f850d0b5607c40d98c1d0e9e13dc3f091a1186d13fe27f8c328bdf09c460a452b8e56305227fc14f18760694625851f188e1a241c8805309e6156c3f0874f0366411406f85890002046c27f8c2b21ae303c07480a1004e424a27fc50f0b550e460a78c3b07221316619836d186d0e460a78c3b074a48820bfc4c502fd07f66158391129600d460741b3829e30ec000805301be074c0fb81f1181e3074019840e834b313c0d286c70dc106963508c4e829f0694611814f185e037c000860100a606cc62581fd069606dc27f858083fb1f6c60c41b38002037c300850502f906b661b8421189506960a780df000211c40d685ef112a0ee20a7c0df000211c40a781ad0bde333c44a8756829f000406f814f06f206920bec1b70a55053e06f8001029e069402e85350002046c08b834b06ee45e400080b9036e30ac06f80010c021414029857b211e31ac39a8027183a305428180e50d52311a0a7cc231822014400080df08e20edc3b3820b0baa06cc60e814f03fa1c6a0a7c05306960ddc19c8c2b02fa053c3ad41b383661be20bec17f02fa14b41408c4b0d4619fa3b3c0df0b1214d400086010a0a11c416285d703fa14ac07586d283fb06dc000414f8076053a0d2c1b70e3500060008c26830f061c6be8d7906c2355a0c3c1871abe0d546ad4187869e0d346ca41078a06041a0abc11b03fa0282083c03b0ecd039639582712361038602e921080f3007485a400181ca014c06f80011a5e041c03c8d33034a1ddc6a280e101e2055c0c340e181be069407080011a5e041c03c8471072e34ac40680dd0765203602980df023602840e981fd19ba140c3b3477781be069403c8d3301c200046978107009a014c08d852720de42841998c5b01961e8c1cb80a1208a34ac0fe901f19b9069601481a518b51d9e849903b2119061e6a6818701a231ec02d8d030fb6330a0c3d1531a99055e2988d5108e2247406283b280f3037c0008d2f020e039428280530bfe0e2469583911a6e00bc697804d08e211d4078807900e229ac3848833240e353480c90910a6620342bd8d03030e10cc340410786a60d648e1400181be000469b836f06d2470a000cd370ece017463d830b01c236b46618d030096050402981170eee01e462d8001005201ec0ab870b1a8a0e940778345067a26ac4b6883d020d1dde3b382c5061603846d682cf00ba08b400d8d030096039429a80df0a0a014c23881a5072e01cc695870b0e12411480c91210eee35246a285890bd6175c276833d0c3e07b43694767861603846d68d030096014c06f8119023603c401281a5072e051c6958cdd240a01cc385814fa08a407a070c00d01e200fc695920501ca037c3b380e11a5e0034078802701ca014c06f814f1a0634cc4078d45043a26fc63d480f801a232c0784803875a08b2070c00d01e2037c0728053009a1d9c4658d03065a3514070880318f51d9e29b81af0ecd038616782c5045e03c408d8117101e038406449bf81ba4842465c5050b1217ac37ec09f0b55053e29a85050bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x48162e391d6a4070cfc1c25201867240ee24c903aa3eb16b40518230a26344c411851e589c6136c34051d9863641628e8d0030d85473e0a58149045d08ce05f8232a39b126c36b51c38a2216aa362c65d0d89456e35d915a8ba717342e984eca15f136c2d54233846208cc0c48024850f124462582870255331635c8cc49cdf42bc73780cd01a23a028dfc5ad23ad0ace65984a30d6e0aca8dbc61f0b0619128dac3f908ed46c61e6881ca35f401c62542858eda0a128d2c3d12105083e8038775041e0a428ccc1bd03b546461cc918b807e43528bfd0c3001a435268ac6131a2a183a8bec485073145e625091d6a2ef14fc33e4ea39d4601ca8b4c08105a9457e28685070c1d455e0468ad6a2a71194209512388e611a420950a18a624282215c48f0855357e16e8d5e9e77448c78a8f3b1c5d448e891819d033e3c0a89cc691080e1a52895c7ed0fc544a671c8f4703323c7a891ce0b0336385288ec53d0bad446e2d6911e99eb18342fc83b68c770fdc331863b19e9333e2cf8ccea21f127c1dc50eb8baa08da86bceb119661a84374489f891e227a866c3ad086d42d60bb8e148b33166471c50b38ff64532737cdfb1cde034c75c50af9bf637cc0678e2aa14314cc36b416d867205b284fc3b119b2424e19c9080a117191413f4f999f323892840c4990761410e0359042a0f71c8427f50718af6425c29986d0a0df14cc33e4d718b5a35c23abc49f0cca1d5c36a506b891e307408590eaa0d314e4862867c81ab03545d55009838a08b481a80a30b5a402491250638696156a82ec5af1a4e4026804911ea09f12347f8504d847a07146efc2ef1bbd411e24c82ed0cf237927dbc2ed1a3106367db818ca0873ff470f503b9e5e10ca80fd14b0e6610da0c6c733031a0ed27fece1b06da38727ccce1303363992798c2f31e5b1b6468c4f27890a404a790d0af0c6d39de25182f300b5358e6b18b7e9c3319e436b4de58b861b5a6f0c78705fd377e2e3905c9a7f1944625459b8b5a34fa2ccce8f019a3b02260c59b098216626e9c6571ff9083e10786be9b97126440e4dc7981e2f8206ac2ab01a9370e29c868481ab0b7406a80cb1802370c56b82fd0f0e1e24803873b1e0247546078bf108b22f8436083f10ca2439c09d4dc381aa1af43718c0105ba370c5898dc70cae0bec3c390071896303451e4dc398020b7417e87870f12402c803873b1a4e3c0451e8bf1093a370c32b8dc7853a2dfa6e1c1d30d821afc22c85ad0b5e048c5ff9047010a0f4430783b1073a184c12391808ba3174474e40d5855603526dfd175024136d62d382029b630cec1bf4dad839a163a6cec339076135c632886d69ad317242c741df98221dac0ef4d5786720dfa06ac29d01a935462479010831f00fc05040d59a5e035406582a704aa1ba46008bff150235442a7818f0a6e3e526a8cb7f1ac63d1a06ac29d1aae300c1538d510b8a0bfc16e8ad715021e1c3c4878d011a402c39d87270246303c23c845917c235c4251811709fe35a40518bcd00d603526a8cd511805362616e8d859992048a6a8c23d038a35426abc2a705fe1e1c60180cb16fe355c09d4d81a3020e726bcc6b7180534662e18d189ae328f409680a31adb127c8eb4d698b8a0c6c1f18cd506fd358e54081771625357e23f81229aaf128417985c315022c4c36b86511a7e2d6a0d1c177034535462e38f9905e21fdc26190349a9b0ce41da4d49883610da69dc4a10b8e34ea6a2c467074134fe05191d69a77031c8eb4ced829a33b269bd11f20d24892697c0cb19fd34ae232839e99d7402c3b68ceb0521349e2488cbe850b0a1410b4d2189421fec1db4d1d837a077268cc49f0da934562b9824c8ff7030c3fd4d11821634262478c9b85ee40340954b5b8eea1db40bb8d088567475c0618b5a841f0acc107828a9357326c4d540bf818a02fa060c3ad07520df205dc0c10175342676482b3042907fe103860303fd340e8bf878699ff303409d4cfb8ad21842667c58f09d91fee05e802480b71fec02d84fe85770b2415d82cf199d02ee05d802499eb098c314489d9136227427647378cce1cda676c261004933ae10a82830251338e805812c994f19dc6534ce18c461a0266cc53f0d01335635b8e9d08ee14fc311842d0d01334e2359235073d333e817915f05a9332e01e91b6999340ac17f45a58b86127c17685a50dad331613182d499870c24185837c997f02a40964cbd89aa134434047518fda1d4265cc2d5205e07242764cb78c4613b20e8c2b3042d020604081d084ef09dc16a4cb389460bcc36b4cad8ba213b2655c277040d329e33884ec994312148fa4c9d8db2415a64dc6690fed3266247812c99230f347564c8d879a0e7a644c5cb0b1d31fe0e4858e98f71e2417f4c7787c647d263ac10b091e04aa639c70505fd31c6621838698df0c6c20b4c6d8b7616fc27645c1867210da2dec5bd0b8213b23cec6b10f39232e24a88ca83af0d440eb422386e6088a083c357020d039628080e498d701447964c698c061b824bac52312e9086e1b3821a83fb14740fe414f89e6053a06fc50101bd319e2848d84832701340c94c6187f2474262dc02b240531661b9917c98ab0d648e64c538096446a01cc039235d1876359861c989712443604c19892a3062402c4951009199624f8664901b120c40646a58a6a) (ReplayFast.packedGroup 6 0x9c01e80e51b0a2e568458ba308922e52072cf431f1638b47af8ed31e2606640724cfb8b4633ea93dc611073a15d48c05279869213741fe527784c203da93ac42d075549ce16d88a499b31b5c6628cd8935f1e1425649a9935e26e422689a8a4e329142248a2ea4df28dc221843b145949b67bc8e2d06ca3d7a383c48b0e0d49ae2459010a4d349a45cd8447171d49a62268449170d427e1eb909ea4cf31cc3e94a238916121c5118a29089628d2932c12d1bc3402c6f0508b888610ec5cd416f82de422a85ac06b2169498e3fd926184c23d1292fc5450c21496e13087faa42713a426f86809a6f401c80581c504760ba469b515da42e457463a46398c72484a92cc09d07a6420a928c3b708ee0fcc2e951a9a0063c028a6c3d3073509d631a827498570fc4615507b830a02e4116507184b21302147c2d5051e08b27cec505206d350628a864699cf49445a54173a4b23e742764111987e05cc288839880c3032c09d8111032e339c0308eb105e6350483d81971e8e44a471c9071033a3e526a0c06102223ac441e8ce709fe1a8c1d483ad070a2f340358d40a0e3142c8384ce78222065c03080cb19ce095283ec01f0032032265bd027196e11da235c3cd07320e7423581e29f3b01e401180c899cf46a409d481790ea145483e46258c4a09aa0e8c17703a23b22086c10b102d018660180d51696032c09d8c0d0222032c67382551c7201ac03080d517fe04341578f8f0d0e358c7a3871122863e848818f76821b04440658ce704aa38e4035806105d645347798281024a2eac76a82d905fa03cc3c3810d200e43b43d38b130b5e413c7ce911924b549760ce8f46a14b066c7284e89a14a3a2461f9208a4a739c473a82711d15339e0cb8ce6a49f1e1c608524d893230aa107c6b1041d42661fb8476a01b198c1fb84309a8338b4717835b1c5132b629f9098898306f416f86f48483028c80642398c421932088ca81019604ec12081110982071411c8cac99cf044482b84c189822a023f9c3a9073d1306065813b01aa2d2c12084c105ae0444673824717560bec3c4873b242e169c5f084850fe5339e92980d5169604442608d41056e128c36a82a11cee339a6a0c0d51a822d2a910c32907393506260824103ea07cc08884a3056e1b5416b8bab05fa1e2439d921717c21214919839e9847144c32547f3822e0f442e186110aea0aca260c0cb0276130406a8b4a89832c4c92e8bab05420444926824105ba0bf43c4873b242e1e1c25182f3022e1adc06a84ff055a1ba42ec85a712a225545f08b7f04b2028c3b681d3249e06ec10a81790e760a44611845d1a82048c260808724421fca92ec1111d620a8473b924d19cf3d1c27f8f8f1c723b5477980fd19ce496e1d68f7684eb0b8413a9216a4b3008400d80c8a4af1b1c63f8ca6a4ab199c88a524d8196493409d46698cd21b5a926c0d5169604441508241048e03541708b1317560bf43c387890eda1cec90b8be124a6121425182f3022e1adc75885ad09fe028c9268218a4a70ab4374524d83764932928c63517c1493e242924d85aa489c23b524b893e13b465385cf0dad492633c9114a48f189c1fc826aa48b0b7417b92438cae417a088c11120d9490623283b6a47f0fec314523d87f603da088cc0d022146c680590071a6d455e16c82fc9f8f0f342f74111822241b2362c48d0d8904460888a80822b09648d84111980603545a582ad05422eac16c82fd0f0e401c3c4873b0dc6045c12092170222091c6aa81151e022fc40d28be0822b2df45ef8c1d1f8d044615082ad17560b6417e8787200e455c6004005822a0014088523b86720e1291cc73b242d48de17e902ba056485a895d12b0b2d48ce1d4914c84eb040413a522f82c2027c10152238a46459a8d8c6b10cae083a8abcc0316262dfc6e98bfea06308841dc91b1076d185e1f185750c2d403632885ad20613f1e0d28bee9c33187c33e463385da3862317c62f0c66133a6efc53509d9371e2ba85ee99471e246084693887e1a4a611cca30de91cf613781da8547403463a4241a0da2a0406a8ad716962eac171873d05460bcc25182a116fe096460887870f121dd439d91d508ba0a440dd81bd162609042e28e9d1f8e08ba151cbab05c603545a58c030d620a8c5bf825918221e1c14881bb037a2c4c1208dde85472eac60182a3180230443c38789200e1cec7808dc723aa2fc422c849d18461b0239ecad717560b8c06a8b4b22ae0b9c08b8a81019648cc35b82f3245e1ba441e82ff0f0e1e2439d91d508ba0a845bf922304b23a3c14881bb09fe0b5486a86250e7948be17180d516960a8c5bf825918221e1c3c4873b23aa117414881bd245d48ce5ff8bab180630443c38789200e1cec8ea84591fe248be6068b12a45b089c129522787ea0fcc1355223a352094a7e3c6511f8d205e32e88171839488607c80fd0df505c628581709e2318e4788521f8cda445290ec499222947f62d391a4a04347f481052198942445290bc2e108fe04040904c2387e2308a8d4ceb1044e13fa3a3c04123510a36085848f051a1d1c095473d802209aa13ac73d04e9484e31f84eca37b00f48de52119c5a0d8471351af861a0c24208505fa35e1e1a0eec2db03b932b6177905e8b97172c656520d892204aa1c0c3d70ac60cec1c05209890a0e82903d02b1821)) (q (ReplayFast.packedGroup 6 0x51c184851709d94b3629085231a194b2e27a84f31add14f6298853d03714b26291855aa58f1a6c86952c58bba161c0ec8596a587112423d8a6aa58316bc3ce52bf89163aa2130c2e904c14af601784fb062d46f613e91bca5674acc95e8e4c9f933fb4736835d1f914a8e95192bf1f860d647e852bf86ba0dbc7df52a39cbe395c1aa8e4c9f534a8c7df8fa906c23f0a95ecfa906d23f0a959d2b31cbe0d4c7d952b3869e0d7472152a3a5463ecc1a68fd0a5470cb41aa92b28fe34a8c3f85231805a48c295dc1ef18854ae62118452a56f07bc66550b18a5e42c295ac36106aa3ea2959cfaf069e3efa958c5270dd94abe8488336a55b111c7e852ab887625b2954ce27069e38a2953c48b095a3a7c62552a588da12f2951d07306310c461888452a5431224442529f890a104281ec0ed01d20e72254d03d09514a76240901299570b941648caaa537173c24f83b0a5330b648d447838d6206f43c18ff0a523121c22184aaa47f0b840905125a24a0ed20ebc04d03ad31a63538c6899130b7494841cd839a322206fc03701bd36b6134923e8b9b17346d651e1859e00042c882bd04091dbe0ce876e8efb06743be4f578922478232fc68b0cbd01de180807694b312247ab84aa93ab299c52c906b13a94a5e71f83631cb14a561718122a5270274077529185c62ad2947d28f178a10ec5df528f8882111c5ee4167a51a242421d89028087059c021528d8882111c491528b9bc24892944ce2b03323d02845c50921154a1e244848b090e28e2942c0a911054a0e23783b6a50312642194017802e0034050527f8a8613b293ecb9d08762e92892cce906913d2e0cf81991e95073e0e7858e832707f48928192999f13b40e48ccea4f7122492b43519c7e0d4472c526d85c6048265cc47d1971221644284aca4c70b74882c2fd220a1e227abcf570f91496e24486c0a4af0b74754521585c647de2448ea8a3c7499c2574f4f828e3d3a0f0cf3b03c234f4614819d1a0d467e23783b0a1ab0dac7d5472588fa1c9284fc81303de0e72845c03f06553fee101808503cd3c1e7838fb106a63f027a7c14b04013cce7838e3f06a30d447234f0786be0dac7d24eff971e2d5c8f88b929c1f204c1ce4d8187f249da6b6c509065533ee23d8b9c9747195c32e8ba299b312247714cb985ba3b8a638d1eb156d288e32c8efe927b24f42218449123d24f6495843b127922562448894921b0aac01e88ff894a1b8a418c147029206e201ec2a70079158e2e18d6c88d72e242268ba280b72f142268bf8807b170c24f805b07be00f41db409b8136009201ec5c300b60f7c24f83b100b6038c02d80dd00b60f7c2e185630c2200f423580b50d6e127c90a80b30b22000424281a507360eac1a4832707ea467a2b1c46b0b86016c1ef849f007a1b641d88535230215fc321841688d7170c02d83df093e0ec402d83df007a17bc02d85fd0db218242e183df01ba243202dc4a500b604ea190c00f001a032202dc3d10b86127c1db85c3093e1b6401e805b0762170c0618cb3022e121466c405b80b600f20b7c2e51971016e24f85c3242a32cc36c829d00b60e1c84f832109d6498a02dc6d90b86127c2b183b1067246048788416807b0a9c01e849f0b86475c06e80e3016a0f7c1d8816f1ff602dc36c890d0bfa170c24f83b100b611f48eb80a3242a20c493488ff05ba11ac1a1859d13af0fdc337843488d7288c235483191063e1c7a18f791c5a0dc4418490d9b021842235c46b05f505be2e1803d07be127c1d891d70db2038c06e927b0bfa0a9c2e183df093e475c07183b101ba49ec05a80f119f60a742d385c3093e0ec48eb86b7070e31c48fb839313ae1b5c16082b704fe18840b748ff921a113422488fe921b2434223892a80b7016c3994ce19f723f2c1af8e4e99b31adc02d89d7875614fc93a8ce0906306744eb474385820adc13f446b8f0e402c096926e807b0f442e1849f007a475a13bc7430255098e24591e3025500f6252803d0275098665386d683c309e413b4169890e12aa01ec49f0b8600f41d840e581ca05a40cd819f1c3905a6707819d1e0d03967998e5903323d3a01ec03d054e170c659853f018e0bcc08b8603093e485435b824d05ca40bc0728169073a204c10382c903921f7413f4169822e0b94817809f24b6078a072c1170d6e0bcc172902f0b8632cc301849f242a1b6484980e5063a0c7c92b87fb213e3364130861f03c209fa072c11705ca40bc1ce846b013e496a01ec03d2111016e2e1849f208e0bb41a486770dad00f62e1849f07621b64659853f007a0ce402d917b0b4e0394153857e81cb0b940b4850704020b2413f405b854e0bcc24f85c3076232cc01e86b7022e49d423c80c7208e016c337853f242a0394308859d028e3cec43588310e0621c2072c0c705e6127c2e183b1196600f435b811724ea11e4823805b067214fc36c85fd0afe46042858507073a021486a802701ca362493441e785ba048a072d26d01c900f62e1849f076232cc29f82f3022e017490a86d90d6e0d2467d803d05ca169c817927b24ae1a0466c82630c3e079c13f403d8b86127c1d8805d196614fc1a48cfb018e0bcc08b92150db21adc14e805b23ca1a0404084eb0c46187c66c8cad05ae11e401e85fd098a14fc02e8387069100f61a5861124f615d48c0808521aa) (ReplayFast.packedGroup 6 0x6a40eb820d080631223d1c0151aca05c4344832d036a06a48918caf080a08361c18a6882e31ae410687a3002a05c46b28c3d0d1206d46e48403188e1e6c3de92b919991e8e00a81710d1206d434381fd1b921a2c3eb8dcc82e31a2419686b908de1adc23981710d0e1a3c34681fd189237ac0ce88071a4507f628a87ec82e3148434481b502e230b40ce8d0b1a5a1fbc3028d6b1ace07f437cc7df21221f1466341718d7205c4106c515032709f4891864c82e31a2429081710b22181430586b71a96329411185d904361be46aa41718d1211cc2348411002a0cb41c181b502e21e8c6a541718d1214840b88dd7041a31020b8c68908e611a42088015065a0e0c0c9880902e23122404c1b50f47100c5df41938d1211cc2348411002a0cb41c181b50fde064c6228c4925ce100c97a8bba832711cc23484110a4206d43d181931bc51e8e29081b50446100c2ec85db177a08846f486a10f451fbe2fd82208a831ae435b8541052e19f23ebcd65195e1cac3ca90910fae150477b8d168faf1ae435b867b0cfa107414b90b11a2d1a263448d390c1a36f2344cdbd0c831adc25d86e48a971a1c2a542218d761adc110911c8c171a2462045659b82181469e4171833a348a00ac7d70a16182c3f780150fda11cc234841108de0cb432884311a5a34e43208d4a802b11bc19684730ca210c428581a90d761ae40a3856509da00540b891f91a5a34e42108923080a32923f7c60b0fde1a8c6a747ef8a16182c35d86b908de1adc0a38d4f0a6619ec8ff84ec841b083462347ed8d72448c32247a3836a35ac6d98dd51bce13ec79187a3208a00e465a47e99aee36f48ac8dec8faf182c0d487d70b021aac6aa47d78c0e3552344c60518511906201868b08422f6a305c637035211a430292b7074106d60da834b0c16204c96d4637835211a41cd87350731182e31b834b035219042c0860b199607bc344838b036a34c43eb8c3506aa30e23ebc35906ba365a344c63703520d2c32085810c161cd40da84690732181c46d460b835211a43058c43073617fc1d04641836a06a4320874725b5190623484731065182e16882bf08d2169c1cf860b040918de31b81b5187a360c1ae92dc8c6f06d431b835f25bd18de9748c308b2f426c61a835f1af5155e2ff857c899b13342ab8d7f069a365a2abc361069e35ea266cd591aba0d546b041b5836a13322a4d2f31a79151e0d4846902d64aec1cf41b5836a4bcc9718d6503520d2c409874704fa3724239862b0f5106d6971834b06e20dcc2a38549036a15440ce8d61061606a435d82d308de11a40a380411886145c3a392cf1026074c93f8cad04da14ec1ff8d0725d6349468f88750fae348c3f7861b103d15263438d610a92152e34492ed1b6d1526237830b028e11a435d82d30a2e32b46dc41b58352051c6b08c430a2e4b3c0e9927f0a3614ec2a48db3259e146c0d4854b25c206d40b58dae8a9706a462181d30fc21f7c3bd901918a6152c2c385db0b2d152e0d4854b1b3e05ac69a454b8712322a2a4d2eb1a3e161c2ed912b25c1151e9718d6103521d1c13e8da2899b4b8c979834b035230f46168c430e8e204c266854b09e213cc2a38549188231242d38641150913369798c3d25a21fb426692e3185a4b3c29d8c4508de0c2c0a384690d760b4c28b8cad189a49fc612834b10260ffc28d81a90e8e09b462192f3187a0b4415f86b707120e2c97882050fd21fbc3bd92e7203220243f085570aa618dc13e8c488aaf001c8b385570cae22023f6c14725c630b428b927f184a0504967853b188a11bc18584690d760b4c6568c4d0a3606a4621804125e630f416882bf229230d41c4838b25e2081462087ed0b0e1f0430d887518914bc6967853b188a06a462181d325e630f416882bf07120e2c1028c4125ce1f5a971d2f125c54bd63068c508307050430d8289099e1d8c0c152e3a5c64bce0a3850b1bbd4b8e9718c3ca5e30dac1b38c3899270e9c649527f8d761ae4185927e836b350c1c48d34835306a40d88d07036a06c461451778d721adc8bb52ed8d724bc2968cc3522930db461c507f8d1e41fa6a0d2cf229235026b7cd6f0d1e35828b7c4f506d645ba8b0cd8d0d12363a8a4c4f31a95350669a837125a215620dac1b5036235041b98d389b4713c42798dd70712368a6a0c197036206d48a483178a46012c696802f09ea0c5c6a592ed0ab61a3c69c431789ea1ae413e85150c9a35041ff8687062e40e49645149836a06c40cb86bb0d720b4c2378469028e0c2428b914918b232b46a7814f1a9609f46a086a71aa931660258d3122c2329462c8d38a1cb439469851498fca43fc025914919494bc613e8d40836b06d40d88d3c987f0a9c61f51c38976365a46dc8db1b253c9679290b09bbf1aec35c830b1bbd181630291c2a5df0c2c6564c57805200ac62b52ed8fca43fc8864c8b874e322a975cd0f1a160e2468d51c38d76470a96ac53b259e4b52974c35b18714b9e35d85d90bb631048e1c1f123854b961d28c44a21b0dac88652e386d236aa970c4f10bb6155a96fc3731afd4b766d5835f1871236e6bb835318a1235646d88cd0caa235296dd2db187235fc1a98d60a5b74b6c616835d1ab14b6e1a7836918614b6669a92d786da34e296ac3a51ab94b4e6a385df1a694b462ef8d310a76351a967c6bb0d72))) (q (q (ReplayFast.packedGroup 6 0x25a424482dd05ee1e1c80386c10c5b194431641fd861207f48fc896083fb0c2c184844303fa2522391ce9f094d1a2634483d50aa51a260c38916882310447b6465f892610ca2aac30b061a4a02266cf711e1e076473f44b78ffe1c8c0584351892612f20c3c4b706120c2c0c38351099a15522b2cf5f06a63db22aac4d706120c2c0c3835109be0d2c39544cd8c0e4aca1a8cf0706ba0dcc1b48fa6830f12dc0c385550c0e13341a8455586120c2c959451b893611da266c30b061213341a7835b1c8112de28d84b686a30c2c1848350830f0d2c26f830b0612061c2aa8f330cbe39620c3c1870d1210742b2834b09be135c18583091e663964395c5790d564aca344c9490aaa0c241858f331cb2135c26f834b0af20c2c18684990e5515962b286888e571a8c218455589ae137c1a5830b0aaa0d3c1b38e490af20ab42be4689a51a24e421e89268cbf07b4959462d86160c348cb45558612389c1a584d709be0c2471f830b1c760d6c72081b70af9151e24f862c899b38ec1b38e48896f0c2c18484b71c7e391c1a68e4e896f0c2c184872b06160c247d583531f7112ce18583090ae20e0a0c3c54706160c2425b84b3030e0eec25d8689069e364225bc54706160c2426683bb0976197c1a78d9289670c2c184830d0aaa3ea425b84b308ed151e1858309061a151c1dd8fa9097212d4266818708ed146e28d830b06121cd23d1c2810cf91cd639a8e3b06aa38f239ac361069e3912395c36506b23e9228dc3690a351be60a181450de91a266ca84bb1b75197e8e18dbc8c6f0c2418690588c5b0c2c186921a8c170c2c18684331245181618583d70a91159624291ae8a8f159425d84b70a8d15961848faf1aba356c2aa40b78616128405b83b28aab12d425c90268aa70c24185837e8a97248c221892e8a93170c1d84547861235d46bb84b3204d146e185830906de0d747d1451787c6330a28ac6a90c8d1446204831888233e342138eec862f147c1b384f50d1a4512149c2930ff909f61a585050a661a8c2bc406d819a01b2038c04701a20dc403842238356130a106c4f70ab107f61f891531d9d078602487d883531a6428690d282e305c453f8bfd0aa22f2a0b8c17114fa153453641718a9e154c5e440658a7e1f7200ac06502e200542a38d3482e306a400a874704fa05c20ebc0d512ed06d62118cd682e3005428b846908e61054020907682d734c46a784211a71019603280150352075c0b881b525e615240b58dc0836b00540d481b482e306a400a81d700ca05c40dacd8702d634c20b8c3bb002a151c0a380150a2e49fc6838015259e06a43a381e1028e145c93f854502e20c5c13e81d700ca0eec28d81b5009607f403890ff0fca35020ebc3bb002a151c19683bb0d76005418486b90a2e075c0328015259e06a4111820d1a8634f439a853118be31546a3420d865a0eec1068c3c862f01940d480d31a861cd462f42239852341c19681b518b107f60d4802b18ae1cd465841e1844630a2032c5910776005496781fd04461524032838503c1088e1dd854700290196298806483fb16441dd8015259e15140f0833b0709078600a81a908d211cc409839f237a1ea20b8c2d105a60b1c0f040658776467a00ac015077618da01ac21f250500560328637006a00540da81a903fa35646c1830109f6142c0b88ca91b1a1cac3ca82231b26181c18ac6ab0af5088e28d85310a6614dc6c58d8f1a1a161c30d81410dd907f60fe863725e601946e882098c1a19020fed2f31a7a019600a806503fa356496a8d6a83fb019431b81fd25ca005461841fd80ca18dc00a81fd1b1600bc00a8d310fde3434966819d002a06d40b88d8d082235fa0fec0650c6e06a40b883a51bc607f42ec86411bd107f61048d1f0a4607f2104c41b052e379c28f81fd844636ca032c63703fa147401a85db0b0e06d418a87e10fbe411480c87f5062e05c41048065185a31243958c16841306a4820914280cb05c482281b500ca314c6858d230e56327a032c03502e214742c381b50352324c0328141033a012c8b382810412411428e85db0b0e18ac28891770d421fa2288c62b09e21514288861b230a21ec43b860d0d5914461d38c948413411401a84f1036a1a1c10492ed22ee35cc6f58301257a18b48c24317836a30a428a8d07033a0c5a18ac03509e206d42aa868725da00d40da8209062a1a3c6dc85411a2625d461c4315989237ac4ba85411a450826346854a83fb147401a85db09e200540da8d59186207f482287e112ea155468686870a824bb48b041fd836a06a418a8c63237a36343958ca880cb0e9c63c4035802a00d46c386051a6100d69798565074a00d43028d671baa1474620802f00ca359c0da8daf0822375c0fe8cb10d0e0822208d121207241fa032c6050352310401781b50d761ae40a3819d1a36150c20d881705020a5c6688dd700ca36bc212865e806b06a416882c7006a1044683819d0c1500d6696803509ea0c2c0da86bb05a611bc23481471a8e350c28e85110ab632b46a791a10a9500d60da81a90fc241146a1873518be00d44a5451583520b441638411a0b6450a00ac0150c6d0836298919e83af42b48cf41938ae2330a00ac01502e3145435c8192802b1e8c29081710d1206d496580151ade1be42ad40158d1211cc23484110f4605c400a832d036a) (ReplayFast.packedGroup 6 0x17cc304801519be351c6a18d2d1a96353c09f803b0b0e0c04292861b0f8641cc2888ca480ef00e435586b700f206d403b85350d5611a4111918101d60e62111c6ab044505760ae9230844706dc0cb80151a72341c69a8cdf1a8e30a4294836f005a087463e805d1036005466f802d009611bc239843506160a0411a807280f300e435586b700f206d62f986e080f300e423783b100ef181c320403980ee364c03c8dd1036a36f465d80151a02088c6bb8503069e00e43ca909118a2005468081991e4634a46f786a30a81088e00e80771b2601e46e881b5032e142438f8def002a340435d86b908de11cc6de84310842088c48284ed0a6e12cc694430da55e1d320dac1b5044701dc6c98dbd06ba31420dac0791ba229c40db8d5480f301dc6c980151a0213dc6de835b00f237bc210868d065e00541118d0080f30054680822300ee364c6de835b0d6e01e42a08d29061a19fc14081b51e490c3603b846f08e610ca03cc35b0a42005468084f70d0e1a742ad8ded0fc21d3c06f8cba80ef0054680807700f23744111c19f18a101e603b8cbb032e005468082bf08d20b34239853521fa37b413f827100f235dc20c8409167901e600e8cbb002a34046f68271059a0afc13f86bb0d7211a4239850909da36f420a8407117501de6de80771bde11bc16382cd08e601e46bb8cd7086a109440e8d2905320a245b3836918a101e603b80790a8614d46f78dd11a52335c21282891c1a32ea03cc0771bde0054680846f08e601e46e884f7044646843ef901919ae10d4885881d1a51088e03c8dd106e6314203cc0770d761ae423784730a1201e421a834880ef1ae435b853f19ae088c6e886a30a820c2c33d8d29083a015418680770542460203bc2811b7a00546808d770a0601dc65d44b383323142186c2231ba21a8c6de853f18a20da41b78d771b4e0f44871422398a2335c6de80151a0200b40cf804906e601cc384901904461a1c2a091771a520a0491142239b7a335c00a8d01005a0dcc0cf804900e643fc3f284f7259234a402f82231aa90c2e35c86b720dd0c26268867a85670b7423e8d8483fb170c159418787863aa20b3c6a30b01026e287839a812b007404a809a82af00740ab80f0816f0f641c3401d8f661a244ab80b708fa220c0518833003902de3448957003a0c342aa854b0d12255c00e830d03fa135a00ec68912ae0c24259801d030e244422486371205007600e862d0f6625a473380a3016d0076259801d02ce061c42e416792d2059c73380a309be02dc25983090d12255c2208443122102de4b4868912ae00743f486c110521e1405b830b095e0eec1da44df92d21a244ab84b3061224244a0844d101222520b3c309096623ec34489570aa624244a0844d02ce21141df91e282cf154c3448957096624241848941089a202444180a302ce17ec49d41678966154c484868912ae0c244a0844d11f625a400e87e9101212ac3e987050f92401c26f828118223fc40b388988aa725a432a84b30612061c48844b3803a1a242a983d902750c26344895711f600743f480b706160c2425987390f9211f416e8123095a02141dd91708967061c47d89690d12255c00e87e90616402c803925b0ca21ecc258843708fa0b742598909084a3b8a259c68912ae0c2c4b4900724b6194480587b3096210dc259868906161b944a48425084e3f0a3d9c01d10cd059e4588d371199007631b88fb026e255c23e801d0f661ff40b3401d816e04dc4ab830d003a1ba475848758e1201ba434c47d24ce29aa427c3c3095d1c8e1de87231fe120ce05b830b221d207e2448ff0902f0f0c96045fb816e0c2c2fd48098d1211f44ab48078e46381a2fdc3df076913a67cc8199033e3d5226bc4d709d20c242fd454b8a96112421d89408fff110c8f547fd8912121c4a647eda362419a305c0b90461145e0ec8f7c845308a414944df8c1623544b1865d1281064e9448002816f02dc3448956816f02dc26f801d0b5a11f43f640b786120eec28b839922fa0e740c991b90326021423c83bb09be00742d680b70ff9064e26f801d12d211e41dd84df0b5a213c49a83bf122e2964224819312c1145e23e84df0bd617b400e85ad06160c244b48a59256a145c48b47fd90ce25a488f882511521cec94a40dd81c6037407847ef810a03ba305c8d50cae19644a644e5a3a642aa26fc5ad09ca137c0c3868912ae182c1dd87ef0bae1ff41ec891b08fa1e723fec68919fd1fbe3448957061a1ba43058187122e0ea41ec8957061a04ec1798811107a3b7490947ed8f3a25a23f4c489091621a2305c1870aa6245a302c5ab0739151e16c8d10804711f401144a98952485a0b3d26702cd0c362a38949061a10ec30288fa861b0c241869059126918162a389490a93121c65c402385ba4afa00ec6050db2127c8d6830b003a008c2a446058c0a0b744b08ea70c151f5e01e8d188c1711f4948894909361f5c9488309061a12bc22490590c1515262e183b90a92203c064454987be1522302c49f0c0a061c47047d983363b1a3ebc3bb0a930c2c24f85488f8b127c2eb83b48f670c2c186872a8817485c3d9840a8e6b1b9c030428d84b21964146472b893a10ca2fdc647082d05a62fd8eb082cf061c0b3830b061212b41dd837e82cf24240b3816883fb23ec0fe89350892258421d89490a8e)) (q (ReplayFast.packedGroup 6 0x27144e48657132d16c608589708b4b03544d6459f820e1034298837c82db12640b6459d8636414a2cbd229197d15ce36d88048ab70f4c1cf455788820efc257455587f210d22a9c6750cde041a2a5c7d51e0112de25b85b68a830b746df452b89361b3a28fc3d51e55102e23f8101081514462e785c9020d07ee016819900961cb48b341e983d207ec16a44f580c2211a279cf2f21d113b627a804b033a44343fc92c889bf14c482a440d8b1214ec083406d8c4210343264029808e00a403644d788f612aa259c5730c2911be2488419a016401c91286c3014616b460c44098c3e1a6434043c5893e17241db43918a0a155a130c6ab0c0e160200ec01d04c105be00e816e86c700746674331803a33b2197c01d24a10c2e00e8638860300749254233803a08ca15dc01d0ba508d600e85ca845b00746904227803a31b2111c01d0ead088600e90b2817f007405f421d803a1fea05dc01d0175083600e82ba8413007465341e1803a16920d5c01d0a55064600e8190830300742cf417f803a16f20b5c01d0b39026600e8098829f007485c4107803a13b2012c01d004901de18192b080e300bc1a981e08073012c3be8070806b00cc0ec871902b1001e01a80770072001c1048d3c81bf01341ae910280e3012c9184035800e01dc01c80df020e341c614814f00e200d40cf8d4f08de11cc69c837323421f7c8488f231a6210d440e414f8d421502083c071027e00d400a86b702ea148c0cd8c290372053c34386a70d42352c6a78d390c360dcc4398a730ab61f843ef91852032041c12885b11a8d053e25d90c0820f0e9487240df807208240034071802a082466f4035802a1adc01a40078072005435b81ab000e00d627b84f102fe337c6348cf2800f041c01c803500ee037c0b581ab0302053c003804b05020054038820d0fbe1f9484890ff043a1d4c67e421d8096005435b86a1043a19fc20e90b10ea63392106c5230d6e0832038c1ab007200d403b80df02d6041c0c0814f000e148c35b80710fc208362ac8221259101c6111820d035600e401a807701be05ac0838181029e001c29181410e9e01c48c24223806a05ac0d581070302053c35b88731232195c156890e841b00d40b581ab020e06040a786b70cb62f620e1d09505f101c601c803500ee037c0b581ab020e06040a780070d6e2f6429180150d5e195c2ad87df0fca406487f82510b62070c6d08cf7005a056c207807105be1dba003c2810302005435b8cdb1a1e347c683813f09ee177c113851d041a001c02687e10fc634343d8821d1a4a088c8c285871a36180c37284a50789088e35b861b0ca6196c69186a717ad060600a819d033e336a0a7c107035605ac01c8077006a037c00a86b7029e33dc68f84f70a46012c0c091670d0e406437087df0bb208320a7c107035605ac01c80150d6e1474116804b029e459c111901919be000c67e87df0bbe1a844ba86e10c0633ca116c1ab020e05ac01a8d0f044e01246604227802a336c016851d0bbe4404106414f8a3a005435b804b22ce40643ef814f0446337c0018cf90bbe31a44ba8cf2844714748b390190fbe1adc27b820d030208862ec86870dc1041e0d5816b007201dc01a80df002a30d46128c451842177c27b819b020e30c411080551835088600a8c210336148c10687df2032459c140821d189a442c60d421d8d4245da0d5c077187a01dc01c8035002a33bc68b819902d61adc0d586e1055a29c20d5c0771a7a366c01c803501be371400a8cef1a2e06640b5802d043a321c07184690c0629c4123839f08d246420b5c07703550576260878881bf057469e8d3525ae057469e801519be341c0cd86b901be08841118d31044e3c9420e87a102d5089e0ae8d3d01be088435c86b7050220846a7868d1a71088e00a8cdf1a0e066c29186bb05a21ae416386b7075a14ec1168c7d0bae01442ec820d1a721f7c34690191a9e1e8c8b3422181be34f400a8cdf1a0e066c0dc8a6e81bf34f400a8cdf09ee341c0cd85230d0e1a9c2ad8d4b0fc21d3c06f8ca482bb1adc2fc86e10d0e1a9c350815d044e0ab48c3417f802a13dc2798cf882bb11bc1d980150d761adc29d85d7041606ac0ae8221189a30846098c250a3e13dc028819b02fd088611084f7005a067c11a87df044640641288d0e846b4b242ad851f1a49088e3ef87e5203243fc128807118f1088600a8cdb19f233f40ce82512146053a0aec01519de366c68b8dcd190e14b40288c3d033203440ae41ab8356366c6d5836f187906ae968837106e6365a01ac077007200d40d585f9044106ae69e801d04461ae435d90ad09de06ac39082a11bb506ae69a8d3908de31f411a81ab076508d61b6801519be065c614802d00e243fc3f284bf23421a1c2a08d4e8447007400a8cdf1a6a1ae435d90ad08de1adc2ec85e1223a350c11583910a1e0ecc63e8d4b1a5a0d8c01d81ab1852065c0388d3906621c2a01ac077044600d49698d3c844701dc1118035806a467a111d19f1a8e34f428e8223029249fc0d58197046a34b4287861117a108d600a918d19bd06ae02f881d08de11cc2618434806b06ac01a4223844606ac01a85971b3630f41ac8d82806b00d48a14223a5b234f20dac7930c2101e6353864680ef007401c86bb0d721aac03b81490a6e06bc2a084ed0b0203ac87e84ef0a12) (q (ReplayFast.packedGroup 6 0x4ec16e847d05fa3aa43c3878907760efc2d390070e76244c36181e7094216b404283b1207e17c41bb860e8edf4694421446988d204ec348c65b11ed11a647b9273049a094c34884690ede1e8c40788508f471a4423e9273049a094c234876f0e061e8a3b7c2fd0f0e401c0a4814d120a496c097865105320ab43b7490585fa1e1c80384890d8622062d6917888d312940098021014204ec129860d0c0617e4234884b0be34694440884288d312842f8883923ae0e7c0978469205e22041734903920a090c4814905855a171c24c89050172240a482c231243e106c7674903981a04ec240863681c312640d280e1076123f6079804f0dd51576027807b0ab923ee132913284f703cc13d47e78a621f9a477c3f3191d1dde24b84810afe15ec1f487768fd700bc1b487ea8ea313f40ac87512589026608c809923c1238e10188e18e8e0e7246dc2dd08fa3a1246bc49b2491235616c812691a719b490e48a1a23e16b445047b78f6e304228bc5171d0108ce174823283fb045c0fe41e9890a31da00ac01503d11456283851491630ba44584819849220621a8c48106a1233e2f58f9c8aab12742aa45cb85e2172a466c48120a1232628392c6841b0b0c10648bf8b4231fa45dc0151a010a3e174828e850b1ac41424233a39e08ca0fec3d103f90d8e1138362916f07c484f48b1847e41ea455c2d920410c0610f903085a30bb4180420d85a20832454c31b016d22961e981a522a2046c08c8345012a0094193908e91430f4c674489b89324812431d1df0d5d206604e8db48e330b74348881910c500ce01987192119043612c810c862b138426c8314913323a4463915d11c5225e16e848b00460bf4067900e912711f493d488b85ba040488248898292051c8944881921a035243dc47f10ef04042a044f3867213ca439d0011ba5217e05190168d9b22b441c88ef10ae417447e422581da139c270822501c604d411d86cd05da217c09c86e690cf1244430c7d51fe1217e11d813509ce138411280e3054a1b3617a86cd076d217632d86e490b711044b6454988861522424c2f3108b199c76e8809a19a32ca348c9530cb7196c27084eb108a212414e82a710124a7431588370ca219f416e82fb0f16257443e86ff0d22153c3fe8958906f124c88a48099262136442284eb0c8a196c424847f106e22943818808909313642758647253a210e49882dd246e2302420c4930c8120de0a68147220d1d4e04687528cb7251442082dd09b213ac41b865b118225743238849126210fc421484992ba2514424844518de244a424c7fd12b225744a28149029a04dc431828d11ae0bb414c82a10ca221f42a7879090872304396893107de102a41bc841106e0b9416e85d310c62514247829d1086326a41bc84109ce136440286dd0b56004c0108139106d210642088458556196a421c10b11ad21064ae89650a9625123b7c76f12b91ff624b87fc906f02844064835892e47123fec6dd1829174e08b85d28ff70b7440c47dba44a47d488f47b389c213ac76787b3086d075615381d509b213ac156864683ab07543ed87fb026a04dc42347fb854e1ff43fd87db03aa0a8409a847d106a20dc12c82ff04ea1e3c42087850f524a441f888428ebf0bac0a4814d0ebd1ff63ed82ad03aa04d442447db8ff60ab40ea82a70fb61ff44248861027220644a748338892135a40cc48b08fa0bec6c487870f1e02148058785025a12b405183bb01dd1ff63fe88098272212a3fec7db05f61e3c3c287890e76254c460847d2522485c4a28f2712611fee15681d511e620e409a87e390ae0a8415388c7116e0964146827511d23c9c47147db85b20b6c44441d5855a0a9c0ea46af800e06922e9c6b705e640ba0eac8f70196004c01080a105421abc270814909d6051c3ed88a111a622fc2e982db1822096462f8e751cf639c462e8e730f120a2408086f50e763a3449581d5090a47b434083f11d0e253c24984c508251f6e0a48147054206e40cb87db0196004c01080a10a8a1f8c20e87fb1116233c0468e8f1d0637cc7388e730976453c1b78e808ff70bfc3c4878b0e761bfc3fd87fd07e2202444d8493253a10d431586510d2120260a48147011a37cc73a8e7b1ce239cc016828901e609ec34847fd89b213ac0a3864b112622ec04692528ff7485c60788888fc7032c00980210142138427586810ff60bfc3f187870f121e2c805873b0dfe1ff444b8c0f123d1ff632c8c750d2a10fc492813710bd1fee44588c9011a1fa67418e8d084a39ca3f1c14905fe1e1c3c5900b0dfe1f8c44b808d1cf63a341448e728fc7196463a86910d2a18ac22287e318de242a3f1c1370b3a216a3edc2a101961abc3ed87e185fe1e2439d91ec8fb7222c44482ff04b211f43c3878f04ea401c3c288931c0e4a4445588970d6e06923d9c49b0cf91e8e40788aa8f231a543c888188f43417c40a4793889222523bec44d23e11dbe32b88d68eaf3a2c0ec8f1a8ea705240a38e7b1be6066473a472d92ba230431a89308d5f004c00d8021014203c2344c493185519ee249867a8c6f125431b467b89020fc4809869d0869196e47b88c1026e0b6443182f70f0e201436d846f12c9193624a8c148c831b7c60a4639892a1f6a31bc6df0fb518b624d92548bf71a7c2bd45d3811a2282295c6750a55172e2e286d68b7b) (ReplayFast.packedGroup 6 0x4e442684d98b2e404445a84198146175460c440d893a3b3a099c49f1bc902ee05d8132879718ac34b43af81aa271a1b1c5350769070e35881bd05b6070a18ac49106290cbe1e790a8862b0b7420c81268617017440d42d199ce30020d3c059069e451c89d81a6857f069419542bb8bfe40ca154c489091628c2142c5a5166109f624a83cf076109ee1e191e8846b09c4790815a8133119c1cf401380260262116c0131149089e009840c844b004c28842238026154a110c0130b3d0256009809480cb004c032401d8026007210ec0131bbd0826009836283f3004c65b41e180260cba0eac013061506ae00992ee8327004c168418180260aea0bfc013046905f6009822c82df004c113416b8026088a0a6c013044102fe00980be8297004c10e40bb802602ea0a4c0130411051e00981e0827b004c0d5410780260602073c01302fd0386009816a806b004c3ee40258026041a010c0130049006e00985890a720ebc65b401381ce051c00d814b09c203840cb814d02de03ac802803502fa004c010865b108d008632d80d48027004c01080a101c2006c4478753107100d627084d901ce0aac070819702de15fc09c81470292006c0a683150c0e064c065834b029603ac80285d909ce04f4275817d11da20bc44e82e305f21e241e581e90e761ebc01a892503ce04840428089011e03ec1ce86f1230237620bec0e7029a03840cb816f121a0c52073c0e711ed05be070801b0292051c79d40e78cb6053417f87890e76138407081470292006c79d81970d560abc07580e70dc605bc4a982e708fa3fea0a6c0e100362222070c01b09d6051c43e81f901c20a9c28a8f9f1daa3c7c7798f8f006f101c01b827a81c3006c43e81d5029a1a440be86e903f217cc2ba86070dc6136427582e50c8e0afc270814905420894340827d027613fc070872d10863e044768839077e237213ec01b10fa07540a6817d09b213ac1728647026a1c643f188f2844b006c348817d0dd21b8c0fc85f3196604ec38c88f683f321f400d883082fb0ab443e414d8036051c43e81d51e9e1a440a482ad037203a62fe86e8808f0b648fb4039807a203a01ac47d08fe2492019c2c508e21b5200dc14d09ce136414280ed01d20aa4122860500360534154823f01c603a4076822502fa0a1406584d90026051c13e84e5073e1214920832b0b5a05b41bb80351c2637e46fe8e690ba601ec27e8032806b051c0a680cb01da03a407180350292011c75a8eb3192e00e476340478292051c02381f91cfa39e474b8e93005a13f429185e11d4107e602384d909d601ec0fc87090e1a16d43d880af078e04942fb82a70c8a1cb449e8fec806b3a440018ec51fba01ec01a44e5850a0534154824509ce13642d5427d89ce13843e283b280370534154823f01c603a40768225050a139c27084d90026006c1a5800709ca0cac24291250ab6175c24f83b3069206941628da5189e1b4c1b8827d1b9d13960a682a9048a0a1427384d90b5640f2234d0ab09ca3f5c1b58e56855305f443e422582fa0534112824510f908960be8285029a089411f80b908d221744384225850a093c47b814d09b2139c14285ab07a603a4406839f0dd21214154884283eb03cc018855c82fb0534076814d01c6065c142817d029a07d4127846902721b920fac17d029a0a1427a85f1044a180437286e90d6e1a84817813503ea053426c8013207a0e7c92c8467065643a42fb4601827205322f8c1970292051c18a8cf082fb05342f880e902f917c60cb8285029a138426c8149028e0f642be84e882fb05340718147029213a42708285032e13642bd857d1d5a05f42f8814d047605b42fb84e709c2128441e85d7076d17de15282ab1182210c44c885682fb13640a3814902fa13a22f8c14d09b20a140cb84e1028e0524274857d09ce16ac07180e907b240f464686a510450a1614284f581d20532142c601050a17c40a683df0292051c27a84e90ab617dc9204601829a0f7c2f886cc850b0534124824b10d621c416d81270c02053412585f1050a20444374285829a092c300875f101e21fc250824310da092443581bd10e20b6c2f891bf05091d7e30084a10be233d2300c14d07be17c430086cd8bf2490430180e90ab518060a6824b10a621c4121886d049221ac2f883df0292051c0748c110f0e402c80386cd0ac621fc91280ad042638947858f4d1cfa07648438f590c023d52366d11f0ac621fa2f8c0e30299174e6fc81d91cd113d60a481470c061804274c4e91f323c2c0ce8f3888d305240a582f121d507ce2528cfe829b05343488cfe82e7401c40f414d82e605340f986e509ea23dc17f8787200e22cc4b2881f12b107ce0a681730cb604dc36641738d2211a409d85d305ca053412a817309c213ac0db82ad21ae1ba427f883d075a0ea434087b3070a4a8c42188dc82e70534150825482df1adc176902e829b17c435b8469048e138426c84eb029a05cc08b82f302de07cc79682ae83e711a40f985f102e6091c4388149028e1d7c474813711da0a9440788f30c12110c072417388d2091c0f98871115a20e42f884e709c21364275814702e6215c054876f02ee231c176813b092a1b7436a8eb30bee1f623b7c1491d6a1b7409d41f38be211a432d813b0ba60b940fa81f30edd17c64b288f708d2212c32d89530912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5e170812282d705ac5f889c3174a1f5c82682b3146d1f5e5f889c3174a2c3c3eb8a37091621c616e85968faf2fc44e1816b0b4e11f416e87d717f612248fb82fd1dc60efc3c48bc50e7607a45ee921708922d141558bf88faf0b745f8847d02d6169c17982fd0f121cec0918085234a1f5c5ee9217168905ae5f889c317ea0f0c5d2816b181a21c20b5cbf117ea2e944e183c302d621c60118a3682d7270c5d28bf5078611f416e82fd0f121e3c39d8785024612bc042816b17f2016c22483cd1d5a2f720b5cbf5174a270c1e18b0f05ba0bf423e87890e76048c04292c117f60bcc35b92630942045c1558b4502022f7424287d910e223bc1d0863f02d608940d48cb2898f1354263487d88ee189c1fe430587a20c12438c4170fb31adc2518c8f07ea0bcc3ec486f8d6e1fdc24f90bd08ed1f0e37b87c28b93121429c811709460bcc35b85c903f20c94919839890db0ab412a4845844a32ca18ac835062a2fea3e0c84517f516de2db83410f8121ae18e839890cb125c2418cd504f9007624b8483079e17544df88bf003920be417832a8037006c47e455d803615720c1c01b0305217e00d8ea28c5f006c317400b8036002a37dc01b0df51bae00d86ea8f83006c3e047c380361f0a42ec01b2309133e00d84ce8ddb006c37646f780361bda378c01b0de121664068fdb20c9215e406906506423f6a429d15507ea02fa428c6db20ad213e12c8ec8909b028c2b143058db20c12159c8970565211651b8b0f20ba2fd241dd0071a7d206e24f881a905f00441fe481b8da619840b5477fa0063fc23a5c0850dbb481c94a44d988fa3aa2231c57110350c1678285c30cc2199408382090ace183a143c6b12016401c143829083eb48940f3801b03ea3ffa158c3270735006e158801b060a11342218463120e23ac26c86dd08fa3624316c0851921118e231883b0d6e045c0d2801b05620c14224846310760bcc226890106721d2c0a6831f079a355a183c11703490c1626c895e856313644af88f905ba006c15884871076118c17986b7022e251c17b878f0f0a0694499877f105e213c46187d712b50ac600d847d060e0c148b282b11dc623e2288c3f10a21136626c896711f20b7431682f68eff2134231462d8f1e1e14316846305e6006c49992ab108a251a316c62d0f1e1e143c4873b003611f447c894703ce121c42d8085095a1dfc48a484d826a2132231c46310c9212e17686790d21196e36387b288c723e400d847d0cb6118c41d801b091611f449984490876111c4af8947122a23e424d82dd1096061c42684e586720f646ab8385201a0ec4284822488c720ec00d8463056213944a383f1093621444af844d23b62452428c94710761adc00d848b08fa23e4425818701ba2132272c4630562006c245847d08822454272874520161cec3e48123095a1c66042877e89cb006c20e84e50e31118e1828307003611f424584630e0a205447c483b89b2259a3bfc3bb1d591b3688f92250b5a1d0226cc01b060e0c143bf87890d9a205400d848908fa0c1c182877f0f9612b41dd86b122ca1d144128859223e136491285ad11d61d060518ce88d9b04d400d848908fa0c1c182877f0f9612b41dd86b122ca21443a0882510a620ec1e183bf23da23c446f88910b4e07a43a986cc90a7006c18383050efe31ea428c01b08fa0c1c18286b10912118a425d1cb12b5211e33586630049210e04285910ab520e61e983b690630fc4926482f860e1452404c2dd1a2120061d384fe8ce30bb433886d68037006c4aa47e384b209d23eec6b701b91f66193814c8f8b12142fb47b386720f3484047a38dd20182348c49f0d21123624691d08f030f94756476f879a32823afc80909fd1d4e36185ad21251d2e24d83f908651cb61a292808e33251c221895e8dbb1b7449f844912411b76221843b1259136618383050f02136236ac33b01c11b36475843b11c90df6806837d063a05ba34bc1a507a21ae400381e901c20c6c8f3465b860e0c14245865b22c91a4636986d70b861ba232dc2b11d09193605c822c8c0b0bcc76e4601991e0fd40a545538dca018200dc01b11f1139e85085788037006c48a84e70aa5167e33b91c689cf167c30086dd09cd1806326859f8b3e256a2fbd1b307e2046c08c85f1068a3b3a2f8d20b0041167e2cf854d0be220541e0878d0e4e1c042f485e70b2216b4406885f183117c609c884c8ba711bc09340dd834a08b405a80dc89b313642128c4a8b4b001c23b459f826e257c40a878709060f3c275896708de21922bac54d1002374a00dc01b0aa704dc43245158c6a102a060c3392502420481d83f707f217cc060816f0646052a288c3390e551366183830508c61d2c095443189224804051812d0e9220a488d83d52125006e00d8139109a23e416e831512ce2014218845909b110c618a896707aa125425c88150db61c0c3c4895f114e1cec0f38085101a26fc75685a1126610fc4a383392126088c21884e187ee0892181c679086d006e27089470926006c24083f106060ce46bf8d7d08ed006e47c84e1128e24cc23f8139109a0b7440a87890e76048c18183d506723ee46be8d7f010a033c7618483137e09f4406801b0b8113d6051901089d7125c36d84bc89c3123c47c84e109cf0c544b344e598ea0a9446c442b8cb2042c21544e185ba) (ReplayFast.packedGroup 6 0xc1e155802685730f5c19c872b210210dc1fb829d104107fe2e187b283df22fc11141d5a43219ac0ea41a3864e027c1ce41698c1a05a20becb55242e2fb2060cb87242e2c82013c4a50276009c28884a5018204ea0b0c3d1076103061838026817b268c226899c804f422401383d10b4e126408b80bd06721ecc2dd85bf0e5610dc233847310d607e205ec47d017a03040f789a90f121f2c255845f06220bfc444840b1319030605e80270c920f4425280c10dc60584444817d1721058625286e30c9205840d181ff1fda18d44348bec83ff11f46058bd5077e011a0d1c47d05ba33645aa417d877e3f820b0c47d02c22efc07bc44917a9030605e80270c920f4440785c303fa18143778cb308ce0d0c33788a702fa0304444926917220efc7e640c188fa33242d382dd024602141ce80f710260ae416481fe800b0ce41a58125083a3efc3958efd086e42041fb80050502208205ec027093202f42428469000e17da05ec4a5027602f401391cb08d203044d889d30b3616b423e851914b1030601380bd08d20f4423e91cb0b3616b40608bb717220efc3ce40c1818212240d1459b87a2169c24c83b7117e183c0618567108e166a060cbed17b20efc95640bda11202f4013811701821aba05ec4a5017a04ea234c3d106fb126419c857106fa1eca05ec02708fa472c06080bd068a166c32884691362274c44a8519888e26ea234c027017a0d142cd8651018211f423484890a322e441df88848b37169c63088711166027c38d4519804e11a424480bd07a20b741a287c10d4247448738c610b5a0fdc8aa88a7116511a68e58bb7239603045ec83bf17da111c8f140bd87a2169c24c83b30dde4a0406180bd0bf20fe4010809f245e238a1d5d2250b36447a1d0c499000e1f12013c027071b12941c6851102750e36252813b060f001c1834027894a009c09d83390e5610dc1fb83f90f6605b429c8205029507be39d89bb242e2642013c02703de0e344d486491fda0e3e85389ce871b07bc25286e886230bfc4cf42359d620bcc9194027894a04ec24c802708660fdc23a847308ce10dc0f783110756081411a85390f650c4624c86050772204441042358932009c21983f7086e19440f7889d08fa081433a853306220efc11a4161877e058211ac1611f86397c1af8fe682c349a422684471676011c5f54027894a04ec1a280271166155487a8345004e22cc2aa83f9068622740f78161075a3ac433e826501ed058630288110cf9009e60681170672001c1a181ef113a126404f83a10ca210b4217838f09aa18643378673218a15e43998161074e009c2628311077e3f443e18fae804f009c324839d102613a418883bf1fa23f7476b80031fc2113422384fd04690c4623e8bd9062222544158c7324d1058604f8161071a49021c7c09f0686217c453816083df227425281ef02761264219847508e6119c21b8667201a1f0423e8c0d040a0eac0b683b9207616b486583bb20ee1e749598bd8840b119c42f809f02c235143f9820483df129409d84a5113a22b419c8007068a1f0424c841d11661554452866310da0e3c1ca88b510be1a1c1d688bf004a1a8c34e81ee8623496c5ec41ef89de14640f784691f1e3da47cf8403062122d61fc88b490db1f041a288b30aaa198c42f83f9181a0ce4436839d074e22d645a8edc90db204c4368202916b0b0407b48b38296053a456c7c1013e0e84331885f114e04ec0b0cc0d02c23b72453c85f013e0e9c1d6839d040b22fc194802482c30adc1618205040e058412a43a1813e1264438843507420fdc194885f004a0e7c1d288be913b129444e86e8914b04648da489d913a04ea1d0c871086a0e841fb885e913b21243724057876226fc1124005800a015c88b4899966e04045e0414f829e025c010489783de000a448c3d71b39223e15382551f1d22265d990dd165921fe16c8e8490e3119c8dd48658b1e009212fc25f0531217e2d485a10049053e0a780208f870d9c7eb43ab82960fe41d592808f830d0c335843681770bbc05d47a587ee10d239ec1a51922001a0eac3f103aa211c192929e829f053c04145e987ee18a22cec3390f4915d68f88b6281830f5c06044f58b5e15d21f0c3e106360dfa260c33b25350c5600c834883471f54361416b88922b0a0aac76905b206f439e84c082a7054c0aa87c282bf044c06cd0ed0015022e1128682810f12243bf4063861645b200ecba5003a2b44031808b17f6021c608408b9386007456882e300c6022c58780d9146e04a62ea870308b213d460c40d9826e018a045c2e3026e28dc38184590b2d018e5f8801d15a2270c3f08ba4803b05ac4e18ba5003a018c0458b0f026e0c5451b408b97f604dc51b849110e1018e00e87fd02d500765d2816b00c600745fd82dd05fa021e3c3813708de28da00ec16b05ba021c51b88150f121cec42885d50fee306413e80a3018a14fc808834908b2079c042801d20ca2194340831f1495021e09b816a80c705ac4e181370f822e944e1816b17ea2c3c16e8137146e02a44a19011102a116423087870f121e34805873b0e4e1d943808483079e04a409081e701e60214043808b101a16442758bf900c60f040698bc50b3a2f7490b8b4510fe036414e8b7a81b333ac0dd815f14f6153c0d1406381b217a476c80630a9a217a43fc2a704a9)) (q (ReplayFast.packedGroup 6 0x8ec1228a8111d2300c6bc849f08ca485c5f0446587a602742428c9124b22f342c8855100a603742f1847717e216b444f915484972b5c16c8a3d05f21e2439d819d242e2f841258b13047e2a040a884650dca300c45d864d17e246a42a38c01054a2dfa232c19d147a092c41c8b1284970b6417c87890e76485c5f0848515ae2ffc4338155180635e404283d30ab60e6c4df8c91093e431c2d583b101ba0edc26d80b5069106765a581351756092c540824921be067412182f90f0e1e2480590070ed2300c56b8b13147a05440de81db08ca0eaa0cec8f9033a2c9c1218ae50492438454d824b140a213434985f90ac20be431987871682402c64c4693833a090c572884d04922a6c1258fb70ac306f45938a53163a30440bb8d02833b092c5408bab0492437c12183e7033a2b5c589815118221e243c587690dfe46640428d2b0ac21b642fc86d118020bb431986d717e21944349908317c11b4636c824b055d15867db819d07ce092c2b082ae833b092486f82430b220be43c4876915ae23ec589419b8336384479a819d1e111aa610286a8833f0b9c16a419b8da2066c0cf8e208da33d440cc8e60840b1b4410288fc8da30d841b6836f1c811b3e7288ce106b63912354d2971c9d15862e185608c5301b435645618db2183c35486a30ac2159c36886cf05820b0c236862910c919a624f8668815f014438e80ae9227006c8e0460b8486171c305426584ca3d1246ecf4722963e82369cd2b073a00d4369484394a6096452d482591ba20920eec3e51941076e0ee884303b5244607980ff0ab9055639d9295023e11740aa415f81f6057a41cc49f0172175441c476b837a30443b581dc91d32c4c5a5912d2002455a41dc83b11d11fce3f98580921f07246b4466985da19a2485c2d123551e761ec83390f3924262a79138905b1bc4416417f82fe46720e3c1c71fd50a8e1518c10920f0fbc21f8514828b050c0a28290820f1b7c11e83db0b8e041a482cb5b024d08469458211050d057612c815d1821070e12c81c29203490c8ab48ff81b2043a0a4c1490dad1e763ce909291fb3eb47e583691ca120f636c883c8467171c11948fb82a2347247cc0e309fd23de60889ec91630714458471d8de21c72479c5ad248123c65d1865516c123be32a889491db0ef425748a7914e0bda259c243096523ae07e80f90ab923a6803900b1a921f6a259c5c70966239612180b907be44c2471c4ad077602e42e391308e7f1cfc8ea48df977e485c59a48dd8d6241c246cc0a3118f0f6490048c391f60532460c4991ead060e02a8182912343144484617848e185a3ecc1170fb10aee28282ba916b1ae447748ad800a0072288c69b231101b6289806c8443162411041838a5a060a279cd4d0a2214e427948a7a002381a366c8250e8a1b3244ed04b0015201e24488069123432c113488585c243820b2c165037121b664481228a371a8421b44ed86d613b21c6c38d0a351c468a18711086d21ae2d78a58908f0ef496045f7877a1c1a288c33922a20ce424c8d4d0bee3cbc28848219d76034471646178b4e185a335c66b086d1fce19f857a8def162429885eb0bad029e05380a50ded103624c840c8f8b18d451747c3a2860c0c80f451b8d6e146a19fc33f0a6610da319c49b0c651e761c2837f0a12425a395c5f309322242377c3f709891a7619c8499070a355c850913c8b0713542c1467d87ae48ea335c3f70cf9199e24c86330cf2433230ac4990f8917de19c88228a7b06e429e906082c7058c0dc45bb9ef23d741b48e2a8b370b541c68625086914ae1e6885f1941117e42f845e8a331f0442f41958e66065421b4511a3f6175a1d4ce9521850e36239924705a90c1e8498006857311f422384a8840b0dcc1b38e3c804f173c2954005871a129409d80050572267c18389a3089211f41028519004e0a74407899323e2269a15cc4a50276146423e8205060e0014013829d101e0ea41df82b924d23bfa1d4c2050a32203c01383d1060e001415c92691fa1081600289a508fa1294013813b060e0ea40028511176e1e742d682050f6649a2102c0271b02225432882048a230f0c5d74469893646b2083c6150c261584083445f85ca4092206c8a5017d01962338398800b129409d8c0d08be1034252802700ca04ec0028511060e0ae4328847d135211a228cc307081a23fa288c45f094a009c09d8d8110e210dc2d3871b068a027c459445f800a103422f8651094a009c032847d053a0c1c23489a920d21eca234c89513a5117e252813b004e3604102d0e7086e0fdc1a28343040a22ca206c4a5004e04ec01c84a50276009c1d48849027500162528065000907be36381ee80cb12141f8813b022e12748fd83f121ce41643d480650819001625280050275102e22f8832800b2054013829d0f121cec23e81e7010a102c1838005004e0b942d383d10e360e7415c8813195609fc8db88708817001401c8026800b0c1c20582dd1d4e0b7417e82dd08fa009c3c3900708d20a7400244698a220f0c2344511980a4b0c604446985ba11f425791f70892302a002c4a50dce11a41e1800488d32dcc5f38e0717c5001625791f717d611345e083cd0009102e1838027094a0ea630280c30752027c6c088b2875318146c0814b05e61ba43488eb10cea19bc11283a910be4882188c535086d) (ReplayFast.packedGroup 6 0x211652486d7148920ce50b8a1f143611ec36b482997220ef45d7477d84960eda38ec71d17c611345dd471d8892111c5e74463948229244238a2480b729145248a130efa2892013c2ab004d00ce36c83e70ac6170c24f8f050cca02d41d8866108c620a2013c033004e20cc38e847d05ba3a148ba805b0c5a048a38ec48b17f21c745ee483380662e92415c1bd213920a6070860e80670aac01388dd006620a46c088ef1256126424588db1bc204b4051816d10660eac415870518220c1a419c84517d6111c5eb48298916158c3a4c0a324c90c1e564844915bd00ce01388dd09320c1c0198499091633ec49784ab24d205b43d980a30b5a04b43a48829223e2ed44198b9e925f1f24805900707562eda01ec07d004100ce01e85630b8607fc051803310c633ec9348882925b2ecc2268b90804f237401c82ab146e009c477c499060f23bc1834027a4e2009a495c3d1115a1e4c40c4027943a42240138cb909122922013c3d1007a158c2e18f05004e19bc07080e30c25249e2238e84924b0ef4011492385ba1dfc5ec48dd855623723c9c3d30f25244604e820291bb223c46e8911174a122c46d82dd05fa1e1c3c4900b0e7604b425880ab015a11f493181e701e600c449081030e52250c375492188922fe2488c8dd0e4a244449088db121a0b74602848b089211345dd81272016236409649218916236c16e802305fa0ef43c3900b025a028c463800701ee08b45df4911975e244449082d390c60b4c06e492187a649a46c08793867205b41bf80b501661e4a488c4a50dd211f444180a3122124667e880ed1f1d24461e9816d17220ef47e848dd807228dc01c8725143a290446e9271121b218c477c2d30c29237616e82fd0f1e1e1425783bd054e1e74512408785ba021a430ca3105522182447cae704bf0aac12f454188fa122c3e485410f951e4e18f80208da315c42b04541a0161cec93184b1025a24440f344618916402c258812d1b121504082833682bf0b8c94a8089024200c40af425f88c2097c58c8443161d097e01c84610da2236c579896d0f92402c63a825e8e4b00e484446d193de27e42a489f488c300e44fd8b1908c211342248aff23be2c22230c8db15f10cde018855c84d70ef44f8416f82de1eca01cc03908c22be212fc29d15d1043e2438b4f0ffe2a7205ec62704d500e601c8461165900e609a8461017a00e412f829d021e1b4425286e91d620bcc34884a3022e32f445a822484bf043c1558b95094a1ba44474039807202f2087c0050072094c424825f094a181420e82a705e6049434886e90ca23ac446e8ed51de60eb402a80f3021e3ddc876852f0f4e0cda349c3c30e4911ae45a852a817b04d405e41d188d6110c2208b8e817b118415589a5017a2edc23e8817175a1b5c4568918817b07444d389a308fa23bc4d180bd23e20a744c940bd9346112405e91df133d07463c98bb5121a22b423e92910f920a9c53381d1053a2d920e8c6590eea1db40e8869316b524363c98bb5156e47b439d87cb08fa4a4400e82a7053a2d941268a67203e05dc4868f468f271e4c456847d11e31b5c5d947938f260a9c00e824d053a129433f88f10dc63e823c9c2a70f25247e244847d23d647c45594793822e1294126829d0dc6407c77987931e8e247c0bb886314bd247e4318b588f27122423e901f1e8e247c0bb82890f26298a48fcb61154611248f5491b887647aa48cc48908fa205c55891ed23d20a7439c83bb077e2d7c8038b8d183a1d4c00e4917829645e2349c5ad0d2507de65081f71d590c1e1e881a50b7e0c1a230c13508c1206604e85a71c1e20622dfc5bf116a05bc07088ed864a45f233cc089015d0a6e22388ec84bf0bcc40886330cf2097c14d8720922b001c11640af842e08640a080ae91df1b5c00e471d889232e2230c71d08c2262a38ec4610e3a1cf423e870315211c76230871d16311b5e22188ee88c3118436b899091f7121c2218ee28daf118438e86d7115a121c47c8b528daf118436b48e18fb2105a422c44d08922f023b3c7e11589118638e8845139e118439ec5491159118608b82dd139e11f42528983037a30443c387890f1e1cec3c281e72522021400e873d13764b0c41989d308c20bcc01c8605053a0a4434886e904a61d9c4cc8f4705063bca422c71d108a22b424388e111f2121c44f8be891c3121c47088f9888632e2470c48708fa0b7465c88e91d52110460283bb0b4e32845ea48458e3a0b7417e878f0f0a1e2439d8845003a2384221896c91c347b456f484585ba0bf43c4873b0f0e1db4252884511c2181401c80a30dd2094c75882350b5a3e1486c83c315b5211616e82fd0f1e1e143c3900709121b0c2d6847d095a0eec1df90930e062afa34cc699108922ee24391e88e3b22ec155871d115a264424388e98786136616e84d891c32b848f689d291771c7445682ab16a23cc45aa848708fa0b7465c91f7088210ec1dd85a7166a328459e489f887632e238ec71d05562642432c9bd183a265238ec2ab0daf438417c87890e7647b455046d18fb247e2349c0a322f117c61f3809d0b4e238440c44b387be12ca1f6c3ed070d15861f683848aa312142f844db84ca0252232d259116a217a0cec19d1755092e2429083218e0e6a0cecb4b026a06745ff82d9147a0be43c387890f1a402c39d87010496))) (q (q (ReplayFast.packedGroup 6 0xcdc95083c317190ee658d8b9302ba2b020efc47d090a121c15984ad07760e6c1cc80850b22262c4d281df13050ace3e487d3200e1c1460e82ff134d086677d8fcf08463ef210acd55022e128445a841d0f9e180444a8dc30d0a14fc1dc418788822f3a0bcc77f158105ae1e58b9d181a0f2c159813502d605e43f08ac882f31814051841d0072049423e8981107e261460881bd1b12498c3c3808f011203e43b68219042a16b465986330ca22654455817911fd05ae0c38135003a121c1f787e102d632e21f7c91f1971061e1598849181a00e416c83cb056604d400e848707de260423e81871e622b121f7c7e1090e11f47988461136d0f2e15983ef079610a420588491765102e90b873b0f961124205851487df04d423d801d090e4aac3e5873b242e0fba23dc135003a499c95542b388f611f41598c0d00720b842ba84d70912163c55691ed23d21ce41dd83bf200e1d4c5c3458f891211f43f088e90ece0be41e8878724ae401c1df87531571135e26b8b9e8aeb303401c82b308fa11ec09a8985130226f44cf8c11038612243c38cb924ae265480383bb0ea60a944d442b388f60acc2c7857500720b8423e8b9f15e22ab48f786b1037a47ac39f8b9504b20a945ac458f856611ec2ba8aad23de09ec69d8b988aeb0acc23d8135133d0ace23e847b026a007460680390566135c3f0833725322b1c1528aa489af1c0c56542b3981a00e423e847b026a26144c089bd0dae0acc15289b888f704d423d83cb176e122421492170e721cec80387cb2556135c2568447077600743a98b908853303401c43ef815e00744c6891b15250f2e606887b00710cde3ea8c1c856726f44ca882510c90836106858e854700fc695425f856205fe08c83f51255041650b8861056503de5db906b16c502be15580af04da03dc01c8a45020a09b407b8039015e11f401392910fa61c146088a1c820b09b408280af84da03dc01380af02fe0a742218bb305462e120bfc26d01ee009c057844315bd02be23e826d015e0a7407b825f07fe009c243841d110612ac13180ab0f921f2c3e9810b20161cec38283371822250494a808f079502be13680f7004e107401c857524de25b43e987050f961cec3e4817f08fa097c32181bd252a49b4608808f011220cc50d8a1701f602bc14e8a0e815f0fbc3da876d090e1964214832d019602bc24f83d3241d190e13680f7004e121c01c8cb913c115d613680f7004e15d4221843b17d115d62ba826d01ee11f4013896d04c61f4c0858705182218f614e8b628aeb09b407b8027083a05ac19bc29d04da03dc0138487083a32e42ba417f84da03dc0138487083a00e40bf926f066e47ac4b7433784da03dc01c89ea82ff09b407b802704be0a7423e841d02fe247c131810b133105fe20e847d128e4a12082c0f7004e107401c86eb13c103de155829d066e07cc0828c0d01ee291450982dd08fa0bfc453878f0f0a4a4441c8a3881ef04146068a4501ee0cdc16e8105181a05fc50988a7039a29220bfc105181a284c19b84a50dd203dc1f882dd020a303445387a90c8618f40bf8a488dd727a42a489e4866f04146068a1c820b0aac14e810503e60cdc24582a7048611f493388e2866f0a742b082a703e6041407b847d0486122c47187c9107607345db4105853a0cdc13680f707fe082c058833703e6032c1058104866f0a7419b856188fa09dc49043cb825a04ac02780f302061ca437588c50216239a19bc26d01ee07cc065820b053a0f2c08283ff016104162458de1025a12c423e8aa9114604146c4833724c50f2e07b82a7091611f41f88bb3175e1584532854f095a1f348ef87a90dfe24b41e54921974a4a445d9427784ee23d65d2810b16c515d65598aa308562aba0bfc49b02fd15868ef882884ef122c13b442b888610aa2a0cb8304f6266a230c2db030e26ea183c575176505ae4a2816b12910ace515843b14650aa62238a2b05520ef47544127824e0a6e23e82b308c2050c14340b1856611f42458c1124c61e1c3c4900b0e7612c40969295009e03cc0478089020602c42da872881ef303407b89eb01ee253423e898315922ad4644829b15b63a14183843b088e2b442b08abe8537228c4c1848b0416150405c84ad25560a6c1dd8ad124022afa07bc8f501ee2534606896f143a21a441c8a488df31ac437c48f581ee11f424584ab0fa61c144a688f51822269247ac48b09561f4c38288f518222e7247ac48b09561f2c39d926d01f64a5404782e30f92402c10588391d0a2edc47a894a8ac315c419c856081ef0aac07b46cd89321b341d98339172503de0f980b9129e2fa421d8447124224f407b494f8892110c2268bbf118e2f724a6c0cb03e5252e906855d244925264a28ace928f0acc5ca49458876110c563491f894a007422189c088b7247c638442b821610ac22d8262912b3bcc7c784251f41090652c88950482220a0e6c5c5090a126c74e866f0cea03840e682230c860c9482848e58b8e23924a1c3bd095925063f88aa2927f36c41c3857b0a0a328249ec0b902d91d663ac916e927710340b64939879a0e1249ac3f301c124ce1ac8fc0904320847bc49319c7249747ca44279df2109c7dc47f185c611f4090466b8cd610ca27dc4fb0b0e1fc42ca492f8216288a158c485016a02cc04a82b1004124ae35b849f08ed) (ReplayFast.packedGroup 6 0x24933804710d225b400586b7045a28da060c47d0181040e1bf80d9867a136a060c3ff091612ac3e987050f961cec1318883182221fc02780af110e3ffc0f3803101e6040c03d889c8017011c524400980122e74005800901820364223843b015e0f9c0a992170e76158c3668ba482a70574590400b80122e7400480d9091611f400540d9808e2872060c009008e2e7406c84470876054c245847d015e030439d87cb095a2e940b688288183030490b815d82da2c920a9ca1502da286206cc47d143a2e74245800b89561f2c39d80af242e2cb2004c16b001600240a982dd08fa02bc54b8e85088e10ec22483df152a2a641be8a9e8013057c46d817b001202260ae86b105ba11f42458c1122ea1e1c93181232016401c0a280fd01f20224258812d0d82109405680d9226900260bd888b11b6002492783e70916402c80384b10d861b0421285ad19d22c020aec1c3024d00261f382dd08fa032c12180090e721fbc091400984160b7423e85d90916402c80384b10d8210940ae9157089a1e3c00489ae82bb122c805812d0962082c2ec815c824f0b74093417b9116158c5f6415f815e2cf416e85d90916032c46d84470876057c60881bd0f0e008c93183c920161db407d80ff0f5e1eb4258812d00ea1fd402780ab226a1bc41438141099613242d9821682bf02bc46d84490876111c23e85d90916032c447817b02be1edc256924f00130b74805829b001105ee2e28b530e6e2d120afc0af16a90576803804f0d621b0c360852502be0a440ae828704ba1cba0afc1bf038212da004c48b09620024096415d8d620a1c148825b0225002e0b5815f0016054e4458ac8801705ac0af88db111607545f2888b05ba11f424580cb18221e1c3c4878f0046498c805876d0e761e141dd83bd01fa03e4258812d0246013c03d8085107207ac0de849f076e16b410b814100161bc487687bd0e1601bc13d80ef049e0a840d88153226a4a445ba4153828205740bd86b30d6a054c60f427b8d0e114c137cc75054a2dda0f5c8af0ab907560b5815f11160b7424580cb03aa2f9c35883d303d609bc58241eb92520b7423e848b041630443c3878920161cec258812d024223ac09141d582d6057c44582dd08fa122c0658c110f0e1e24931900b0e7603f407c84b1025a048c0ea855d0efe2fb20eac6f9126d002602783c90f5a16d403a800882bf236c057815f152e10ec2238a9902da2a520afc8db08fa122c05787b7095a0eec13d8b3d019610ec22381eb088e10ec16e847d091630440ea87870f121e343829263037a402c3b6873b0e02101c07d80ff080212c4096804f0156127c1db85ad042e05040af86fb051205ec141861d0dea1ad426785930ed613dc2f1427b85ba122c057827b167e2ce43bf80b084f7122c46d82dd019602bc21d844704f60754931877f113205b45a3427b888e10ec05781eb966605b45a141d585ba11f42458c110f0e1e24931900b0e7603ec07f84b1025a048c2ae88b902da22f20b5c04708fa02bc13d83e702d6158c16e82b303aa1ac4244887713c607ac4f9826f982206f43c3878924c60a44803876904de1b0c47981da83d70f9c12192050c16171c24c83b524de20742b883ed0c220e5c077416b808e158c0f5816a84f7032c023827b07720b6415483d3077e127c1db85ad1116278c4f98c11037a1e1c3c492630eda055407e80f90cf10efe9318101145621844f942a9808e0ee416c847d107221ec51882fd05521e1c510900702da496c514926f0cba0a9450843b9815e0ace500843b088e280c0b689fe84f7011c110926712da12bc4458a2b14520ef40b68a20844302bc50541eb808e21a40eaca31242e1cec3c488f682d702bc4348a0c821f1094775404782d6045c431816b090a011c17984a30d6e04d408b80af094a30343ec892b116a0fd4173812f0d22043c37481d51d620eec2e785c907361a040f590ce821f1adc2b183d1021e0e6433b80e083ab094c37482351f0904be08b84a3116a0bcc470863f0d32206a087d1e50c4a45a205dc485082a105c1fa83270175011e023813502d6045c431801c80db121408b849d07e210cc88a81d50d7610ba023c06d02d6043c097804707760efc08b8221157d011e23e812f015e2b845508047156904be087806d025e1f841df83bb02d6045c5c88221894222d42df83b10daa07a2097c8bb021f01b409a810f042a0a94097813508fa0ee494c89ce842b269419b8998825f34ec01c410f826a274a036c487015e01b4097827b042a043c1108bad0ffe2ac210acc0d042909ee23e827b17621c0c56e427b88fa0f0c13d84ad24ce2ada097c47d026a04bc1dc82b30dae272a1dcc6d713450ace23e848705ba1dfc36b8c0d131104be2438135134e23e44e8406d80da121c09a82b3054a04bc1dc8aa70fc22d7a1dcc27b03be2a8a159c0af110a121c09a89d3139a04d44d2877f026a30344c542218fc24a6456c421588fa09ec40b8a8b03bf0f0c449412f8a822aaa036c487026a10a4036812f03be116c2218bb283bf0b8423e84871dc61c0c474844315b104be23e82b32522274419b89a280db10a408b8135094205ac45a847d0502121405784a5181a0b9c37282531f1e355410a8441191e18fc036922703be0ee464883cd0ede08840f583b7025e0b521dcc4a50dca094c6a983b90cba)) (q (ReplayFast.packedGroup 6 0x5ac326871c80b712240048127026a08ec0f5847d089a07a41de8807094e1f243e990070e0a076c02d8d371e0203045bd82a71075016e23e805a83d311342448009026a11f48f884ab0f92290469b8b80824f07ac09381e9176a301c1de822c83d3049c2268135176e11f416e8e851491049e0f5847d048204d40938af7108e2eb2093c489000e11f416e8221024e223c3bf8e8502d6185438e412785ba001c23e81e9077a222c742812717c50906244847d089a0904447886b19722eba120c44d08fa122425587d30e0a455c5d7872315f108b60118135148d088651f8a1b0efe27e20f5c1d1001107a6170847d257d016e505829d00b5076e22681db22ae2eda0edc009026a11f48ab81db1a6e28720edd157060d0756220844d02e628220e8c5a724b206fa0e3c3f923b906c60d8855083830f442df415f8942057a0dfc3e71031061e17588c282ff12140bf4027883a009a0bdc88f15c905e60e9800882e709b401340bd81ea02f2049c093038d015e24f805682bf045c300415386361f5c042815318de1434904415d8c5a1f5a0a9cc6f23b20fcc323414387ca0c6c49f41278c2a05aa07bc5170005037695592390f9503065aa91f1163d02c619e83b2815f0b7c0a88272808f126c272403388363cea005c4411d0900260239089016200cc00480dd0016121447780b704ca05fc07b8ba4801702bc0608bb70016040c59640c181460302081cb9d08162eca060c0af244a1d1439d8b2d242e2e72058c033175e11f401980090146037405880c10d262692058c0dd008e002401980b108fa028c04485f7172103760238033143902c60578a1d0146122c5968b9d0162485a060c97f07861c1a05bc3d3056102c6671873881130f4c0bc82b08067011c252813b05ba0024051926b0012011c01980b713d60f9c02380890162121412f40b7808e27ac023803304420b7423e80b111de02dc9438a2501823b8a058cca30e76485c517403385ba002402380af017200cc4f389df13ba0bf4931878702020f4c80389e3103e1214158817f13d900ce05c8033011211f402382ff0f121e3c39d878503ce485c0428a2f0fba324451b885b144902260238220806711f402380af18221e1c3c490070e76079c0428033077e1e04231815d162d00ce5038a0d103e223a005d1cb0065002602384a5027600242b1800a80130224005800908fa02c44778ba511e22eda058c0470012002c0448a1d11de2e94047c2a501ed022600585630016002404780dd01120c6c3b783810161022647782dd08fa050c0818e85024e054c0448ad082a702bc5a241278916049a081c8ef17b2040c5fd414391de2c3c57f81038882236a06ec0470012002c05b88ef250e32e451280c1888228da05bc3e7063636c40f480b1926a4762047c00b00120f9c902860b0b8e226c23683b523b22072005c00b175e002c55a808f018202c4245800b001211f417180dd07a6127c1db80b704960214091873b0f9620a425640dd8206001c30a80dc82070f4c0bd40dd88fa032c0818b89174e211c06e410382860742047c0c10162002c0658103011e2eba081c48b08fa12ac3e5873b015e22345498a8b0fae48fc018888304c602ac489408f8162122c23e84ab0f961cec0048485252a021404783d30ab626fc1e285aa811f032c058808f00162eda047c48b08fa12ac435808e816f0c6c3b788cf016d030606080b10016002441c82d3174a110407b8b9106360f940814143854a036206ec47d09162e9c5c4808f128503662208b9320d62d5a060c83901b1023e3e4900b241a1f2c39d847d05c61fc494a808f01810366004800b016211f424584ab0f961cec43680850f02001c1e9864d04960edc1da8dcb176e090413b40c181e6402c3588145129502c60238a1d0017002400580b101820b7423e917503ce021464880dc8183002400580c101b202c405781730d6e0b74057814307a6127c11683b7161a2d0c608878902aa02141254143815e2d442a383d3093e0edc0a984410286057a0b9c173030e477c0b98915030f2c345a1808917ed05ce2208b5107a605cc0bdc31b0ede0dfc448915523b105ce5e9808915f902c606c80c100160024058817302f624940c391df15a106c608d8c8e830f1f7455d417b82e611041e9849f076e2afc0a9c31b02a505ce16e848b02f605cc1f284f315a61dfc547417385ba122c492817282f70b74245844102e60c6c1f2837f19220cf404a817987ea47620b9c179151902c6004800b018211f460887890e76079c04287872016008c1de83bb05ba122c0588ead0efe001c0b9817b0fba2f120bdc615178d05ce756848b088631d40b98bd516da092c33441738efe2f5c1528b6e824f0b7409340dd800e2af422080dd159905ae0af8bf3089a2f0a0afc443030d050e1528b6a824f326c21287a081b3082c060800b001202c441c82d315a20f4c058844115c2049c55f831b19220dfc06c8aa88207040c64840b185ba11f4242848b07fe032c0588c1124c61e1c3c480fd01f2402c39d8769096204b40f3855d028604fc0ed40c18012011c0608a41008e0f4c4f5847d02ba127c1db874b04950576608878713f605cc52440c1808e290400480470182011c4f540c188fa30443c4873b03ce021441c8a49242a32441de8a2480170024060800a82a71dbc7ce83868017) (q (ReplayFast.packedGroup 6 0x2fa45ea82d905f21e2439d826d08fa054a048c06f00161cf2037c06f15f230340058005143a15840378af9003a2ecc23e92910f961cec25282e10246040c04291fd135501be23e800b000a00745d98443001626949428a1d25221f2c39d826d094a0b840918103010a054c24281fd0fb21ba411a839a80b71ba47554047915a0022018c8b5079a1304295402787a2170c78286651a2a1984070401388fa004a011c23d2069004e5ce927d0951002e00980310016011c011808708fa49f40138262808f00240098023001600c4037848b173a2e4441482b905562cb2013c2a511e9008e004809d001600c40098781000e1854037805b091611f41528023095a12ac06c8b89077a2e82011c7c9201623d4095400b8012002c11d80c0801700c40058023004e021c46d8047087605cc4458b44810f071c3c9404780260b742458b090efe2fb417e80470f0e2f74805826e804f004c004806f11b62f9421d888b02e62d42011c00b0062008c16e847d124a3a149318bbf251e04040138b348047002c004801300de00c416e847d17a2249c5f2400b8012004c037809d0062122c02d8c9105a6008c00583bd12462bfa005c2dd08fa2f440058bf480df027412485a7234a01ba027cbe502022d42018c135143a04d4004804f047600c40828087083a0242043c2dd05fa1e3c3c2808701f2004c9558126810f09b404341058012004c02dc49f013a0f4c242925902fe26fc2d080b7027a0edc2e7822508ca0b2c788403185ba04d4004804f0476092417e878f0f0a016c1df8031111d016e0278009049208ec09a810508fa0b7417e87890e76079c042878108c6016a082c2dd08fa47dc5244031806205cc01392ab020a25b2027c009009e030605c809d015b0f4c077404f826a287409a804f015a0302093c2ab140103065178087113e05ca056c487012305cc043ca2f1116282a037c3d3013a06fc2d38571036a1b42027c009013a478409a8c9110c607440278487146d016e13589f6809f289452083bd09b100c6043888e80270024018823b00260f6405c92928063013c5d9805b0182004c1ec848b009e0d2c23e800902f2032c16e82fd24c61e1c3c4878d20161cec3b284b1025a079c05180ad0156021401880ef0122091438a871700361c2c0a0813f10f201bc0d040c1809e2c6202dc04f0012004c09a8a1b00b609b40b98027090e32e4937809d1921016e0278013026a286c23e818905fe498c3c481010e7628b40f380850f01013e02d80c1091611f40278173004e110c1318cb9053a23d2027c01307b2030402d804f0012049c124824502d6062c592869d05da0aba0c5c16b0916004c16e82fd0f0e402c09680a3118e2d120b5c48b088632e45964127802611f409387fb164a477c591844911b2220a093c01307b211f400484431106028c94940c180b604d423e812713fa05cc94887d30e0a0302093c1350a9205cc505405b80b6102c0048127049209140b58b9d08160b84009847d11f61e745ee416b8286004a093c013081600243fd809d19222e72089c5c3093e051c338890f0c2215a40c9405b826a102c5178013026a016c8ef8a3680b711f409a929100b6287207cc1731405013e093801308fa05ac027888f01f205cc0898b2f16522c9443591df08922c8a089c2dd16aa122c3bf8b5081f311f494887d30e0a20540ed404f82d6062c0278013001202746488102809f0b84136848b08fa00240bc80cb24d61fec64d8d8900f60914027926301fa03e4157828102261cc438b8090831711f40c581d4810f04d450389fd010e28320c5c2e108fa23ea093c01300121294371818b03b605cc09341db88fa075636b8bb6831705ac00482490ff505ae23e816b026a282c422817282d7004c205813502d6477c517416b88fa05ac50f86d7143105ae170847d11f628da093c6170be1004e00480131fee05ac5ea812702d6062c5c888db088605cc59a418b88fa0b840c5840b000e18545df418b972223ec5e24127824e05ae00980091fee05ac5d9818b03d605ac4928c04831707ac0b5818b04da237409a81d5090e32e450d418b82d6062c09a8a1a831707ac0b5801308fa0b7409a8a3f14120ef47549263090e040451a87dd1459062609a8a0882d711340f5816b04da237442d87d30e0a030421588db0c79030609a80c082d707ac22684a5026a1ba40b588db089a20a448c416b889a05ac25783bd148105ae50e805b1415030640a8a1c80b71f4c3829156802700240b581350476016c0098b930ff6289a009c05b17aa07ac02d816b026a001c23e8a250dae004c5b6924523e22e2432692688027002409a8a25038a08ec00382e9116234dc80480c10f0e062c0c480130f322cd48ab882882d7016c003847d02d62e4c5eb82dd05fa498c3c78785252205cc5e38615113105ae02d81eb17a22e4424482dd0efe2bfa093c1351449016e02d813503d611f40938bb5180e291c16e83bd257d049e0f5805b026a113409383bd095e1f4c38282ff176d049e5d888db14850306244847d0fd9016e2448009024e082c0f5847d0196016c06083bd095a1f243e587d320161cec382816b254e34dc0ed8815200e002411d900b0fb634dc5d188c11062106c5cd82a7242e2caa0edd20d08fa2d8446881f482d711f409a927b14350306244800708fa2eb416e8ea70956) (ReplayFast.packedGroup 6 0x22604e91e107a6119442f80888127074437482d301a9022604e84150739010e00a809d032203f424c804103a2478445a80430dd20352021c015013a064407e86b923c20fdc8ca866310e1010600a80870156051a00ac09d07a60a9c0208015073a10042d483871b620aac2bd4015812602740c880ad07a6010404480b501720b948f08135063e0c74198802100860a7493b846707f60e7c42f801506764a6c17a404384fe0aac32283fb24ed010604e8191015a02e41e982a703a2010c0e4804105560a740f48581031a3cea0e4c093013a02b405a80b923c20cc401081c9040649847ed41c9826a204c92c826502fe0bd400a4043812602740c880ad07a602d41cd8467008610aa0c8c1c901c606420e4c09d07a6072410381f10ab6038c9204207839208ec1248245013a450c1e980e3076e490424f914d0dca1a9421441c9847606741728249013a0f4c29d83b50876081c16482c30392175c155827f0dd21b4a21dc093033a0f4c04e83b50ab6119c1ce9259116e010419e842ba4ee00821dac23b048a450c0ce85910b5207c40f28227076a0aac89343b5833a0b94124824503d2014c2748cc5055642da0c8c23b0492091404e83d30766208c1da849f1a5626fc37290c50dee07c40c8842989d207a220ac8131221102e481826e880302742d383e707390fbe1b387c70ee60c1a002c00510850676002819c87db00142a942d1800a0b42142c0050509075e00281d687cb00142de40df800a037a1ecc0050e6905c6002817080c3001403043cb800a358a1e4c0051af1086e002821a878f00143e843c3800a25421dfc005132d0ef600289868773001458943af800a0f1a1c0c00517fd0df60028c00866f00144d04307800a113a182c00508a10bae002845485bf001422b42cb800a2baa15cc00516390ace0028b68856300145ae42a9800a2df214dc00516fd0a3e0028bb8850f00144da4283800a2dc213dc005172d09de0028b0284e700145ef426f800a2f82136c00517dd09ae0028bf084c7001451d425f800a2eaa12ec0051715096e0028ba88497001454d4241800a263a11ac005164d08b60028b48844300145a64215800a2b52102c00514a507d60028a4c83e7001452d41eb800a29820f4c0051501077e0028a8283b7001453a41d5800a25da0e0c00514fd06fe00289c4836b001458541a3800a2bd20d0c0051621064e0028a3c831700145e64189800a300a0bec005139105e60028bca82e700144d6416b800a2cc20aec00515f5054e32485e882a319d42e84147800a04e45d541138d721aec01240fd800a2eac055c005015604e409a8b4b17e228f4152854716fd02ae0028179000a05ac055813901fa04d4002810902ba00140848147000a042408986b703a60b9c51e8005033a0b6c0e988150f0e1e2480587691932028c1508a811d12054478f8cdd0dd20a3c1f381bb222603ba089c11302a5057651e828d16fd054e0028147920e2f82089c005147a2c4c24782db03a6205493287890146055424f83d30ac602143be4109800a2d2a07ec139026a001460180050caa054a055c00502f200140b58005022617640ae8173019604e40ce895115ae300c3748135147a02ac7fb8b12815720543c3900b1932123c16c8c9b021202ac7c78ed51c72111407e801b10e9044e089800502d5044e002815d02e604e45ff8ad71806044c09a8a3c8227001416c828d16fe0f7c00282ed033a1a442e18113028e19445e68611088a15143c8417382ba05cc0028179827230020b9c005253205ae09c8bf082bb001409c8b4a82a71e8451e413d8f8a282a096cf8b1eca0da471a41278bd6424a081c103024e39841b68e52824f0dcc1b78fd2820b001456b41039cb63f8c1b88fcc81f31aa410280f911fa0d947d840f986e2435206eca770c6a295a06cc005138d0356002890a817700143d14091892a11da039c6e90015013e00283ae808f001406a4039869601ca009c48f0b2d002e00280611341002631580ba800b002c0f98013000a03642508117020a0022009c04701b2013c01c80dd1611001600280f901b2013c0658091003a00e408183372532077c0098aec8207013c57c40f9809e002c4c540478016011a060c3990ede0c9c07c404f809e032c00488ad01b20014244803902060b643bf915725320cdc3c4878f0e761e142ab92ab024e0f442d380c1054a2ddc6508b6c824f036401c8be517a211f40ae41038196002445680d90942001401c8117024e0f442d380dd02062e72093c47d102e2eba082c3d10b4e040e0e0876f034645e407cc00702bd013e002800b001222b406c84a1091200e408b80f905b21dfc4e683d1009e169c0d182150382099448b40f980162692027c00b001222b406e89ba800b036401c80050012002c4568487009e0b6407c810305f21e243c7873b0f0a155c5ec847d24ae1c643eb4103800a274a07cc2d904da001417c806f8f121cec0be404f800a2eda009c2a5162900160028c0d01b10016005872501b201bc79880d9000a01bc136801324c604bc027401380160024456848700de11f409780130786222c4dd401385b23aa2002c0d9001201bc00588ad090e00145d789a5078604bc0094027860a1b6464e802681b3002c8444091800a0022037c0090016001400e806f0122273c060c2d905f21e3c3c292ab0aae))))) (q (q (q (ReplayFast.packedGroup 6 0x57612f829b026a064c0ae818902bf4914155837c82bb0ee414d814d054e07a20a6c2dd05f21e1c3b68015020a2134415412d81b20a6c1c08109025a05341be8093826a096412f8193248a09d40c4809304dd05562348135031249140c9414d84d612cc12f810905360ee400a81050386472c0c4412d84be036420e80aa822b0b6404681548207092415e82650662391a06ec0dd1511040626a8308813b458c78a40999f2217747c9409192623774894408389060242040c005003901e6294916a80d712ec84040418d620622002c1370009002e20283ee800b0204041881100d6010400281350016303416e809902f60904116822105720f6432b80792326021422c8d88813301040c4808310220014606809d0132068416587e304ed026616e82fb01321e2491c828281330b7417d87870f12045439d8098813b204402080050016127488a8ecf0686386420b40839dba0b1c408800500d6127408b81b30201020612f806b0082002c0028135181a127404183bd02f60f648ab80810f1248e413b4099a42e09ca041c06b0082001409a800b093a03641ec808100f202146c4847f04dd01e616e82fb0f12027403c4081a22a3b3c20b90d3074e0eb4371915e80f30f441ce85a7020901ae09a8047066e0a746068041000a04d41df83e500f2028c0354079826a0014020817d037e303404c83bc808304d460684ff0cce1d7c1cd80a30ca201ac002813501b202ec606875f0cde19d427f86671cee001404181030082002c407814d05ce057404084d300f2105c168818b025a05a407c415d82060bcc24e804109fe199c35b800b022e166c75280f903150536104824702c5040e04181b7093a01043af839b09fe199c35b800b000a04d408b814d020649d20a6cecf040e05e40b582b30fc60a3a081c0d908ce11e4940818b074e16ec6c480d32421020e27f8667000a0aba020c13501b21d7c0ff865b00c1002e0028135181a002c27f86670ebe04dc0518651073601ac06c804103fe02ea035c047054e0ef41df81d705ba2412020c041064e04d4002800b09fe199c09b839b181a036415780410ebe39dc33a866f05a2192405d880f031601ac10481fd020a11e4381406b8a12059430681028083002c24e82f3026e13fc002814d1b023a94020901d03460caa020c4ff0d6e057a005c137000a04d4606849d00d6002c020881101060cdc1de81bf077e0f940be809985ba0bdc3c390071ba61afc44089cc810712746068135000a01ac0058041007e011c19386e305a219247658e6d019a3a62005d1dd23be0c8c1fb800b053a020c0b783d88107057419b400b867210dc335853324060f5c1ec86e7001627341de81bf077e05f44398814808312746068135000a010404183ad074e01ac1948098820308d4158827b0fc6096a04cc49d181a04d40028083068601ac01f8113013221c4873839f07ee217c070825307b21b9c1f28fa08133001409a8c0d093a045c21684c50dc602643078613036e460204cc3d922820ef44e6817d0b5e0912041c4370cd614e4840816107760f641de81bf139a0efc0be84f502e501060358005093a0a7402092811d9e0fdc194864b0dc60b447e4818a80830a8414e806b007e00141a183a723020c9c04183f70652026432580e10081020e24e84350ce60a841d68343053a01ac1948c0d026a001401288bf0dc6093406a406b800a01ac0a583f9038e4a041a181870aaa460c080406b800a12744088edd05820adc16182c7226605dc03583450042020c30a901d0656204c1c5827f034714241688103031501ae767806b086d05de19c91df240241e433541018aaa3d14035c583065500160028137093a445415582ad00d607ac102887b03b501ae00281370b82127488a82ad181a1c4415582a5026a0404035815d848221ec143406b854a001409b8c0d026a0aac1568711093a44542e0810102ba05dc035817b10f609da0bbc28510f60a3a0aec2b910f60a0a035c06b000a439c1fb847310e20ab4606871105561f0409a849d022e05dc85a8dff1c3a388c1268255041217642b38e1f062e3ff470b860d0c5104060d18337046a0ac412e827b02ee01ac0808dfe800b0ab4606871105560a9442481350ca21a84351813703aa00140f9923b02ba068c158825d02ee410a0aed23b055a1c4415582a503be057407c874709d107ce6068135054a0ab41558651026e0ed40ea41dfa476001c20a40058ca207ac0fa81f3000a08140ef82dd22ae083c3c34415882a0ae443d8615050510560bb840120860a120eac33704820ef41df81d508030b6417c8779109d0ed635083d100c10e6e1cd8135066d0e6e42480bb078e203a1abc57b1b621602198c2bd06ae3962167c0031e96429470d42bd849209941b683551c9109961b8836f126509263678ce106e60d747dd414985da0522122cff91fe617847ef423b82720052103c207255238b2103c56506d20d747ad41f187aa10c20e8c3cf092a0cbc44883b683930f3c24191911019064600b9023065d063626890ae827b04f4522415781e2055c05bc2cf057a00042c88201246902b608c847108ea046c010805d0865027616e808d02aa0422049c17f016e158a044c2dd1a22064a033c19310120a6a021cc5b00ce2152020c2d102e21ba47fa4015808200540c880fd0932010c04487c10125) (ReplayFast.packedGroup 6 0x3c4c06f87950f361e7c84887bd0e263c8c01c922b1e3a065c2998187042e421478d8403046f06f41264217865a0c3c1c18f1321220dfc02685f51e32149c12081bd88463b6a0c3c5710d3e018206fc32d061e0e0c7898c471e36061c343869b01be3c720c3c32d061e0e0c7898c471e360dfc0c381970242141c789857b2222137478e84211e461e9c0cec7bd049a0ffc32241879e26311c78d802f009a00e438490911e463c7478f82370442149c20e90f2806b162401a417187a60362090c6071e3d03fe0d7810281f70c8467440eda2fe215a071c19d026a064c076847f0476041417180cb028e0bec071878907721cec121823f0242079c0f480fb01fe05c41c082fb0f161bfc3c3900b078631d413581bd0312061c90641bd87020bc424d817d06fa1ba48d3890881c708ec082819d028e30443c3900b01c609ac63a8171853a0a6a071c147047604140ce83d318221e1c3b681bd0416038c67485ad042e0a7415383ca81db03b4153819c81db09bc13380ed033a0a740a1c5d9001103b60ce823b0dd207a414e80ed028616040b88fd71cca07fc0eb8fb51f8a310c20d84e884cf0aac0ce426583663f2a12ec5090de500d629c803481bb18ac94e80dc84b70ce4181425586961562127c34b075d09361a5830684930d2c175424786960c4a122c34b05bd09061a58334846f0d2c199422186964462108c34b097d041e1b48106841f0dac083420986ce041a034c069020d081e2258106840b0f0408341ff86ca041a0fcc36f020d07d6222810683e710f408341eb86be041a0efc35d020d076e1ad810683af0d6408341d586aa041a0e7c353020d07361a78106838f0d3408341c386e6041a0dfc371020d06ee1b681068367153408340c1890a0302018c49f0061068e0be884a80f309a491e405180a201e20cfc1471349064602880790eba0d0410985290b0e16e20c5c11303f1061e433855d251506061b0810682fb15cc002813b2392005415683b90556097c86f8105021206f415282ab05f21e1c3e1819d07960a6c6828e0282f7093c11d825482f3018406c417789320ec41a285cd039e03220bac6630f4905ce208842308423bc20b7c5330bf505ae7748411084a3dd20b2c3fb030102664138165013105a67158e2f0bbe38ca0b2c8270bbe17847cb41639d7a38bc0688f7a82ab0d5c07cc0f9070e041a0a9c6f306c615e20a8c01501b105362d180e102264262098c6ef01c1040e1c28103020d04a61e784950baa1fdc13e83b7018a29e2083cb91031604e40838bd9031604dc35b8a250262007430a8131003a04a416e82fd0f121cec0c5849713622efc24183cf100a303c23f8abf03ce02144df885903de0c8467484e1086904c616e8131002626c2098caff025305344d8818b02aa04c40a882db025105466068a2482632afc0a9818b02aa04c40658151003a20543c3900b083232620a8c18b02c6001c24b8151038a120c2ea87f7183219bc22f840c82c720543c4873b121a237a0aac10717b104c6083818b026204e44d9413193623fdc55f410782aa2f440b18aff0b8e062c1ed814d02622f54083902905fa1e1c8038f01003a402c6068a250e8248920b1c14d02622f544d8810720520bf43c390071e0200748058d27000a2892098c18b092a05545e886410315041e0b28b3502d228940838bd5248a04c2083c15517a2058c0b48a2509220b742cb8aff02ca2cd40a6818b053e2db4835801d0c76041a0b4c11702aa2f44003818b0906169c16e82f90f0e1e24803873b0e36020c042809f03ce116423f86c3177e16b41fa891682cb05940a9c153144905960aa8bd102c60b64248859715fe071411e816516da0ba48d888d482cb05340c5854705fe21ec00e87870d122efa0b1c14d136105761e781c9073e064460c40819e0202020aac8150f0e401c0aa814d144a303457f904f0101055616e85d30315054e09b818a829b04e40c54131853a2db2063c32b05463052057c4672549018e31c80631195024e6fb84251be1022605e819e80db02fc0a740678ede0f3418d8db10b2200042354041818e13fa013c67304ce44540a9402385c20b7411a400980ce032c1c080090046013c0844023855a097c1be829b0fc609bc0118193022e009c94c869704d5009e1be87e304de009c24281fd0311009e1f18dc680470ab41be829b0fc609bc146890104d60f2430a400980ce0e040f48093004e0a6c00480470212097c044826b10f6102a004c0470212096448e82ef0312010412f82d905ee1e1c3c4887b200e1dd4148877104de06ec036826b0cba1b1414585ad02ea008c11b81050262002405740278702019c04981e907720a6c02381090196097c16c887b05ee10041378787201605340c98d27004e06220a6c651243209ac32e883d031104b6085826a8127019c02382ae80cf0e0414d80d904be04b40aa86e302ba07a40498015020a058c137813500ce053413581cd0771058e12f829b06fa058c12f8c110f161bfc3c4873b08fe0b7424d814d02420ee412185cb0b8a05441f386510cde44e4070925e81270a6c0aa837d012603620aec29b02aa0df406c82a701270424049838082ab0ab41c0812d0db2036447283b903120a6c12f82dd026a0be40c98787092208448e8412d81b20e04096815d04be0a6c259837d02aa058e135813500cd)) (q (ReplayFast.packedGroup 6 0x1262978059027e13f40ac85870e9a406403b865322cd010e01a81f50d0e000c15d80431c2a38a471880590a5e0734713838b1be60c340ac40438d0e14cc0ef81071eb641d48714035806a38ac0ef8f6a806b07540fc8e28805f38e40fc8f84805739bc07780d8805300a40fc81df1ed609847bb40299c520754014400b8d0e002c8c0802b03f2041c7ae82611ed100ae7138181005338ac1308e38801714d43438003032e06bc0058e150052389c0c0803b0a0638ac1d38dfb005615e428285071c6238d401783a51c6500be09f852900a2161c3ad87630c5e463a015c6071c7100a66148c270d0e450428485d900560e5c01f83951c620cac0178dfb005238cc12e8e3880571a1c0158e2b228207d46f98035075a38cc3a88e310bfa38e201acdf30a1237ec73780ef00f603644e18c6b1c6609742f58351018d00ae8a0838b074e1f9c2ff8df31bf638cc718815920360142005c1af032e1a1c0fc8107001600ac79e8f410c0e4502015c197035e002c08381f9000604fc0158f5d0a6a181c0f68f650d163d9c34385790a0a3d8426a83a7035e081c01a8eb7032e1a1c15382a1217e3d8c118852900a2084c2c387630c5e2b8a01ac5350c0e15e426a81ed05421a0446686e88057001c00185350d0e4504284825d0bb2181c2fe8f7f1a663df42c384fd005600fc1ca832b005e3ae4028875b0ef61652017d1b3061500ae0018f7d09fa3dfc2c385290d0e04fc74080f702b207ec3a682810fea1bb430c86530b66468c7c1400b820e07e434380031ed23e147a3914107160e9c3f385ff1d1e002c76040298b0e014429482130529002e014870b0e121d3c80c815900a23e5a001cf131c1600cc343800b038607e40ef81071e2a000c7878f0d0a6a0484871400b8016382c0248eda8017382c0058f150056085c786402b861e00d4019802b1e3e002c78a80550d0e382c026802f1e1e00741bc887101d20e62017c00b1e2a382c0268f0f06ee3c340178f1300660154065922b0e1e1ef40c38ecc806b00cc789802b1e3a002c78a80551c1600d41ff824d0f721efc84887131e463c3c1bb8f0d005e48ac41b80cb003900d60058f151e2600cc0158f1d0d163c6c28381bd1e1e0ddc7868edb1e2600cc78e868b1e363c7c02a868719ba3b340c384b9096a1eec405913f0c4210e2015ce0b038200ac0058f15006601547058f1306ee3c3401787eb00723c6c38787bd046d00ae0cb8e0b0382002c78a803300aa382c78983771e1a00ac78d8c4708061e6c3de824c8057002c78a837700661a1c01585110a0e14cc3bb848123e6157a015c00b1e2a141c70583771e1a00bc01980550d0e3c4c82483ff049a1efc389922b0196013c464400b80663c4c2a2868d1e3a00d40d48f13006600d402a802b06ea3c340058ecc80573c4c019868f1e361a3478e861f0a8a01543438e0b01f2144c766802b0072067438740358382382a019ce0b1db6012478981bd1e1e3b3401580f30066070c0fc81071e2a000c786838b074e142473a8eaf00f6033401a871f032e06bc41681411e0500d67058f130066070c78a81071e1a07e4001838b1cea06f478783a71d5e03347668edb1e3a42ec01a8197035e010c1448f02806b382c789803303863c540fc800304c23c7a019cecd1c1600ac0de8f0f1e2600cc1bb80ff1e1900ce7058ecd005606f47878edb00923c4c78a821b1e1a0dd40018033217606a401c870f21fe1ef43f282450422101c2f0809d1e3600d478b40339c163b3401581bd1e1e3b6c0248f1304921ee43df80750e26215401980388353065c0d440338502065c01940ff880a03fa110c7550e1a1ec4127421786ee07060268f0e837b01347054187880a093207fc2450ee6091a02ac68700aa42ec76d40559e2607d402a8e0b083a03fa02acf1303ea3c543468f1d00aa10747898e0b1e2a013476d8f0f0a7e061c3478f1f087e3c6c204917305020a7478190d121f21d6478641879c160134787841d1e2a3c4c0e1818703720a84399867f07aa175441a8003013a30120c3ce0b009a3c3c78a81870353432479d41879e263b6c20f804d1e1e070c0d482971e0613b40c38f0d06ea000a0d4ca5d021604dc4ec418785020a7409b90f914c629544ec876105b243fc3aa80d1202101567898edb08463c3c29f8f15083a061c3478f1f1e3643bc20491731e320a0414e8f030a3a06a402a8f3b1e2e459c27885db20321f7c12a41879e263b6c2118f0f030e0a5c39982a9181a042c131418783723cec0e040ff9db601240268f0f06ee3c340178379000614d47898ecd080a03fc0c38f1b188e1e7c389922b01a23c7c75780eb075a3c5c78c85dd09f5061e878829d119103fe789819705421fac8788f1a809b3c4c0ef8f13037a013206fc0af0cbd013678f804d01be3c340c380ff1e363c4c10b84071d99085e789824d0f72424411040ff8d420cb4789851320920ffc12687b92122090429085270a5e3c5478c8f0306f603fc15a4187809a0cb47898f1d08423c8c3d58713042e032c915802b1d99037e1968f13061e0dfc06f83eb030e3c742108217886e00720c3c32d061e0e0c1bf80df07d200bc0268f13030e065c3f580391e361c3c3de8217046f09341ff8510842f06f47894187865a0c3c1c18f1322223c6c2018c470f361ef411b40df865a0c3c1c1802f009a) (q (ReplayFast.packedGroup 6 0x16a007c02300fa0034007811d0202001408180f9053a10b401f80bb0c6633a406486e1097204c411e917a82630ba423a800705ce08a414c82c9045e180c1cf40bb87ee03e4611803f1026040c1d681310bf217b47378203071e260c3ab80ba826303e41fb86e10652089203ec023026202bc03e8e95068a19b48408077020501f614e807c82832084088c1c3037638aa06ece2f1ef607e47c3407d854a04c401180af023a01f408a8d6d024101f608e813108ce11cc1fc8021004602bc23a8859012e01f403f811118320504080802305ce0a8414980dd1e7617e412b414185ce2164042864905420a4c0cd8a6505fe1e24099c73b03ce11fc53b41318e5a04cc0988135823604640104133900a008a098c0230972001c8ca41218c12016a08ed21d00460fc4469829d253a434487b41018272008e15283a102020a7401180cd01a904061528100822b0a842c041018dd20404371410783f207540c08e3a81d316040059032806b00d40748d99038630ca074c1f9037630ea01ac0e9186d008e06c8023006a0f62040c4e700161602027c29d01a9010601a818904be20543c39007026a0a94040837c80471764004804f01b209bc23f8023046a1c0c020824a8047013c01192170e761e2417e825e8203176407fc035001101de03b800b0de503de0b9816a80c70b6412f405580aa3eac71e81df1f45015602a8107039e3ee202ace45039a393a005c1b701ee14242b7800b00aa3de2005c56b0ada002c374806280170f7428581b70a1215ac2b7856d00b6002c7168f5f039e3db407f80d907b2200409d40ff89763e3a07bc5050a120eec2b580f721b60e0207bc56f040a0eec284850501ee03640cf839d04760e64042810508f21b7207bc3bb0a12141486d40e99b2a06fc6d440e3897603e2066c13901c5031e0f3847f1611030676f8e0903323b9205dcfd91fde06ec7f440a181423ecc7e881ff1cbd02860508faf03f2390a050c181020e395a04eceef1dd606ec77640778be6160202dc0551ebe3de40ff8e2c805f00bc7c740418082016c09a804e80b70b7401a8109026a036440883ed07a2169c06082f9205609ba020c151006a064c16e82fd0f0e34bc0c4900b1a4e0ee201ac05b006a068c14e80aa806b0a9402d80d9009e027446b801d008202841768077079a1dbc64880bb006a346203bc49f05da031c1c0820503660bfc3c6878b0e021bfc2f38d7100ed031e24f82ed0266170c0b0859f23ad028616e822d0342004c17b82630f12045c08a8215006212140fe80ba813b013c02d810900e721ec137405b854a016c03983c71f6d0106020813a80b7016c14e904701f9016e14e805b01f901ee16e81931a1209aa03bc1b303ea1a5202dc17d00b501d609a80d88057040c25d802b00ea077c0f58fe680eb39347e281c31f8501660518d50809b0adc27c40398ff200e2024c219084e10942108ef4808702fc041816504f900ee1a1814c806b0e5c2fe80f88057397c73281db1c9900a60e581c50141002e00580290a6a00ac01a83a7007620741d183a5046201246fd8e331c2a38141098043009a06840da86a300a3109471b404d9852309c1ed848107ba11dc00e83f3084a38dc35186810542059a021cdfb1c6638541098231008607cc60c81b48093041c02483a50a6a20741d382610d56181c0f681970af245047b284ef1d6e3d8c7b08f3d1dce161c109819103061af40808f668093041c02c86a30092018c1ef8895003901261d283a7183100ee0148035074e00ac29a800b00060d1424c83a50076041c024804d00a20f4460c806380c205c202cc3d100b101461d382310a6a1aac30381ed2282233475b8f631e7a084c0d04049805a0e941d38535027e012413086ab0c0e07b40cb81af0af245047b282311e7a13bc75b8f631ec214a410980510b0e2c1c3ad874f10ba18c40ad4049874a0e9c0244059a2823da2024cc191ed20e2c2cc8170807700ec713850907a201242bc404d835e130c88a403b883a00ec70040439c66010c6fd403b807638c2021c2311c2a084c0248b068077101401d84fd060a1eec8228318806b00ac014800300aa00d40fc8e31008600bc61385090a6a1aac2bf825d032e38cc3a88df3007e1abc195404380aa14240218028806b01542848029006a010e1858043005e1aac0a985630dc5010e60c88050d56097201ac003005600a400580350a2e080c01786ab15bd00d669980550a12087401f82be805700a429a800b0b221414000821d006a010c2bc85fd0bd600ac0268055093204c202ac05503f2060471340559c56041c7ae404d80c609b2015c5350a0a15e42f585fd083a07cc1858063248245540158273072e104a021c029006a1aac01740358a0a14d42ff811d072100a601a802903be073471383890052077c01a81cd1c4e0e2c00580031c62080c02180498d5638e2021c1df039a389c1c58df303b214243f38e330a4e010c81985790b0238dc29b8197084238540ac8059061900a601a80291c51010e1ed82148053041c7ad800b0712041c7ad838b040613347bb86ab09760852005c003027e1a1c0058029032e06bc01a80430092077c0838f751e7e3d6c296838b0fce39fc7b983891ee2133427e81590b0e07ec3a686530dd9012601a82070d0e38547148e37034e389c1c587e71be638cc02483891c61) (ReplayFast.packedGroup 6 0x4dc05081050216287408e8bb70caa399c05180a9240a2be209dcbb3026f028409d854b05ba04fc17e81370f0d04ee16e813f014204140098d51014604ea09fc10b0142292416e91a9148904ee08e9205163504de803900b181604741d540a18142049e08a801c820b0454065814d13a6067c16e91a90292273a07dcc3f188503be0868130814304b407d80a10196001c48680ef020a00fc04b8d6d114a00ac090c34500410416082800501961c6a077c0a101f604140bb890d0196042c002800f0e36204c0968137029a041408a918b007e005c6b69205076e06542fc853d1e7603740a080ee8143041407d80a101b2041407d8165024203e2083c9bb10f6264207dc12d0cfa1cac09b40ef92f225ac4b88973248a25f203ec07d1c69024e0498df481db033407740eb819604041cc40e9825e020c01f832b09aa134418a83fc81cf039c7ea81c31ca9039e0dd81f91cc502e629a810102621aac07591810275022608c83f52335011e0238088812314c400540478122077c02340919c52076c71740899f0e38b40f58f6c80ab01540838055011238fc0e38e46811301540eb81ff1f49016e01280e7041900ee37086cb011100ce065811b08ed009e4b789d3033e0b7417d81430f0d00160028027024e48ec013c005004e03e401a8103025a0e4c01d4027800a04b42fe8136800b04b406580fd004e001435580e8800b04540138007025a032c07e810b01f200d41cb84c5034a0fdc002803310be002437040338686040a002c0f90a1e040c0968115000a009c0038035098a0fdc11389cd055a02e428c8256804f48ec0c1812d019603f42c886ab0a0a1fcc0db811305420a9c0008339250210dc33586c903de088c2c58088800b2434019812d019603f4370805b0d6e0014153802701f2040c91d850f044e204c01a842f0c8a05f2013c5050fe50016019812d019603f4370805b021604542c880050542009c28281b70002024436481ef04460b9c2c5838c812310dc29a83390015016e09689d6804f03e42878103025a032c07e86e1044e48ec7ed803519aa03ea002c12d055e001418180270c6644dc113831d01f100ce09680cb01fa042c08a8687028e0aac15681750d421a9c355851b01f2143c1cb8747044e04e43e0833910be0094048825701da161401981810172037402d820b027e140430d8f9b0b6d060e19f9202806f3de476880371dd506067458f8101a638d2074c00b01d20c420bec743239905e6066825680b73dfc7c981bb1f11002602d800881bf037c00440ed81da0022021c043001104a6094800882bb05740044177908200220b9d0a90011020e041800882e30724004416b83e200220b3c1d10011059631c800882c32144004415f90b200220adc4eb0011056613e800882ab0cbc00441518c8200220a6c7fd0011052631b8008828f19ec004414388de002209dd0db001104e660c8008826f30540044131900a0022097c80d001104b62498008823b1254004411582720022086c6df0011042e09b800882130f74004410587b60022080c3cf001103fe36d800881fb12f400440e38976002206cc4b90011035625a80088197120c00440c981923d7c1078e2c8193070c1048e268177065c03a40b981ba05a40df81c31ef102be004849509060c940f040ab87f60892048c009079e024472a8e6303763972048c009079e02447ea81f91fc9024600483cf038606fc7e74087891e0b7424682fb19361e24085873b16f22aac607899a80f70f540044071900608ba031c00901c61ab2030c51f001101068328008805f0714770902c805700ac004402387c2002200ac49f02910026004837d0156010406c86e9002a0e040668f950a9e06cc0f488a900450026004804101b20aac07e400982fa002200ac0150a6e02ac030802f0016018c0c2912f053a02ac02080d90dd203340ee80d480171604005857880c700540d780ab005e010406c86e9002a018429b80cd228615ec77985091c723ddc7b48071052e3e8200ac015005f0a9403040158082036400a80610156010406c86e900c6065c0668e3907a63e14110802e80c7010406c80cd03d20a74048406180c202bc055804101b21ba403180870b010186030807a815f00240be80af00c301840c9812d053502be004817d00f7018402080d900f6051a055c0ab0bb203fc0c440ab8d7a002203ac0f918863cea039c1b90e66040a031c04101b20b4c011c04101b2033415380d48013018402080d9028e064c0c4849100ea0424031802300120a6c12c810d04d600540828c110f061e1c1dc900701722282011c04101b201d40a3804102120364055802323be01ca03ac29d008203640a3818900c2064c0af829a80c3010403a404783863dba020c0410286011a020c04120d9011e12f80470212018406586e90dca0b7417b87890e76485c09d812f04dd026e07c850502a901f675f80d11f01016e406892b079e419442c84c7013604a486380fb105d013e007804f00b61674370406b854a1b8202dc25b001d013e007805b02720a9406691df009d016e007817900b602bc8ee405b801e0f540bc400f80460f3c002c2a50046201401184b9000e001400780352329003e0118005000e12e403e800d020204543048157232900160118101000a0fdc0078077022a18242fe806b19d205dc1a180250a12)))) (q (q (ReplayFast.packedGroup 6 0x1be08e81150202014c45a81290115016608a8027033e477c4e1807102160b740378059014204746488101076e0ecc1e28225067a1bf452588b480e30c6c2868416804f042c013406f822a25ba036c0ff0261009e08a8026809f0454027801d00f6003c4e789bb01420454129843f1ef20884716406b823a0b3443e4061819621ba02fc0a10135016e065893a80af040402b4011863e0042014c1190051015603d81f6803310b400c404f8142013a029c0cb1255014608089be809b04041cf404381422a1a01cc115031d00be02a811500a6016c0ac8101023a0ecc098802f003a17cc18f80390086046403080bf0f2d010e08a805300b604040ac81310be600e4298802f009a0c7c18e801d023a0ecc065808300860144085907d07fa188431390c50d9601ac02f812f02e2078c07b405f8146131c02f82d505ae0b9409e8d51111101ae72d8e6b0842392a02fc1e501ed00e608a81590a6204040178131009a0c7c18e801d0196056c34f857700be04bc01c8061835a30ba02fc159020204741d985910dee0114021405b82b204040988103000e01da029c159020204c421b81030d8e17cc34f86e080a30564080813102061a7c87d4003822a25ea000c115020603e4029801d05560a94156800701420cec19e80030262003c2f7831f063a042c35086a713aa000412b817b00b60142001c0ff02c205ec0018f9480a7001c19c851b01bd001e029800700ab040408140078202015402980f9006a0284156811d00c2032c00385a5075a004402f885300d5001e08e80cb073e26fc0ad85a502ce001c0f0805e80c30474050803501f2032c2d2800700be0224192806100ba0784035c17b0059018608e9023007a0eda02fc01108e63f6c074401180220034193927880ab0ab409880e300a900f601f803c80ab04b4065805301f204c4003810d0d420a941559115000a003c1cf88a514ca00fc0008179012e0482029c6ab026100de06580608053032c055892a801f065c08e8101006e014c02a8029001a017419e813900be018c08a800f0059018e2878226801f014c098803700520d1c026805d02720cf41a28197023a0154007810101960e7c95d8cf101d202bc884405f8202047426a832b009700d445a4029832e047401b8053019600a419d831d063e028402580cd02f6095c02884e31496062c310805b9b5a01b2028c02510be1732025c053032e047401b805500520c7419d8131009a0404025808300a20fec012800f01423cec05d874710be243c15586e080a3040408e803700a6065c02a8029001e0c7c0108051012e01d2028c11d0202012c0298037032e0154014833b009a020c18d8339063e008485e800f00b6007405d88b3029e028c02f80630fd2034c71680511c09018e7bc810f1f05017e4b7848f24ca067a02dc0b301d901568c081510d4900b601680dc8053001c0cb803700a6040406580a1022a1a9401a808314f201541cf89bf000a0d24811801d09ba04e4417832710a6461c02d802901cd016e0168f8680ab04740298197006e02843528007001e00fc02a8f3b01f6204c04b808900410156029803f006e001c080819701421a9401a808314f2045400792bb04ae03941678097037600840608c610039014e08080f9032e02e401bc03702b2055409881010196065c01c839f137e0104081913709be14c40ad831f0226010c37b4039820200bc0808103022a0554080918b007e032c08580a102b20474284853102de425c2be811308d6056c0418043218a41f41d483fc806f055409881010196065c08d811900a616441cf80eb007e008405f80b5014202b40bd8103003a14240b780f6801f040408e80cb032e00dc02f80390096003c07e404b823203c404a8156801f065c01b85430096003c026c113063a001a007c04b032e00e401b91430836150c041800f063a0c7c026805b07f608ca026c197006e450c02f84c30fee01ac20d400f832e00dc8a1841b001e03ba025c197006e040405c80f8807300dc8a1805f020204741808f29043e33a201bc1550e420562017c37f00a900b60888e2d037e3de2001c04d005e1a1c2a282ab054a106c3a380031e7613dc01b8f8f1c723d1c0e1802d0a46012c01c9062809b1514064807b01f100de35386a1005e0a9420d82ab0a8a038c031874700063cec01b811118de0c7c0008a64806f3d0c7c68f8b1da63bb4144827114a100be2a28939008d00a6212809c800303e43a381030836028400080050132040c1d6800101f200a491d832a805303fc06c8001000a0e7c07c8747022a0214081841b0142432c02680290402221417d87891e7604ca000c0d901aa042c07f80f90e8e040c20d8115014200041d6802f006e432c4df80b7005201c4163831d01d100de050841b075a00bc29d85ad022a00743a3832b02260e7c05b919b017a0cf401b802507f6053c0438f3b13b500de2d68115003a17342c682f505aa0b5c17d848d00dd00be2878397112240dc026802e800303e43a38103083604140008115020d00062c8800101f2143c11c83970e8e040c20d80a103023cec0018a870c9e05a40698036820b028404cc0991e762a1a00cca79003242f2077c81d02aa08ac0ac40c181ca03042128e631ea6066479b400b8a6a002a05ac109016a05ca070c0cb0356056202dc0e100b50286077814d0276) (ReplayFast.packedGroup 5 0x116422e812b028a006c3a6840f112d00fe17d878d0e0204042c880050bca049c2d68d51014604e201ec0a1000e006417d87890f1a1c04393873b0f0e000401e803f15bd00f6805809b0202048c08f802f0072116422e80a3007a01a4095814502aa04e4079800b0b5a022401685e7009e1d840e182511e9102960988001004102860008a4481231adc010400182621aac0808000801702840054033823a00ca03ec0a10121000e03e8002813b04540ae409b840a000a04cc163000501a6034800280cf04740334097822a05c204ac0a10319004e0098002811f04740d8408d9042000a045c115075102260538002810f02842634081823a22d203fc115014248b203cc597000501d605090c6802f045400b4073822a41f2036c11d19a901ae08a8cd280cb045408e868280b33194001404f822a028474d404b81424502024c11d0c41010e0528002807f0234001403d8152000a01dc0cf000500e606d8002805f035c001402b814216aa013c0d100050096050811504a5008605086e0803f028480a401980320ab40078042803b0284520401981423012003ca1d176601b45db801902d6001a00cc11500da023c00e401180f6009442f831d00c9000e08a8027001e0404098804b00120064075812f063a0c7c001890f012e007c0148021067a05540ac802f017e1b1c11083a9002100a603c8029004a0cec0ac401f823a045c00f802901c232ca00fc11d020222cc0a580b08007045408e80a1004e00640808cd300a6032c0ad804b001203ac0978131001e1adc0b88039076e0ecc0b6801f00fe17543658c6700d6094c001804f05aa00ec13c80728033042c08a8019004e012c004833913860404065815b005604544dd89cf120e2642015c19f004e012c004833905ba003c14e8115138625bc24782a70b62326a00cc115004e05640258009020204c4363802f001e001411080118092270a004c02b0142032c080815b0012056404881028013045405081010196056c00580f9006a0e5c7ed8053002200641fb83430ebe217c004402b822a028408086b701d604bc845803f006a00ac02980e902520fe41a2803d029e094c016404b8142047406580270202056c025876f01d604bc47687d9010201ba025c0a1023a04c406580270202056c02c808700ea028c1db815300960892043c3250a0a03e203ac0a1023a016406580270202056c0988075076e054c11288b5190632140dd8c8080eb04740508059004e032c080815b00ea021c040c2c5010200d2043c115004e01043ec86b7033e06944e182dd1aa225ba03ac11d072e01c402988b500de089465980c314f20562038c47520b1)) (q (ReplayFast.packedGroup 4 0x4d402983fd01ea01cc00f806d22b60a741734011802204c200ac00701360992008c00100420044048800902fe00542ea8129027200cc0628550802b0004003801101220084004890d024e07d4247817f0196049400d812f00a21684014815902720054051805d011e29e4497926516c500a60008009019601440808077044a00d4040401b800204040328077006a03e4192806e80230004080809101960494010802f002200143d9816d00b60134363808a8023000401081270036049c24782dd00f200bc013802d00a600a404280310baa1fdc0ac88bf0c460cec00840319992031a014c127091e00bc016880905ba01e4013800f019604bc02885a10052018452782a115dd00be04f831f008100b609a833d0e920552013c031063601c200dc00f14ca006c02a80668037001c5ce8019920e0a9c596400b801601f40ac40078216001c0658001003600b417d87890e7600643b7804d010a357c5f440198142001c00c802d05f61e343808001026202440808591000a00fc0938d510146009c01d81390b5a178c2a2804501f2020c1cb90fb012500b616e80068037001c16e80190136028400382fb0f1a1c0439380cb007e0134042802f014604e42d685e7020200040aa800b005a00e403480430f121cec3c3900b001e00f40e98123023e) (q (ReplayFast.packedGroup 3 0x40988005001a005c0ac807700fe011a00bc005001a032c04e805d012a0d22006c0cb013a04040aa81392046003400b804102be01640408062800b0004098890d00120082001c0110002001c03d80cb02620084002809700d603ac0aa8139063a012c2ea8225004a012404680990d1e000a002c00100360e5c098802100f60014038805f000201ec1cb837f0196049407c88cf00270194150806c800b001c0028127001e004c5ce801914c9004e0008131000a049c24780850042322400980310baa1d2409c401b80f6006c002812e80373244092812f0002021c0658131008201440108075063e00ac02b8139067a) (ReplayFast.packedGroup 2 0x42c0038003000a049c00789db000228bc48382a71415000600180010202002400780a513b6032c0138c910ede0c6c7e38023119e01c40094005814a001401b865b0b81002600480070006042c0068a2f040e002a006c0070006042c486812703ea002e00a801c801300040054005921a0022001c0110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32464 : (runProg 6 (evenMask 217) (s32464,get4 s32464 0) p32464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h62 h64 h76 h80 h92 h96 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1143,Z5240,Z1143,Z1143⟩,⟨Z2140,(R (R Z5866 u62 62) u126 126),Z2140,Z2140⟩,⟨Z2879,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z232 65),Z4311,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,(R (R Z5410 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z6138,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3049,(R Z6974 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z478 14),Z4563,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6400 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,(R Z7390 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z960,Z4806,Z960,Z960⟩,⟨(R Z1867 u68 68),(R (R Z5703 u62 62) u126 126),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2679,Z6578,Z2679,Z2679⟩,⟨Z3595,(R Z7664 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z5270,Z1181,Z1181⟩,⟨Z2197,(R Z5976 u68 68),Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R Z6815 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4358,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5441 u62 62) u126 126),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6186 u24 24) u74 74),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u92 Z3085 92),(R Z7058 u75 75),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4651,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1753,(R Z5598 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z6438,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3386,Z7523,Z3386,Z3386⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4854 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5739 u96 96),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2770 102),Z6616,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3642,(R (R Z7687 u24 24) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1234,(R (R Z5308 u62 62) u126 126),Z1234,Z1234⟩,⟨Z2247,(R Z6012 u68 68),Z2247,Z2247⟩,⟨Z2988,(R Z6842 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z343,(R (R Z4462 u62 62) u126 126),Z343,Z343⟩,⟨(R u93 Z1489 93),Z5472,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),(R Z6244 u75 75),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7117 u24 24) u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4684,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z6475 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3458,(R Z7570 u24 24),Z3458,Z3458⟩⟩,⟨⟨(R u29 Z1051 29),Z4891,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2049,Z5773,Z2049,Z2049⟩,⟨Z2820,Z6656,Z2820,Z2820⟩,⟨Z3735,(R Z7776 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z147,Z4242,Z147,Z147⟩,⟨(R u93 Z1286 93),(R Z5368 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2304 45),Z6062,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3026,(R Z6871 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z383,(R Z4516 u96 96),Z383,Z383⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5508 u62 62) u126 126),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2514 113),Z6362,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7323 u75 75),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z921,(R (R Z4724 u62 62) u126 126),Z921,Z921⟩,⟨Z1829,(R Z5660 u96 96),Z1829,Z1829⟩,⟨Z2659,(R Z6544 u108 108),Z2659,Z2659⟩,⟨Z3505,(R Z7647 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z1122,(R Z5211 u96 96),Z1122,Z1122⟩,⟨(R u102 Z2067 102),(R (R Z5845 u62 62) u126 126),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2852,Z6690,Z2852,Z2852⟩,⟨Z3794,(R Z7816 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1147,Z5244,Z1147,Z1147⟩,⟨Z2156,(R (R Z5871 u62 62) u126 126),Z2156,Z2156⟩,⟨Z2884,(R (R Z6773 u68 68) u75 75),Z2884,Z2884⟩⟩,⟨⟨(R u14 Z255 14),Z4318,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1380,(R (R Z5415 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R Z6978 u24 24),Z3054,Z3054⟩⟩,⟨⟨Z530,Z4568,Z530,Z530⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5570 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6410,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z7498,Z3351,Z3351⟩⟩,⟨⟨Z979,Z4823,Z979,Z979⟩,⟨(R u102 Z1962 102),(R Z5711 u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R (R Z7669 u24 24) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,Z5292,Z1186,Z1186⟩,⟨Z2210,(R (R Z5984 u24 24) u68 68),Z2210,Z2210⟩,⟨Z2942,(R (R Z6820 u24 24) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z308,(R (R Z4364 u62 62) u126 126),Z308,Z308⟩,⟨(R u92 Z1454 92),(R (R Z5452 u62 62) u126 126),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R Z2457 u16 16),(R Z6200 u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u92 Z3093 92),(R Z7062 u75 75),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4657,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u102 Z1757 102),(R Z5604 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2588 49),(R Z6448 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3412,Z7541,Z3412,Z3412⟩⟩,⟨⟨(R u92 Z1017 92),Z4861,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u103 Z2013 103),(R Z5744 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u102 Z2779 102),(R Z6630 u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3649,(R Z7740 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4038,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1243,(R (R Z5312 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2254,(R Z6020 u68 68),Z2254,Z2254⟩,⟨(R Z2995 u126 126),(R Z6850 u68 68),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z347,Z4490,Z347,Z347⟩,⟨(R u93 Z1493 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),(R (R Z6266 u75 75) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3244,Z7165,Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4688 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5644,Z1815,Z1815⟩,⟨Z2642,(R Z6482 u24 24),Z2642,Z2642⟩,⟨Z3465,(R Z7605 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1077 93),Z4897,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5779,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2827 103),Z6664,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3758,(R Z7795 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z154,Z4252,Z154,Z154⟩,⟨(R u93 Z1299 93),Z5375,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),Z6078,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3032,(R (R Z6877 u64 64) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z393 80),(R Z4530 u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1590 93),(R Z5521 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6372,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R Z7334 u24 24) u75 75),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z927,(R (R Z4732 u62 62) u126 126),Z927,Z927⟩,⟨Z1833,Z5667,Z1833,Z1833⟩,⟨Z2666,Z6554,Z2666,Z2666⟩,⟨Z3528,(R (R Z7651 u24 24) u64 64),Z3528,Z3528⟩⟩,⟨⟨Z1128,Z5219,Z1128,Z1128⟩,⟨Z2073,(R (R Z5850 u62 62) u126 126),Z2073,Z2073⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6700 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3810,(R Z7824 u108 108),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,Z5251,Z1164,Z1164⟩,⟨(R Z2183 u108 108),(R Z5958 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2889,(R Z6803 u68 68),Z2889,Z2889⟩⟩,⟨⟨(R Z270 u38 38),(R Z4327 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 Z1390 92),(R (R Z5429 u62 62) u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2398 45),Z6158,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7015 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),Z4580,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1733 u38 38),Z5578,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6422 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7504 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z985,(R (R Z4836 u62 62) u126 126),Z985,Z985⟩,⟨(R u102 Z1966 102),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2734,(R Z6598 u64 64),Z2734,Z2734⟩,⟨Z3619,(R Z7673 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3986,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,Z5297,Z1197,Z1197⟩,⟨(R Z2236 u108 108),(R Z5996 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2956,(R (R Z6824 u24 24) u68 68),Z2956,Z2956⟩⟩,⟨⟨(R Z323 u39 39),Z4400,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1472 29),(R Z5460 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6216 u74 74),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7087,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4666 u62 62) u126 126),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1787 u39 39),Z5612,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6460 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3424,(R Z7545 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u92 Z1026 92),(R (R Z4866 u62 62) u126 126),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z5749 u96 96),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2802,(R Z6638 u108 108),Z2802,Z2802⟩,⟨Z3691,(R Z7748 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1250,Z5340,Z1250,Z1250⟩,⟨(R Z2265 u12 12),(R (R Z6028 u64 64) u68 68),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2999,(R Z6857 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z360,Z4501,Z360,Z360⟩,⟨(R u93 Z1497 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R Z6276 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3259,(R (R Z7230 u24 24) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z894,(R (R Z4701 u62 62) u126 126),Z894,Z894⟩,⟨Z1821,(R (R Z5648 u62 62) u126 126),Z1821,Z1821⟩,⟨Z2647,(R (R Z6490 u24 24) u64 64),Z2647,Z2647⟩,⟨Z3491,Z7620,Z3491,Z3491⟩⟩,⟨⟨Z1091,Z4902,Z1091,Z1091⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z5784 u62 62) u126 126),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2831,(R Z6672 u64 64),Z2831,Z2831⟩,⟨Z3763,(R (R Z7802 u64 64) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4270 u96 96),Z164,Z164⟩,⟨Z1327,(R (R Z5380 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z6094,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,(R (R Z6905 u24 24) u74 74),Z3038,Z3038⟩⟩,⟨⟨Z406,(R Z4539 u96 96),Z406,Z406⟩,⟨(R u93 Z1594 93),(R Z5535 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6382,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R (R Z7341 u24 24) u75 75),Z3320,Z3320⟩⟩,⟨⟨Z933,Z4787,Z933,Z933⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨Z2671,Z6562,Z2671,Z2671⟩,⟨Z3564,(R Z7655 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z1134,Z5225,Z1134,Z1134⟩,⟨(R u109 Z2110 109),(R (R Z5855 u62 62) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2870,(R (R Z6715 u68 68) u75 75),Z2870,Z2870⟩,⟨Z3816,Z7835,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z5262 u96 96),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R Z2187 u74 74),(R (R Z5966 u68 68) u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2893,(R Z6809 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z285,Z4348,Z285,Z285⟩,⟨(R Z1412 u75 75),Z5437,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6170 u74 74) u75 75),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3079,(R Z7035 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4587,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1737 u38 38),(R (R Z5584 u62 62) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2574,Z6430,Z2574,Z2574⟩,⟨Z3375,(R Z7508 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z992,(R (R Z4847 u62 62) u126 126),Z992,Z992⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5734 u96 96),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R (R Z2758 u38 38) u62 62),Z6606,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩,⟨Z3635,(R Z7680 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4006 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1228,Z5302,Z1228,Z1228⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z6004 u68 68) u108 108),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2975,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u103 Z336 103),Z4429,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1485 93),Z5466,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2477 80),(R Z6226 u74 74),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7110 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4676,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z1796 103),Z5634,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z7556 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z1038 u68 68),Z4886,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5769,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2813 u39 39),(R Z6648 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3725,(R Z7769 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4211 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),(R Z5352 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3009,(R (R Z6863 u68 68) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4507 u62 62) u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z5503,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3295,(R Z7285 u74 74),Z3295,Z3295⟩⟩,⟨⟨Z906,(R (R Z4714 u62 62) u126 126),Z906,Z906⟩,⟨Z1825,(R Z5656 u96 96),Z1825,Z1825⟩,⟨Z2651,Z6536,Z2651,Z2651⟩,⟨Z3498,(R Z7626 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1114,Z5205,Z1114,Z1114⟩,⟨(R u103 Z2063 103),(R (R Z5788 u62 62) u126 126),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2840,Z6682,Z2840,Z2840⟩,⟨Z3769,Z7809,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z194,Z4301,Z194,Z194⟩,⟨(R u92 Z1344 92),Z5405,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨Z3044,(R Z6958 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4547 u62 62) u96 96) u126 126),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R (R (R Z5540 u62 62) u96 96) u126 126),(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R (R Z7370 u75 75) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z953,Z4796,Z953,Z953⟩,⟨Z1850,Z5692,Z1850,Z1850⟩,⟨Z2675,Z6570,Z2675,Z2675⟩,⟨Z3575,(R (R Z7660 u24 24) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z1138,Z5232,Z1138,Z1138⟩,⟨(R u109 Z2122 109),(R (R Z5860 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2875,(R (R Z6730 u64 64) u68 68),Z2875,Z2875⟩,⟨Z3821,(R Z7845 u64 64),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1144,Z5241,Z1144,Z1144⟩,⟨Z2150,(R (R Z5868 u62 62) u126 126),Z2150,Z2150⟩,⟨Z2881,(R (R Z6766 u68 68) u75 75),Z2881,Z2881⟩⟩,⟨⟨(R Z244 u101 101),Z4314,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6142 u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3050,(R (R Z6975 u24 24) u108 108),Z3050,Z3050⟩⟩,⟨⟨(R Z483 u12 12),Z4564,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6402 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,(R Z7489 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z962,(R (R Z4811 u62 62) u126 126),Z962,Z962⟩,⟨(R (R Z1868 u68 68) u108 108),Z5704,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2680,Z6580,Z2680,Z2680⟩,⟨Z3596,(R Z7665 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨Z2198,(R Z5978 u68 68),Z2198,Z2198⟩,⟨(R u113 Z2933 113),(R Z6816 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R (R Z4361 u62 62) u126 126),Z300,Z300⟩,⟨(R u92 Z1448 92),(R Z5443 u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2424 109),(R (R Z6187 u24 24) u74 74),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u92 Z3087 92),(R Z7059 u75 75),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4652,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1754,(R Z5601 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3390,Z7531,Z3390,Z3390⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4856 u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u103 Z2008 103),(R Z5740 u96 96),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u102 Z2772 102),Z6620,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3644,Z7733,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4026,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1237,Z5309,Z1237,Z1237⟩,⟨Z2248,(R Z6014 u68 68),Z2248,Z2248⟩,⟨Z2992,(R (R Z6847 u64 64) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4463 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1490 93),Z5488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),(R (R Z6246 u24 24) u75 75),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7138 u108 108),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4685 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),Z5639,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),(R Z6476 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,(R (R Z7571 u24 24) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4892 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2050,Z5775,Z2050,Z2050⟩,⟨(R u103 Z2821 103),Z6658,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3739,(R (R Z7781 u64 64) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4246 u62 62) u126 126),Z148,Z148⟩,⟨(R u93 Z1287 93),(R Z5370 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6068,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3028,(R Z6872 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z387 80),(R Z4526 u96 96),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5514,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3313 u96 96) u126 126),(R Z7324 u75 75),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨Z922,Z4728,Z922,Z922⟩,⟨Z1830,(R (R (R Z5661 u62 62) u96 96) u126 126),Z1830,Z1830⟩,⟨Z2660,Z6546,Z2660,Z2660⟩,⟨Z3506,(R Z7648 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z1124,Z5215,Z1124,Z1124⟩,⟨(R u102 Z2068 102),Z5847,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6692,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3795,(R Z7820 u108 108),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R (R Z5245 u62 62) u126 126),Z1148,Z1148⟩,⟨Z2159,(R (R Z5872 u62 62) u126 126),Z2159,Z2159⟩,⟨Z2885,(R (R Z6794 u24 24) u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u14 Z258 14),Z4322,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1382 u28 28) u31 31),(R Z5420 u96 96),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u45 Z2386 45),Z6152,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3055,(R Z6979 u24 24),Z3055,Z3055⟩⟩,⟨⟨Z531,Z4570,Z531,Z531⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6412,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z7500 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z980,(R (R Z4824 u62 62) u126 126),Z980,Z980⟩,⟨(R u102 Z1963 102),(R Z5712 u96 96),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2714 113),Z6588,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3616,(R (R Z7670 u24 24) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z5294,Z1193,Z1193⟩,⟨Z2212,(R Z5990 u68 68),Z2212,Z2212⟩,⟨Z2946,(R (R Z6821 u24 24) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z314,Z4366,Z314,Z314⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5453,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6206 u74 74) u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u92 Z3096 92),(R Z7064 u75 75),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4662,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1762,(R Z5605 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z6454 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩,⟨⟨(R u92 Z1020 92),Z4862,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u103 Z2021 103),(R (R (R Z5745 u62 62) u96 96) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2782 u126 126),(R Z6632 u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3651,(R Z7741 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4042 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1246,Z5317,Z1246,Z1246⟩,⟨Z2256,(R Z6022 u68 68),Z2256,Z2256⟩,⟨Z2996,(R Z6853 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z353,Z4491,Z353,Z353⟩,⟨(R u93 Z1494 93),Z5493,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2501 49),(R Z6270 u75 75),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3246,(R Z7171 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4689,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R (R Z5645 u62 62) u126 126),Z1818,Z1818⟩,⟨Z2644,(R Z6484 u24 24),Z2644,Z2644⟩,⟨Z3467,Z7606,Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1082 93),Z4898,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2056 u38 38),Z5780,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2828,Z6666,Z2828,Z2828⟩,⟨Z3759,(R Z7797 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,Z4254,Z160,Z160⟩,⟨Z1304,Z5376,Z1304,Z1304⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3033,(R Z6881 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z395,(R Z4531 u96 96),Z395,Z395⟩,⟨(R u93 Z1591 93),Z5527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z6374 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R (R Z7335 u24 24) u75 75),Z3317,Z3317⟩⟩,⟨⟨Z930,Z4768,Z930,Z930⟩,⟨Z1834,Z5668,Z1834,Z1834⟩,⟨Z2667,Z6556,Z2667,Z2667⟩,⟨Z3531,(R Z7652 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z1131,(R (R Z5220 u62 62) u126 126),Z1131,Z1131⟩,⟨Z2074,Z5851,Z2074,Z2074⟩,⟨Z2867,Z6704,Z2867,Z2867⟩,⟨Z3811,(R Z7825 u108 108),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z5256 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5960 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2890,(R (R Z6805 u64 64) u68 68),Z2890,Z2890⟩⟩,⟨⟨Z276,Z4342,Z276,Z276⟩,⟨(R u92 Z1391 92),(R Z5432 u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2409 109),Z6160,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7026 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4582 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1734 u38 38),(R (R Z5579 u62 62) u126 126),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2556 113),(R Z6424 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R (R Z7505 u24 24) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z986,(R Z4838 u96 96),Z986,Z986⟩,⟨(R u102 Z1967 102),(R Z5716 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2747,(R Z6600 u64 64),Z2747,Z2747⟩,⟨Z3620,(R Z7674 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1198,Z5299,Z1198,Z1198⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5998 u68 68),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2961,(R (R Z6825 u24 24) u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4414 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1477 29),(R Z5461 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),(R Z6218 u74 74),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7094 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4667 u62 62) u126 126),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R Z1788 u39 39),Z5613,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6462 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3427,(R Z7546 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z1028,Z4867,Z1028,Z1028⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R (R Z5750 u62 62) u96 96) u126 126),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2808 u39 39),(R Z6640 u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3715,(R (R Z7753 u64 64) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4190,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1251 u96 96),Z5347,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R Z2266 u12 12),Z6030,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3003,(R Z6860 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z366,Z4502,Z366,Z366⟩,⟨(R u93 Z1498 93),Z5498,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R Z6282 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z900,(R (R Z4702 u62 62) u126 126),Z900,Z900⟩,⟨Z1822,(R (R Z5650 u62 62) u126 126),Z1822,Z1822⟩,⟨Z2648,(R (R Z6491 u24 24) u64 64),Z2648,Z2648⟩,⟨Z3493,Z7621,Z3493,Z3493⟩⟩,⟨⟨Z1095,(R (R Z4903 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5785,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u103 Z2832 103),Z6674,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3764,Z7805,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4275,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1329 u28 28),Z5381,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2323 109),(R Z6102 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,(R (R Z6920 u24 24) u75 75),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z408 1),(R Z4542 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1595 93),(R Z5536 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6384,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3321,Z3321⟩⟩,⟨⟨Z934,(R Z4788 u96 96),Z934,Z934⟩,⟨Z1838,Z5689,Z1838,Z1838⟩,⟨Z2672,Z6564,Z2672,Z2672⟩,⟨Z3566,(R Z7656 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z1135,Z5228,Z1135,Z1135⟩,⟨(R u109 Z2115 109),Z5857,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R (R Z6719 u24 24) u68 68),Z2871,Z2871⟩,⟨Z3817,(R Z7839 u64 64),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1175,(R Z5265 u96 96),Z1175,Z1175⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5968 u68 68) u75 75),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u49 Z2895 49),(R Z6810 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4350,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 Z1441 92),Z5438,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2420 109),(R Z6178 u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3080,(R (R Z7037 u74 74) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1749 102),(R (R Z5586 u62 62) u126 126),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2575,Z6432,Z2575,Z2575⟩,⟨Z3382,(R Z7509 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z993,Z4848,Z993,Z993⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5735 u96 96),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R (R Z2760 u38 38) u62 62),Z6608,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩,⟨Z3637,(R Z7683 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4007 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1230,Z5304,Z1230,Z1230⟩,⟨Z2243,(R Z6006 u68 68),Z2243,Z2243⟩,⟨Z2976,(R Z6839 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z340,Z4442,Z340,Z340⟩,⟨(R u93 Z1486 93),Z5467,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2481 80),(R (R Z6232 u64 64) u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7111 u24 24) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4680,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u103 Z1797 103),Z5635,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z6470 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,Z7559,Z3452,Z3452⟩⟩,⟨⟨Z1042,(R (R Z4887 u62 62) u126 126),Z1042,Z1042⟩,⟨Z2030,Z5770,Z2030,Z2030⟩,⟨(R u103 Z2816 103),(R (R Z6650 u64 64) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3726,Z7770,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4214,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1260 29),Z5358,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2298 45),(R Z6054 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3012,(R (R Z6866 u68 68) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4512,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z6352,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3296,(R (R Z7308 u24 24) u75 75),Z3296,Z3296⟩⟩,⟨⟨Z907,(R (R Z4715 u62 62) u126 126),Z907,Z907⟩,⟨Z1826,(R Z5657 u96 96),Z1826,Z1826⟩,⟨Z2652,Z6538,Z2652,Z2652⟩,⟨Z3500,(R Z7643 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z5206 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2064 103),Z5840,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2841,Z6683,Z2841,Z2841⟩,⟨Z3773,Z7810,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4303,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1346 92),(R (R Z5406 u62 62) u126 126),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2330 45),(R Z6122 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3046,(R Z6959 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z466 14),(R (R (R Z4548 u62 62) u96 96) u126 126),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5546,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R Z7375 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z954,(R (R Z4797 u62 62) u126 126),Z954,Z954⟩,⟨Z1856,(R (R Z5696 u62 62) u126 126),Z1856,Z1856⟩,⟨Z2676,Z6572,Z2676,Z2676⟩,⟨Z3589,(R Z7661 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z1139,(R (R Z5233 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u109 Z2128 109),(R (R Z5862 u62 62) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2876,(R (R Z6736 u24 24) u68 68),Z2876,Z2876⟩,⟨Z3823,Z7846,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1145,Z5242,Z1145,Z1145⟩,⟨Z2151,(R (R Z5869 u62 62) u126 126),Z2151,Z2151⟩,⟨Z2882,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2882,Z2882⟩⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨Z1375,Z5412,Z1375,Z1375⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6146,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3051,(R Z6976 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z524,Z4566,Z524,Z524⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5568,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6403 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,Z7493,Z3339,Z3339⟩⟩,⟨⟨Z967,Z4819,Z967,Z967⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5705 u62 62) u126 126),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2681,Z6582,Z2681,Z2681⟩,⟨Z3613,(R (R Z7666 u24 24) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1183,(R (R Z5275 u62 62) u126 126),Z1183,Z1183⟩,⟨Z2199,(R Z5980 u68 68),Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z302,(R (R Z4362 u62 62) u126 126),Z302,Z302⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5447,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2435,(R (R Z6188 u24 24) u74 74),Z2435,Z2435⟩,⟨Z3089,(R Z7060 u75 75),Z3089,Z3089⟩⟩,⟨⟨Z724,Z4654,Z724,Z724⟩,⟨(R u102 Z1755 102),(R Z5602 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2586 49),Z6444,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3393,(R Z7539 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R (R Z4857 u62 62) u96 96) u126 126),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u103 Z2009 103),(R (R (R Z5741 u62 62) u96 96) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,(R Z6626 u64 64),Z2773,Z2773⟩,⟨Z3645,(R Z7734 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,⟨Z1239,(R (R Z5310 u62 62) u126 126),Z1239,Z1239⟩,⟨Z2250,(R Z6016 u68 68),Z2250,Z2250⟩,⟨(R Z2993 u126 126),(R Z6848 u68 68),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4469 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1491 93),Z5490,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),(R Z6254 u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3237 u31 31),(R Z7151 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4686 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),(R (R Z5641 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R Z6478 u24 24),Z2628,Z2628⟩,⟨Z3462,(R Z7572 u24 24),Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1070 93),Z4895,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z5777 u62 62) u126 126),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2822,Z6660,Z2822,Z2822⟩,⟨Z3741,(R Z7786 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z151,(R (R Z4247 u62 62) u126 126),Z151,Z151⟩,⟨(R u93 Z1292 93),(R (R (R Z5371 u62 62) u96 96) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3030,(R (R Z6873 u64 64) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z388 80),(R Z4527 u96 96),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7326 u75 75),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨Z925,(R (R Z4730 u62 62) u126 126),Z925,Z925⟩,⟨Z1831,(R Z5662 u96 96),Z1831,Z1831⟩,⟨Z2662,Z6548,Z2662,Z2662⟩,⟨Z3512,(R Z7649 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z1125,Z5216,Z1125,Z1125⟩,⟨(R u102 Z2069 102),(R (R Z5848 u62 62) u126 126),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6694,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3799,(R Z7821 u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,Z5246,Z1160,Z1160⟩,⟨Z2170,Z5935,Z2170,Z2170⟩,⟨Z2886,(R Z6798 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u14 Z261 14),(R Z4325 u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1383 u28 28) u31 31),Z5421,(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u45 Z2394 45),Z6154,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3060,(R Z6980 u24 24),Z3060,Z3060⟩⟩,⟨⟨(R Z533 u12 12),Z4578,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5573,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6416,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R Z7502 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z983,(R Z4827 u96 96),Z983,Z983⟩,⟨(R u102 Z1964 102),(R Z5713 u96 96),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3617,(R (R Z7671 u24 24) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3911,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,Z5295,Z1195,Z1195⟩,⟨Z2229,(R Z5992 u68 68),Z2229,Z2229⟩,⟨Z2949,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2949,Z2949⟩⟩,⟨⟨Z317,(R Z4378 u96 96),Z317,Z317⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5457 u96 96),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6210 u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3099 u108 108),(R Z7066 u75 75),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4663,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1765,(R (R (R Z5606 u62 62) u96 96) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z6456 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩,⟨⟨Z1022,Z4863,Z1022,Z1022⟩,⟨(R u103 Z2022 103),(R Z5747 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,(R Z6634 u108 108),Z2787,Z2787⟩,⟨Z3689,Z7742,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4043 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1248 u96 96),Z5335,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2259,(R Z6024 u68 68),Z2259,Z2259⟩,⟨(R Z2997 u126 126),(R (R Z6855 u64 64) u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z354,Z4492,Z354,Z354⟩,⟨(R u93 Z1495 93),Z5495,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),(R Z6272 u75 75),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3247,(R (R Z7203 u24 24) u74 74),Z3247,Z3247⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z5646,Z1819,Z1819⟩,⟨Z2645,(R Z6486 u24 24),Z2645,Z2645⟩,⟨Z3488,(R Z7611 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4899 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5781 u62 62) u126 126),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u103 Z2829 103),Z6668,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3760,(R Z7800 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4258,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨(R u109 Z2318 109),Z6086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3035,(R (R Z6882 u64 64) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z399 80),(R Z4534 u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1592 93),Z5528,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6378,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R (R (R Z7336 u24 24) u75 75) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z931,Z4774,Z931,Z931⟩,⟨Z1835,(R (R Z5670 u62 62) u126 126),Z1835,Z1835⟩,⟨Z2669,Z6558,Z2669,Z2669⟩,⟨Z3536,(R (R Z7653 u24 24) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z1132,Z5221,Z1132,Z1132⟩,⟨Z2075,(R (R Z5852 u62 62) u126 126),Z2075,Z2075⟩,⟨Z2868,(R Z6708 u64 64),Z2868,Z2868⟩,⟨Z3813,(R (R Z7831 u64 64) u108 108),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z5258 u96 96),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5962 u68 68) u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2891,(R (R Z6806 u24 24) u68 68),Z2891,Z2891⟩⟩,⟨⟨(R u102 Z277 102),Z4345,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u92 Z1393 92),Z5433,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6164,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7029,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4583 u62 62) u126 126),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1735 u38 38),Z5581,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2557 113),Z6426,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,(R Z7506 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z988,Z4842,Z988,Z988⟩,⟨(R u102 Z1968 102),(R Z5732 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z6602 u108 108),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,⟨Z3632,(R (R Z7677 u24 24) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,Z5300,Z1199,Z1199⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6000 u68 68),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2962,(R (R Z6826 u24 24) u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4415 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R (R Z5462 u62 62) u96 96) u126 126),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u80 Z2471 80),(R Z6220 u74 74),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7106 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4668 u62 62) u126 126),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1789,(R (R Z5615 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z6464 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3428,Z7554,Z3428,Z3428⟩⟩,⟨⟨(R u92 Z1030 92),Z4884,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5751 u96 96),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2809,(R Z6642 u108 108),Z2809,Z2809⟩,⟨Z3716,(R Z7758 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4194,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1252 u96 96),Z5349,(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R Z2267 u12 12),(R Z6034 u74 74),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3005,(R Z6861 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4504,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1499 93),Z5500,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R Z6286 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3261,Z3261⟩⟩,⟨⟨Z901,(R (R Z4703 u62 62) u126 126),Z901,Z901⟩,⟨Z1823,(R (R Z5652 u62 62) u126 126),Z1823,Z1823⟩,⟨Z2649,(R (R Z6492 u24 24) u64 64),Z2649,Z2649⟩,⟨Z3495,(R Z7622 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1102,(R Z5197 u96 96),Z1102,Z1102⟩,⟨(R u103 Z2061 103),(R (R Z5786 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3765,Z7806,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4298,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1330 u28 28),Z5398,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2324 109),Z6114,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R Z6947 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4545 u62 62) u96 96) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1604 u96 96),(R Z5537 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2525 49),Z6386,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z7362 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z936,Z4789,Z936,Z936⟩,⟨Z1845,Z5690,Z1845,Z1845⟩,⟨Z2673,(R Z6566 u64 64),Z2673,Z2673⟩,⟨Z3572,(R Z7658 u24 24),Z3572,Z3572⟩⟩,⟨⟨Z1136,Z5229,Z1136,Z1136⟩,⟨(R u109 Z2116 109),(R (R Z5858 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,(R (R Z6724 u68 68) u108 108),Z2872,Z2872⟩,⟨Z3818,(R Z7841 u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,(R (R (R Z5266 u62 62) u96 96) u126 126),Z1179,Z1179⟩,⟨Z2189,(R Z5974 u68 68),Z2189,Z2189⟩,⟨Z2916,(R (R Z6811 u68 68) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u102 Z289 102),Z4352,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5439,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2421 109),(R Z6182 u74 74),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u92 Z3082 92),(R Z7055 u75 75),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u14 Z689 14),Z4649,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u102 Z1750 102),Z5593,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3384,(R Z7510 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z999,(R Z4849 u96 96),Z999,Z999⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R (R Z5736 u62 62) u96 96) u126 126),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u102 Z2763 102),Z6610,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3639,(R (R Z7684 u24 24) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1231,(R (R Z5305 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2244,(R Z6008 u68 68),Z2244,Z2244⟩,⟨Z2982,(R Z6840 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u103 Z341 103),Z4445,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1487 93),Z5469,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u108 108),(R Z6238 u75 75),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3211,(R Z7112 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z830,Z4682,Z830,Z830⟩,⟨(R u103 Z1798 103),(R (R Z5636 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),(R Z6472 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R Z7568 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R u29 Z1044 29),Z4888,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2047,Z5771,Z2047,Z2047⟩,⟨Z2817,(R (R Z6652 u64 64) u108 108),Z2817,Z2817⟩,⟨Z3729,Z7774,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4216,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1261 29),Z5360,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2300 45),(R Z6055 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,(R (R Z6867 u68 68) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z381 80),(R Z4514 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5505,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6354 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3298,(R Z7312 u75 75),Z3298,Z3298⟩⟩,⟨⟨Z908,(R (R Z4722 u62 62) u126 126),Z908,Z908⟩,⟨Z1827,(R Z5658 u96 96),Z1827,Z1827⟩,⟨Z2653,Z6540,Z2653,Z2653⟩,⟨Z3501,(R Z7644 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R Z1117 u24 24),Z5208,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2065 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2843,Z6684,Z2843,Z2843⟩,⟨Z3774,(R Z7811 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4306 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1348 92),Z5408,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6124 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3047,(R Z6970 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u14 Z476 14),(R Z4550 u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5547,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z6396,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R (R Z7376 u64 64) u75 75),Z3328,Z3328⟩⟩,⟨⟨Z957,Z4798,Z957,Z957⟩,⟨(R Z1865 u108 108),Z5699,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2677,(R Z6574 u108 108),Z2677,Z2677⟩,⟨Z3591,(R Z7662 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z1140,(R Z5236 u96 96),Z1140,Z1140⟩,⟨Z2133,Z5863,Z2133,Z2133⟩,⟨Z2877,(R (R Z6747 u64 64) u68 68),Z2877,Z2877⟩,⟨Z3824,(R Z7848 u64 64),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,Z5243,Z1146,Z1146⟩,⟨Z2152,Z5870,Z2152,Z2152⟩,⟨Z2883,(R (R Z6770 u68 68) u75 75),Z2883,Z2883⟩⟩,⟨⟨(R u14 Z249 14),Z4317,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1376,(R (R Z5413 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u45 Z2383 45),Z6148,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,(R Z6977 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z525,Z4567,Z525,Z525⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5569,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6404 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,(R Z7494 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z970,Z4821,Z970,Z970⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5710 u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3614,(R (R Z7667 u24 24) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z2209,(R (R Z5982 u24 24) u68 68),Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R (R Z6819 u24 24) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z305,(R (R Z4363 u62 62) u126 126),Z305,Z305⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5450,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R Z2456 u64 64),(R Z6194 u74 74),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u92 Z3091 92),(R (R Z7061 u75 75) u108 108),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z742,Z4656,Z742,Z742⟩,⟨(R u102 Z1756 102),(R Z5603 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2587 49),(R Z6446 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3395,Z7540,Z3395,Z3395⟩⟩,⟨⟨Z1016,(R Z4858 u96 96),Z1016,Z1016⟩,⟨(R u103 Z2010 103),(R Z5742 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u102 Z2776 102),(R Z6628 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3647,Z7735,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1240,Z5311,Z1240,Z1240⟩,⟨Z2253,(R Z6018 u68 68),Z2253,Z2253⟩,⟨(R Z2994 u126 126),(R (R Z6849 u68 68) u108 108),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4470 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1492 93),Z5491,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R Z6256 u75 75),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3242,(R Z7162 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4687 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),Z5642,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2640,(R Z6480 u24 24),Z2640,Z2640⟩,⟨Z3463,(R (R Z7577 u24 24) u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4896 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5778,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2823 103),Z6662,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3756,Z7789,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4248 u62 62) u126 126),Z153,Z153⟩,⟨(R u93 Z1293 93),(R Z5372 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2314 109),(R Z6074 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3031,(R Z6876 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z389,(R Z4529 u96 96),Z389,Z389⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R Z5519 u62 62) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2517 113),Z6370,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u96 96),(R (R Z7333 u24 24) u75 75),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z926,(R (R Z4731 u62 62) u126 126),Z926,Z926⟩,⟨Z1832,Z5666,Z1832,Z1832⟩,⟨Z2665,Z6552,Z2665,Z2665⟩,⟨Z3527,(R Z7650 u24 24),Z3527,Z3527⟩⟩,⟨⟨Z1127,Z5218,Z1127,Z1127⟩,⟨(R u102 Z2072 102),Z5849,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6696,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3800,(R (R Z7822 u64 64) u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,(R Z5247 u96 96),Z1161,Z1161⟩,⟨Z2179,(R Z5954 u68 68),Z2179,Z2179⟩,⟨Z2887,(R (R Z6799 u68 68) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u14 Z264 14),(R Z4326 u96 96),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u92 Z1388 92),Z5425,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3066,(R (R Z6981 u24 24) u64 64),Z3066,Z3066⟩⟩,⟨⟨(R Z534 u12 12),Z4579,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1712,(R (R Z5575 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6420,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3355,(R Z7503 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z984,Z4833,Z984,Z984⟩,⟨(R u102 Z1965 102),(R Z5714 u96 96),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2731 u101 101),Z6596,(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3618,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1196,(R (R Z5296 u62 62) u126 126),Z1196,Z1196⟩,⟨Z2232,(R Z5994 u68 68),Z2232,Z2232⟩,⟨Z2950,(R (R Z6823 u24 24) u68 68),Z2950,Z2950⟩⟩,⟨⟨(R Z322 u39 39),Z4393,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5458 u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6212 u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3105,(R Z7083 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z758 80),Z4664,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1786 u39 39),(R Z5607 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6458 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3422,Z7544,Z3422,Z3422⟩⟩,⟨⟨(R u92 Z1024 92),Z4865,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u103 Z2023 103),(R (R (R Z5748 u62 62) u96 96) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2796,(R Z6636 u108 108),Z2796,Z2796⟩,⟨Z3690,(R Z7747 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4044 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1249 u96 96),(R (R Z5338 u62 62) u126 126),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R Z2264 u12 12),(R (R Z6026 u64 64) u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z2998 u126 126),(R (R Z6856 u68 68) u108 108),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z357,Z4494,Z357,Z357⟩,⟨(R u93 Z1496 93),Z5496,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R Z6274 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R Z7207 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z883,Z4698,Z883,Z883⟩,⟨Z1820,Z5647,Z1820,Z1820⟩,⟨Z2646,(R Z6488 u24 24),Z2646,Z2646⟩,⟨Z3489,(R Z7612 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4901 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5783,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2830 103),(R Z6670 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3762,(R Z7801 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4266,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1315,Z5379,Z1315,Z1315⟩,⟨(R u109 Z2320 109),Z6090,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,(R Z6889 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R Z402 u68 68),(R Z4538 u96 96),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1593 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6380,Z2522,Z2522⟩,⟨Z3319,(R (R Z7337 u24 24) u75 75),Z3319,Z3319⟩⟩,⟨⟨Z932,(R (R Z4782 u62 62) u126 126),Z932,Z932⟩,⟨Z1836,Z5671,Z1836,Z1836⟩,⟨Z2670,Z6560,Z2670,Z2670⟩,⟨Z3540,(R Z7654 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z1133,(R Z5224 u96 96),Z1133,Z1133⟩,⟨(R u45 Z2084 45),Z5854,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,(R Z6712 u64 64),Z2869,Z2869⟩,⟨Z3814,Z7834,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z5261 u96 96),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z5964 u68 68) u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2892,(R Z6808 u68 68),Z2892,Z2892⟩⟩,⟨⟨(R u102 Z283 102),Z4346,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u92 Z1395 92),Z5436,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2411 109),(R Z6167 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7030 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4584 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,(R (R Z5582 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3373,(R Z7507 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z989,Z4844,Z989,Z989⟩,⟨(R u102 Z1969 102),(R Z5733 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2757 u38 38),(R Z6604 u108 108),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3633,(R Z7678 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R (R Z5301 u62 62) u126 126),Z1200,Z1200⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6002 u68 68) u108 108),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2970,(R (R Z6827 u24 24) u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u103 Z335 103),(R Z4426 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1484 93),(R Z5463 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2476 80),(R Z6222 u74 74),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7108 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4669,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1791 u39 39),Z5616,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3430,Z7555,Z3430,Z3430⟩⟩,⟨⟨(R u92 Z1033 92),Z4885,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R (R Z5752 u62 62) u96 96) u126 126),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R Z2810 u39 39),(R Z6644 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3719,Z7761,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4210 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1253 u96 96),(R (R Z5350 u62 62) u126 126),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R Z2268 u12 12),(R Z6036 u74 74),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3006,(R (R Z6862 u64 64) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4506 u62 62) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1500,(R (R Z5501 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R (R Z7271 u64 64) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z904,(R (R Z4704 u62 62) u126 126),Z904,Z904⟩,⟨Z1824,(R Z5653 u96 96),Z1824,Z1824⟩,⟨Z2650,Z6534,Z2650,Z2650⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩,⟨⟨Z1112,Z5198,Z1112,Z1112⟩,⟨(R u103 Z2062 103),Z5787,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2835,Z6680,Z2835,Z2835⟩,⟨Z3767,(R Z7807 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4299,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u92 Z1335 92),(R (R Z5401 u62 62) u126 126),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6118,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3043,Z6951,Z3043,Z3043⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R (R Z4546 u62 62) u96 96) u126 126),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R Z5539 u96 96),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2526 49),Z6388,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R (R Z7369 u64 64) u75 75),Z3325,Z3325⟩⟩,⟨⟨Z941,Z4794,Z941,Z941⟩,⟨Z1847,(R (R Z5691 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2674,(R Z6568 u64 64),Z2674,Z2674⟩,⟨Z3574,(R (R Z7659 u24 24) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z1137,Z5231,Z1137,Z1137⟩,⟨(R u109 Z2121 109),Z5859,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,(R Z6729 u68 68),Z2873,Z2873⟩,⟨Z3820,Z7844,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R Z5267 u96 96),Z1180,Z1180⟩,⟨Z2196,(R Z5975 u68 68),Z2196,Z2196⟩,⟨(R u113 Z2921 113),(R Z6812 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4354,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 Z1443 92),Z5440,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6184 u74 74),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3083,(R (R Z7056 u24 24) u75 75),Z3083,Z3083⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4650,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u102 Z1751 102),(R (R Z5596 u62 62) u126 126),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2577 49),Z6436,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,(R (R Z7511 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1005,(R Z4852 u96 96),Z1005,Z1005⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5737 u96 96),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2764,Z6612,Z2764,Z2764⟩,⟨Z3641,(R (R Z7686 u24 24) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1233,Z5307,Z1233,Z1233⟩,⟨Z2245,(R Z6010 u68 68),Z2245,Z2245⟩,⟨Z2986,(R (R Z6841 u68 68) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u103 Z342 103),Z4458,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1488 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z6242 u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7115 u24 24),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4683,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5637,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z6474 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3456,(R Z7569 u24 24),Z3456,Z3456⟩⟩,⟨⟨(R u29 Z1050 29),Z4890,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2048,(R (R Z5772 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u103 Z2819 103),Z6654,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3732,(R Z7775 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4226,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z5366 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),(R Z6056 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3023,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z382,(R Z4515 u96 96),Z382,Z382⟩,⟨(R u29 Z1505 29),(R (R Z5506 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z6356 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3307,(R Z7314 u75 75),Z3307,Z3307⟩⟩,⟨⟨Z920,(R (R Z4723 u62 62) u126 126),Z920,Z920⟩,⟨Z1828,(R Z5659 u96 96),Z1828,Z1828⟩,⟨Z2654,(R Z6542 u108 108),Z2654,Z2654⟩,⟨Z3503,(R (R Z7645 u24 24) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z1119 u24 24),Z5209,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2066 103),Z5844,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2846,(R Z6686 u64 64),Z2846,Z2846⟩,⟨Z3793,(R Z7814 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4310,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1358 u74 74),Z5409,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6130,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3048,(R Z6973 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R u14 Z477 14),Z4562,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R (R Z5549 u62 62) u126 126),(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6398 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R (R Z7381 u75 75) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z959,(R Z4802 u96 96),Z959,Z959⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5700 u62 62) u126 126),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2678,(R Z6576 u108 108),Z2678,Z2678⟩,⟨Z3594,(R Z7663 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z1142,Z5237,Z1142,Z1142⟩,⟨Z2136,(R (R Z5864 u62 62) u126 126),Z2136,Z2136⟩,⟨Z2878,(R (R Z6751 u68 68) u74 74),Z2878,Z2878⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32464 ok32464)
