import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s35047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124213952) (lf 96766553096206) (lf 57349)) (node (lf 11879637157) (lf 1135002774548742190) (lf 11879637157) (lf 11879637157)) (node (lf 17114341567) (lf 864791188308672542) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 1130533259848810532) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110511187370117) (lf 3522875) (lf 130851950936086) (lf 110511187370117)) (node (lf 8707655931444491223180) (lf 1144052852273938499) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 8855355984270085161004) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 1130537660042870852) (lf 7584161895) (lf 7584161895))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 9076689893756261417008) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 8265006119719660945432) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681671) (lf 9371954895824997842998) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 6493893499862860808200) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286299) (lf 1008892084880957468) (lf 8560226107782356140102) (lf 1286299)) (node (lf 12416639129) (lf 7084369465202851627036) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 1130538755527983112) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 1153055654153191432) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3244303) (lf 108861181181966) (lf 1597587)) (node (lf 15637881009) (lf 900827140072210486) (lf 15637881009) (lf 15637881009)) (node (lf 1153027620231151792) (lf 963880277192015902) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3408201) (lf 130852890460196) (lf 95118293049483)) (node (lf 131403519221903) (lf 810731499300306968) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 8264961095818015064110) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 140754334302278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147990677) (lf 3359103) (lf 9003074054247129382960) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 8855401009271242670104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 9371909865326282195008) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488510795824) (lf 9076473698983914684424) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4362330141) (lf 100066497314846) (lf 130855843250256) (lf 4362330141)) (node (lf 1548459) (lf 7896107269240841109532) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 10403020812) (lf 1827037) (lf 1827037)) (node (lf 206715971502136) (lf 96766418878476) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 1153055654555844622) (lf 11074117765)) (node (lf 15772000427) (lf 1008911880586788928) (lf 15772000427) (lf 15772000427)) (node (lf 11953940561512599404548) (lf 1144037459110920222) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 1062946279485440048) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3440987) (lf 101166210285606) (lf 3154370575)) (node (lf 7583703087) (lf 8264916047727113371672) (lf 7583703087) (lf 7583703087)) (node (lf 100344827885064449117683724) (lf 7084369478396991160372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 16846225512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879239) (lf 864774695835664408) (lf 1153035866164822072) (lf 118207768879239)) (node (lf 93696104730989123407757334) (lf 963856087935860764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353737) (lf 9372081008709192351820) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 101164197019656) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10625756967207314882584) (lf 131948912074782) (lf 17181769832) (lf 10625756967207314882584)) (node (lf 4362575917) (lf 9371954881531346681884) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130504671069667342) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 8707800028486463782924) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 1153055654958497812) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 1080976073842098252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430036103) (lf 7084369473998944649260) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1130537659237564472) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288440841) (lf 3309933) (lf 1153052357631524902) (lf 3288440841)) (node (lf 1080969475564880044) (lf 7527082313574408159256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897071) (lf 1130537662727225452) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677893641) (lf 107212852936732) (lf 114362363281476) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 6641611578635998052380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960373522580) (lf 1130494775062216712) (lf 120960373522580) (lf 120960373522580)) (node (lf 7852564533) (lf 1153030365385375752) (lf 7852564533) (lf 7852564533))) (node (node (lf 15369347237) (lf 918841537910636588) (lf 1153056760912593012) (lf 15369347237)) (node (lf 12684992669) (lf 900815587817930782) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 16845537300) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 9002677718788222386190) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 9002803819577788989454) (lf 1138821)) (node (lf 11879637129) (lf 864790088998453300) (lf 11879637129) (lf 11879637129)) (node (lf 1144019871287656622) (lf 1008906378532012062) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1153045214564942032) (lf 1130538757407031332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3440961) (lf 91270471270436) (lf 1006739467)) (node (lf 26941189316623) (lf 6641530511643681980440) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 9298122878036193493036) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 936857584546742342) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182836931263069331474) (lf 3473785) (lf 8781587024572645507120) (lf 10182836931263069331474)) (node (lf 93091568025198314593337380) (lf 7527172385566955733016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 7896107289032050409536) (lf 16040648847) (lf 16040648847)) (node (lf 9372026984762366017710) (lf 78074452492296) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946329101) (lf 1080971123422527516) (lf 130855172161606) (lf 1946329101)) (node (lf 12953526425) (lf 8264961085922410414108) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951382) (lf 738675560435449868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280234678) (lf 8707502790911056789516) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 9076734911060837531662) (lf 2483101701)) (node (lf 1044936280432230564) (lf 1080971125167358006) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 581699) (lf 1144024264971190302) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 140754334040102) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3391821) (lf 8707908128071660404772) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 918817891967811608) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 8265006131814288850990) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1130531063778312272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 3473791) (lf 9076897059339120836656) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 9298167903037351002136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7583965257) (lf 9298239982621621616704) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363565) (lf 7305658325498614562824) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6509813785) (lf 105557613084702) (lf 8707908152260916215888) (lf 6509813785)) (node (lf 1564843) (lf 9371846795140289593372) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1062926485121359884) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1153018271025725452) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 96766955749396) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1080969471201927232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369543813) (lf 7084333445201925619756) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 1130537658700693552) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3375457) (lf 114360350015526) (lf 95667109314694)) (node (lf 7583834161) (lf 6641611576436974796824) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323595) (lf 7896071253637961613364) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 16375832692) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 819738705199775878) (lf 1008889885857439768) (lf 134152767569976) (lf 819738705199775878)) (node (lf 135802505339063) (lf 1144000075715035164) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 9372026971011221946454) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 7305793433487435923464) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351843) (lf 139648916504606) (lf 17181802604) (lf 1351843)) (node (lf 4094074909) (lf 819749693805658142) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 16845488142) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513899808129212) (lf 127552744914956) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 96767089967126) (lf 13355835527)) (node (lf 130303739125925) (lf 1080981565829988419) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 7379562415175108132908) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 140754334187576) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219405) (lf 3285391) (lf 101166881374256) (lf 5436219405)) (node (lf 7717953587) (lf 9297969744653746339864) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132620) (lf 8265006136212335362102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 140754334679156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84122774184073) (lf 878297595318222876) (lf 127556503011396) (lf 84122774184073)) (node (lf 31339772813337) (lf 7527055294175667142684) (lf 31339772813337) (lf 31339772813337)) (node (lf 134155184144532) (lf 1130511267736879112) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980549813) (lf 8781587002582412951560) (lf 16980549813) (lf 16980549813))) (node (node (lf 30239724199943) (lf 1080958476085649452) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 1080959575597105182) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1130531059885998102) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002353) (lf 82472901722126) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7674674275065304383502) (lf 1138823)) (node (lf 15637733513) (lf 1008905283517022260) (lf 15637733513) (lf 15637733513)) (node (lf 141300197744825) (lf 900825483422728222) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1130511269750145062) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3195205) (lf 101166076067876) (lf 11476787339)) (node (lf 61026049777679) (lf 7526974227183351070744) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 9372080991117006307372) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1044943975603830854) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537312403) (lf 3219847) (lf 127555160834096) (lf 10537312403)) (node (lf 134702591025331) (lf 9298059816646293913624) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071971074081079438) (lf 9371846814931498893376) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856913489) (lf 9076437670186895654920) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 990878240020267148) (lf 1144000075715338268) (lf 8707908146763358076998) (lf 990878240020267148)) (node (lf 499755) (lf 7379562406379015110684) (lf 499755) (lf 499755)) (node (lf 778333) (lf 792718755963994124) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 6789140486433576091660) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 130851414065166) (lf 2483200005)) (node (lf 1044936280432214152) (lf 1144021519950659638) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630403) (lf 1135019264605519902) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 882802294390292528) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095354028164) (lf 3539277) (lf 1153055656032239652) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 1134990677302820888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 8265042160611307880494) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 1098992668690514000) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 47832446984211) (lf 89620398456856) (lf 107764488110136) (lf 47832446984211)) (node (lf 65424767508519) (lf 9372080980121890029592) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206733) (lf 9298167929425630068808) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363537) (lf 96766150443016) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 237593) (lf 112155286855710) (lf 9003074071839315427408) (lf 237593)) (node (lf 1466523) (lf 9298077833243826683932) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1098963530625744908) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9076626823570268815372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 101165002326036) (lf 2617319431)) (node (lf 59926403964965) (lf 1144019866924638272) (lf 59926403964965) (lf 59926403964965)) (node (lf 47833655336967) (lf 8264925065921484406828) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547845) (lf 1130512370469748792) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435940877) (lf 3309923) (lf 129753513033766) (lf 5435940877)) (node (lf 132503030849709) (lf 7895990173451506008088) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 9371810779537410097204) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 1062977065811017832) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386017198214) (lf 1080953530968047640) (lf 1153051259327840312) (lf 963870386017198214)) (node (lf 135801968418983) (lf 7084324429206577840156) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443400389) (lf 698134917183275016) (lf 16443400389) (lf 16443400389)) (node (lf 16443662515) (lf 8707745983091911983112) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 810742501865848876) (lf 17181884534) (lf 1351717)) (node (lf 8389107741) (lf 963864884028997662) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1130534357884059662) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 8707908114877520871436) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1122313) (lf 3359031) (lf 101165136543766) (lf 1122313)) (node (lf 103915728511117) (lf 1080987068958376032) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 8855301941074556616748) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1130517868833275972) (lf 15638257831) (lf 15638257831))) (node (node (lf 663601) (lf 3408241) (lf 9076626843361478115376) (lf 663601)) (node (lf 12282388627) (lf 7896026202248525037592) (lf 12282388627) (lf 12282388627)) (node (lf 16040730827) (lf 8265042165009354391606) (lf 16040730827) (lf 16040730827)) (node (lf 16175194343) (lf 6493884492663606050824) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122707067016) (lf 864776894858919964) (lf 135253084520516) (lf 84122707067016)) (node (lf 4362543157) (lf 9297942725255005323292) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 1130517864806744072) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800679) (lf 130851011411976) (lf 8523800679) (lf 8523800679))) (node (node (lf 10847144912192639614982) (lf 810743601377476654) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309039) (lf 864790088797028382) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1130500274499485732) (lf 1843423) (lf 1843423)) (node (lf 141304358904001) (lf 6494001589552452780046) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 9076626824669780443150) (lf 1204363)) (node (lf 12416491657) (lf 1080971125033140276) (lf 12416491657) (lf 12416491657)) (node (lf 141300197695665) (lf 1080969471201902622) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 16845684774) (lf 1876131) (lf 1876131))) (node (node (lf 3020136461) (lf 3162439) (lf 108862657576996) (lf 3020136461)) (node (lf 91277957943850287122169870) (lf 9297861658262689251352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747592) (lf 9371756733043346669614) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3441021) (lf 135251742343216) (lf 99516071190661)) (node (lf 103916265447573) (lf 8855355973274968883224) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 1153002877594271752) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080563215) (lf 95668450738206) (lf 9076897071433748742214) (lf 2080563215)) (node (lf 417819) (lf 8855301932278463594524) (lf 417819) (lf 417819)) (node (lf 778315) (lf 882790748511567884) (lf 778315) (lf 778315)) (node (lf 206716105818216) (lf 91268860657676) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8707908115977032499214) (lf 10000343173)) (node (lf 7181017131) (lf 918839888039215168) (lf 7181017131) (lf 7181017131)) (node (lf 42336097181701) (lf 1135024762163740702) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 1130517867491098672) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828892453707908) (lf 3424599) (lf 8707655927592038826022) (lf 918828892453707908)) (node (lf 3288719405) (lf 7084324427007554584600) (lf 3288719405) (lf 3288719405)) (node (lf 51132458639373) (lf 9298122879135705120814) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 140754334384208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546404981246148614) (lf 783715955561054232) (lf 8560181064089500958776) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 819740897712521244) (lf 65424633159703) (lf 65424633159703)) (node (lf 16175079633) (lf 9371909871923351961676) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 9076590792574226530312) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6510092317) (lf 123156241842206) (lf 129757942218856) (lf 6510092317)) (node (lf 2056347) (lf 9298122869240100470812) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 738675560569667598) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 7674737324360576057356) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617434119) (lf 3440941) (lf 127553281785876) (lf 2617434119)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 7527082324569524437036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 16845832248) (lf 1892455) (lf 1892455))) (node (node (lf 401423) (lf 3228009) (lf 17181229094) (lf 401423)) (node (lf 12953460909) (lf 9371729699350954491928) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 7896125296833490157620) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298226494919463764140) (lf 1108013062084804712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301653) (lf 1144003925751349272) (lf 108864805060676) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832672917) (lf 698139315229851656) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348923200854310916) (lf 878307491996762156) (lf 1153052362329145452) (lf 10773348923200854310916)) (node (lf 16980123837) (lf 1144008871808172062) (lf 16980123837) (lf 16980123837)) (node (lf 1810589) (lf 698140415546802196) (lf 1810589) (lf 1810589)) (node (lf 141304358953199) (lf 9003074034455920082956) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10268778631) (lf 3359035) (lf 108861718052886) (lf 10268778631)) (node (lf 130303739076749) (lf 1135039055815114819) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1130531062973005892) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3506545) (lf 8707746005082144538672) (lf 12013707411)) (node (lf 1482805) (lf 9371765728147973521432) (lf 1482805) (lf 1482805)) (node (lf 14027382927) (lf 9371864823832450269238) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 9076428662987640897544) (lf 16175194287) (lf 16175194287))) (node (node (lf 237595) (lf 918820090991370268) (lf 9003074065242245660740) (lf 237595)) (node (lf 12416639157) (lf 7527082315773431414812) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248573974) (lf 1062934733338279944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975031351) (lf 8707908112678497615880) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282290311) (lf 918841538044854318) (lf 12282290311) (lf 12282290311)) (node (lf 8523341871) (lf 1008905279020367902) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 16845668388) (lf 2089183) (lf 2089183)) (node (lf 141304224555201) (lf 9076545759876487626766) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 1157564758318907584) (lf 8560081961807954444302) (lf 155653)) (node (lf 12416508069) (lf 1144009973803499566) (lf 12416508069) (lf 12416508069)) (node (lf 12819292335) (lf 900819985864507422) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 1071946881670430756) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490004101) (lf 3350935) (lf 134150485868566) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 702645106767003672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 9298077842039919706156) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161893) (lf 1130538759554515012) (lf 7584161893) (lf 7584161893))) (node (node (lf 1220629) (lf 3408249) (lf 114361021104176) (lf 1220629)) (node (lf 31339638464533) (lf 8855301930079440338968) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 9372026953419035902006) (lf 13624729743) (lf 13624729743)) (node (lf 140203773452463) (lf 7231763262812585050120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 1008913529384468508) (lf 8707800060372300988486) (lf 1269907)) (node (lf 12953526453) (lf 7379517370382741323804) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 140754333794312) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 6493893502061884063756) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 114358739402766) (lf 7158066364012550996100)) (node (lf 15637815433) (lf 963870381587324982) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620231119024) (lf 1008916274136809502) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 1098969578946330662) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3424585) (lf 134151425392676) (lf 112710479093899)) (node (lf 96218744414351) (lf 819738698689265688) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 9371765740242601426990) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 13959913552) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 1153051258790969392) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 9298122867041077215256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 8855446067257749012544) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488242360368) (lf 7305649318299359805448) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6509813789) (lf 100060054863902) (lf 134154378182736) (lf 6509813789)) (node (lf 1548443) (lf 8265042150715703230492) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 16845471756) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 8707655913298387664908) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 82473304375316) (lf 13221601413)) (node (lf 11745452171) (lf 1008911876090257472) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 1135039055815114782) (lf 13758963909) (lf 13758963909)) (node (lf 15906709733) (lf 1130533260654116912) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879698046982) (lf 3473755) (lf 7674728331454972461094) (lf 9961448981879698046982)) (node (lf 4362477613) (lf 8855211858086892765208) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 8264961099116549947444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 15838961772) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782161559) (lf 918817891968114712) (lf 127555697705016) (lf 118209782161559)) (node (lf 101717107957927) (lf 1008892084880654364) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 9298167937122211463254) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107210014896) (lf 8560117987306438590472) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 303139) (lf 131954482479134) (lf 130857722298476) (lf 303139)) (node (lf 4362575901) (lf 9298239962830412316700) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 882790748645785614) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 8781587004781436207116) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 6494001593950499291158) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 1135019267223158860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503777927) (lf 7527091331768779194412) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 1107986671322202139) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435924489) (lf 3162479) (lf 9076897053841562697766) (lf 5435924489)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 9298239976024551850036) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 1130538762373087342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410069) (lf 774708756574732316) (lf 8560226106682844512324) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 6715398554930970476572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184259220) (lf 792718755695558664) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549875) (lf 114358336749576) (lf 16980549875) (lf 16980549875))) (node (node (lf 12148056197) (lf 963864884029186092) (lf 12148056197) (lf 12148056197)) (node (lf 16980091053) (lf 918829986595848222) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 6124994650483552600078) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 9076590795872761413646) (lf 1204357)) (node (lf 15637815463) (lf 918833290969448500) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 1080963973643681822) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 792724804284579878) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9597722763) (lf 3522881) (lf 6789194542823244169252) (lf 9597722763)) (node (lf 61026184060967) (lf 6715317487938654404632) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 8855446056262632734764) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 1130517868967493702) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182836931263069331460) (lf 3506553) (lf 9002947953457562779696) (lf 10182836931263069331460)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845455) (lf 8265042170506912530496) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 8707502788712033533960) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663780156267462668) (lf 1134996726765027356) (lf 134153707094086) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 8855256896282189807644) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108003719927611542) (lf 1130493675819008012) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 6493920523659648335884) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1153035863346249742) (lf 4630585349)) (node (lf 1044931881714614408) (lf 1135007172595253302) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 614467) (lf 963882476215304222) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 828759098861748272) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3440973) (lf 9003074047650059616292) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 963853888912605208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 8855301942174068244526) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1062963871671484496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 3506559) (lf 1153055656837546032) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 9371954879332323426328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7584096337) (lf 8855355999663247949896) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 91268592222216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 532511) (lf 107215269134366) (lf 9003056057440805912656) (lf 532511)) (node (lf 1564827) (lf 7896125283639350624284) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1062934733606715404) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 7231952416195958210572) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 8707655917696434176020) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1080971125838446656) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 7379481350381815316524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1107982273275625499) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739465) (lf 3490145) (lf 8781587019075087368230) (lf 1006739465)) (node (lf 11216124835161333678124) (lf 7084333434206809341976) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724082829) (lf 8265006135112823734324) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 16846323828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963853893275631750) (lf 1008895936929988632) (lf 135252279214136) (lf 963853893275631750)) (node (lf 101717107859607) (lf 6420241642551826022428) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 9298240000213807661152) (lf 1728659) (lf 1728659)) (node (lf 111830139851395719213236274) (lf 7674728314962298044424) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368227) (lf 139646432993310) (lf 135255903092846) (lf 1368227)) (node (lf 8389107765) (lf 864785690750451742) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130531059349127182) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 129751768203276) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 9002803823975835500566) (lf 11208417415)) (node (lf 130303739125901) (lf 1135024762163740739) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 7527136367765052981292) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 891820488761327684) (lf 16040927463) (lf 16040927463))) (node (node (lf 401417) (lf 3309935) (lf 8707691961886615994416) (lf 401417)) (node (lf 12282405043) (lf 9371756720948718764056) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 8855301946572114755638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 140753998405750) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094462613) (lf 810737553593761820) (lf 129755526299716) (lf 101715094462613)) (node (lf 3825655861) (lf 7895990175650529263644) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 891797947497889800) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 9076734907762302648328) (lf 16443547829) (lf 16443547829))) (node (node (lf 10846928735012479320070) (lf 1080971124496269356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592303) (lf 1135002771930857502) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002337) (lf 9076473702282449567758) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 101164599672846) (lf 1204359)) (node (lf 12416589989) (lf 1008913530995081268) (lf 12416589989) (lf 12416589989)) (node (lf 141300197744817) (lf 918839882200645662) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3227973) (lf 8707691955289546227748) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 7895909108658213191704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044949476249747652) (lf 7084360467899201519662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145161) (lf 1130531063107223622) (lf 16175145161) (lf 16175145161))) (node (node (lf 86321931657349) (lf 3375485) (lf 129754184122416) (lf 86321931657349)) (node (lf 99517816152213) (lf 9371846792941266337816) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159822) (lf 7896125303430559924288) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856913457) (lf 1152999579059339272) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 990895282651873428) (lf 94568939094046) (lf 1153049061244076102) (lf 990895282651873428)) (node (lf 516147) (lf 7527136358968959959068) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1130500272888872972) (lf 761939) (lf 761939)) (node (lf 7986913337) (lf 90169349013516) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 134149948997646) (lf 4630683653)) (node (lf 1400875) (lf 900825483422728227) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1144026463994478622) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 891809493645049904) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3244369) (lf 6789194543922755797030) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1143997876691779608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 9371846805035894243374) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 1130537660848177232) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447049751) (lf 83567380250648) (lf 8560172056890246201400) (lf 47832447049751)) (node (lf 65424767508503) (lf 774704900767727644) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948557) (lf 9371954905720602493000) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 8707655911099364409352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6509797401) (lf 112163272884254) (lf 1153051260938453072) (lf 6509797401)) (node (lf 2056371) (lf 9371864809538799108124) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1130537656284774412) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1153022669072302092) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 8707691946493453205524) (lf 4764803079)) (node (lf 26941055082509) (lf 918844286085726280) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 8855220876281263800364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 936849887965347896) (lf 16443547813) (lf 16443547813))) (node (node (lf 122889) (lf 3342691) (lf 130853024677926) (lf 122889)) (node (lf 12953460911) (lf 8264925054926368129048) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 7527172400960118521908) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167084) (lf 1130533264412213352) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870385950048390) (lf 1080947480969371672) (lf 1153052358839484472) (lf 963870385950048390)) (node (lf 135801968418967) (lf 7379472334386467536924) (lf 135801968418967) (lf 135801968418967)) (node (lf 14161584277) (lf 1130480481410842632) (lf 14161584277) (lf 14161584277)) (node (lf 16577880275) (lf 1153029265873731592) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078338053) (lf 819749701120606252) (lf 8781713156148537688168) (lf 29140078338053)) (node (lf 12953559221) (lf 1008900880973791262) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1130537656418992142) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902398014) (lf 9003056020057410568204) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4899020805) (lf 3408183) (lf 8560117995003019984918) (lf 4899020805)) (node (lf 130304812916909) (lf 1135030262339436640) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 9298023798844391161900) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 13154607172) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457404407816) (lf 3441009) (lf 1153022671488221232) (lf 10035389090457404407816)) (node (lf 16308953267) (lf 8264961083723387158552) (lf 16308953267) (lf 16308953267)) (node (lf 14027415695) (lf 7896125297933001785398) (lf 14027415695) (lf 14027415695)) (node (lf 132507192058031) (lf 7674476113383164837896) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101165338640532) (lf 878307490923020316) (lf 17181474884) (lf 101165338640532)) (node (lf 3825639449) (lf 9371729701549977747484) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248672326) (lf 10402988040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523800663) (lf 134149546344456) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282355879) (lf 819750800632234030) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 900818886352863262) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 882795697320525860) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 6789149494732342476814) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335435) (lf 3178761) (lf 1153022669206519822) (lf 1335435)) (node (lf 15637880997) (lf 1135006073083625524) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 1135012667535654942) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351))) (node (node (lf 5167620109) (lf 3293511) (lf 114360215797796) (lf 5167620109)) (node (lf 91277957943850287122137102) (lf 9371648634557661675544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249731208) (lf 7084369475098456277038) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1098987171132375110) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876933) (lf 3473789) (lf 17181311024) (lf 10268876933)) (node (lf 134702591025317) (lf 9298077831044803428376) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 8265105220901695832128) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 6493929528659879837704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572064459407374) (lf 95662008287262) (lf 1153055658313941062) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 9298023790048298139676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 891797947766325260) (lf 778267) (lf 778267)) (node (lf 1693418338862825528) (lf 8707610877302113878028) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 9003074035555431710734) (lf 11074084997)) (node (lf 3154468875) (lf 918839882200670272) (lf 3154468875) (lf 3154468875)) (node (lf 11953940561512800755778) (lf 1144031961552699422) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693605) (lf 11812429872) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3490135) (lf 9002803832771928522790) (lf 1171471)) (node (lf 62125695688749) (lf 7379472332187444281368) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551661581) (lf 8855446057362144362542) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 15570108443) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 810737553325326360) (lf 8707755016679445807160) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 864776894657314844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 8855446073854818779212) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314385) (lf 1153018270757289992) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 532505) (lf 123151745310750) (lf 130857453863016) (lf 532505)) (node (lf 9224227824150015983770) (lf 9371909845535072895004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 108861046964236) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 129752305074196) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 963882476215304259) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430052551) (lf 8264952087519248678956) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167))) (node (node (lf 663567) (lf 3178861) (lf 8707908129171172032550) (lf 663567)) (node (lf 16174686381) (lf 6715425574329711493144) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 8855355988668131672116) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 1130538761970434152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677910025) (lf 1143997876692082712) (lf 8560181070686570725444) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 8855211860285916020764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443482261) (lf 698140414741495816) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927598900822020) (lf 900827139401121836) (lf 1153055660864077932) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 810743593928343582) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 792718756500865044) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 1153051256375050252) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110511187370119) (lf 3391803) (lf 8781587010278994346006) (lf 110511187370119)) (node (lf 130304812884109) (lf 1144046257687216240) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874249) (lf 9371846803936382615596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1062957274601717828) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3359091) (lf 9076680886557006659632) (lf 14161191059)) (node (lf 31339638579237) (lf 7379562404179991855128) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845521) (lf 8265105215404137693238) (lf 16040845521) (lf 16040845521)) (node (lf 17114718443) (lf 1152998479547695112) (lf 17114718443) (lf 17114718443))) (node (node (lf 253979) (lf 918841536836894748) (lf 1153051260133146692) (lf 253979)) (node (lf 101717107974297) (lf 7896017197248293535772) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 1130533257969762312) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 1153049057083326472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059360903) (lf 1008901984982138926) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 1080962874132037662) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1044925283906158628) (lf 1843297) (lf 1843297)) (node (lf 141303419248833) (lf 1153012773601722382) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1157563658807279808) (lf 8707655914397899292686) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 819754099167117364) (lf 11208532105) (lf 11208532105)) (node (lf 17114325175) (lf 918834384642424862) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 1098968479434702884) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490135177) (lf 3375425) (lf 135249997512726) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 6346382606463792283672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 9371864818334892130348) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161865) (lf 140750642962500) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004465171) (lf 3424633) (lf 8560226095687728234544) (lf 29139004465171)) (node (lf 64325255864357) (lf 9298023787849274884120) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681615) (lf 9372080996614564446262) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 7305550239107557474312) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 1080953531236483100) (lf 127556637229126) (lf 1269899)) (node (lf 106115288703129) (lf 7527091322972686172188) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951430) (lf 698136016963354636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050111280365782) (lf 7674485122781442850828) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1089541) (lf 3522833) (lf 8560226076996030562318) (lf 1089541)) (node (lf 15637880969) (lf 1008906383028650038) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620096901296) (lf 1080973869248479262) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 1130537658029604902) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3490121) (lf 135250937036836) (lf 112711552835723)) (node (lf 105015105872015) (lf 864774695634059288) (lf 105015105872015) (lf 105015105872015)) (node (lf 1925323) (lf 7379562416274619760686) (lf 1925323) (lf 1925323)) (node (lf 62129722712109) (lf 16846028880) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1237015) (lf 3408255) (lf 9076870037741356564528) (lf 1237015)) (node (lf 9002857885867424759956) (lf 9371909843336049639448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 9298167925027583557696) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 90169080578056) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 253977) (lf 105557411520542) (lf 135253889826896) (lf 253977)) (node (lf 2056381) (lf 8855337961075482624028) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 9002803818478277361676) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 15772016811) (lf 1008913531800387648) (lf 15772016811) (lf 15772016811)) (node (lf 15369609413) (lf 1144052852273938462) (lf 15369609413) (lf 15369609413)) (node (lf 16443580645) (lf 1071953478740197424) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3490139) (lf 107763280150566) (lf 11745222795)) (node (lf 62126769446957) (lf 9297933715856727310360) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114897932) (lf 7379562419573154644020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 16846258284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145171) (lf 918841536568459288) (lf 129754720993336) (lf 118209782145171)) (node (lf 135802102669491) (lf 1080949679992324124) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 9371954913417183887446) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 8707691939896383438856) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 138549404860446) (lf 134156257230956) (lf 319523)) (node (lf 8389140541) (lf 783720896249823262) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 1130511268139532302) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 9002947933666353479692) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 91269531746326) (lf 10134610055)) (node (lf 97318390292621) (lf 1135019264605519939) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 9297978762848117375020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 1107986673805738040) (lf 7449927719) (lf 7449927719))) (node (node (lf 401421) (lf 3211631) (lf 1153055656166457382) (lf 401421)) (node (lf 3691421747) (lf 8264952076524132401176) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 7379562420672666271798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666995246) (lf 1108019659154571380) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759285257) (lf 878296495806578716) (lf 8707800059272789360708) (lf 31337759285257)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 134154513055892) (lf 1130500272620437512) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443662517) (lf 8560226073697495678984) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412526040113556504708) (lf 1008900885470511148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 963865983540641822) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 1071941933398343700) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 6493929531958414721038) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1153018271159943182) (lf 1335429)) (node (lf 12416508041) (lf 918833285130903604) (lf 12416508041) (lf 12416508041)) (node (lf 4362543153) (lf 1135007169977434142) (lf 4362543153) (lf 4362543153)) (node (lf 140752589652176) (lf 1130504672680280102) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11476770955) (lf 3547567) (lf 96768029491236) (lf 11476770955)) (node (lf 61026184060943) (lf 7084252369413516525592) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 9298167914032467279916) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 13288824902) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 3539321) (lf 9076734929752535203888) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 8265042148516679974936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978771065159878) (lf 8855337980866691924032) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856946281) (lf 8781289765007005958152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103914386137229) (lf 1134992876326379548) (lf 135253218738246) (lf 103914386137229)) (node (lf 516157) (lf 9297978754052024352796) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 747682759690207244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144050110474928310) (lf 9002677717688710758412) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 127552879132686) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1144014371850010678) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 680003) (lf 1008918473160097822) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 828759096714264624) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552966797) (lf 3457357) (lf 1153051257985663012) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 1008889885857398808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 9298023799943902789678) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1130533262801600592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 3539327) (lf 1153056756349190192) (lf 47832447000599)) (node (lf 1499191) (lf 9298239960631389061144) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078755400) (lf 8265105225299742343240) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363561) (lf 6789194527430081380360) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 794655) (lf 109955994902558) (lf 9076843033735778336848) (lf 794655)) (node (lf 2056383) (lf 8265060165114212745244) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130533258238197772) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 101164465455116) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3227943) (lf 9002803822876323872788) (lf 1105927)) (node (lf 26941055131685) (lf 1135012670153392192) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1130538758212337712) (lf 15906676933) (lf 15906676933))) (node (node (lf 122893) (lf 3514795) (lf 1153035864956862502) (lf 122893)) (node (lf 11879702701) (lf 7379481339386699038744) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 8855301945472603127860) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 16846340214) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386017198226) (lf 1008889885857701912) (lf 17181376568) (lf 963870386017198226)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 107761266884616) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 783720904101576748) (lf 17181818990) (lf 1400995)) (node (lf 4094009373) (lf 900814488306286622) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 1062934733740933134) (lf 1843421) (lf 1843421)) (node (lf 2089087) (lf 134149814779916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 9076590800270807924758) (lf 13355901063)) (node (lf 97318390243469) (lf 1144031961552699459) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 7896071249239915102252) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 663561) (lf 3342703) (lf 8781478938181588418608) (lf 663561)) (node (lf 12148170899) (lf 7084369463003828371480) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 9298023804341949300790) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 140754334695542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462601) (lf 819744752848519196) (lf 130855037943876) (lf 101715094462601)) (node (lf 4362543159) (lf 8264925057125391384604) (lf 4362543159) (lf 4362543159)) (node (lf 47834326425623) (lf 1130512367248523272) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980596) (lf 127552476479496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10847144912193109418018) (lf 1135001675037114412) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592287) (lf 1144009971319816222) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1130494776941264932) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 6493992582353198022670) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8781478919489890746382) (lf 1335431)) (node (lf 11879620745) (lf 1080962877555081268) (lf 11879620745) (lf 11879620745)) (node (lf 141300197728441) (lf 963875879145439262) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 936839992360697894) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 9076626836764408348708) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 8264843990133075312664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 7527082325669036064814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 1062958374113345606) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339658901) (lf 3391869) (lf 130853695766576) (lf 99516339658901)) (node (lf 134702322573477) (lf 7896125281440327368728) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065127054) (lf 8265060184905422045248) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856716849) (lf 81372987424776) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990895282651873420) (lf 94562496643102) (lf 9003074066341757288518) (lf 990895282651873420)) (node (lf 516139) (lf 7896071240443822080028) (lf 516139) (lf 516139)) (node (lf 761931) (lf 828747552983023628) (lf 761931) (lf 761931)) (node (lf 7986815033) (lf 9002749775282748817420) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 135249460641806) (lf 4630814725)) (node (lf 3154485291) (lf 900825489529700416) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 1008923970718318622) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130512369932877872) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707914) (lf 3359063) (lf 7674638259462424887334) (lf 918828892453707914)) (node (lf 1450033) (lf 6420241640352802766872) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 8265060175009817395246) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 1107999867945271376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832446984199) (lf 107212584501272) (lf 8707746009480191049784) (lf 47832446984199)) (node (lf 30239992635415) (lf 783712100156686364) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206729) (lf 9298239987019668127816) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 8781442887394336833544) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 532509) (lf 117653516083230) (lf 9076897076931306881104) (lf 532509)) (node (lf 1400987) (lf 8265105201110486532124) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1107970729880502284) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 7674728317161321299980) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 107762072190996) (lf 2617368583)) (node (lf 59926672416805) (lf 963880277192015939) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 9371729710346070769708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1130517868027969592) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457225) (lf 3178857) (lf 134151559610406) (lf 3288457225)) (node (lf 16174686383) (lf 8855220865286147522584) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 8265042163909842763828) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1130534363923857512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 9076897063737167347768) (lf 1253401)) (node (lf 135802505322663) (lf 7527046286976412385308) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443400341) (lf 698136016694919176) (lf 16443400341) (lf 16443400341)) (node (lf 16577880243) (lf 7674737322161552801800) (lf 16577880243) (lf 16577880243))) (node (node (lf 55528894341157) (lf 864785697394393132) (lf 9003074085033454960744) (lf 55528894341157)) (node (lf 12953559213) (lf 1080958476085461022) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 1130538755930636302) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 9076842996352382992396) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4899151881) (lf 3424567) (lf 9076626829067826954262) (lf 4899151881)) (node (lf 130304007577741) (lf 1144037461594194016) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3457393) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 16308920467) (lf 8855256894083166552088) (lf 16308920467) (lf 16308920467)) (node (lf 14966988999) (lf 8265060179407863906358) (lf 14966988999) (lf 14966988999)) (node (lf 17114734831) (lf 76974940848136) (lf 17114734831) (lf 17114734831))) (node (node (lf 101165338640520) (lf 900805692213452828) (lf 8707908145663846449220) (lf 101165338640520)) (node (lf 4362543129) (lf 7084360458003596869660) (lf 4362543129) (lf 4362543129)) (node (lf 12617996332616565440534) (lf 16845438984) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523800631) (lf 135249057988616) (lf 8523800631) (lf 8523800631))) (node (node (lf 11745419399) (lf 864786796906020910) (lf 11745419399) (lf 11745419399)) (node (lf 8523341879) (lf 918833285130780702) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 891802896575283236) (lf 1827031) (lf 1827031)) (node (lf 141304224686305) (lf 7674593210272011567118) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597579) (lf 3211529) (lf 7674728318260832927758) (lf 1597579)) (node (lf 15637717129) (lf 1144013272338382900) (lf 15637717129) (lf 15637717129)) (node (lf 9445602264933595545776) (lf 1144019866924613662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887))) (node (node (lf 5167751181) (lf 3342663) (lf 127554355527716) (lf 5167751181)) (node (lf 131403519221931) (lf 774702701744472088) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 7379517380278345973806) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147957909) (lf 3506557) (lf 8707908134668730171440) (lf 12147957909)) (node (lf 134702591025301) (lf 9371864807339775852568) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 8855401031261475225664) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992464) (lf 82472499068936) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080612377) (lf 98966985670686) (lf 127557308317776) (lf 2080612377)) (node (lf 1564861) (lf 9371810766343270563868) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 936833944040112140) (lf 680011) (lf 680011)) (node (lf 206716105818168) (lf 6789194529629104635916) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 1153051256509267982) (lf 13221568645)) (node (lf 11745468587) (lf 918841539252813888) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 1080987063388209182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 16845766704) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154239499) (lf 3359067) (lf 9076590809066900946982) (lf 3154239499)) (node (lf 4362477615) (lf 7527046284777389129752) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 9298167915131978907694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 15570526312) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118207768879251) (lf 819744752580083736) (lf 114361557975096) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 900805692213149724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 9298167931624653324364) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 7231952413996934955016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 794649) (lf 123158389325854) (lf 134155988795496) (lf 794649)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 114358605185036) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 8707908119275567382548) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 1080976071694614604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118210990497927) (lf 8855247897879028072492) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1130534360702631992) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436219407) (lf 3195245) (lf 9003074048749571244070) (lf 5436219407)) (node (lf 132504104607917) (lf 7084360455804573614104) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629957) (lf 9298077846437966217268) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1071986464089030764) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 89620666892316) (lf 8707755023276515573828) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 9297933718055750565916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443285653) (lf 738675560167014408) (lf 16443285653) (lf 16443285653)) (node (lf 7852679221) (lf 8781541966586139164680) (lf 7852679221) (lf 7852679221))) (node (node (lf 12148121765) (lf 918828892922937388) (lf 9076897093423981297774) (lf 12148121765)) (node (lf 12685058205) (lf 819750793317302302) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 891797948303196180) (lf 14832738461) (lf 14832738461)) (node (lf 141304358887615) (lf 9076897039547911536652) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13490004103) (lf 3473723) (lf 1153035863883120662) (lf 13490004103)) (node (lf 6936768500368374268044) (lf 1144046255204073539) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532530700077023300) (lf 7896125292435443646508) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3424627) (lf 1153029268558086192) (lf 12013723795)) (node (lf 31339638579221) (lf 7527136356769936703512) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966988943) (lf 8855401025763917086774) (lf 14966988943) (lf 14966988943)) (node (lf 140203773485231) (lf 6051171642093026263048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 963856087936163868) (lf 1153055658179723332) (lf 221203)) (node (lf 12953526455) (lf 8264952078723155656732) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 1071941932593037320) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 9003074032256896827400) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875364007) (lf 1080959579020197934) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 1135006070465789982) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1130531060825522212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124345056) (lf 6789194530728616263694) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 1106053) (lf 3162371) (lf 8781442890692871716878) (lf 1106053)) (node (lf 15637733541) (lf 864790095440904244) (lf 15637733541) (lf 15637733541)) (node (lf 17114325167) (lf 963870381587218462) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 1130537657895387172) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803497552822404) (lf 3408193) (lf 17181098006) (lf 900803497552822404)) (node (lf 1433647) (lf 6420169582758764707864) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 8855401020266358947884) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 140754334285892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004497941) (lf 3449251) (lf 8707800048277673082928) (lf 29139004497941)) (node (lf 64324987297813) (lf 9371810764144247308312) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907023) (lf 7527172407557188288576) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 7674485120582419595272) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286173) (lf 1080949679992627228) (lf 129755660517446) (lf 1286173)) (node (lf 12416622745) (lf 7896026204447548293148) (lf 12416622745) (lf 12416622745)) (node (lf 999917328870719638) (lf 698139315498287116) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1144050111280365750) (lf 78074720927756) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 8781587005880947834894) (lf 1409359877)) (node (lf 828759099600830600) (lf 1080963977066709046) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 565315) (lf 1135017065582231582) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130538757541249062) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3375437) (lf 17181212708) (lf 95118293049477)) (node (lf 131403384938639) (lf 900803493189894168) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 7896071250339426730030) (lf 1663115) (lf 1663115)) (node (lf 68727060930637) (lf 1044949473161969744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830433718291) (lf 3441023) (lf 1153052358302613552) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 8855446045267516456984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 9371954901322555981888) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 1153011673687425032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4362330137) (lf 105564055535646) (lf 17181573200) (lf 4362330137)) (node (lf 1564851) (lf 9298059818845317169180) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 9076590794773249785868) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 1153011674492731412) (lf 13221666949)) (node (lf 15771984011) (lf 1080969474624847936) (lf 15771984011) (lf 15771984011)) (node (lf 13758931077) (lf 6715398563727063498796) (lf 13758931077) (lf 13758931077)) (node (lf 15638241477) (lf 1098975076504469552) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3318163) (lf 108862791794726) (lf 11745222791)) (node (lf 7583703085) (lf 9371720692151699734552) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082885) (lf 7527136372163099492404) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 16846274670) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145159) (lf 963853888912908312) (lf 130854232637496) (lf 118209782145159)) (node (lf 105015777091751) (lf 1134992876326076444) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761491) (lf 9298239994716249522262) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 1153022668803866632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 352291) (lf 138546787147806) (lf 135255768875116) (lf 352291)) (node (lf 4094074925) (lf 810742494416699422) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1130517865209397262) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 9076734909961325903884) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 6789194535126662774806) (lf 11208351879)) (node (lf 130304007577771) (lf 1144026463994478659) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1130538758749208632) (lf 7986798631) (lf 7986798631))) (node (node (lf 663565) (lf 3244399) (lf 7231952435987167510576) (lf 663565)) (node (lf 3557187603) (lf 8855247886883911794712) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 7896071254737473241142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 1130538762775740532) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3825410057) (lf 783715955829489692) (lf 8781587035567761784900) (lf 3825410057)) (node (lf 35737953558581) (lf 7379481341585722294300) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269451923604) (lf 882790748243132424) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549861) (lf 8707800026287440527368) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368103) (lf 1080958479508570156) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 1008901980485435422) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 16845553686) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 6789077437138304417806) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 7231952417295469838350) (lf 1597573)) (node (lf 15637880999) (lf 963869282075697204) (lf 15637880999) (lf 15637880999)) (node (lf 11806208975238779568176) (lf 1144014369366392862) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3178821) (lf 9002803831672416895012) (lf 13624254603)) (node (lf 61026049810471) (lf 7379400274593406222360) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 9372026947921477763116) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 16845946950) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268876947) (lf 3187075) (lf 1153035865627951152) (lf 10268876947)) (node (lf 101716973740181) (lf 8855337958876459368472) (lf 101716973740181) (lf 101716973740181)) (node (lf 999913480043151502) (lf 9298059838636526469184) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856946225) (lf 9002650693891923230728) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 846763051944411276) (lf 1144003926019784732) (lf 17181491270) (lf 846763051944411276)) (node (lf 499763) (lf 9371765730346996776988) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 82472767504396) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 129751902421006) (lf 4630618117)) (node (lf 1044936280432230536) (lf 1144014369366499382) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1614019) (lf 1080976068271767582) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130504673351368752) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3490125) (lf 9076897052742051069988) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 1080947480969068568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 42336231399437) (lf 7527172397661583638574) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 1130534362313244752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 7305793459875714990136) (lf 47830836371475)) (node (lf 31339772698647) (lf 9372026936926361485336) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 8855446071655795523656) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 7674638242969750470664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6510092319) (lf 109955995164702) (lf 1153049061915164752) (lf 6510092319)) (node (lf 1466539) (lf 8855355975473992138780) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1071941932861472780) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 8707691942095406694412) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1153018271562596372) (lf 1543577607)) (node (lf 24741897609229) (lf 1135012667535679552) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 7895990184446622285868) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 1130511270958104632) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288457229) (lf 3195235) (lf 127554489745446) (lf 3288457229)) (node (lf 106114751783085) (lf 7527055291976643887128) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 9298023803242437673012) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 2097403) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 9003074058645175894072) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 9372081028500401651824) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 8560172030501967134728) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 878297596391964716) (lf 135256305746036) (lf 1466531)) (node (lf 8389107757) (lf 918828887084204062) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1071941932995690510) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 135249326424076) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 7674674279463350894614) (lf 13356032135)) (node (lf 130304007577765) (lf 1080987066810892384) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 8265006130714777223212) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 936856485035114564) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219401) (lf 3375473) (lf 9002839867066505691184) (lf 5436219401)) (node (lf 16308936883) (lf 7379517368183718068248) (lf 16308936883) (lf 16308936883)) (node (lf 14027415751) (lf 9371810780636921724982) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735783) (lf 5239505895649074839560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094446217) (lf 864780749122306076) (lf 134153572876356) (lf 101715094446217)) (node (lf 3825655833) (lf 8855220867485170778140) (lf 3825655833) (lf 3825655833)) (node (lf 52232641372183) (lf 936833943771676680) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543))) (node (node (lf 10847144907794593103878) (lf 1144008874291871788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523358271) (lf 819754091852234782) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 792723704772952100) (lf 15101321431) (lf 15101321431)) (node (lf 141304358904033) (lf 90169483231246) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 9002839848374808018958) (lf 1597575)) (node (lf 15637815461) (lf 1080962874132160564) (lf 15637815461) (lf 15637815461)) (node (lf 141300197728433) (lf 1008911876090232862) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 1130517866820010022) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3342661) (lf 107763145932836) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 8855139800492854706200) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044945627757707400) (lf 8264952088618760306734) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537345173) (lf 3416479) (lf 134152230699056) (lf 10537345173)) (node (lf 134702322573461) (lf 8265060162915189489688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978770662473870) (lf 8855355995265201438784) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695729) (lf 8707529810309797806088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8117414155484147122316) (lf 107213926793246) (lf 1153051260267364422) (lf 8117414155484147122316)) (node (lf 417835) (lf 8265006121918684200988) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1130504670935449612) (lf 761883) (lf 761883)) (node (lf 7852597305) (lf 7674593209172499939340) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 17181032462) (lf 9463472261)) (node (lf 3020251147) (lf 900825483422752832) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 1080981565829988382) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 936845489918836784) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 96768163708966) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 6641602569237720039448) (lf 35737416622125) (lf 35737416622125)) (node (lf 59929625468997) (lf 8855401021365870575662) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 1130538760359821392) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84022336846697872777953286) (lf 774708756306296856) (lf 108863999754296) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 810733698323562524) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 8855401037858544992332) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 9002803816279254106120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 794653) (lf 123151745048606) (lf 1153055658985029712) (lf 794653)) (node (lf 2056363) (lf 8855401011470265925660) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 140747891376140) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 107761535320076) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 108861583835156) (lf 4764852231)) (node (lf 59926672416781) (lf 1144024264971190339) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 12349300792) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435940873) (lf 3211625) (lf 135251071254566) (lf 5435940873)) (node (lf 132504104607919) (lf 9297942723055982067736) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306960662733) (lf 8855337974269622157364) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368015970476) (lf 1130537662458789992) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910037) (lf 1134990677303123992) (lf 7674737355146901635140) (lf 1677910037)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482309) (lf 1130481580922486792) (lf 16443482309) (lf 16443482309)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773348927599370608674) (lf 864785690951942188) (lf 9003083094431732973676) (lf 10773348927599370608674)) (node (lf 12953559197) (lf 1135001672419213342) (lf 12953559197) (lf 12953559197)) (node (lf 2072797) (lf 140747891392526) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 8781713105571002810380) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9740205143286557491204) (lf 3522871) (lf 107762206408726) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 1135039058432458864) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 8265042159511796252716) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1044942876092203076) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3482023) (lf 107763951239216) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 9297978751853001097240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730823) (lf 9298077847537477845046) (lf 16040730823) (lf 16040730823)) (node (lf 140203907735727) (lf 8707493781512778776584) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101165338624136) (lf 918823944650850332) (lf 1153049061109858372) (lf 101165338624136)) (node (lf 106115288719541) (lf 7379508363183486566428) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 1130531058946473992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 17180983304) (lf 7986667575) (lf 7986667575))) (node (node (lf 15503581351) (lf 900827139535339566) (lf 15503581351) (lf 15503581351)) (node (lf 4228243487) (lf 963869282075574302) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130512369127571492) (lf 17114587351) (lf 17114587351)) (node (lf 141304224686273) (lf 91268994875406) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 107761669537806) (lf 1335443)) (node (lf 12416589961) (lf 1144013269854871604) (lf 12416589961) (lf 12416589961)) (node (lf 1153027620231151800) (lf 918844280247222302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3375433) (lf 129753378816036) (lf 42334217805837)) (node (lf 131404458762415) (lf 783709901133430808) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679563) (lf 7896026214343152943150) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 140750777180230) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312389) (lf 3539325) (lf 9076843016143592292400) (lf 10537312389)) (node (lf 134702322458773) (lf 8265105198911463276568) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192781) (lf 9298122889031309770816) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8707538817509052563464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 253981) (lf 98960543219742) (lf 129756331606096) (lf 253981)) (node (lf 1548467) (lf 7527172387765978988572) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 1130517865075179532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 206716105719864) (lf 7674638245168773726220) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 1153052356020912142) (lf 10000375941)) (node (lf 11611234443) (lf 963875879145463872) (lf 11611234443) (lf 11611234443)) (node (lf 11953940559313576148996) (lf 1135030259721961502) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 1130531061630828592) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239495) (lf 3391835) (lf 1153018272770555942) (lf 3154239495)) (node (lf 62126769446959) (lf 7895981166252251250712) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344237589254090412032012) (lf 9371954891426951331886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 15570264168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615582834823) (lf 864780748853870616) (lf 9076734934150581715000) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 918820090991067164) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 9372026965513663807564) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 7305739390291907379208) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 794689) (lf 131952334995486) (lf 135255500439656) (lf 794689)) (node (lf 4362575925) (lf 9298167905236374257692) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 792718756098211854) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 8560226075896518934540) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 9003074038853966594068) (lf 10134560903)) (node (lf 90673421184014633310388236) (lf 1080976068271767619) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1098979474550980664) (lf 7047274567) (lf 7047274567))) (node (node (lf 106505) (lf 3244397) (lf 1153051258119880742) (lf 106505)) (node (lf 16174817457) (lf 7379508360984463310872) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 8855401024664405458996) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 1130534364192292972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759301641) (lf 85766403506204) (lf 1153030369411907652) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 9371720694350722990108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134155184259268) (lf 1130493675550572552) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389566517) (lf 9076689871766028861448) (lf 8389566517) (lf 8389566517))) (node (node (lf 11611185285) (lf 918828887084392492) (lf 1153056760509939822) (lf 11611185285)) (node (lf 16980091061) (lf 864786790262095902) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 936833944576983060) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 6493920524759159963662) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10268778629) (lf 3506491) (lf 127553416003606) (lf 10268778629)) (node (lf 8707709976289488486564) (lf 1144052854756982908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754491495030974873608) (lf 8265060173910305767468) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908841) (lf 1071964473856475204) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3252619) (lf 108863462883376) (lf 14161207443)) (node (lf 64325255864371) (lf 7896071238244798824472) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040730767) (lf 9298167919530025418806) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 6124958618387998687240) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 1008895937198424092) (lf 114362497499206) (lf 221195)) (node (lf 106115288719513) (lf 8855247889082935050268) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164759) (lf 1130534357481406472) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 1153051256106614792) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486322024707295297670) (lf 1080971124630487086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 1144013269854748702) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 1062939682415673380) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564759124345024) (lf 7674638246268285353998) (lf 1157564759124345024) (lf 1157564759124345024)))))))
set_option maxRecDepth 524288 in
private def p35047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf549344e658ffe1c241ea928c9cbf10bc31687ad0fb615242de4e4780ba143a702c7a323f5376e8858791221936d626e84cd0d9e19342178729039209dc134862d0f5a376c3ed87dd1b69376e3d687fd0e12480c2f88db587761d5c2de474f8c5a1eb43a985bc8aa31334270864d085e09ec3948183030a0e8c1d583b50b62154413e81c9009236d43ec86730e9e18b26dac31b1b6a0394723455189c21b3c125827b0e5209bc2a886590ce619dc33a831b1c0a376c20c8e238e021ffa702ceb11dca38147118e9b1093070c0168635085211bc02d81d9107a2024424889903e21ddc22b45518aa2106416787090fb2376c72f87951dc9376e3cb87911cc915463ff87d9063615446dac7911b63039c75a455181ce3ac218dcdb10f2236d213dc7290c961ef4368827b09ba4b1c3ed860525ca192c39487bd0da21b4c13d84e109ba4b1c3ed87dd0f56154418d88050d0a47a4221855d05b236841d1841b07124ba40c48ddb0e36377a974d2ad17450c6e26e84e10f7a1ca418d844324824b9e6d280e71d4d0c6e3de8729063649a6302880486370f6c1da831b24d14b9632587290f7a1b4413d84dd0da64b9497387ff0fb61812973c7f3258d4b968f487bd0e5220143fe840107aa0b6420d8389255a4b8e5de819f18790c6e1ea831b083209f2970c3eb081d4b7e342911e920b24643ce88139026241221ec4270879114e2148452a5bb243c44c52db8b5216ec27352d9838607623dac7a30f694b5e07280f11f7d4b5602f8086a5a7037c07680eb1f3d4b3e02e80630a1d1ece3d187b29bb303b40758e369ab74b3c6b74d599bb2356c0ab8d589bb305840ad8dd8a5a31e8c1e587b4a59f03c40768d62a58719ac34a474f8c3a18a431587090046031c154806f0a1d0c463d692c284f71ca432587bd0da209ec3fe85cf258d09ee32587290f7a1b4436991e90fb61f7413d8183074616a42db85bb0c0a139c40282750156106c188856109c70e2409143118746106c2db85a9063a158213dc7dd0fb61eac394864b0f7a1b4c36892cf04ea1344271826b04f618142de83bb100a1d3c20d83110ed94b3e32587290f7a1b442ea92caa59b109c319847508794b2e24f84e6a59308f41dd45518f7a1ca426684dd258e1f6c2a885bca58f1ff4962c5f10c094b0e3a785bca5830c0c31a803103b5024611e8091019102e63b487c6816b02d400480b8a57f175422184e6a57b1eac2fb87810fc54aee3b387630c594ae63d287730f9d4ade1e786ad0f714ace2f992b28b2b08f416782ae898313042ca84c4a56b171c35391faa5671eac3f992b188021f92957ca97034a2d12956c1bd036e06b4541480d901a2a540da8b00901b06c40dd8b968f93176c3e444258f521f1c3e4874d0c9618b2211c425073a108a405c005101a202a955c08f099602ca464d1f3119148de1679236a55343a43ca9118a54f101c3f352a58c6a0762951c4050fc14a862a385888aaf15442ab85bc8547024415180c8a53f0bcc1dd529d8baa13a294dc79521ad4a66175835aa52f44f48ce879523494a5681a902d0f2a404a3f3c7ab0fcd4a4e21781c90092008a948c5470b794a3e2ea85bca51b08f413e48e3921e238a27ac4ef09ea15f42de528b9ba2373c2de52898caa01242254895918e225241fc911107d211e07c83ba902320444234095830a0252943c1df00454a1627c84f7055d4a0e0e581fea50303f40a4527f8eaa18b293ec0f7029120c62e98830a4f70f840c95279823e49de0888022a4eb043c08d8022a4e7188c3b65271847a0aba0c9c5d9032549be2ea8560a4db0e24934526b87120f54934c2d9083549760c0925ca4cf1eac2fc87070fc949960e5867d03fd498e1ec8420a4b7060492d482791d2209a46fc8ff11bd49863d487c89123244444848b5924622d242bc91710ad22ee46688baa4bf204c45c52518302494292ec5dd24b70f5c0ca5259912a231c42252578bb613aa92ac3d5245947a62ee91e8a4a3177c92847e18f561f82929c8911222235a928c3e50329493e3af83cb0f6d493634c86d2a46b0b4c91a524b91ea1c82924c86f120e2462490c921124621aa923c23d055549163368694a48708f436681e104fd4906322876d0c3a1a5291fc6110f0d48f6339878691eb248449188ee902b205447a521d879a487291dd1f3122548e60cf8c28a46f0f5420d52278792489a91ac389083547b61c291eca4670ebc159523181520652917c1cd039e0eea916c23d050548ae0a18170a4531ea41f186cf0f95483e3d1920ea44f1e8c2e5875f0f6d20b648b882ca4334864207522583ba0f6c13e486d922e21b2911c433086a16f2910c2e5061547e68fc8724a43f1aa4130521d8b961aa43dc521b8f460dc43af840f0f6a48668fb8886a42f2cf45538bf3242b0f7408a91e4a4270b9419e5211870205d2907c5cb0f6d483608e8176a41720f4904c90f1091222e496840f103320644455205a40a1f52903c299240b24a4430c8f710c1480e20383ff0ffd480614c88ef10bb248c42e51ff81ee008a8fec5470ac547ee39087b923f323c48fbc917122920ce4918832a3eb24ac41cc8cd107147ce4918920a3e30e7c1ad51ef870647b61e9841aa3d70e5413051e9830202b4418c3e10329205e40b8830a3cf0f942ef81938302045c0c951e58302064a8f1c08502ed) (ReplayFast.packedGroup 6 0x6040c7855903293f4e4a5808523563ac416c8267091e123405090031fba3f4a801c2d900fa024480180c89fbb0b647ee5269839607fe33d81fea357123430650258b9e4b12801c3ff246e08341554a97a55e06c454b819f155d16561ff85949fbb3f7488180d90e2640927eec71501b61c448014fd39fa6036c07890069fa7442406c90269f8f16847e3494b891a252c13384830be23f1c302494b8106021403e848d0906252c2d082671f8f1694286494b8eb20f840c0894b085e3f4a133c48d085e01f4041808504ce189c7e38fdd0eb206041f085d91fa73f4c0ca4fdd885e1734302850b0b620f844188fd3814249dc8f24fc784ce1a6434f848d00fa021416c83d504fe0a0c2a78eb10c1b1734962454f81423f1a133c48d085e01f4041808504ce0a7c7e986731fba0b641ea84230c1a108410c837d080209f43c38eb1014218ac3a6854f00453f7614f8fc49fa71234133829f010a3f747e9494b929606fc0de893e929729040dd894a9fbb18347e24fd3891a0a7c0428fc5091a0a7c247807d010a0b641ea8423084208641ff827d1d62028485791aa9d634ab47ee460d87420ea4305c2d908410a7e30685a10c15099e247848d085e01f40418267053e0b641ea8fd3075208fc6ec823d083608641be8eb1215e153c89f91aaa36b174c962492d925a22061cd888d110146b619e892710eb241c43a51ab81922a328ccc7770ee62be289fc6730fb21e1a2a7c54f0bb204442b150af8bb215748f24eb187aa110c7584fd3853e0f5416c82670906123403e8083010a09fc1418fd30142022c04792ad0a1e17c47eecfd5152a067c5564fd5834a06c45a14fd387aa3f1c22180b09f8f3f4c44cc5d923c90a7e133842f00fa020c04288990a1606041f091e5032a02847e38fd304fe0b3416d92770c420a7c38487ab245d3f4e08892929f8f142c1f091e5085e04446ec4fc59df23f140df81ad15493f1677c8aad03562c0277cc1a5037a06ec60b4899810a2262758c27f050a08fc0584ddb8f0e1e141ab85869ab70d3c2c34a8d9bb6036c078900920061e4480548998bb217343ac480d830206523eec7dd0f7f0ffc3844759901a06fc0de81b71519142e28581bb035606d4541450b8a162a340cf8aa48a1706940d88b3a84f703640668f9e84e7022c05842678e521934241848f091a10bc03e8083010a09ec13982671ab61b443df87c1113208643ac86210ce64b142854ddb9bb60364811450b8f821efc3d487291d623be46ec826b0a963f1428585050b793f167d88ddb01ca03647c24ddb9bb644127d8c0db01ce03c47c14ef98f5209f41dd8ef901620064045808f1f62158c2d5850e9f630c3c0914ef98142479407c80228eb31ea49628eb1245e18b42a485631df21d641d780f9061e09f401180a102453be63ec875525921c2244ccee50ce61f6444c4ee5a52e03c476cd2a9222137660e6823f0045356e133864d04e610bc0c08183030a356c01e844b00fa02c494992e49ab7099c6ec8d5a9d9306040c280b089c747bc2714eb18fba10444014e9b866207c244cc709258a200c404c3ff0835154688b80f123451376404889908a90a862a4875884cf193439482730da21efc1f187a9085e09ec13a8267054219ac1108223059a1c243ec84dd0a0a15440c283b10b6e03243ac8e65802a18b226ec4dd1cca3dcc06f80ed1f8939963c9901301b644f226ecf7501be3f3a18dc66908a90a8613382750c9a1ca413986d10f7e0f8c3d4842f04f60a842dd831b0ce60a7c917927f07750c6e18d84dd1cc9115621484549ccb46f473292e889bb1e443ca8e6522910c6e18d8e6509b90a7e14f87dd0e1136c674d8db11df13a6e07380df1ed539962d9842f043e140424c844b0cef011c2b144dd8cee13723edd1cf0f2e452a33bc7db0f2e039c8da44dd9f621e5c7ee42a184ce09d4137864d0e5209cc36887bf07c61ea4217827b09ba0a8473285510cee3b62732c673063746b40738fd4854310bc1508797063619cc8a58e65043e3dd2732c0df1b6303b47e347db81ce44fa18dc42f0aa219dc6d8831a8cef10bc2a885b10fb21c24167860510050a8615086750aa23b943ec82cd0e110a8612582a11dca3f748cc85510cee197c3ed90e285431f6433987090aa20a84424c5b10a1d1f6e0e291b5233242bc214846f00b600b49528eb11079137613382750c9a1ca413986d10f7e0f8c3d4827b09ba1e443ed88490f223f32424c24b04de19dc33a88489c4710a402d8456909319743c890d52316468c42490a28fb710bc76485518fb61c24167829f100648bc1dd85f11cc9137626e855125d63db22a8c21f25d113767e980e72355133617583ba84e7193439486cf09c2133426e855125ae09cc133926905b210bc71192e71d354bae07680df1f7d4ba63c99142a4d310bc3358e9b05b216c493452d789c24b5c88180e71f414b961d183b504f94b5e270855125ca4b5a40dd20910354b96394866b0c9a110c34a52c7891e1a52946c05d01213ac6404889908a91546758855090cf23fc43351fb8d0e07bc75ad20911a93ac626e86cf0e521c049634e5f88f611bc6b64db5847a0aa22a8c55109ba133427086cf0c9a10bc3948db51cbe09cc1338e9b8fb61ffc16787088fb71eac3ed87dd245e0eec732c5bd0eae18b272fce650f561f6c3ee8e5f245e)) (q (ReplayFast.packedGroup 6 0x1a823e3c7a90f8d1f163d487c48f871ea43e144658862119217bc1cf05ed1f2e3d487caa6e70f44907444b885e112a9a8c5f926a1244633c8910a57b101495e526580de4992944c42f251148a62ed9228a6e31354225536f875e0ea41ad536d8a8e1612142c4a70b790a0614083a105094dae37c8744a6d3048c00c80aea6cf1a6436853238c9a4c8a429c88310a54d963ec8788a6c7168c2c2434386860eea9b0c05d010d4d7e24f84e886af19cc1ab51fb838a0a2c38991fa9d6b3ad4343535d893e1432973d3090f0915662ac92e6a6b7071414881ee887f109c21f41f1838a07c2996c1c50cc24cb21abc7d90f0907fe03581cb06ae07fa9acc65f08a94c1e06280229183071498348b98ae6167c45c890711814d5e330930ea6ab18cc32d87130d0d4d4e34d85bca6a31c1c95353218e2e1a1a2c0c5812641141e28385bc922310c4036858308c9233e30788e51222233a9a7c5d50ac5237648888dc8a2b127c2de45118a2216b428a48e791fe239a9a6c2570c7212ec9934139867215c409c9310a69719a402d81c505161a5c0f793498dca4d1e429888311d94d163f785f30c114d0e01e808690f3248c43c839a89db1754276534188021fc4210530f838a4c3a99fc74d0f094cf632186990e4e1b5299dc32f26214ce601c80868ad310048f7427180b609c498845658aca168c2b4427184e2214a99bc3d504f94cd62b5814ca66716cc2d68584a6630e84154532f87fa0d641cf841aa65b0cbc0f8532b8b661612991c42f00864c8a18cc319061e0eea195c053065601da994c49f0a253a6e0e28e9aa64f1a5c3574349868a0d2413253258c3e1884011530da61a226a991c4e108954c862bd85bca63f198c372531d828605d21aac05308a90d461a8835507754c6e48888cf0c1d4c660e280511d37199c74d53178d321b52989c42726254c5612283baa62700ac21f5311838a19a40f8530f851207ba40fc56b0f150cae40f82719106227418d426584e209941dd4137838a05741978137065607c2986c8c710a14c2e2d684e4a613188c3845307851607ba2c6c4270c7a10fa2c5c58b0b561632982c74d0ca218b21b0c67900c611921afc35f074e0d82981c0371fa54b060e192c090530714414482191fe2082474c00b000e0522427c0070295206e0e281ef103601da414c66100b207c209cc1390657213c4748828864f0cac1cf8326a60317d422d8584a5ff173497ec5ef0c094bee08b85d90ac54be629c92f78be2182297ac53b252d4bce2fc86f50fbd499e2039266a5e3122c323869482a3054466783cf18ad05461e283bf0782317a0a6c15100260532972c49f0a1d1b6e07b81228daf1b6c30986d6a4ff1e8c2e3809d256e1ab4130885b9236131647b885a84cf021424684c504ce4b9414f841724fd24563af87b5122a246c48b88f711e2216c39080e704c14bbe11a829884cf1314042826725cb4b947e252ed8caa0792975c5d903214b9e2a985bca5cb0f5c75852a98d321c22772c08b015d22c63a6876c84cf1314133848f091a020c14f92e50ff210541e98ee511622a363a686510ed922c645892a915194b96246808524fd4aa6045902501654a5e2e68604a19b433458181ab155d1316246860d098949fe8da850a927f49fc49f81ab126149fe0d281bb134d43360d281bb183141f620183589163468c06d8825899e404a3c6c0f70295137e30886130e11133e8168797206513161338483091a01f4041808500e21e3410f82091d6249fc15a84371f8a0b4c16f8fdd24ee209420984c51f8a0ff41d69277099e138426f87c923ca49f445881a5037a153c61f86a9239122c696b92a9219a41f48a0902b065e03045514825a4ee3f7421b84c509be4a5c8f244c5a5ae025c059808f25ce4aa426281ad0182153c58b80f30d562094260888d116113169738aa9155a2a742e086ab25ca1312973c1a5037a30b42a785230d561304972c8a9122e23c439086dd0a214b5e96481a5037a2f9a964cad3255f06b454f5297830210bc26780a30a224a5c2d7850ea52f48bc94b8022a553036c295854f155a2b4c28785f90a2208d41fb85e116561b74902c2990f4a481294bc0f907761a7c124527f9d6206560c08194a357137446a51a3a34646720ecc1c3005a09640ec51a3a3461e5c89e478d891a1e3454641958bb206527d8c74d227d2a3654680e701e23e82546d10301ca3ef213dcfb104f63e140728ffe8f1b099c247848d00fa020c042878d1f8a0ffc7588fdd0bb22a327eec08b01912a36546844301652a36758840107fa0eb41d5808f215e2a343c48fdd200717d42de4fdd8a8e1e223c6c2670906123c246807d010602143c64fd3811602ca3c6c78d1f89252e3d587a910011e368f7841b06fa1e344a58eb10302110c05990af0032006c0458a8d0f121eac801494b9d62252c7e98fdca0070eec3aa82f69fbb151c0a485869fa706042d585a10b5e479491783bb24fa0bdc3aa858a9297060400c854d0166137c8f280f701f2161c2d783ba8f1b10bc0e6808d0046044405747898f1218743c6454f958206945e9411182222262133d1ab12960f5416c8267091e1234217807d0106021475890af1fba153c0508fd3200649dc3a387f1151a17648f28111004618ac0e586210f0e0df41145277a4ee2c9c0d68aaea4ef06940de8c3c9fbb) (q (ReplayFast.packedGroup 6 0x1ecc41690258a624092a3dc7b90f6a172c3ad875f28f551d61c894748f67171c353888d0f661ee43ad83d128f72ddc669c11d064920b68fb882d173e4dcc91383d10b96062c3ad8cd302060c92a3cca8f07aa064aa3bc067004551d616080c1053151ce371945ca8e301e4118541d8c2a5072a34c5f10c0d443e2919230951f0f540d29467161e443c1678acd033e06b41fb80c1151e2c340c091e9282e174c8f28b0904ea0d2458985ed0dc651c43fc87d5162224942e391f728d151c65878b090a46498458886a72366476427f903c86930f543d584010be61fcc13287e3083e1d5407c830f06920bda887c1a5221e51be0d68b0ca21f0694a33910f28db067c547546b8b9a1822887c3d528962c4c2f683fb161e47a42e98b090a46443c3fc8b110b8e51a448991f30faa50dc3718aef159a0df491b5469911a2b7ea248adea21f512c589842107fe2b3437180c10582403489384ff221d519e0d2819f035a2a3c58694658ba65162a31c6c524c1518648e88af0bf9517e3ba833ca8bb492c3ea545b9152130aa2cc7fb25f1515e0d581bb154d515661286a7183d514e1fc83fb17c14926924830aa8a324948fb888ca89f106ca26c3a904fd512e20087f30841512609091e497871ab45e15447a4761edaa22c79d2887204c4935441a47650daa1fc3ff084150f61ff82aea877174c9c854398ef21f4aa1bc3f50eea1f4aa1ac5ab0abd50ce1728878a86317bc303542f8b9a181aa16c813123150ae45d892aa853229448e54279232204c3d0542584fa090436854238ac6157ca10c0472641507e325876d283b188c368541b87f6066c3e981250ede0d72a0cc1f30551505e2e9925aa82b06745d254138ba62032a08c3fd06fe107aa07c1690f194e162449384a2f319143239178a81b218414c51ff80ca47faa05c66903dd502607c82f6a80f198431a871b0d0d4e6e2b5832d27355016435830aa80721e442a8260a80313dc274443f8c8210fa9ffc3bb27fb1d4417b53fb916e15ca9fcc63527c54fde0158076a7eb0a449bb53f38c8e122c487c043121d4fc6456859e8a0f140c28348c18cca23029f5c30527d54fbe3228694a7db190421e53eb8c7e076a250c4a10d414fa6175835ca7cf1c6c2378686a7cb0ff48f75253887a494c34353e3805a094c96c403380660c0c0ed53e18ad611629efc059065e07c29eec5a10b114f6e08e91fca7b320fc46b8686a007151c80153d78b5618129eac8971022076a9e9c05b0cd223029e8c54b02014e3e335938ea79f0f5420d93cd87520a0a9e5c5f50b094f2641f81daa78f002406453c5a6f64dd29e1c11507ba4f062ee91e4a77f04541ee84d923c910fe01a843ea77b19a402d828b11394eee1bf841a84d70eec135869d8d3a4eba43dc4c510f54ee61758320a76f091431653b58202008a9d9c28d0dc94ec630d86d08d3f1a7c9d7c08d04914eb609d8022a7574e849ba53a9880210829d3c5dd27214b3625892cc8f8717443e1532d80b24cb29d2c31d0abd4e8e2e68560a74323549cfd2dd06354e76196878aa69b00bc9a6539b83e24c3422b5399a41207c29cbc03d272b191c225539380c6021a9c8c3d723c94e3e3968694a67f19b499f538d8bba06429c5c5610b66139a9c4c5ad0c094e1e22586510ac54e16031924ea707128c04a4df59bea37dc2de538180be052a9bfd25326e94df69ba863300664dee46b9379912210fa9abc05526ad4dde33081eea6eb18cc3435371a61a4c429a6c4b325994cee02b92b6913b227418d53218c9a112a982c5ab0b66143a974c7fb08454b9e2e98190a573173c30452b7863619a4144889d913a214c0f752b5a13211a484b52a58be24b9294dc19f174549fe33e8464a49f19bc2325243a136036c7f74ddb8cf6376a09bc661026d206e028881aa4631e8c95a51fb8cc247ea90fc6312641487633992e68273016c09c4fd5879e49fa491d29b2181245e1e7921e921f10bc9b849078e1e4d3247fc42f260923f602d933a91f71e4497448f783864a92469c1bd1fa923463d192b681731ea405c48cd8bd24ae2465c5dd24611eee3d187ba83af070c0eb41db8386076a0c5c179031510ee213843a8883109c220419b82f6066a0f5c1c503d5115e214845683df07140f741ed838a07b23e8c7a50fa11f5e3d287d68fa71e943e947cf8f4a1f3a463c2cd248523163d1921c911b1e8c92747b78f461eda22cc42908b11ee63d187b88fab1e943ea4877911a21da43fc8cd10fd22be46688ca914b23344574883919a2292434c88310d1203e463880e9137231c44d48ad91ee22b2411c8f71045230e48388c29147241c451486f920e21ba43ec91710f9201e48b88069153245c454474b92461d2a45ec923117921c64918870916723fc4594005921e00123a5c8fb0e95230e47e874a8c1f234c30748bf91a2183a2cfc8c30b3d22f645e859e90ff23142cf487d917e167a1cdc87f073521ee43e839a900f21ec1cd4005900e0012407c80f00094bae0c092eaa623016c988436188620d82976c1c925d90a863d682a083b318ec0ec52f38f564bca18dc05b06351f263d487c8a46f0ffc91b52b18f564ac2151c067054520c60c088308203060c0804249839a09223efc7ab0fbd1f8e3d587e28fcb1eac3f2418f8302063a0c8c1810321065e0c0819683cb07240f246a18f5e) (ReplayFast.packedGroup 6 0x30943d98c11037a308c3fd81b1167a53562e992f8a68b14fc2e79344a8a71fec910c5cd2861334e0828bcd29d2309c3d98c1119a64884a6a540d8b221ee2910c3650d520f3c3af87b5123221bc1c4837d154e300c9108103020e2cf444cc3d711314ae626185990bf947ae1cb830899a704145e687b318224ae466994f708360ffc200940c99a7334c61487b318224ae40828bcd29d2309c1eb8b3d118a246c262891310ba47cc1d0839d073e1aa41e79503180653ac1ad876f28a60aac36e87d1058e02648f5545397c2514ca83c6e30fa153ae0f381f317c2514c11a82bb29d554160f982aaaa07334c61487b318224ae40828bcd29d2309c1eb8b3d118a2464409886f122621c41e98bf3079e0b941fa875f06d61dd4184879b0676074433f81e70451334e3d98c112572108c1eb8b3d0fe6334aa80c3a1073a0e7c0f982ab0fb20d6aa7fc2e506d60c22a7ec3d7083d4ae615a87b318220b4c5f092b917e653f4a06d40d185153f63d98c11080204145e6823529d2309c35483cf29fa107c1eb8b3d118a026448d84c529cd53f6a748c27020a2f347ea8c1f079e1ecc60887f31846170c0db888d167a246c92e84c5012e098295cc105179a2f8411a94e9184e1ecc60882f907a64ae47ea8c1f281a30a43f98c23037a485e0db8b3d0bba485aa06c105179a2f8411a94e9184e1aa41e786e328a650342c887b91c0a244c06d885d05314ae60828bcd046a53a461386a9079e1ecc608841f07ce100461486e31faa307ca0685e10b2217947028c230a324ae2a06c6e30faa517449480db281953ee3fb94f985be108aa7bc2b50576106c1ff8be0a9eb194c32787caa9e70ffc1698420a9d31ecca748c23182253c63fc94ef8ba251a2a76c3ff05ae1082a75c6e3052953a63d98c1107b206dc59e8193037a2a9aa73c23505760982a2bc5d70f8d1ece0829457036a05540df8b3d1846174c90b83710f65539635685c70f75538e1f29260a8c7171c46847b3979a0b0ca7385d30f661a8ca728c1f28c6309c1f291e50f961574298849f09c9518e1e086a9184a14fc9a28c2907de103c442888723e647dc446859125fe518a3d9d4e3012e49443d954e78ebe539aa71c5d329c6040c8f283e50f67309c3d992d0a9cb5394a73d1e7184d538e1e094e2a9cb171c44686ad0f65538ea6c8887081e0e541c994e184c20c2c4378858a9b3215c43694d8a9bf0e5c1268308a9bb0f041628917072a486aa6dc3930615536613083970615504e3fa92f88f670f0448c891b123e21bc2628819081e0e541c98261012e504c97383dd02062fcc3af830a820b04143d99456a9af07ec83e47b38f6604140da927b16791ad636086b50c59527e1f794818bd25202a31c7d30ee630829ddc3ef0fa50d2629c829e820b1ecc1a48b3d020a334e0db8c22935b0ff49dd41058f66527c6148349167a30441ea8cd3184e1fe4a3185d1184a1f1c3ad8105180650440d88aa6820b50fc5f086e328a61e944d789ad04961dd43e88925124e21d4409810517e60e0ca3c410590da05e41e482e506d6201c184830b06761e6c11d8031020a07a43418005107a4b62a6ac38317e5534e3af94b499a71ecca4f8c2906922cf460881b1154e534c669947d1849334e1ea8389246e106c5f09453074e0ff43718c030eea1f4449291f726e6489c3ad8cd317e5534e3d982d91821527e3d98c1107aa534ca4f8c22a9a71ecc1a4945b836e2cf21a4c7b3182217643d9927b154e06f4611834928d15156a2e87210b32516c4784349869230a41ea880d012e47a460f87f90ff6309c61294550b8e534c446944917e5534e29185c707aa244c48d91f3115a130c2cc943718060ff416c94d186fa106aa67c2e506d65282a66c6e32461532e2f29436a9930b749a054a98ba20f8c2f987eb080a49843f187e50d7252a2a63c3e328c5531637187d4a98716b427454c1853e18142f987fea43348643db54bf8ba22e9aa5ec5ed286d52eea1484bca96f174ca5b54b98be61fac30354b79062479401f80a1021a008aa5ac2e529430f2ca50483787e617ac099877703360cf443a8836a8c71744a3154b38ca2112aa58c5d323c952ae3ba87d328861e6a3d9c7b3034a06ac57d819f295552be2f894ad8a721812a55d27b172152a63398424a94f1be415554a58be61812a51c2f127a1518e3fa9462a9031dcc3e94a8f922622323d9ca8f29020f543d9949f85b2512a1a4c3d528960604a0b85d3069247923d9ca8f0f660f54a4f54a1861621bc48c87b6a93f48e40c98ba8a93b0e2403c8174a93710041ea87ed2932108294dc1ad2535526692885df04ea4982a4bc1dd292652563de827ea9270774191543f87aa0b3ca1f54918a8e161a3d9c7b329022a3aa47c5ed286e24948fb948f1746489c66a548f8346170c4468b76a91b33c40d18b82a917117c3165489a6e6521e08e875b0649521608e948383ba0c82a40c3d5033e06b40c98ba2a8ff0b74a3ec38925d11ece54787b328f70e24a3cc2d9084551d61c484228f6751e454783890ff61ecc0cf8ba48f6748dc2f683fb0f661f5437194748f6751ec37187b2a8f748dca3ac19f16cd1ece3fc87b32713067c5d3482da71213a23d9c7b31252218449291f707f60f54a3a80c105820a6411982d908360a0c1d386a328f51ece16c8097124a47dc1ea841b074e)))) (q (q (ReplayFast.packedGroup 6 0x10bc275825513c2368421784bb096a39bc7428e77042252960708d669d0b0954217871713d61cc474253c5886210bc0c093c504ae523e4f0948d813625929e2cd991b36362431c8205040e35446d2802b08f21c5c32f93c486ab0e8c1da82831b5619fc6c88daf0e8a0d548fdcdaf1b5618c41d183b5050636440c183ab030a3634155828b13b609546c481c92526008c6cc84311b36016c23591fa93b7060c0c289cf139a008a1aac65b0c621c2c0c181850396008c21784311b32366c235868711aa4b741aa89db291309546c44355830a060c9498d990cb6072c6c380230862366c235820506aa35426c3c18503064a4c6cc803b008a35446c3847926f9521e27c8d9a93b710c46cd846b0a6e276a05cc5d707be02e257dc1bf15f51afe0f98381045d1ace35986bf0c59504e326864b0abd4e260e681cb05514ca61d2880ca62f494401f8ba6a46b151c2b05181863e34428b1c243055d098e054819684bf098c1c8825e9ecb14cc9944afb836e06b459d47b3a2c63d942369180861f1cac98b4105a46a0c3c08287b3034a2bea685c3e50f8d308e1fd8c22820b0c3c3d981050356342a9b9c5df29c52e9e2ef8ba6a613101494dc5f90fc5342e0d68d0a9a23194c0f24cb18bbe32c2687c38103f2089a686c5f508c2145a158c707055b0ac41d482ac99af025c634c11725d523461ee93088e9701a423243458b8251844684105861e1ecc0828345246a31a466a8cc5078e174c3a58d1107f617b48f38d0f0ebe46d466b891323e61f4c3b98d090bde181c683c5390ffd335e3da94e50d52341c29f8d0c8e97479c6348cd719aa174c3a591f499af17cc16382b91a1a3294519c7ef119f1bdc66b474b8a323314687875f0f4617cc3e68c69078e28cc51b86070fde14c46868d070d5248c404e85c729ca3f54489891b072e08d411c84c5115a2054652826309861c949a881d50b3a196c3b786e70e96233a91cc76f06b548d60d587b2a3eb174ca524d33822e1582698c1f326de0aaa697c64903c934b6202878a99e319fc3cc4cd7880e1f9266ac5d3242932c608a8ba698f317442f987eb0c112e9e1f291e4974b0f9492884db0f912e8e2e894129723025c08192e686bb14fc9624345833e06ac5c8430f820a1ecc187834506b92d9e438886a967b1fec1a44b0f8ba247d2553c6dd03ce0ffc155483785ca0dac060883686bb0e241ae8c79154e542459e435d87120d745d28b6705be53ec21187f1161e0f5c1e98cd4961f0e244d6841b074e0f9c5d3819317462c3ca4681a30bda1dd469887d3124a47dca444ba7832633525d1c19317464dcc5d38b0f1706179c2e19437124a47dca4387b6975308d415c8fd4974b0e245538b6799ae0f4c5d2435d86ba2ea43fd8b66974b067c0c98ba497530e2421182df16cf067ca848ba486bb06b41ae41018a9a04021aec2f9071205ec69782df29f6108c69887f11a660fec2f68b67073e0e741eb8ba3291e489ca46891323e61f4c3b7877306ba050c6964b67878e2ddc4d68cb119e208d45774345861e1ecc1a28b6696ef0ffc91a4b67aa124a6a1a2c30f0f660414a85834508021fcc959950329ee1b745cf938926e6067c3548b77058e1d7c968891b098a20541c487210846039c16994e716cd2e7e2e894b8868b0c3c1a292392a122ea21a2c30f2a121ecc18781052a160d14a5f83cf0d520dfc2f683fb033e17c45cf891323e61f4ca8a94e8973f1ee42df85c72a262e7aa8ac76f0ee62e840a1951183e60d7aa5fd51128830f643fc9410868b1ecc1878345033e54245c143458f6617b4082830f2a160d14a5f9441118952fe08287b3061e542c35494bf079e1ecc2f6830f286e24948fb87b90b8e54245cf85f12a2714c430254bf879e17b42df94410f710d163d98345033e52fa1a2c7b3061e0d14a88c19f2a122e9aa5fc5d3297d543e1ec9260aa1b168c2c4550b833e2d4ca84c3d7032530962f683fb0ef23092a81c5d329f31fcca3354f787a60e1420f54eb8ebe1e72a74cba916ce51be371946d87f617b43ea54678be6181aa2cc4010fda107a66acb7703463352a0ac4a701294dce1e783cd174d4c2608a818ea42f1a9c63bc51f28b92cf663b81a316a52c3e5d481a31a650c3e3d98105161e2cf40d2830ea3eb1fe49304cd38c3a4c22589c5c70f712c4611a940295df1e943ba82e5125a1f4a56fc75f29410c3e187946e959b1eac8014abb857651ca187cabb0ba60c3c58883458ff251a2187d417012e0f5c2e991e503020f3c35482c715be246c26294e7122e2b3411983ff15de2c4c3d587f30be60eec20f87e3061e0d14614c75528112b7e3da875f15bd2bbe1ff85ed122647cca1b8aef05a6534259ecb3d0f65307e1e9841e961f1ecc60f8c29282a2c3a614d4670f6524164829372984b04cc3eb8c23a3ea066a60fc7b3183e174c6119459161d308e0d287b2983f06b40d28b0c98230ff4a684c0390f2215412e4bcd8bf24ac259ec1a528d92a9e16f92e88f67334c612810529d2309c3d98c11167a2a9ca758c23071253dc3f88c290bca2f3448991f3286e300c1fe82df08360f5ca2d4bcd99a630943d98c11020a2f34a748c27167a53ac61185c3111a234490b8c1ea9ef1ecc6088b3d154e334c612838929f153ae55383890ff62f3497482b505ae2f8411a92f90b9e3f5460f4b3d99a6) (ReplayFast.packedGroup 6 0x190c36a861b0d2927e6022918093ef0a9c6f549db80a6115a4b4c561030606042d485b7274a048a4b2c64d09a7134c22548eb8306061499244dd8b7616c4335866f0a190d562348104804b0d5426e8d91004a38c401e80df1ac500961aa8025008a10dc475402589ba36447208355004a37bc25d86390882225c40881d889bb13740728daa91b700f401c856089bb0e8c1da828306aa13744b280e5004a16ec1d185a90762354401e803b007213ac6cc8dff1b1225a46d288db13b6373403f8225157a3654190837318b1276e33584910e5e4fba4b4c6390e2e23dc422883f112a235c9668d9d09ee366c235865f0d0d259607084dd12d203bc27f8d9c91d716a42db856091b716a42db856689bb13741aa802511d6236c4ed82550c764b6441e884111c6237c4b28d7d007a39fa4b2c9db0c76095414383b507561a5c38786e50d5e198c4b2803d1b9a4a147354965876a0eac6a88d6b01d24a146b748db876a0a1c1d582af12ca27dc34b870f13f2354407489071ade236c94288e3263e35aa4fcc03b01ca36224fbcd7d0076380a4b2c639004a095496c883d1082211447188df112a27dc4b28dae93ef18e421b86970e1e1b9448386af0cc6521c6e64865907e21924edc9db009200f46ae49db9ace00ec6f948eb89ba0d5401288eb1bfe276c31d92d9107a238c1da83ab050e03bc0708d9d1b5e4a1434b870f0dca198c6cd48eb876a0eac26e82af050e060c0c2929301de03846ce8daf13ee4a1434b870f1b36198c02986e508aa226c47549f79b3211b46cc8d9b08ee13e46ce49db81c2362226ecda109ba061406789db019235524edc0e11b41265e02888c092d303546c244dd87460ed4141835509ba25a46ff8997030235e46c2828d13b32d2c0cf8bc4932f16a42dd8355007a13ac1d183b5050613744b48dff030a265c0ec884111be241c06780c91b85265e01e81851be612ec626828d019236e24b4ce030c7636bc0ec8845112a25a401e80e11af923860c088e092d336bc0128e7f12cb12ec22044dd86aa0e8c1da82830b76060c0c085a9030a4a4c02284eb09ba39fc6d78de50976095c470c18916a913761aa803b030a060c949802509ba529425d8639120e238444a844089bb1c3c34b803b1aa213746c682071b4a196c6c344dd851619940288481a69207ba1aac3a3076a0a0c2dd8183075616a40c2848106aa07240e8929314c2008c275843109ba259412b93c51b5e36646cd8d8d23f60aac387828b1b4a27fc10e86931aa211b44fb49658b5216ec27583b503020eac6d58edd29720aac70e828b13f2027c4b444dd87460ed41418355030a060c0e480230c2e07940c083ab132e25948f781a113b10d5624083a3076a0a0c0c183ab030a13747058dff1d2a276c15581cb004610bc6dd8dcd1c2a36bc38789eb06aa369439d8db69c2b0604a464dbb9bfe06044b2809b1b55276e6ff89db1af216ec0c185b1030a36ec0e580230862145a6ffcdff291236aa705c4dd09020e8c1da82830b76060c1d585a9030a13ac217802303960aac6bc8dbb13b637fc70a8daa9bff094c12b8dfe9b7736ec14682891c4136ee2dd85b10b5216dc6dd828b251535e60c280c889bb12041d183b5050616ec0c183ab0b5206147208d911c8a37bc6bc825909d610bc01181cb0556382c4ed8291019236fa240c3a3076a0a0c2dd81830b52061426e8e411b2229846f782591af213a4275842f0046072c30c8e0b09020764719883d0cd2016c90481ef132613fc0608dbe9af337bc12c8183030a3a5425a84bb1c6e38c4217802303961864225848d091608aa530cd911c820e8c1da82830b76060c0c085a9030a0724949802309d638c425d89e1013225ea26ec3a3076a0a0c2dd8183075616a40c28e851af213741548a6103924a4c01184eb08623aac6c68d851b32366c02a92b708d611b46d2821d1aa13aae12b8eab13b529861d583a3076a0a0c74284dd055235e42dd81830b52061470a825714c2276c011842f09d63aae74a84bb1c1e0a246e14e159b1a36146c4828904aa276a530c3ab07460ed41418e8509ba0aa46bc825713b6298475585331c293aae0c0825712c6026c74a4e158582279a530c3a3076a0a0c6bc84dd1d0a18642dd85b10b5213a42878e950902373226ecd7907460ed41418e850b7616a427f84e90a1213fc0c1818514c2095c74a8dcd096a10bc9498e151d12008c84d866900b618640ec844b107a119c26e4a6189fe060c0c28d9d0e3229846c482551d2a373421780231d56279a530c4ff030606140e49293004637345308eab8df2032274ac183030a27744f080229b9b373425a84b11b3137366ce84bb1cdd35e61d183b50506060c0c28d79004636ac0e48dff04a606044b18dcd1cf7026c4ee4dcd9b5616ec2d484e909fe033c6e644818b7616a42409401089512062418481045535e61d183b505063a1470e8dab0b7616a4217843109d639ec74a802f0cd2016c6bc8dff04a619044f092d9096620f47559209261e13fc6e64d79a91e3b4410e8d78a91f38742188e9500b619a42178e7b08d6523c44d8454a91f016c334818510a24d5c0f78dcd050e0322742c5bb030616a40c281cb004610bc2758e851b56523c6ff94b9840a35e60708d78a91f0604129948e9d0b16a42dd842f09d63a149e253d9a7b223da742c5a90b76)) (q (ReplayFast.packedGroup 6 0x512273bc3c5243536e63878663051a1a5c37247db8fb61e443ca91489197060446543418c9e0d0218bc3171b712c3e1ec8b0e9a17177c6854e6f891e4e5a037c06f24fd012602492ec9cd707dc9234e65a3d6096a729d289264609f2722c80d262e02ca720d1e5101a022c93c41f983f201741154e3b823e065a71bc3fb0fa538ce1ef811d0ed20c92718c1f320f938862f494389c3b127c29885129c2b19e42bd84649c1f0f84a5b4da19b4636842de4e0b8b9e14c43014337a3e61f543e8859b066e21e2701c5130b4a180a6ffc3dd032537ee15f92e09be71fdc9314def880650626f5c3af073e37960ee827e9bbb0aac157808b28ed36ee6dd85129b871b3c3e44dbb9fba01a428647e1880e1bdc3f04341808209e40f2433f86820e4c19f4db981f24ff26d7c05126ed36ae2ea8da5893e400a6c4c183030a3692183c30703b5361601a93789abb3ad40f74d518a5e4b92530c06502a527de27b82b292d306645ee45b194c216c46b946cd8712089a2d8cdf31d86060c0c286cd004a361476484e10b62072c0118431042227da2d8cdf3030a06043668025015e092c7618ec909c212ac6dd85b108ce25a47ee8dab050e37ac4b28dee92d31b340128df31d8636ec2d884671d9213846d78185030202bc12584ab1b0a37944b28db88d9b01f42d8c0831be63b0c6c28dbb264616c4475806300c2017492186cd109219ac6ae46cd830a0604057824b1d9212ac7618dbb1b5e25946e145b19d8637cc0c293231b7636140c185b10b521b346a8808713ee10c44b4802304520e243028d8893ef3b247618185030202bc12584ab1b7621246d789f71bf639dc4b2c64112c935466f98ec31b0a3542366cdf31d923b0c0c28181015e1b346ee4d899b1235ba6fac475020937766ee86949be7001c01b80249b8739ac707933b1b8527de0c08185016212ac057824b0b7616c42d485b71be618cc4b28df52136197c9f388d51b723f749cf89f70a1937ce2dd85b11cd639bc6f9865f0e3618d434388d51bca4e7c7ee8e0f054e14326f7ce6b113a383a6f5c5bb0b6216a42db8df51bd6227602d889c92cb00d44b24daf9bde38c401a8dae9bcb39bc06e8dc29b73426c06e8db89bbf00d432092d89bbb06040c280af1b9b1b1c0584dbf80d236aa6ddc181030a09e40574db7802e39926d7cec30302061405880af0956092c13c8def0c82259621e925925b1122e2458964913b19a444e40338c8200ca6d2c1c90082008a6cec4990209366e319843c9b331a643ec87290e110c3e308830e9b2b10643ff4d9180da16126c6c14302e525ce4b981a1035e260a4b9c973034629124d5c9ab12c206e44de4d8983022bea6c2c4db1d9135be0c0897f92fe067c4dc4d6383023ac2287c183030a143a6a8c5bb0b624b3a55ec479020928f61da83a30302061405880b5008209fa4bdc46d020925a60c18185039601bc01148e18b7606042d48185016a02bc02184e489bb172c1e887b8810700940418d9101be03346b1805d1b7d020e07580e501b2354402e8d84804b2af44708085074606041d580250836142a012c02509ba2af426985b70b522384042808312d1238671d80e51c7604144708d7912f523860128abd09ba134c1da83ab147a0abc15584f911c128f60128abd09ba134c1da83ab09fe13dc15488e1842223824bdc0d91b0923866cc8da508d6366a424ce731d7a11ac746450f8c2e186401144d38c9a00f424684d289bb2af426e897b0a1e0844753450f957a13740e589b312f639bc3198d9d004a212434c85bb0b52139c71d83b503060e8c0c2820d040a09f4287909b27c620fc46b88e1004610c430b8e890daa11ac32f870b26e9238684d8e53074606041d880391bbe0c84470830301362d324bdce3b01d22af426e81cb1366366471d8211040a36946c4847512f600d431984750306061401184311b36197c9bd93e690932af426e81cb136638ec42482051d4628f46c48da51b5e366401a863508ea4dec9aa4a3d9c7603a4751494588621432424cabd04221372287cd9d04a6426a26ec3b5075606144a284dd0556032226ec945004a38ec55e8d950a1e0e8c1da827d109213742dd85b10b5216dc2848d9b1bea3a4412993f90e36211444a934d1cd63a7c4d9872913cd25166ca8e3b01d225124d9c183030a10bc01e8022928b365471d80dd1b09212642483a3076a143c13e8d95157a38ec01280e9128925ee041810489bb00941d183b50a1e09f455e864309ba4cf439392c725b5251622685bb0b6236346c4894525b625ec6d2848f1ade14324bdc46f2742501a4a2c183030a25146cc864d007a112c01184670c4e4ef436a8daf0e5236da4a2c66908d24ef46d7933d1b4a1c6c9d54849909218941d183b50a1e09f401286170b7616a421784e70daa0eaca538d78909316ec22688488a1f2af42dd81830b6206140e4803b004610c42878d95030a060c94985bb0b52139c0e48abd0076008c4a28e3b01d236646c684690cd2016c0c280c9050e22724a2c431157a0e8c0c083ab1b3639ac259897b136606240ce81a11bba251451e816f083536ae1da83ab030a032428482aa9b2b36740728e3a9b0f06044c98963033a24da6bec46b020935be3218727258535ae13e86d69acf0e8c1d5841a9abb16ec2d885169aab49cc3694abd9ae629860758e3a93ff) (q (ReplayFast.packedGroup 6 0x1d761fe837d0839183e3ae87610c1d571e337862c99870db4661487ba3e618fa17ec30305fa21ec12d482b878e20aaaa2c6a30d561f245d64cbfaa8a32841fa8cbeab8b540420d5511824a1dbca8855c397f20d9c6045369807e4da2ae0c2f11c6156fe2a5854905ed20be1be8422905720ac4178879098a56daaded0ef1aaa43aa688c03b1a2156ee1ad95b983ce0a52adbc39705f6096a3bcc3f50ef246b471055b59102247c3da4d558c9635528a9c6dd11990a6e3719152852f0a6c1ca8296ab67489cad8d23b290156be3248280ab5b050cad5c5f5254156a64368308ab4f18443b653ff84664ffaad2c5cb28a252f2ad1c6450ed9568665e80c1187d567e00d800d016135166a28cfb1a0135163ba87771a8956763f692668e070ffc16b8df28dfb1bf4381559b8eea5112accc51708b6150aacbc3c104c1565634d8516ab27004400380b2ab23007400780ae8233078c08c558f898250a4a3145a98e0e16a2ac6d27d23c9562e47186e49a771ab469d45778b2615daac4c24301464e0aac3c2510f694c162fa9304ab0b1b7415652c3a58631bc1638d22ab0704b40948c34ab03188c30d878aa4df110c937557f8c961b4a43bc877121955f633d878aaaf7090ca0a5579839a072c155553ba60e54eaabbc8150e3d55d62529002aae70f3c16386a9122e55c642d87b4a11717dc3f34f9da1d6422c12c8f9caadf07dc15653158f5e4c52ab6c6ff0e0a18b2ab5c5d50886157aab4c61b0da554ee156916303f6008a948c03f00820c9a939c5d525213e0e24f927281af54ec68540d181a23e0c06580d71f3d50aea158572aacf15342de556583ce0d6276fc6a90dc63b7aa45c5130a221294a4554898eb65222ab1c5f90dea127c2998dbaaac31b8cab084df224d558635486e32246493489347bb879e098442d87ba84bf0274356825eaabf08a4118806125051a7634e83ba861f1a641878708aabb175c36187caaab7172404d9454aab31ea46d5433787f2217419b555780ca0522a47c3f123e621c4a478878aa7b1004a9e55558ce24a0aaa9c4010fe253daaa8cfdd000e3b92903c6e307f2481c31f554f87f255363718298aa97127c2dd55498d0a1c928f5c3cf1d0a216c8f555478cf21e1aaa2c3f107f23402aa1c3f707f23102aa0c3d3074e5002a9fc5b50b4e1582a9ec7f1290d54863359520aa770c745d35539847a0b3413f54558a460b041fc86e328a954de7ee800704e554d62ef925104ea1f2a136c26d064154ce02e80610551535e09f94d6862b0ebc18a827eaa63513420e549987e25262a97c7f708453fce3fb80b89fc73fcc1998fe2aa5b08a439a84229e431de40968f2099f71dcc67d4f5588d63d52a95c2eb06b154a629184c2aa4f373413e4f839e023e0c0718ffe81a33c0477880d11e5d549624f8516aa47017c0a455218cda1f9a048c0911fba0a0aa8fc45b2a3b17d4286551b8f123faaa8cc037010d545e3368786aa2b14a4a85c6850e454de61fc948099a7334c9bc5087a29a421c0af8f76aa0f00dc13e54e98802107aa72c3bb00ca0242a71c66b0e11537e16c91eea9bb4454888870d22255316118822900c249a2a61c5e90c7d52fe053827ca97304a419e5305a60a161aa5bc7810fcd4eb609f93aca957166c3e954a58bae1f2aa4cc7752a0d524e3718720a91f0a3c3e8548d8a6e126a9bcc6730f1d38ce122937886f70dec1758e32a913074419154598bae0f7ca2c54878dea501a7b2c5f91ec9046608c8320a8ef1b0c3e454598ed21f2a085c45b0a21042608580030211512637b85330b511d1e37c85330e8d50e62d094c2a8330e9c1904335866a0a4a19bc33705294f8e354823504b943ce1b690f299774f8c65d48e1815a2382a07c1d1045932d665a80c11859502e0ee8228a80f17e43f252fb8a8e4bea147c397051e0cea983c0c7260d500608e8320a7fb3f740038fd28b5306042fc849f0bba16a428653f58baa4b1a949c69305aa4a4a9f6c3eb07da2f9a9f3c11d064d4f8e0608c3ca78b0af41648cbaa76f0ebc1d083b526ed4eae58f813315594e961d783a106454e860fa82b294e32bcc67d812b181129be5378a710c594e5e3548c7ea6f7171c2e58baca6f3129435052b7987a2c4c61642ed85da008a470c5dd032d1d4e3bf92b68b77175427245a98f564a9c2de86790ea615ec3c544e98b5216ec47084e8a69b47949a6880ca6ef48bc9db83baa6bf0fb41f48c08a69b00fc059533d901a479401f8fd2a4e3101c93853258c2a18443c5494588662512987d20b03b54bb63a9862ca5b717e43ef52c788861392961c2c90586322a381c7030c594ade3bd862c9c831764720529383e60214117528b8a92157a93fc085093547ae35691ea8483090425052738a5e4afa92cc52f26bd486e1f080ad050539fe1ee8e7ea3f71a9c29191f916271a9c58951eb813a0982375c6eb0de218b2379c5f50a251bb637686f30c592aee1fc8abaa3030fd4a5551798d5253728a4c3c729bd3b7632f93e6826f016409b463f87f25312183c63f060d343e03c8d0e9da3151c6994ec987c6526275ac3db29253aae02893f49187015498747a78f4e230a71bc5ed1c6d38861fa8e209c3b17c470e4e0b8be2382a751c03527d936663398d989d3f016ca054e958c8645e2748c3d928b13a2602f940e9d0b0f3ca724e7f8bb2) (ReplayFast.packedGroup 6 0xb4c06b840125c658ac11a882b0dba501a48ac23510571aa416383cf1229035e06b882b1a4e06ac620482b9056542406b8b2b034a3102415c0d70f932f040cf8c4085331d7c3dd4191818e0ab206bc19105320f940c980d71f890a665cb80d781ae51ec06b950903220f6406b882b16ee0f6414d87c9282258b4b15823505821b8c1fa8298987b05e40bd8b4290b30f1ca0147c98d46551435587c9033e30b214dcb59033e2f4a06bc82b03220f6406b8dc3287e3ac49b98ec90d461084b1083e707fa587c646852305821b8c92585ed28b9035e41580d7058e153a06bc19110560f6475894f324a2025c5d3810326e61a8c685875b10b2035c3d296210a9e589c1fc829b06fa587a42cc3d90846107c15a83e707fa0ffcb108eb12c3e1b8c9b98ec90d46153c11a8299a93224a443088150532036c390429b846a0b941e3940329ce05ec42c8aad10de58020c8c29b194206441b2829b1f8a2e5c65f81ab07de0f1461e95e9081e221c8fb92b723d23c6265fc29b03222e5c7e28c1724f6348c637838119d20f3c1c38ccb1e8e52f2547d611151d32f61ce819283230a6c0c88ca19a4a1b7e0d58c3e83230a6c0c88cbd24f62e5a0c8ccbd19420a6c65f81910dbe06ac5e98c090d5234f436b836d22a134f60d589bd13722e5c9e195c31a791b7e14d8ca1197a32fc0c88c6f19d2305c36f8d151f6757b4a3146df972e4f0c63786a9032229045228cc31a7906465cb92c3032206ac1f783c517a61aa478c86d7185a4adc29186de9e332f4c9e1961d17f13c4e2ee81132c313bee09d95c083234b0c63783cf0d52064436b8d150a46518c36fd1fb2366246c33f81f30a861314042940f04bd06469618c1707f631bc2f68a41148a2e5c9e18ccb27861aa469e81910a52036c07380ed020a021477d8f7f1e2602a40518341018e008c793810d06063c620c8c1f30d52100c196945d0dba1b7c0c8958905660ebc1d08e3111964eb20c8d3c3050e3ecc0c8875f1aaa46da0c8c5dd09b64ca40c84fb38d520f3c86f91b303da13e442891971136016c22c94811e8f48ecb024d3d9cd2454467f914109b606447d980cd203533fe29480ed020a02147a34191893e17740c084fd09b616f40c880fb02264c1a5cbcb97036a06ac5a14b97972e067c60b4cbf85364b0c69e82e103562f4cab08be6997b0a6c7e24ca185360cde69181ab18790a6e19b829b0712588a14dc337053650fc415837d197e32848f483892c42323437182c10a46171c3539455221e1c840668391240132861c48eb0991b30b40d28b168e3f510c3cf4337a8f20a6a136c11504da234214dd625071258944158423056a0a6c6468c3f033e0fec5df83d72822107c1ff8cbd0dc608d4060829910c224a467f429bac4a0a6c5e9819f2a122d6214dd62510560a6c650833707fe53dc20f8bf907ae1c7a19bc423056a54241e7962b066e58b65c4819f1811328614d882b08460ad4b1282d32a120f3c65083372c550a6eb1283fd282253dc1eb829b1a972fe438fc19f16f90a6eb12941107ae20ac3548423056a0b4cb1586e307f20a6c6a5892511e21f443ca871eac572f9c0cf8b6c99431aa465f87a51712328404c85cb046a0bf414d56259056153cb129622ac5339fc572477982661de2b13cbf9034a2b92b12c2c72c4a0f3c75883d706fa587c19b94f32c4158961e78eb107ae107c21183fd07fe0ad4b0f83372c41588e59481a5187d58865f381a515a5587e60481a515e5307e1c18c1e866f1b8c3d286a9046a0cdc42a88ef29ce039c390429b85364e5c8a8482ba5c6542493b42fd82f220ac17e818aab6b0f844704e3b8bb20f840538e3a849f0f1c127830505f656d2b02c6a92c0942fe14890beac3b1aa473b561b8cc2199438f561981520642b0bc27505c158561e287b8ac27494498b8e451fa6458ab08c3cb291f47cca47859b286d583e2ec9002ac1b564ca8c474f8cf21d3ab05c3ad1b5558261c494faac0f08d41e38806ac0b1d7c3da56038d8e486aa5cc2e506d252e2accc6110c9e557a925c6e3058230b4a4c852324951bce2fa95990de558061b4830aabff0ff41be841eabfb47dc3da830190ae201c180825c9a971aa41e791f71a9657ee2cb87b8a72f493434c95ce9a9708d41e787a310ae201c17d93e29a7b31bc6928d231a4e32a417095609a7734ec69e8c8d0d56352a69dcd3b0d4e4e5a69dcd3b1915370e1f18dc2abf31c1caf340ab83be02aaaeac3e307754f169e295d5195157de13e86990c9e1b42370c01b002a0322340c6e10d021c8aab2c39705c65594149460b87aa182aafac369067950ce1f89432abe71d443b655f1ab7e16f2af7c5f90c5a1d4c38087e6815702ac13e47578eae153417b55eda47652f2661d5ed1986332aaf6c37106d633a2af5c2f306b557a660b82c918790c261728308abcf0b340f995e58806491aaf1c487010d578626c922299f71dd467d42f58f5a0bd41dd55df8032002c05855dd803202c2a47c2e5291d126622d84988e871d2427f8742abb71ea42eb85470a0e161aaecc3cb1625575e0e481cb045157569e282c11a4556ee1cb82e32b75574e01b80b0aba31a9ca2a55cf8c221c22ae6c12d0ef1523e3d28775291d33fe6a68cbd19fe52646a54d118452344411755cb8ca601040f255c985a60ffca6854b78e9a1e1a3b0c405296d))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c3168edb06b619d419882ab1daa0a2c64e4d998f5e16e41dc85af0b4e07246cc84311caa19543a796749cab1ebc1db83ad0f56487c7068e4f0cc24d549ba8e5d0e161c6c33a8709250a395290fc4310f5e16e43d683b90b5e169c0e4921f0e9e18b433a933b0f2a3a0a99dd3550f2a3b8a90fc64f0ca6487c33087971c49487e90f87971dc136661db83ad2ce259ec6cc828705524cec7098e110c663b74b3fc4ff1c2d4cee44e8e8e9b3359f46cc8e511c1a393c3198edd1caa13fc99d8dc0acfb197c3308e129b331ebc3d5921f2ce619cc384870b26ea39f46cc8e86acf71ebc3d681c9085e195431686732ce959e670696778f2a389ab3ace592ce71e5476656719d1e3b1c9de8e18acdf3b142698ea4acdb19a4461966ba416377ab26c3d92c99357602d8d5c90cb2194165566984aa4b62b33cfbb08d63edab32c2551f25598e328964886270c4ca044d5d8cc23572b30c06f09de400ab2fc5cf25f159761ea82dd08414a3e24f928eacb359648c7565b87620eac1ac51cd89fe4732b2bd657231d59667bb846d22e5595e8b98469234d388e3348e22acab0f5c0ca56538b6616942af5651836e2d128dbc5ef2921450684d91b7060a4502a98c3d52a61593e1e9962f083d1f161ec87c4ac9b1fe43e3564b8ba6065ab24c5cd23f94d4ea0986d10f5e4d4aae6c2e52b99591e1ec87f90841591629a92c4ac870b641ea89acac830f643fb9476ac7f0d9c20748bb9176242ab1ec3711115128635b84a0ac771b243b387caac170feca40492d8f4a08d4496863eaaf70fec0cd45798ee615e2a9ac3e32a6934ce2ec8d32a5270e049494cbb87e632ea77dc3811df54dee2e1937a860f00c418340c5818a55ea719c6ff1c650ed61da85b10d460e8c14155c38052426aa0dc5ed28353776abc8ddc9ccb0f1c73254d9878e5362577c3f515dd525e1ed949685eb060c17a53098862072cae1529b9e9a11d47b650318756582a814d0291fee40c41459000a0534c2494d90b69e2303b406d8f109ed73dac0699028ac7301ac3c64ef381a2035406780dd1de5102620483ba9ddf17d42c340e981de03a47774d3d8b5634f2b1bc06d08c919f633e862cac6b010c22551399cfe4ab2123c2470d413cfe79e846b1e7d44ce899846d227158ceb0896199e9a58647b6563187be1f2ab17c3a7073a0c8a995d32b0a2d58860e49620ac5b177c3e556278b5e16e4286480987a620223b2c54b02a50bbe1778764ac4b11e48b0562384fe01040585611ac2245a42369184ac43073413f561fac223d34b0cc46b1ead5846239847922b14a469488fd2831f3f4c0c755e98d4616c2ae1c67d0d65570688b95a1a1d21e5c88855838bbe49440458e44aaef19143248322aac341c48a5833921814b4e3ba8b86862b0f6c18a4ef19de63d9c25d8f4a8c17182c96980e701e23bc2aa2c5db09c953a62b085630ed6112aa73c387023a478aa01c1c9280552fe04d8b32a8f339fc57d540f8c32189c36c540b807a112a3b2c7650541501e00480070191500e0e58226a78f45fc8ce84731ec51dee202877b2bd54f1651e8024a76b05bc0b693b4a75b027404c8b3e8af715ec28353ab8572329a9d4c547200613bc2c342ed87ba060491782ed07754ca61c3940aa6130a3414490d2a5370a4488a511b85860af45e2504d9f420964846501ba16e0cbc8344ed18bf63f1269ec5b30a2d32ee2f58133033532d628d954891170fbc44594808fbf1f7ca734b6796ce0c2a2bbc5771119307eabb892894e3066c092956491c32f4c0ce8ac090f7175c95d87c68fbf21ec42a469da4761ee214dc1ab17a509b60d58bf881af09b415a829b01ae499c9e283d72751153e042854284db09b488d4337a09a29c2136c337053609b406b8ec924ce0b8219bc29b04da342c9b983e501ae1eac200841f05a60b641f2818106fa2e9c92883170d3909b614d80d70a9e0cdc1ee87df1f8a0e1c90a85a10fc60e9c203826d05c11f7e2008c1e866f035c933854f1da20cdc17087df24f60a6a3efc0d726120e2a19bc29b1da20b841f0854f01ae3f1419b8cbb2b4234f42fc83cb0fbe1b74887811711c232d219bced11f8a153c06b85f90fbe1f8c2028cc3203613fc19b4ed18a9e035c200929a8a9f153c93380d6922b1a14082469f8ca61db22a7c54f122a0e2434f829a99ff0f148fd4bcd8bb23b4248ac29b01ae153c994869fa4f60b8219bc0d705364ca48a08cff066d0a8e15183508a9f3f1406b82d927560df41c1869f0bee4ac436e96210a9e49dcb1389152c451a7e06b840105360f5c3d58bcd030219cc3c5875507761a7c0ca4bcd979a035a9d5c0d705364ca61eb94e8a5db127c29784e49a971b846a5862ca58701749e38086a56f193c0f2524b8092079432784e494c3006453051b38032555a826d58327553d1e0ef94be86a7029c089818e869f0d3c1c540fd86a603f214dc29b172d182e9698ef301ca3cba14dc29b01ae10043054f19986a067c5da40198032004c0644dc3a4464bb42de4d4b9b6e00740644d3d97f2030464b4d238a1213fc2494cbf8bf213dc958429b85362e5a646c229044e021434a4bbd860a0c0c826429b8536035c75883891d2103f607e82f685370a6c5cb482b9a4606d45de42f78eaa0bda14dceb101ae1004a7b8d4b05362efc0cf8c3e85370a6c75883890846) (ReplayFast.packedGroup 6 0x327e9c38560984741e40cc90209357108c20d83d90ff925ce4b989aa94b318d476e4a318d32573c3684a218ba2593247fc67911fd23662d785a72d051abe2dc85af1c8d19f63d487ab06571d046ca417f8f5a1eac33d834d0f0d00160be817f00090c7e3d787a90e6e1b4210bce8f1aea11c47524203a3d23ac2100c7a90f561ff20f6ce5f1ae211cc74540538d2e1c34357402783da014c01382011c6a03ac6cc41ed9b32009c1018201040e07240b28653042e03ac71787971c91078e1958e5882cb1ebc3d684310cf9014e0f68d7500a6009c1008207042d014e01380532ce219ecb39802700a659c433d82031ccd014e239865f004e080c1008a3100a638bc7278e6114b2078c0ee816514424dd20b2c02b11ae22446cd84ab01c203546cb8fd31b81014e5188e751d96014c52c831f02ca327c40e889111b129663d687a90d3d28c6013820314621e5c7274a31804e080c239865f00a608048d58a3093b71eb43d589da9463197c9ba879714431c2c6c749db8cf61e12491c7ad0f56551a013c1ed004e35d246cc63308f24c4a345ce3926ae2304109ceaf1d1614246e34027804e084c0758e3c88af19d4749421781d638fa013c0271d82085c22b868b11b23b3a22bc1c90c921d3c10b89231cb207b43d787ad2ce218b422b8e8e903717b46114457875a0ecc22b802b08da35941ad881b07660eb41ad87ab13b628c43498a590eea2882518c8d91c51276e1988a310ee6276a40dce4d1c4e19a440d869319464ef4771481b8d2a28841b7881b1dda0a2c3968ee29acb115c23687ad0f561e143c3856b065a38644edd3711c45115e3d687ab1c2219a422b8e830f0a1e1c2b5832d0b1a4c4498689da88af384433483ad07661dbc98c833106b6214444d87ab1462014c3b98e8708ae2364238873b1ce1248e0138e5903da07246bb82170c921d3c6b689232ce2360c6b449239ac219a402d8d65076e0eb43d583b30cda19ac1ad8d81055635fc74d833105162144491889b27c1360e21b874f1ada35846c18d810b1a19a402d87ad0f561e149cd87869b0735b46b0833104e235b423384691ae21a5439d8d828e9f1ebc3d684312b8d009e0138e590f5a1ea43cb8ecb0d3e0c7ca9f465588621d3a013ce590caa3664013832b8f2e3b2a013c55d1c32059419580271bc105960b28de0865711cc1954d9983da35d232ace591d1e16bc32a81c9085e169c3d785b907721d3cb394d8f91b239a2651c7af0f561c24143889c993f11e49fb4c9d8b5e16d42c34b979d8211cc6ba4923993e1dcc65148d9874a0eb43d487ab08361ffa2c6cd751d1e11b473a44878f5a1eaca8b41ed8f5a0eb43d583b3040a08640f68359090e551c2c646379cea11d4752458d87660eb41ac85af0f5616d42c38788890f487c10c967486372bec5cb41ed843207b4233831b122259d490f431b842a081410c81ed243e0c6cb3a445588aa11bc23a8e6c88ab3a2c2358e708637114cb38831b1c79114e747846b1ce90c6e30886731d1e0edc1d682ab08ce0e94235846f1c3239647528ec71cea0a2c269890f2cde106c1418da3081a095c62441ed843a0c6c22981ed1d25114e18d821d2cf608149cf8e1a83db0c6c10e967b2412086472d82051c36085471f84531bd21eb43d581ed1b960a2402a88c303d63a6c32c832d0c6e3b6a0f6c21d040a085410c831b1c7e3274218967b2412396c70d87af0b720ee42d785a70392142476a8665051607b422a83310e9e3b6a22ac5a70b6a4cea229c05911fa0cbc4608e9303d6395476a431bacf6482410c831b08a619846f393df1cb1114e1028e188637081418d86590b1a59f218dc2152cf638f490487ad0f56114c22a935703e20cb4243831b0cf218de2c1878e86374b7490488c103e20cb43d687ab0c6e1e3c339831b1d3118de2b584571d1d121eb3d9209118208642438dc11cba14249cf8e50890f59ec90488c125ba3a6c6ea8ee30a120c6c74e445588a60814b3d92dd090e11547094487840a086470682151c7a366446b8891090e59da2c6c4310f5e1eb42d385b5039259c499d862c890f10c43d785b9077216bc2d381c90cf224443a79671090e193c3298e111c2e387c31b8e2488a708741028215043259ec71e8d9911ae224490487af0b721eb41dc85af0b4e1eac0e480011246114c21886790b0624443a796710f1e121c329832d11b238442c68e2491b34d5c0f6828b11b237142c68dd291b3348c0788eae88a7114c02d8e8e88a7081410c96791246000410a967b1c7a366446c886711ae224496e83b7075a384c02b8dbd08a60a1c15586732ce238446cd84ab081a363c38d967e9b1f0b2c072824b2606363a229ce132d02015c6de805f0032114c0a55681810a0412491c2050432248cb3c96812ced114e2b58452ad03016c3ca8e9cacf3394402d8e0c9247081410c96792d02248ab41c60512955a06b418e67ad02399ab41c3311d9959e61028219042a59ec71e92092d0659e49ab8dd50f2a3702b41c2052cf64824b4181ed1c315a0e10282151c7a5a0c713828b0a123b8ab41c2192d031e5472c567b842a38f41028215043223546cc921eace31ebc3d681c9085e195431646378c6e12c421d533b8ca6157a90fc21d1d81395614485091b9532762188e1b1cb61ebc1db85b90f5a0ee42d783ad0b4e0ecc0e486550906)) (q (ReplayFast.packedGroup 6 0x41fc196856b02a50d9e2179169006a18e40078433086a007412582591f9202cc25584d90b7a13ec8dd82911d3e212c44884408597062406c902c83130d9c0c484ff23750626217836700b246e40c48dc50e5e10c4424805308ce187c314866305961c3c88891c1043e08541048dbd22864274867854300b613f491184d91f92076441e920925ba4c4474d8459065a207c8df42cb80b20d9c8dc869700a6198c0c48dc5002e00743128a4b01920a1c16986e5222223b418f8869219e0b2c1028e4e8c4b06240d589c286cf005c00e80c900a611ac2178367090313fc8b64367850e0164217805308d645ac32f81891b8a1c3434b8367218a016c2404367885e45ac1068209040a07cc89890f7212e28a412a89eb2a720f541ed8a4b06ce28620c4c5330311135e1b882ca854746e434b831f0dca433c472820511ba393c99341898e16005c6e2805900a606243988741054611ac88891bb2372198c34b831f219e081484e8e4f1bbe20f442088e311be1b9448382871fba3f2218fc6631b310a8e2178dc500a645a487b916d22d6197c34b82a3040a366486242a3803a0a8c98195d307c24a3413f42a3885e43dc0728fb6831301646e2842f0546062418f821522e6014c2358fc9213a46e412c89e0863f01643a1418980b20622151cdc52606062616d874280b3119c35180590312136c151418983120c7c39b873923810c7e219831f09ae10d435180591b8a062431285bd09fa365c7e480cd2059218e2b88f8e8c4b189430b87a9074a0edc0138ec10da6088c13e4189863e135c0298431085e11acb33818909fa033480f431f8d46016423382a385460c7c39c91c100a611ac21791728e5f10c421784531d810c7e31286170da21ea439742a38c2e1cdc18f872e80b33714218842f1092088c2d840539b8a10c402c90c7041243fc102909904224614217915908ea45fc151884111be014c3208e8f1d1a119c72e8863230e09544f5828110ca150c6de8e2290cb10c47478e8d086610d425584d9264e397c2de486388ce10c46e28059218e082487f8211230a10bc8ac847522fe014c7478e8d0e5e136c0728fba8e5f150c6de8dd4854710c421791590c8200d4007801d0545014e218842f22b2371402c90c70422461423a917f040a42643208035041243fc007801d00a60a8e9fc88f72cd23eec1258e6680a710c48c784311b8a10bc8ac8059218e083489b820921fe081484c8211230a003c00b847522fe1c2c206872f1f76210443388df0c823a3c746861f003a1cc439c9189230e095402982cb09561e54143828d0166574c8c6928320420f84151472f9082237c218842f22b2463c39887392312241c8c34059886210bc8ac8dc508ce005c0078863213226243979137044a461423a917f010e10c410f90ff085e45640b6907900b2463c39887392312389c8c3472f931210c4217915910c6371439790ff0446461423a917f0e82463a397c365086242640f3842f22b20ad4114840d0e16190401a80f122fe1cbc39b9189230e0a2c12a88652cd12626218842f22b2119c30f8617131245fc23a8695230926262188e8f1d1a119c312861f0c2e18a47308c23231e36f42a18a6f09fa06dc91185dd1311308e218842f22b2218c84c80351b8a003c00e9021184644dc10f822521fe46149ab884b107e4fe447b8fbb04960954733c0b309b6461a611c431204201547308863213237142338017001e0d9473390ff0446021c8c28661184605a482b92c1060620f450c9209064e07bc0f88e9b05220cb48c691891f62463a611c4311846270a734d20b2581399e21880d92041398621886851b2e461272fc4fb2311218e4318431085e45646e2821d230a11d48bf821521fe086489b8e8f1d1a119c2068e5d01b2292c072902108463eec6de854309fa578272ec4311d1e3a3438987172312463c8c38dbd0a8613ec26b922290c710c421791591b8a08748c2847522fe085410c8431230a1984431843121fe1c2c2179159001e00748c787310e7246248c3828b0d2e14cc37280b311ca3eec46e890690c710c4385913721fe461420686610496463c39887392312461c14586970596562c4314e5ba20611a487b4e55886210bc95a909a9ca30f54a644e4fa13a09548dc4e4d84a63f2a4f0c4bb13c1391e723916108d64672723c46f08d245a2717d1a108d245b2713c2552cd623026e2c42f0862389cb0884670c3e185c34a842f0862389c6e296110e765962713cdc51c4e391c39d8e2e9c8f10bc21896589c8317dc2de4e2f886210bcb0c4e278c2e187c233842f0862587c34a8f6c9c47003c00e94690ba602c26eac6250c2e3752706c4db04ea02ca6ead4690ba21b426e9c4ff1ee13716218842f1b8a3d347ab84691ec53716218842f1b8a11c423b91589b8b10c4217916108da45fa6e0d59b286d251639685f1128936f621984350bfe18042de4189885e06226d1d20b27d5366e39d86949b33016c14593491181365e2338d958c3e185c34a4d8f88f23d526c1c2eb07b6520a6c0c5cb29761372343c085092d062673a8e73244504260c4816302110d1e88c857120d10d0e1a3834280ef184430d86d4809f013c03b4493892604120afc6350d0d01de014815f00ed35fe1eb94ec9ad335a407580d91e1135a680080d31e6135961e786a90b861ee2651c3d71c81) (q (ReplayFast.packedGroup 6 0x1812243cecf090e08843d587a90b5e08942dc87ad1d8e143439d87fd0ffe40941c195a30c76163470c93bd1c7918ee2d385b50c8e19dc2254487890e384c74e8667004e37dc3d783b7074a16bc2d387a90f5608941108d6d1c6a00a40288e4f1d2e18ec12a92d9107a48240f788c1050e3a6439694e29c9f190c39a87fd0da61b4413e84db0c09121e2d785b5090e356c3d687ab0cda1e12723c4730209391623781049c7319440b24e2f8072017c0b480869c4f18443c24e2388ee04122d4c531093e17c438392a70b523874286877f0f02031c2324deb8a8e157a6eac55925953716007828304fe022c9434dbd847a37bc20183bb1c6216c403286a31b1209fa6dcc401211536d61d783a1064136260078d890049213e005884e9b331d34af54d97801e1dec37e44b59b2e12d47de84b11f6d12d625a84bb22c1365e8cf8fcb096645aa0d9cd97166606cc54e4d97834606a45424d9585921c920c5c3d10315308e16083f928e5270e1fe89c295770ddc94c4a4b8bca18fa522d00d217e449a514c3ff059e491a50cd1dd21c60a2c8944a13a17a0a4489249eb87aa2dda4f0c2a329951d7616f875c939f1fb495849c386ee4fa2496c3f9125926f62e18989a8c222324c1c3d7135925ce4bd8f6692c31aac55d494f804e426c12a8e3889fb0edc27e494588de11ec7a44935a476518a483c37f246d23267a988c91ec123b6319803524a510ee9bf843a91cf030415c8fe48d3b1a74a3648dd8fda498a464c46b1ef5219e1ea944a8e870b1c39044fd804e09fa21ac053041a48da217c027076e0e94167827e801f003c27e88670e8610d42178d3290d30b3c0294867801e13f40db81ad12c121961eb841a90930f145894743835a06f449a473388e63d2a361c6c326e5159e060900c89fb159c52284fd130654244a781a513791cbe1eb94d08c531dd48e346178eda1d7c8ed45678ace284c2058e7f12e5159e397873305f2185c314842f086a06ec4a781170acd1cce39783e50326253c0d389bc8e5f102c4b946c58bbe0f949b994770d8a39122a0c54122663d0a331c7f70c631b14a874625a47651b22b3c76d0acd065e1f281968acf17642b3461f96261a9c48d88ad0981150679f847308f244ba27ec19f137913ee1e2921889af15c484144939bd63ad221cc2eb06ee0ff41ac42a3919217f2007c2a3087215040078945053d10e6007861f0c2e1a54219c5350c1910c621880df01d63e8a218cf3301ca3bda1b3c0cd01a63bda1a3cf0b01be3e2218fc2cf24a90b6e07591fa801f003c218842f092614d415142cb868e43fa151c00f020907661ea944e83130e14404405387fe36d200ec4ab0881005e31d9668801f3714218842f00a6003c72382230422396c00b90c5003a595c3858e470e5a1cd4717934b22d501661128422803b014c217800f1b2e391a00bc42f00a6003c72384670c3e185c34a805308d2003c00b919f085e391c21887352cad005e029800f1b8a10bc723821108d2432402d8225002e087472a82231cb6119c30f8629019e20f490488c126223a6c8d0832d234a365437a8786802f44c4234913c801f06246e2801d043a429c029801700b6003c0c48059085e45cc8e480cf004220f481b92091182473200bc1891b8a007410890d8801f371400e82250422088c02990e9216e016c007883d24124b749888e9b065a446485b866900b6187c31493e10f15003e2178dc5003a088c87b821d211a0164889822521d2119c00b800f1bbe00cc0ec824b20923e8404381172b21062600e84670c3e185c6cd40cf84aa377a010c2552cd9007602c80531b8a10bc0c480210e1600748b4902d237218e406787310e8246ec88886630d2e0a346dc831f054623948678439107e0814b34909c819f470400ec021031201640298dc5085e11ac80f916b003a0b6c862820921ee033c217805308d637140108189203e01648b586310596425c00e82db218a0834898872f086221242338617002e003c314884103ae4b0417c830520aa45bc8b9876d1b7a021c106811729f625ca16dc42f05b6036487b42db885e1ccc16d82d522da0a444e7401d80a611ac2178dc50042062480f805922d60b2c84b8431001e007412582592cce14cc05942cb8cbe085410290f7218a230c42680cf91ce36e48b6873122e500860c480531b8a119c30b8431002e003c217801d010e0084235901f0596092c1b39097042a079487b80cf2cce02cc9df959086cf0b2c1258059085e014c010846b22d6062480f872f086221246e2800f086610d400e825504b243dcb3382090166431426c85bd09f645b4386869705224c7c9a38e9e8597014c2178189004211ac80f805700b245ac32f800f08ce005c6e2808706ce425c26b88f7107a4b7422c805300b210bc235916b1b8a15ac16591710ae241dc0b687952261135e217901f000600c482a816902de41dc8988199026e270c8628717041243da1b3c05308d6197c0078467002e3714043842f04320854102913121ee431438b8289118627ac426932910ce135c50c42cb8c5210bc41e88e30596431410490f71b7245b41ab9172859720f4904861f0c524e74988402183121cbc2178431109201640298dc50042005c8b4902d2372015c31c82cb2222087c10a82092286427486780350cd20d9c96c883d24124b749ef931108b2) (ReplayFast.packedGroup 6 0x1d041d285af0b4e18dc302831b23ca15740f142138002009c0bf867f0451038e0bf8001004e0e942d387a9076616d410980e31c5e0c84b3a8a8d0ac1038e10b87af075a1ea41d983591cb238646f3832f265a212c448883f258237842ae8e75006a377c125957f1d8a4b34752810501de114c0cc80e2842f009c6fc42138002078c0bf41b3924616220bfcec102fe088c0d9420d9cb20c1476541ed83da083462c86a718b9083635686a919b507b666e8c5f0d56338a0d9cd75020a3b040d9858d042e4fcc2dc85af0b4e16d406f8da083673b040bf8ecf0e7a16bc2d387a90f561ff430284f901a637220bfcec11d9e00041d683a5083616bc2d387a90f561ffc4a5873b0c09057e32180f48273009c2728df11b26096472140f58e6a1b4a077cc0b0d523032000cecf0f521eac243800101de05fc1958e9302be35dc2d787ab0b6a38fc0d981ed02aa05b40b78de90b0e378c07a820d1c360e0409c87891db507b602e80271bfa5464043820d1b4e00f470d82531cf2016c6ef883d2412230427f8ed4836738fc06c8dca82ff03bc2438ecf0002057c6bb84f91b96087c06c8e3e82bf1ea43d580eb065638fa077c1ed090e03bc0bf84e71d9e000427b80ef0f5a16bc3d485b500c610ec10981b302da1624232815f0c220d2c1c2876c86973b3c000834b01dd10ee767800112460df40af434b89ee169c2da8213036605bc2b141b380c60e942d39519101a06cc28587fb152d06ce1db82b5074a009c13e87a90f561ff40d9873909c906ce0d988e116b1084e3898ec683db07b476681051d1e121c3d582130f1232745cb845300be05b49a142139d9e00040f6810501de05fc15a834b1d1e115428c8487056a0edc1d682ab172e38641098ec7051610ea22ac7ad0b5e1eac2da8ecd247a356c1ab443b86fa0e046248ab5034e2f120f6c1ed0209084e0138df904aa084a1a5c45508a5084eb37845283db000407787910b7216bc2d385b508a63b2c328890f01ca36820bfc20d1aea000407782b503da05fc1db85af075a16d4037928524ca0d2c2c441ed820a11cc74740ef81de38f20afc7a90f56341c4a540ef9d9e19f400040e389f23722000c0011d9e38f420c88d8800300042dc85af259e3b3c1098001007a021c2d785a707125a0a000c2b5042611542438ecf004e115c071846b0002426c0778d5e80030ad401387ab087607b463d822b02be235c46a883f25ba23dc000802926b235b20afc6391d5a3a2c38b865f02bd18e638d8a5902be1dc40bf8e9c88d70ad422a87af0f52193436987292c4d038e013846b264618e484d8d5f01c6362a31cc2531b3e03bc6a9446b856a18e4077865688af084c243802708d6115c32b863b1bfa09547694657804e357c12a8d7a8c770ad4243821308d6115c2588639929e3ab222bc44d056a009c21d80f1213635c4014845711ed139e15a8027045510ee21d8ea889cb009c272863b1c01139612a82531b59115e41e920909ca385c0e581650ca2115a272c0510d1511ae15a8455004e1ebc3d687a90c9a1b4c36c93090455115601383b7074a09f499184fc887703bc6bb4213890e3b0410982b51d9e009c078909b1ce2190421d8eaf0c6e139221dce71004e426c3d787a90f561ca421d8d7108f211ac12586d7272e55fc25582871d663a8c44792091b5e1152235c4790e52009c84d80350f5e1ea43d5896511ee12ac41e8a310da24824143864b1b5e115e75984558f2211aa21dc4e70f5e0eb43d48457087618649c4924d0da2142412584ab08aa2592273c027076e16e41d285a70f52139c6b5443b8c720edc1d684570876003c01b83b30b6a022c9da80868c73018c35744e58cee4d52258c47b0209115e3d785af0f521eac3848a310cea4b9402e8fdc887708341544213842603c473842138b4e16e42728487004e1c54109865708763a9400784570e2e0ad401387af0f5a12c423a8d2b1ac2294c3a28e070c5a19cc3c88e0888af003c01383b7056a0e9413f87af0f5a37f4754825509621c6463a8c8113ba11a43a284570c5910ee00785a70b72139401383b7056a0e9413f87af0f5a1964316843b1bfa3aa412a84b113b910ee0e586610c6e385c2588a528427121c38a85a70b72139401383b7056a0e9413f843b04261974330863708d612c463a82551c1205fc6f6446b9d6e05fc70b443b8eb6009c1db82b5074a09fc24383650f5637f4754825509621c646408c850e8a1e8436e890123e651b45e742138c72169c2dc84e5004e0edc15a83a504fe1c5c21d846b08ea11e484d894f1ae200d447b883d1082482446f82130976367c9818dc71186083470b4213856a253c993820d0426230c70b443b8e2e18e40138d61213612c421d4d618e2e18e401a825527b11c560138ead1c023b4c38d864108ea1c5432e8661238e05fc70f4715a6ea19de6c288d6890f083c243463b84ae362a243cecf0f5e0edc1d685a70f521eac2da84870cde19dc31d873b25e24fbc2af46778cde142439687090ffe0b4c154463b804e1ebc1db83a50b5e0eb42d387a90f5608941108e4f055609fc33b8ec70e2a009c84d8e171d5a0954145870f0c751c56013871501de35846af8d7b0516095431dcc53139a18ea33bc2211c7918ee347874e890f3b3c3d783b70b5e0eb42d387a90f560884243872d0cd61ff438482a909fe)))) (q (q (ReplayFast.packedGroup 6 0x1a9c27689dc92770f4c4e889ed07ae258caeb81cb039a073c21192e90fe21cb44f2922713de0aac48985e5139a47cc1fc94cb0fa648e44e947918f22106a3f2c7e514ee1aac53147e58d5a1aa452e479184ce01641e983d70f221aa431595d72b461f9400681c90036327427147e58c56575cad1800d0392006c97487e512d6338c271c0af09c51f9600681c9003602bc27181b719011e464c595d70f224ba40db8a728f231a8c3108619001a006c53b86ab14c613b634a848f092202bc27644e389c6096412b908e89c73e5412a8fa484cf0164133879108460f5c1e984e28d9b44ac12a90b089c71864006801f0c56072407184e30eda1b34420881d0fca411c12a904e8fcb1f9412a81611e4d1f960b08f3a8d9b072489590b10d9a41823c8c26708411b3612a87e484cf01640e681cf04ce0eec133841b0302003400a801f23de038c1be84e31b0e05246ac892f12aa1e4449e893b12621fc4ad2895884cf1054a0140f5a12643ac1298fae81c7072c0e486cc80b316c491783d7001a006c05783d30396005400f80e300b210c47d190b901ce441c07a90f904ce447433095d70712138c043904b19ba119c9be42678c42186424882251b36108a07ac621001a005424680870712108caeb873b25e1016691783d7001a006c05786270c320054369940f12ee039c299860b01ea43d402c95d704ce34d202cc6270c32016207ad40f0956189c30c86d30e16341c02cc0f500b1341e0e4909b0c8200b40e590b5001a0054882866124a63544aeb49778a66189c310861903960734315827b12ee0aac6a549778e523ea2071c5b1245e0f4c1eb8977001a006c05786270c32005407280f11a561b4ca07870b095614cc13d860b1a0e1ca439384231f7e1b8414380e31aa3119c69ac389010d038e0e58f970cc2072484d86350c4218644768d5d1f6a038c7dc4d0781e2072c0728f97039a0aac6838fc29a57036407880e51f823e2427f81cb01ca3e6c0e682ab1fae341e14589fb036e259a4bbc00d003602bc30c862b0eda3374683897701ca03c47ec8fc10a723272683c6270c321b4ca078ceb8ff6597a4bbccdd0c3218ac3b6800d003602bc7d1912101ce32744209107013a026429f897699bb1864315876d001a006c05786270e161b4c66e8fa32242210404c896b19c71d7c4c54cdd8c4e186438586d30c561db407282c710823f6266dc00d002a006c0c080af0049328e0e681cf07aa5884af483ba993b28543af8a76990328443af8a7298f731ec7a081631e2931ee0b3816120a131d663a815b02c2410a63acf1502ae3c7262fc1a5137d31760b3815b20e12e5e1ea800d039a072400d82dd2a4e588255ac91b123e131440c9597072a103a52cc5d32c89252e1f080b291bf237c4a589a694a70f84b10482d8b9e20b2518c6270c3247a41f086d12c4125be16182c913cd253e27a932a929706d44ae48ff91fe067c4e289238d52264a47fc98b0d52258a1b3c9bf033e26121a3c367068d23864b1809d12ed237e0d5819f12dd23662f885350c051f5e14587d691af0b346de48d58a760a7a447c1810f520f94917487b801a006c05793c1016521064e8875f13d9207649d875f12a91f964e88937020e258a3c8c9510d5225523b8c39d06b11ac61eb922e8d430b94afa44838d62120c3f285a10b5a49841d086a089070e741d492610b4a1a82074c483254503863b493da81a3034477980e91e0e03847c24753813a026c5af4745a28a1e4c8e247418d9e1ff238dc027076e13f413e872908d51c56008800701611c362fa845b1aa11c06099836b0eee0fcc90946fd823a5922250c6cf2435091612284a08db31b6467581ab18151bee1df963c8db3542436c46ed8e0e1652375c3ff05a647ba36ccaf5034a302a106c20d0fc5098e1f285df023e098a35ac45b1ddd1ace2f987f308021f8a357c70724e11a2e2f985d10fc608343f2467d8ba6519a13bc7010df6078a134c26904ee0eea199c333065e42f2040d06d0662418a03dc08100f6008a33bc08b007e003a106c67324c21a6410646759e223daa32ec5ef26d9003e00791fe85db003c1764659801e21ea32bc00f2bdd18ee007953a8c73003cab64637801e1bf2316c00f2915163600786ea89cf003c98344e5801e4dda243c00f276d120e007875288d7003c6ee4457801e383a22ac00f0d69114e00786ec8877003c93a4425801e1aca1a5c00f24f10cae00794a8842f003c6ec4213801e4aea106c00f0849078e007862c8047003c011417f84ea3f4a0b2c7fd01ad038e01e8063090611946d5844a809f003c651400182fe00043d780e30396013cb3a81e311fe0caa027c21301c6072c0bf80011d9e009c6fc8e591cea0cac0b2820d103a235cb3a89111bce013c6ba82091c7a4d5476384f70a123a9406e8dc8841b009c6fc80350c6a1ea4448883f1d46377c0ed820d0c963b1412a92cd0d561ab471e82171d490cae3d685af0f5616d46ed9674842f1d0469a4213800205fc07182130eb6078a109c2131aea072c0138df91d9618d410b863708a639d40b284f7006a13e43258ec71b923b1432d870d0d2e0d2c472883f2cd20caa1a5d3b30657082471e4217801e072c3d787ad0ca218b433d96748427072c23984791d963a3c71c8e7481c705fc33f8001004e08b4767800102fe038c109810505be) (ReplayFast.packedGroup 6 0x57e0e48025073a02dc0e7832106461d6c07183e704ce19fc0af8121023a06744e2893112ba1dd41b78904833b17b43ba87d3124a249c8fb88130f360dbc4aa8937125e0f3c907415fa80602dc133802507fe100431386210c32005400d94fb0e121a54244849101921442071c0b7004a0ff41ce81cf039226841c18321024204744b6819d127902de01283fd07fe09344f98401145a274c0af80e30f6202dc3108619039618ac0e4876d04a610441cd8c8d06010e6e12987fb035a2892129c3cf0396072489590e50d9a0a2c31287b4849b038c3d880b7004a0ffc1fe84010c42186431587870eda093412989f106d61dd48aa841123c1094e12686190c56038c3d882530eda02dc012862b08020ff4310878703961dd48f08a1908221cb4aeb424d849a00941ff840113de0ae45014253849a038c3d880b7004a0ffc1fe84010c4e188430c862b0e121e1c3b6825313de280c15d8a7a84a7189c30c87b10da6094c4e689fd0d5218a2129c1cb0eea2862126c0e30f6202dc01283fd0802188430c862b0f0e1db489481cb2176005400f8339066241ac87783890291057e07187b1016e00941ff83fd0802264c4cc82b91342272431086190c561e1c3b687752251038e05b802507fe0ff420083e7002a007c0718993138a26744e489a1133208d417283c704a60524498836902be1dd4126886b0616040c0838ba712b909363d291f310e221e419d859b0fad057e1fe89a106d210044e487a505ca0f9c310862b0f0e1dd4725906d10f2055ca0240e3804a0ffc1fe8401039600540e4801b02be28744f78a2d1406093407183890192030415c8fed1fe23ff41978fe5060605a47ef424d804a10041ff89ef07fa28b400a801f029225640948a03002a006c06488e682bf02dc01283ff02be0e6c4e6824d14010e6e0af8301803e00941fe801502920ffc00d80c90802188431587870602069449e43018396030418082b9034a24da180cff120160ce47f2415f804a0ff4180819f02bd0c06315802508020ff4310878706020ffc00a801b019202dc060839b09c60b0415c960913cd138e3ba900a8737186431589ed0eda1dd415c9128860300941ff8a0104a7188430c81cb03920e24a7d8c8c849b0ff41ff89f313e20b941f3893902520da4126887328bd09361fe83ff13e60da417283c710da0c2c0818107174e259a0afd50912d904e636e8a45051a0a2c7fd40b78eb600941fe840107ce0e7431086190396072409c8a21016e27bc4e8899313a627943ba94cb124e175c43a87c729721fdc2088c8d126d02de3ad8139004a0e74a5281390c56009420083fd0c421e1c351875b073a515c20083fd07fe1d6c51080b707ce189c31081cb0fee10443ee815f143a28b453d89c914060f1c172836b057605ec2f3823521e242cc8768e2d07360a4419c88390335057e3d285e502be289c50289a113e60aec31f83c702f608d4180892482bf17940e48775299624a4430824d06d6398c0af424d839627c450a82350576284caa6415f8eea0f1c1b58aef21e2093484a40b794ea26e451289fb016e284209cc02507fe0ff420088410272057c351840107fa1234271875f143a17b4a1b892523ee13744b59509034a20720afc62b08020ff4310878707fe057c64e81a90d52094a0d4ca7f143627145158a010bda0f1c172817b1259057e20083fd07fe057c09c848d19d606a464044e38ebe2812246c75f133906a63af81a903462074a84896a82bf18ac31087870272057c3568253a38e1d7c50e87751409057e3af8a0a827329fc50d89c51456280405bc3c702f617b411a8aee804b003400d80250f561ea42d383a50b7247bc24684e3083610843fe800109da057c12981390e3202dca84895503522712129d1ef004a1ea43d586190c561db41d2842109c61ff400085b90b4e16d4129415f804a47bc30c862b0f521db424683a508421eac27187fd0e16057c3af8a1d004a47bc30c862b0f521db424683a508421eac27187fd0e16057c20d84ed0b8600042dc85a70b6a17943308253a81e1ce412992be8cc31d7c1e780010b72169c33086ad14161c6629e92c68cc31d7c3dc891323e650dc1be8a0484a7503c270855e82bf000423387a90c4e072c0e48e071c4a392412982551b663b84a07815f0956138476b8e810cc223b2276c6190c561ea43b687ab0c42320453a837d0f0e28943ba8ee689c700941d28421091a47bc30c80250f5216e42d386270ff6000436984e30fca14c496344e38c3218ac3d4876d1dc2390c1638c9c891b47bc30c862b004a1ea43b6862713da21047248ee9091a1fec36989e71dc21a9c38c89dd0a623aca246d1ef0c3218ac01287a90eda21044f687ab13de3ba400089d113ca1ff42e185e50d262234aeb891306fa47cca1b89d284cf0e0caeb40598fca27b44f386a713b9009601281cd039e0f644b140258c3218ac02c826709da24ec01283d307ae10544bb876d001a072400d84e30f221a8c0068015103a29743548c9d044a1d24043848d0ac929764c5819d138925de1c484ec804b13b41338619001a073400a862b039e006c1dd85b70302009405b83830f221db49a7493b89da07340e7893b12c7336c1dd493b87ae258c1c481b1126d1e46006801f02de048a276c26700b21a8c3108619001a006c20d83d70f2227b4aeb893b13ce)) (q (ReplayFast.packedGroup 6 0x67c6e886b1131504561ee88df07ba1b341ee86310bce073c1c989d50d52186431386d30c56045430b8a06822b045449f439387261aa40d589928727186431386d30c5606ac0dd83930eda12348ed4393822a24c20e7c3dd0c6220142f383dd05c218c43df81cf001a006c3ff839325ce02cc2f992f50b510e4e08b81bb126d0bb61b883c51cee4b441c99248839f1efc2f383dd05c218c430c86270da600340e680150c56006c35487ff24061eac176876d039e4b9c8e281bb022e20720e7c61907ba179c3df862b0c62073400d82e12406005400687ff0f560bb43b681cf0c42060427286a90c4e1b4c15a8097031a23fc0e6801b002a00343d582ed0356123247fc3c5039242ac3da905f03562ad4181899c8f7f179c1ee82e10c62186431386d30ffe275435481810c62186400681cd002a18ac0e4801b0f56101c176922f0eda281c3af90ab0f7e3f640c680b320be0c0c8a7821f1efa03b429891b08f7f039c04e91b10a6228e22f3c8df07bb18c41ee83d507ae105c16986190c4e1b4c006801b015e18843158d4b11fe40f40668fda87bb18c431386210c320f742f382d30f7e2274917870905b21b4c4cc89c91dbe264a3dfc6310c4e18643df8ec305b21b4a3dfc7bf0bcf0b4c2f349238a6a4a5a43dc18111fe3b0a2f3c3dd0c4e188430c862b1a9621ec06081ad1246179c3f98dd71139179e31386210e1203040cf8967245e06042f38dce92cf169c49cd6450001248e060862b0c32189c3108d4b1ade2274917870914ea1b8c6e8487b90f606b44fd487b90f6189c31087f30e12067c4b38181245e23462d785b9000214d4289487b833e06b40d2896701ae24e408b943a87bb104c20083ff07ba035c0d6852b139226643e387bf85b2248a1eec62b0c32189c31083ff1a9610043df84130c620b6436983dd139226644c986e30d5247621eec00d00360f744e686a9207a033470580b31fb50f76060903f207a1b8c35489ee822b0f7408a887b11a121ce1ee887293a70dc427d49d183c254e2224c5590892143a0c8c1f50321273e2ed87ca8e3f1dcc38f9480937308bc01d8228934f188c36a49a1894e15624c7c5f1251d26162a4928e92ff1ab4ac7497785a248b24b7c3730ebe509c473496d87ca58b20a7c00b000e053a2bcc5e90af118ee201863a8e33175438c496b8c6228c2134c02704d111d623a8d8e92c70da4ae644878576121a3f4c5cd11b1120e3f4848292bb0ff455d49598b9a37aa4a8c5db2c7524f62f6957a876f0ea41db46bb8db22e2a27ec3a509f9090635d8240849f096412742fd879a0bf249dc36b288924be1c99564920b0e4cadd48ed8bea576a31dd5790c7518b62fa862c91cf0f1cb0242c5858a587232bc4050cad2386321959890830e3cadb4487879e4f8a147c3f1051d04661c38118876f0edc24347dd87fa37ca3ebc5f7041b0f64200820c8f73151c35a420d8fda08344e747298fd251da345c54b0ac10e6e11e960286030bc409d907c82731fac34540538c6204e43ee81cb039a0ad4029839b073a0f541f094a706010e6e006801f056a1ca43dc95090fae0e6ca1f47d7927206944cc47b9927e0ad493d87288e57171ca674729839a072413e800d00363734b10439b87fe1c6c420405382721f7415a8a3111be014c4b3819f1331014e518805286030c044fa41398fba1ca406c80f10e560e6c14381cb056a1b8446f813914a51cae14382bd0f72291a1cdc729056a0e6c3188a3111bd0e6e3948625056a531c46f83e123d2588439c82bd11be18942e991e5050e1b8415a89a71472030407880eb127e0e6c0b78f068e530ad41ea962111c20a1c0e582b501e2036439486e102721cd420895d6827304e4395902a8e53072c15a87d708421ca439c8eaf0516385a470c2b50c6228c4160836682730ad409c903f0512438244ec1cd039e1eac20083ba8e6f1ea4aea439b8c3218ac0e494032bae0e6c04287370e6a281c3b68a350a3a4502029c287039600340e681c9145221041ea8053085e000413e827308ce12ac270850903960724470889d1bda259470848e19bee2594736488f880e0eea439c38707351f7615a8993004a06ac4ea47bf8c4e188420087be8faf328c012466186da222a318c6310cc21892126c1cb039a0932318c66100361f743eb87f72c820f642ef863126991f7633087dd111e21cc1ec81ad037a064c498487387fe1b84313862108021c2430c862b13f626e406b8a6f14ea030420982c10dc6401a420c3ff059e328a3eec6610faf25fc0db81ad12b91f1e2f28c228f730b2416089f48cc319841f2819329de1fe449f4791863a0e2a3a4cc5f12a11b3693d893e89c7138c4704661a9de1fe446f46298bd2308a312c625134e06fc4dc4625835a06ac52045e792ce2614371898e849b101c12644edaa1a180a271c0991cf512463ff92208913188431592f31a5a521a1cdc1cf03925002180c1b506010cce2f98a32860306ac4ae4267a52e1734a1a42538eee1e72126c6f705550676148828d2169065e3f58d0a82bf41147c582592095038e2ef8196816f25bc52382c713a9009607180b7004a0ffc1fe8401073a188400a801f0c56073c0e4878702be27bc50182b9033a05241c29400833b072c1c1808082bf02dc1c1815e81030674126808120cd093619c833321650676878833320d9) (q (ReplayFast.packedGroup 6 0x182629f85d305da18242f786c3150223d453549958b3e297c53287f529a90bb62cf902505da2e7c53242ed834240942cf8999204a167c4ce89df034239fc506875f078a265416486a905d926760d090250b3e49ec4cdc1bb128526664a58a5e932b0684812859f06ea0dc44a18cd514190686812859f136240942cf81a09327548434a498b98f21fac5d2496b8b9e544a4b3c5ef2541254e24f90030a8e06140c1844702821184a4844478396008c2238560913b00042de459f913a167c4b5896723ea1464213842b173e29e42e381bb12a6335450b888d123622b425e84bf0d5a025c41889e892cf22744b589668fcb112c4ac474b8fde17cc37a92f30a72380c3018fc70cf21d2a2cfc89d0b3e1f9453e87f513160a7a3f2c89d07de262c3f288df25fe29a23f2c98b0fca167a4c5c539113a167c0da898723ce23e22cfc89d0b3e25fe47c896b8a7218322cfc5cd113a167ca578a7c8b3f173444e83ef12d631a493d80970b3e29e429c8977a5fe237c535459f884e167c4ca897712fd167e2e387a5084e10b4215817b0bda167c45684bf12ef1464962496b836a06ac4af4967836a261a4b2c5d3295d196632c93fa92ab1d7c1b885c709f5252e3f794d491f306ec4a948d782f617b445e489d835610cc213842b135e146c46b889d138d235e0da895f07ca174c385840b0866109c46b89cb0fd604e49b9899b057e2034991961721f9235e16481b512be10cc4d7851b084e10a4342847d11061a141f287a90a3623e44858cb50e461a8c35586e312da26544cd875b0f321e843ba836506e2268c4cf82eb11ad24fe342847c834306844bc4139880e04e2358c427085626bc4d8895f0a361ac249bd2fd053e24c62e887fe913b0f142e3889c91ff174c1f0883109c6479247ac3ef11bf10b42148773290217a4a1548b7884e10ac291889d8d4e52ec589487b857a4b822bac659116e15d240eca3b103a2922439c7fb2cb92076213842b0a461ac23f2c7f5053d1f5e4a091e712e11efe9f884be8e9f028c054806300451d2629a85f3252d1c6608b89868dc3547c3ec93008da7172c2e389788d9b1a9c26e46b18d4e3602344c07b24be249cb054677880a04e2266c42d085204ac2ba447987a61332239c23d073e0bc413f897708db0104011426384c645dc236919284c711e4239915e848b127c1f2895104c606042eb87a90b7a261421282450a96014c12695892a4a118c0114659885610b443e46578a624a922c9c4031a6101ee2c985910ee615ca00dc4430baa045c699801b2716152c2a481c9014601ec344849a8cab0f942ef96128c731d8c0d48425032118de39188f528d918c61b6836f06d62b72316c069249d18ae2e887ca8c4f175c2724625859a37ba310c5c328a2532a012c0350049186620182d306fa34c230bc3e52b0506560118123014206522f3c3e1101916ae1d392328b5317c4298935c8b1b1a64aca44e7806e017413980b72a310836144805503d50036006820c89cb00343eb44e3801a19da074c00d01d101ee006807a84ef003413b4139801a04e2246c00d1b8912260068d96801f0034007404f801a013a22bc00d0e9d11560068dc288a7003432c443f801a195221dc00d0cad1096006863886cf003431b434b801a18b2195c00d0b19093600684e68427003422a41e3801a114a0e6c00d1365072e006843a8393003421241a9801a0d2a08ac00d065502de006845680b300341094053801a078a011c00d0045009621f864127a9007e08e801b8e3216cc937401587f24812006c1cd00b2014c0e68015003e31a493d8115049a003400d86e1035202ca00fc025022a188430c81cb0c5607243188c8d100a21cc1c0801e802b479c30c862b10e61db497d84890c3218ac439876d004a045431081cb039232341c080150c49014e0e6802500a602dca6a8624816f014c0e68025016e24fc08a81cb039208a439d802523ce46d440040b7839a009430c862b00b2479c1c383811002007e3b680158ba6186400a801f18d2045c97d85630aca054c2d581710c0a02144874059804a24fa029c1cd004a18c43ff86190c4e04540e6896b0c621b4c012805322460164705862480a704540e6896b016e009630c8115004a18c4315896b091a0e0c3b683890496014c1b3912b103a0d2427143678c3218ac3b68115004a1fec20883671c922074271c1bd1901123608a802507aa58840e581c92a59073631881150c3200340e6801f0c56072446f8025091a0f5413f959f09c2138c1c4838302461db42b244e391be045401283d50392073413f848d2b3e138426d84ab04962e5c31386210c32072c3158229246e014c6a5869508ce43dc4b29242891b04540e681c9266e0092176c8e705da2e4455a43dd846a553a1c9c6a91c090d9e0c083e1245d06a637a8f64822b045416f8625035224fa0e7d4472c1506a646f9025022e174c006801b23ca252c9734115822a06a452381ab137d06a608a8367022a54243a44115822a18c40d48a4d035627120d4c631022a06a453981b7037a262ca8489548353045431886270c320b4c16c86d313da21ec0e783fd080227140d2819f12aa262c66a81a8839f18c408a82d305b227b430c86270da6003400d81cf14fe1fcc44e83d71c1602bc27187e51fb5073e50086270c42186431587cd0dc61c246a589c50182) (ReplayFast.packedGroup 6 0x68430748bf834222fa46bc1a12635203e0d0880e9017068440547d583562d02214c3ed07d62f921c1c8ab11be2bfc46b838319d62c844918aab2a0647a45928abf07f617b4214891323e652f471b87d515e211ae3b786dd0c3110a647388dc8707235c46f8aff11560e0c21489228707237c49188df164222ac57f88d7162a148c35385c70ba60f5ca0b943b1556540c01f8b250be20e0c55f934d267a0f3c163808f1c0a47ec36e86850a2614d458543838bda0fec1eb8b150b8e0ffc167823d246e0e0c8f987d50dba04442354383922622341c18ae291af237c4558aff15a2235c491ca93033e2aaa46bcaab2a06030459285ed11ae519459048d785821b8c4878015162a08d446b48df91be248a4a3c6850f3d248e0d8892292871a9ca944941846a0ae4130493f858e2d5a499c7f31c15248e0d28b4092431b8c487c6a70a460b04918872107220e3490048f98a6a126a46fc8ab11be51944559025034a22ac2f889231156505c47c943b007e0f5c6108c370d0a01d46158e7f02222fdc12683cb06e647ec06c8f09205a0894809490b85b21cba47cd503282e025c0d28c3b186e30ac5f285c72ba123d6321899291bf069460a48dd9cfe2b8a1cdc2d10735235e8f48abe91770b64a9848b987d2301a45bc2c3275522ae45088a7963e069461a48a3911a2dea450c1ad037a2aaa44fc775180d220e3af89d2905b1b8c90b481d938658e44ae45ad924238da25ec38119aa174c789853f097a0a7c2d6924b0452343c39a80a910591fd65d384e324a11f8e20088dc88e7084c239472f87fa1cba331c5df0cc51f5e292950a8f431fcc93347958bbe1b3c914849f015a56d42ae84ea8dd308f416684a088531fec6bf41a1885206dc0d044838dd2120a0d0c4290342067c4dd474b8baa254a38cc80501ad13362fc84cc8deb01fc77d807900451b4e29793f48d87151c386849f24de138c95f465988c202a605180a9004515d6322864312d914f62308eee803714f400d447f8bb2179a23ec235002910a623f8429037a11f40d68932892317648fe44298342124423f81a1085215d2304c0972ca915d6a84894c8ae7177c8fe44cd8fc61f9c37a88048923290c0d081bf035626ea23fc1a1130206b44af400d8bf2003223ec1ad2a1211f40df89a888fb06844dd81a12a1206ac521442d8ee61c62215c5d7001910a60d081a513750bb60d492ea8343068421982ed146e10ac4a0842912e212445288e7f173e2824527842d12962922216c3730ebe0f2c342896f0f42275c48191e923ee2c4c51d442b83420bb42148971092229442f98433146e49ec66a91e713ae282433e9297149e1fbc28c8a490aea239c8fb88a0885312440d082ed14a211fc2198b9f0e96409440e8a4e884f1fac93342ed8922133432c89910b9a4b1417694f115010bb60d8895b0a3205e43d185cb139611fc536843314ae109c2168429085617ac1768573117a04cc44f8a2f0aea11f41bf86090f2a453232cc5cd29f115ce21684290cb1133624885730866542473f86b10ff21fcc3048a811396256c52b8a1f06e61a143af85eb099a22ec3d046b18ba651a22b9c49108fe540c536449188fe10cc21386d30d6212441eb857314aa542473f8947141e0dcc3618a6b0ebe370451183fd2bfe0df43fd886514d20b64342896f13c51b0e3eb94168ae71b4c24886b12a1239fc361842d08521dcc46f857307f622d4499899f12020dcca7546c3a82e10cc21386c30faf1fe4587932322e51b0e36189c68923124423f897d0d86257a369c1a10da626a238cc3730f391b4e23f81a1147e1b0e2f4842d08521dcc2b9925f124e38da358c47f0bd217b44da449182f2068436984910d8626a4214868889231b4c248817908521ac438c868913611c6636987f50fae1c623fac1790b961ac23ebc7f91c151efe34287988e331b4c0bc8429138e1a2435846d388fe12448128a5a892305e42e486b109211b0e23f81a1147e1ac63d2842d085210ac2f48773117112463d2847f0866295424889b48aeb109c214893e897f118404344918a3a17b42e48490897b173c29f86048923109c216842b02f2026c3df447f8bde10cc2138429204a12442e986070c0a146425e859f0ff6041423f8a6514be1a1473f9509141a250c1b9875f0f4211f4441890a88ff505c04b87fb0a32109c216842b0aea1e8c2e384bf114e11fc30488d7138111fe2e38433020a1a9c23f4575938e54240d28956897b068425e81a5135112f681281a1147617bc248894119aa282425e8a490d62293c2e385748d63068424881870fad15d61e588b6897b174ca56449183421b0c2f790250866167c25e819f167a124435889c6897b17bc8128575086625d44bc8b3d130e11fc35186a7161e263223fc6850a3a109c214842b097a22ac45488a311e211fc0758cb48d8725c40cf89a88c131fec3f98a7c8b3f17443fc86068aeb16fc30381a10aea1fe44b885c9147515d6369898d0b922992248c19f13810bb621684290ae906860d082ed0b3e102c304870b204a299c1f788df14b612442cf902523ce266a304c97f0ba60bb42cf860914fa0d7453346098c121ec42cf843307de237c8da86c30a7e296c97d8bcd18d2194448746c385da102c3ff922114d118260c389950c1229e45d3871911f11826176853f0c121fd454083ef12ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb744d68b39299624948fb85c3111a2cdc8f683a9085e2cfc3638de4885f06b40db8b39299624ac45785e50a4217f21a1c1f5049a21a218cc34303fa084c217407d80fa49ec768923706ca50fc1ff823d23d20f840c081bd035a2aa438d895515621ea45d393170e6e03e418c819503ea031c43449558b8206042fd87b10ffa1eac1dd82e30bb239fc9c88aa102062b7a38dd1e9037a06b455485c1246e0d94a1f82cf07fe08f41f081810cc62ac42ec8e7f022238ec9c88aa10e36040c3af83bb05c652824a9c4610b15253609e8022924704f4086817280fb39fc0d681bd124647a41f085fb129a2a7c55485210b82254c5588ba724a2198ca4d8097014249dc55982c128aa1b8c52586a3125225b440a90af0e4619fc3428105035201f422d849692a747a40d681bd1552170455083e1030217ec446891b115a151c2ec81111c764e442f38195012e254c55987ab1ca217dc93b85bd093a250a4a9c5c1111a244c8f985e507f218843e98aa308c21dbc0a3858a929b54244914933842e0eea491c3e103263b4247cc0690045237e3ba91ad2995237625e890e917f068421487f9097a243c78c43279b6a525419344bd8852542425e48a7a69a02341dd88a1862e50244b68615134d12f60d085df085212f43fb88a125f2229a455c5231845228e311861b0f0912f60d08429097a53c445080d6897b1fe445544298852265447c4429834212f40d581bb085112f60d08c15034a479c57f4429a3ce2aaa1c1c80f10a10d76053802283ab074c0ea88be86930274355826083430e0c0d082b508520d7446e8c89058e351c1c484bd056a0ae465c83ff071221941a444bda5d2350a1aec35d0853068415a838312f22374214947d070606844bc88dd08520ad425e83ff07122194491819f186e0b1c5e844bd967a24ca214c42911f20b0c0da8b56885310a445182b501b2237c4a681f307023bec1998d21182a12f4489883323e624f4a888e36897b31b4a3184bd1a25237e46f894d858606ac5e848df99aa228c214833318da34846648ce7079e1d7c1b58c1502f617b4a5e8aef124a21b48a448b79a421dd467347d588065412214c7d50851228e45b88a291bb0e0c46e83d516ee25e40d0838311ba51fc46f9509033e2edc1608b6a927f35243ba8cfc91bb23744ca88f911bb24fc4bc88dd0a7e0e0a46ec1a10706237416481ab186d237660a819f11b924fe0d08977127e067c0da8c14927f2e5415e8b6a926724cc65b82c7189d24ce16082b9190d248e49f8bb6921f06dc49148df97ca0b0461b435186a21d54abe48a3989e0af463647d585860b1c68e442998da0b2464341a183421f541c1950908511f565dc819f187114fe37c87d4885306841aecd1f035630e21a4c1b7177106864bc81a106ba061c1a483ff08520b5c3fd965d053e14fc4ba48738b9e17fc29d889c8f43017c0a94429931a0d241ae8187034210a405a86d70f42061c4ab88df05a63e8a214c1a1069227ac1c14349931a0d744bc8383034210a43fd834910e60f5416e94110f12067c44f912c90e7067c4a64349869210a61ae81a112f2228c3d084290a4621ca451d2b30dba0f44439910f0f4121ce0cf8c2a8f43067c61b442987a210a40cf8be5299a30aa214c19f18750d764bc902512f206841ae83ff121e2d045d58429176e0b5c3fd965d12e910a62e386a70a461e845dd83fb0bda517436e86eb1146244c8f987d30ede18644af435d92f206841ae893312b62dac5a08bbb0b9e382cb2287fb174221cc5db435d92f206841ae890f16d62eec5d58b41018210a2487c3832a120682439c6e30d0a14a431b47ef8d0a47ea214c921167a2eda1aec4012566540c36e8b6b17562d04060890f17522edc4398b56834310a40da8429070625e41ae90250fde0682214c98d11f2344c1c189790ba610a4a578d1c8fab02dc166819083431f5466a81a10dba25541e28953221e0fb461541a199aa06844aacc371a6e337c1f689548343254c1ca83ed034230ac7ea95e717a1254e4a986a7035639dc5fb495399b239dc93d88de8853335466483cb0ba625fa1aec35d036a0d7421489790fdf25943ea434992f21fbc1a4435d92f210a41c1835d11f32e540cf8c1486bb329c2e9895306ba344a214c979085223e44cd83c5036a2dac5db8bbb0dc6443c4cc8baa933723e42148979194e34746908b950dc60f448878d1313331ffc70548f9885223e44cac1b50fa926461b68dfa91f325e41c18d1d08522e5447c8d130be625aa47cc3d1013647ec291861f0cfe1a1421b8d09010a23e24c6d02512f110a61c1897919aa49ec4c681ab085230dc5fb82c517a126368128cd50ba634746648d13079625fe8fd86852c8a34224bcc97f12f11bd634782d50dea1afa4bcc979131a06ac61a498d837e25e21a9c3e106a525fe4bf895b1e31261e462898190b6245a4bfc1ad036e256c5a0497d815249724bccd1b035a30524bbd27b070525d605a89571f51233e3f888ce92e314a4aa44189859e062245fc80f117d257e9698bba913f227c61d495baa120e0a4abc957013a026c5ab495798fa02645d54953975249ec636494d97ca30ac5d48bd0924706b45a048df8d4e1aa463e48dda4f62e521c1c3831646069461c438391ba0e0c0d58aaa91bb06ec1c148b98f5a4a7a0d0c3ed117100160d080048c1f) (ReplayFast.packedGroup 6 0x8e6163809d0a460a1c4a487cd0fda2ca41e78fd51626187c91891fb072e08e448c891b0d0a196c3419351098a22b4373876f04be250c472859d0c7a1e9c46b4a67964e2c5c56086ab1f8a2b4c06b8523013a2ea459487ed14ae2caa532c62d0a25298ea818ab28ac717342b14a5f8742090c9a64a5d9f662caa52ac09d0d5629543ef4a5b9506556c54f4a57984629562c8945494a70f8c36586450f9529461f1869527de1b2c3154975847a100c4ba499f8582267c5654a4f813a026c5424a4dabb239fc564490583ea06a2194c9c9075e0ca235ec625131a0932241ce3b0352528c01140e9a6e61af424183e501d11bbe096812b1809114e3b7890481d303a43778452949304b40958c00869b53b421183a1069a0aaa523c3792a55291673f8bf0885717e42154a438fda02e2420c8412c0d27763bb8c0e8c1304b40958773181d147e1a28a2c89cb1aac69443459da206b40de86090bf60d142fb807d153a147c2728ab08a3f2abc355809d0a3e3594452891c868b06b40de8ab300fa06dc541818107ae0d144ee8ab0868b06b40de807d153a14842f2834489cb13947584a4197aa1ab46214a3f85a61cba51ec84703290d9e013836683f707ec0d44a3b968a233e3538b4687870f141e18b468bef17dc46746098c1228b24b0d427111918267688961255a139403e8a35037a28cc5178235079e1ab4a9e8a370576359448d84c50c12098251cccb5020925864b08a2d835a06f45544961946a06f451885e5037a28b403e8a3312c228de2fd9276914b170445788a52571258628f8960945b28b451ac1bd255d28ce0d68a9c945b3b4451687f70bf64ab46b186c5141649423aec7f707b21d72516c1bd00fa28b45174a31835a2aca517c1ad156128b60d68ba9153928ae3dc8104944f179415187ce944b1aac5e14a238d5a353a50fc0fd266513962ef84e4943b0b7c3974289813a52fa0cec289033a3ffc1458ff494371a9c3558ac4941f1a9c3558bd6941b1a9c3558c64940b1ea44f884a70bae06044fe845f08c2016450749dd8bbe2832144d10921960a2481349bf808e27724cac217137d237e1fa88de86930b1c1a449438b8e250a273c4e7260512a64ca84a893c70b7c50243c987c2278a083c3c9020d0f7615d83dc88f30ff423c49858f5a2612312c23d0c49253e2fa894e943317d49d44435859e10d2127c7a3049d285e1e08ab484a70dbc129463d8c7a361250ace7f1541284e1f583ef07da2fb2508c6a72c29283e0d48572941b49449a68a0b811e27b215bc2b7158527862f289e09413323c3538c90895312a465582c7189112a616082b918e1091e2548246932b0b2415e82c318a5038e4ca939280830794022804101c5265601b8994940f49445d3959324f900ee114822f0076021a4f8c1812c1d0d9e11e8366876b16c44f883b4940b02143498472940719bc2c24a018fb646f2499c7b90a850bde17b893293fb1ebcaba49fb85b20f5460849f5a512394c13f47278d3219ac39387088653192c19449d38cd2116220ec3fd06fe1072463c3fd1171012e0b6816b00962532239c389045d02ae11e88c7015607dc4e9824c86cf07ec2398d8907750bd611e80ab047a231c0fa836705ea1e0a4f9c06525011d063638740810716c404189f18d4628f2027c0c7009d11ce17981fd08e527be0e5817693db1ea42eb900293d31eac72049e78c8656ba2d0c5a126151d862fb876093cb185491f49e382220d724efc1df2a0d275e3b6861d2abd08fe2a388db13ae021a04ac23f01292776990855d0f95275e02f806329211d2e2fa874a864f077419349b3845e26cc11349d5845e089c324938e829323a438a95dd0291274e17a8052939b18449d847578b6e1d5a4e5c94d02e9211e0c188469393509414049c78b86170458d49c589e216f20acd04921d2056483449539fba01944a949c38a864c123abc5b50eae0eea4e0c5b92a3e00024dfc02306ba025225fc6b5097e3bba083c2e5020e5802070c5d701c126ee4d4824c936b151c2c2806d25411f1e29587c68f031e041af49b38c921a52286c49f0a661432329c65304fd26c601e9320935f175c25284a700b2072c2b149a98306559a3c1c783014a008a447c7ab047a223a056c0ad2b69269e032927c815b06042ee80ad093e37524d1d2650459267e15e82c915a918c6318899a933b0b2415e8be88c6318c44ce4145828e0514011499d86ea0dc456d499b8c622bb41b98cc08bcf0d742f348c991922f324ccc5a327b9124691a8a8d09212326a5992fa8f67151c77747839332008a3bec7830efa36da399c7b308ea1ccc8ab426384c623224ccc2172705263611e82cd1319265601c80e2931b0f847a3497f9a7a3bba4a6c14112990d76050835c92f3127480149778df2579a4bac2f10e6d256e03195e292af1004935462785ba54ba217c02303ff0504a4e407d8bf601f418d83d51d622ddc0db807d035a17ec18d8eb112ae2d1c0ff8627169107fe0db81ad166a10bc5a282c10a56292c3718929102a1c8c33f8685020a021416c838902ea08bc0ff8ed892af06dc03e81ad166a17ec18d8eb1085e2d144ab8b3712b6100416c91ec92b71ec42fd87fd28f5255e2e183d5111a244c8f98a4b1692100493649558dba1dbc6dc442f835a06dc2178b470e371fdca3d442f836e06b47288b4907aa)) (q (ReplayFast.packedGroup 6 0x174c0c09645020a00044f88a19093a129c27992ab09e206a42ca8147051a08e42e3830f15aa2b9c57a834d86d62a3a187c391128650a4526428d95d62cc457c875f0e5508e65968ab115ae1a1408ac6e3058218da018cb3d29e206840188b191636045408fca91033e2aa208ad5031cfe2aa458e8ae10b9a1d7c1469645161100c6a7881a100622cb408a8b2f152e171c73f8aaf039e2b9a08ad503152d00c6a7881a1069a00c418c81a10bd21dcc1c8811515062a7c1e886cd1226246c8f984c51c421f4c3e78aa3072a1b741a495e7153904561c8819f2c162a1c49291f716261bac11c4031a9e206841a6830f282e025c35381a1009e50ec08f81150062244c8f98e212c162a8a018c3d7022239fca3195d9156e00c45644115a82e025c35381a11cfe013ca1d811f07ae044408a8a9f1542576448991f3119a1b74169863a822b505c04b86a7034239fc027943b023e0f5c08883fb069e2b240188114869f0684aec859d1225073e3af83cb039d0c3e73f8ae9156206842f4960b124e21d43808af7061e242c50d430f947e0c3a1a6c34d061b1734a7c830c869b540c5318e7f16622bac2e3888d122621c43808af912161cbc56382d317522b621a1c19f150d0c66558819f15310c3e4558ad6861b2a6c0cf8ab2857f1fe435842af88b63f1c97e428f87a20f3c542423987960f445444115ab62045204fc93529010096012809f000904562e39463111a2ada04fc9650a1500960028025022a142c2e985f1013e1ffc303409f8be2027c5528115160e433457e850b0ba60f848f28831012e06043d48433020a26fc73f83c9236a08e42149221140a197411f8a19069e0a3c0a3899b0a8108e6b05828d12521d6c40a953512da1a8c027823915961b740c84115813e2bf428583e11062029c8668b9f160a1d2408286851cfe044456e83cb23f60ad44cf8707055d027e08a809e856f0f140cbc94328522c4a08ad0cd03560b2428585d3022a065c55887ff078a4bdc8fd85351229065e0d590cd022a2acc2f882c90a16174c1f091e5106206043d48433020a26fc73f83c915420efc1b8888b08524bfc910823f143228144da828f069e150208ac2c90a1610cc0828685022a33fc55841158ba60f848f281150fd6065c55187911d9243ca157c24d24e10a3e2f8857514a249149c7845f0b0a162c3fa8d3c851b582c3b9892710261efa12fd2fd0b461694370829e8473146c342871c809f148c52b4025800a013c8668239004a2ae416383cf0a16174c8fd868501d3591408240258b8e284448d8815115a131416487b1143606ac54e825f0a46027465a84c122f20092027c239000a013c07490cd051a142c92885d307ca4d3404787a90c2e0abc55c8aa5058e1aac1fd85ed0a46517436e85f1051e144a157c28d05920fbc28592510ba60f949a6808f0f5206ac54e86ab236a0a3e29a8105196a23bc8f9948113e210a2146c50b07ca0a34583813915950a36146813903562aca146c1ab153d013e027823995fa027e0d58aa8809f142c0748617013e013c5578aa5153a0f0452a404f8f9a0a1c170804f03562c0c55c86e30d56148c06090071ffe0c3c80240e9960a06ac558409f8a16027c5cf8ab2813f185c14382e1009e06ac58387eb0acd013e02782b71605013e15f82bb157100167e28005162e2ab46b18eb1013e2ca40278ac11ca22cac2e380e915e652f449291f7111a58a2074c3d7009e2b047288b2b05ba171c1fe93e508362b941e5875f111a073c4898b1f106647cc2a38e3728da1dbc36e80e915a608f451488c7063103a6060893d024a17d42c7846107925952027c04f05ae2ea4569409f9f8a3ac41eb8d63155a05ec00287a90e061fdc331861724a22e9c56986c51a162b0404b83f7046a0304046808f0572027c5798a07062e0eec2008b2b0eea27b419b951a813f1fdc9b986a30cc62b043d483d707fa03a423c83bb16562b9417187a510b1013e1e786ad0b8e1e8c0bd809f15ca1d7c0278e851226246448f883323e621bc11c8af307e60dac1729149110108e61e783fd047230441be8b2b073e0e84a0d869d01760a3436e82af15a508e63f8882e813f0f4c9f2934114ba2bca027c3cf0f4605ec3af8e851226247c8f98871009e2bcc1f994bd05ca1c045958881163e08d42fb8ad2809f1d7c742891323e60f3c35685c7009e08d4569809f16561a742358e3683d31dbc30c409f87fa1fc437b834d0fc1013e35685c70f76027c3978a94800b2c5c7e2823901ae358c593800515a63ac407c8165009e1bb207cc23d07fe1cdc9289317174e03e4018c34306b9001629183d504962524160830d16521e8c2e38391165610042fc82d9182247bc20d8af315ca0d941f883cb2bb21d7c172910f23f6244c48c94b50dba1a0c438886f0fce0c243b7803125b20a3c19d883d10f207a400243918b8e1a9c49080cd28a90c3616082d90fda2cac1fc86e307aa304457994990eea2494493892910da21d440a87210e461a8c3428b0d0c7a0e9c1d4841104fe2ab4758949703a203042f68ba712da2b9400a81030eb60dac1c8830c8c7b0f546088af3083647bc1b28ae505ca0cf409287b9066d08e658b8b271f8a2b0453380d7047205945938b1715821aac7e28a6701ae08e45958aad0bda148c16383fb28ba1b7475883ff05a619522ced1f32c15) (q (ReplayFast.packedGroup 6 0x325a055c2cd01550a9e15382f489231d9c31c43518bb21242187c3af06a1006e187801b2a1222da2bcc5e313110d0e31b874a861f06b41a1830f003606bc1c482df0d260214118804929190d0e187801b2a7a006ca84945b035e006ca84871d06861c843b8888d123a22bc46e85270bf90d0e00d9609061f006ca8489b5078e266c2bc834307120214748899f1aca2464437830f0da61cac04b8f8327590c3e1c48e91133e1d7c5bb82d30846540418789ba8687006ca84899b020a0e24748899f0d5235943af86e71232246c0d08813102a0d0a2bcc01b2a1226d42fd83890f4e15e436983ff05a626aa2bcc99b046a292c37183f9124e24a492f8861102a0aec14a87d7020a02140ba812511ae26ec0a1890f04e215e2373c5e30dcd26ee0db8b388e8b1d148e349b5803654240d78768935f09342d546598cb249724cfc1ad0ee1266e0d6965092ab255482682572cc9255684f8e4d222522968629169265a41da3b4c1ad0e3b06dc59b45258ed205da1a1c6850a4a1e644aa871c861f0dac172830e83932ddc5b1401b837e072400d81bf133e0d0c4cd9463123a1ab457d811725d6025c29088a4933f06b4609499b835a306a272c6ad09c926162a38a051ddd26060a19210899b1dbc20284cc92930fa4b1f41eb8d5235020e4c1ad1795006e0d68afb035e07ac0df8bf123ce306c2e181c90036305408285e30a4e26220f5c1ad03d524d649a80a883d706fc60c8343183614ac2e181af17e22bec0c0863b03d6262249ac24d27410d0e8f38afa827704ec1a14921828214f243bc70110ee237a485c185094517162e285c1167d128e2ea85bd09460bfa472c547135e27b2378c2c70de1237e1b58777128d235e1b582e511bd0cae290898883731dcc3bb8b8e835f44e40d785c10b8a170c2df85fb242a06b446b81b915f62cfc5a394590656290c3518b450f8e2d2246bc1af0b7e48543758afa916b1dcc4ee41af9cfe2bec0d79138911706f45514393879e0e4a0d7ce7f035a22d446b82f911ca554cb2886eb035e178c44548e591ca0f4c16f8c11035a06dc5a48b3929ce2784293810491cb06b417c88d70dd606bc0dc88dd2ca2222c1518bd891af39fc0d687711fe606b4b2883851d220dec46b48dd8bca1e9a46bc1b70a562ce44f08b48916f06b445ac1b7166522ae419885d14e221e2445d4e70dce041242cc1830a961112417cb332a122f2a3f0c3e918191f3e5048c8485130a249d68bce87bf010ca59432b87be590419541eb8bc610a2028c051261e07aa3dfcaa505922aba35bc6b70d191eee2fa849f13751e4623891848f1f3dd478e85711ead1c5e15682a90cd60eda346c68d0d22014a389d4dd0e2e1c3c38991b88e2f470c38b91ba8e5345c42b890768547178c29582a32985145630a86110f1d11163d585f90a290d1610a93b8835f2374a3c81a3035e0d140d681a300fa3fcc3c88728868b06b42558345070a01f43c884451d221ca60db8728888b06dc22247a7836e2d223c8c4ab2a120d12394cb3317522d1a222cb3316922d141fc8444835f06b40d7441f85724bba0d7d4790e5206bc0db9509167d06be0e4838507a617ec0d780e10ffa40c420f4771836e2d1a3b4c4e302e91d2673f8eb08e531ca49564737837a2a72395c235057626046b247298d8a147a1dcce7f063507262fa81c907721d2a390c5c30b8a2d1a378c6e308f906be3d5874a834728d40dc8bdb035e068c649950916c11b0e452892a837328d436181b88dcf170c6b2852528c11b0ea8486e0837328d436181af037237fc59a46c397be068c36146e1835a1b4e0db8b348d8b060431d432b8e520caa361ce7f16c91a7630e95a68d07026c04c8c588ca7127c36943278446108a05cc0b9023a0f6c1c38653064d094e3db942d04a5196e2aa928e8cab1dcc45b444585761112329c76928b209bc9f3463d8eee341231dcdab0c6f000430cc52f0d861ee20e4c5331b5607244e0459d8ee6289a222c5e50dc61aac63b432b87be16720e4c6f1093e261419581c9088a16ea2d6cd390eee33e22cec7690172557440145778a56148458c4447806e3b92187c30b020605da184c75f0f3a240448188b523ee15da17dc2e5078e221c17d886d06110bfe2ea844685f71e8c442888710f247dcac3425d87961e8cafe424f846a1aa43d1825d05f6093c187425d8f46300c17f957104b9002e005800702a5159e7a2816120a5150694d8f628a37011c22544c180da052a235c67300a5114e0038122886705543ac43c18d961d9c4b6431d82ea0c740b8434f873e1dc21a1c2f1021e4f4218cc7750b5a0c2a18ac93b0fa50c3e15d8b10861b1e948f9885d10f2114c3e842db8bea26a2157c7a90e9501061f285df29ea0102147c773288a4de2146c38723c5051e11995b926dd00c61b88dfa804b117c9b64005800a00c4012411f8a6a0aba018c03128a6051c08f8031028e2a5c14685ef0b9a4884b2287f9020a000411f83190d0a1a9c1c8830d061e02d452786d7051e0b6c77b430f87fe151c2e685ef07aa0b3c11e83b513ea0eec9a98959062a194caf9430d8686296a146c147061908e61608014828f540c0a38b1d15522c64a1d9417007e174c0189645020a14a497f80010d0a27c408a84f3255613c42ca8ace828f00c497f851924421fe473f943b0206505c01f80972a06) (ReplayFast.packedGroup 6 0xb749a292f505c20c3e15e85f303562f1c5fd8bf30d521a142948531220e23d488242dd83562fd45d48bc685470a841368cd500f60a8c16bd025198d0a8e66a927b1752315a150c26d19aa479c03d8297999e06ac5fe426daa1201ec73f823b8036332c00d826c842752bc3ff41ad86d6523a06bd25107ca177c0c088a680f7084c0d680d70476284c03d927b22361bec44185c7204a30ca0d6c01b0476035c1098be7035a310211dc23b129608ec634809701ae01ec93d8213052d0a663548a1711cd0a5e4ce83cb14b2409414b8be917c21fbc5f1429786e20f2c1f5887b1106221c2e38857185e45e45e7423b8036035c205807b07961ec49f6821317ce0af43af837111064b842cb85c7111230b440991e917a60bec60484cd0f39084e0d580d6836f1ec438c40d7836e174ca5780d6836f54240db41c7803635120dbc01b1952305c1fb817b00f61e8c3af81b71a4e52044928c6924f6025c63782b903520a3a0dbc01b00f61d7c65480d724f631bc15c823523d63454ab18c6881af06dc3769509036e035c03d8cab0ba61ec493d84a918921aa44738913123621c440a870119360e0408b91e32982329428c9548836f54240db807b183249ec5e582350ebe335cab941b7aa1206da0dfca59020906f63ff9468836f030406b807b0f6249ec63484a905c2409436b93fd036e401463886ad1a2d06de17084a90f621b5c9fe90050d521a9c63540d7803601ec3d880d72a12201203dc07b036e06f40e381b700f6006c0d58be6836f06dc03d81bf04260af437d81ab12963112109c1bf038f2e8c0db41bf803601ec8f386de836f06dc8f3807b037b06ac5f541b780f60efc8f381af036e310c018888710ae49ec5eb82350692409461841b7835601ea0d7c01b0dbd06b615e86fa80f7542403d40ab81821bc203dc07b204a02aa0d4c857108101ee00d807b23ce25946924189a58a120480f40f3a8121022039ca5901821b8c61280c107f617a4a3786e3058224a44958239020a208c43088151072071c11d852901e60a5c391819b00e620a409783828157006c8f38d2480fb006c06b407ba4f612a417091e7183632b436b8d1918e631a406084e527fa401200dc1bf0035007e93d831a803706dc00d92ad003601ec0c4801f037a06a48f481af0af202ac16b807d035a1884397888a835306a473f857881571ec41eb80ab0bf61ff4a794189803e01ec00d81bd054247a41c992af00fa127c0c485330572179411a925d012e084c2e189bd0a4e04149fa86a305310a860d48213a27215e20d4ca2d01560c3c3a585c3065506260de8a370f624abc39591e9145a0e4403ec0ab1461007e768801b80f606a428f801b0156007c0c489070ed206b45a486211671007e00d83d50b8602ac3708213035a2d2459f807d05ba1b1c4d68b3913c218842938769003e041203ec1ad0dc202ac5a487b1003601f40d085c30546266a109c01b07aa170c05581ad0a422d2410989ad13c22ce2109c3f90f6201f40d085e3056a0b74416899a8353147c57d407b842601ec0d4899f042601ec0d492ad00f6006c38d8720835306a40d681bd24a2177c1f280970a3e0d9cb2087030fee198c1879373267a12f43519037145a2a7c9bc80db0d8501ee03d899f0353147c0de8a2e80f7084c39081a9255a006c4cd807b13d61b8203dc52b035a006c03e8b4105821b8c5258929102a1c8c33f892724be16743eb85c500f6041422684430d0d06a639082132a12170436285c10aee49440518ba703520f644a8811107fe4c5c055824d05a657240fa82a9092206443c483af054210922e0c57707fe17040d785df174e06041ec87a914be0eecae488a08aef15dc0d681bd146e2a7c52586e30f8e0b0449486a3102a1f5c32981048aef0c3c2bb84bc8b83060407c807d097a47a42bbc1bd0aee06b451b8a2d153e1b8c2e0859c8e430d9c57d442d885a240448191f310da536c3e943678a3e3b42109c1ad01562d2410981ad037a02aca848ab2842706b40558c1c83fb0f644d641e3847a100c45c81e305a208f420188b90e4207f41b3821304fd1cde1b9828e8ddb54245ef46d393e212f22d5c24d26a21c1c2d5451fa4f6006a215c2c305922f521dac2c905862b0a187c51f00fa006a17ac3ed0fc102ae0558ed105ea49ec0558afa85eb006c76880ab85ea10ac03e82cf07aa4d4438380ab14520ed4187888e85eb0bd40de801b035e15e60d68aa085eb10acace81bd05e90e4e00d8a3285eb10aca9e83930da6147c51782f50aee15e40d04393885654f420087ab0156006c51b92ad145e0f5c2ee925d1196170c8f28097035a14ac39b875f058e55cc1c982330dba211c49a424185a60df4a808c1081570f5420086ed0e0e28a412080aa885710ac0de8859116e01f40d085e3115e44e4a9e8a2f23d2170c2bb81ad13122a8245bd2ad115f255c42cc01b2a7a2164957872b803628bc0d68a9d155e1cac5d4809724ba28b242cc01b255916ae18785aa8f4f19c41af4771870207cc718835b1a22050c99f474b8bc6179459241b98372257a390c2d1248d1c7611a88068dcf1dcc3bb8cee8da727ac00d42ff92160bfa028c02900a119563e68654861f276c187463993364b8a31bc3bf129115de2bb800484bf14d412f4031877e00c22fec5d510b1060e0c1897485eb271c00241a38346)))) (q (q (ReplayFast.packedGroup 6 0xeb41d4840128f6590c16c83d50ffa081c06d80a513be021403c81051fba14a4342819d0a86132c26c82db0f050676882821d042209fc393819c814b0f5416c964324d610044f583a9026251ec3fe820701b649ec05295371ad1071e7fe80d31e5902961c480a503fe27ba06dd27b0c720acc16081c70f12036c36785db04fe095c79c80ed01a6443480584f909aa440487d92ed12f5095e042821d25be041206dc63905660b04a9b900b01a6036c79c854f2219081e93d947b24d6100409887fd0c7227ac15982c107560ea4b21838905b20f549e7827d0f7a1d040ef8207038e1e2489490f11f4e1e5c06f911f043a3ce2103c38903fe081c13d8543010a50544e542078192024c4f64131a8f649ac1f389eb0802590c1c482d924f6189c15e8257056604c410393cf0e72468c2a880f12b41081e93d82d92c8649ac20089eb07ce0e2431382bd056604c40ff82571fba081cad080d91049081e10380d9222d081e267901682a3054414c4131a4d60ea44f5947b07120b641ea873b0e5a1cd49e7827f040e08740ff8fdd0262067212bd27b2c8649ac20089eb07ce51ec16c83890c4e0af41d583a907aa095c34f81ff05424f3c39c827b019217d404982a306210a8693d964324d610044f583e70712189c15082bd8036068415982bd17122d0c41b8b7c857b006c0cf8bf9188256cc61f42b3803658aa150c3890c4e0b641ea964328f627ac93583a904ae1a7c2a4861d03c2077c200927b03fe4a0c4f182a102e62534052844b0ac20a8e2df82a3033e006c5f38c0917f231041a68c3e8547006c5b68b8917822efc1a68b7c85430eb41d5855b0396023c801425784fe238439a89d681eb0ad407a825504ae3e4211bc23702090a6e2038707049a458a14ccf3701a64022077c0ef179109b6500875b11f61f6c8df423b8d56304a0c9c07b097a479c11d826d053205b40b785d925f6151c0c98c69179a236c1cf8651151a112c080874f0b150a66136807b097a045c97d8c69179a0f7c7898171271a028c4a6426da3ce01ec25e81170487151c1a89300847701ec25e823b0486176408b854718d2236c464892302e605040544243810a08ee08b8176846f150411b919d08ee45a211bc47b2c4907be1f0821706ba09f20dbd00901b6442a0a8c0eb01b23c3a098c0db01da03c4780407b9cfe54240db9025026206dc03d8151066607bc11b91e703562ffc1f78bfd178e027c5fa423783de01ec0db8151066604c46638c5719a208dc667809f07f62fc211bc1b7174605420f7c07b036e14fc0a841bf85a21be40c84151826206fc93d91e703de054411b8bfd17f62fd421587ef17e508de93d8131037e479c0d581ef82a2333c6638ccd18ae331416387ee837f29640db41bd8bfe16f2098d509026104d6172836b16ce1c02098c1b712ca04d40df8131037a07bc3b98777181e1b641f682c524f6319a0f7c56b037a04d43c481bf0f621ffc8e84135837a06dc2f9927b18d2025c0df813106e21d7c0d5842b026a0fa415e84fb0b8e25ac5e7413586e21b6414c8bc8826306fc0db91e70ba6530428c81bd18d2025c0c983bd24f601ec14381870ebe08ec4178c011832269416386a92ae60b941b5877711ce0e5411b89131232246c438886f102a0cf419d94ff026a04c4b0d81ef03a60e0a11dc5eb04760dac3bb8133061108ee36c8c61058e1aa4473891b102a1c943428a5919c906fe8f381bd037e0bd493d811706e206ac6068c4308560b943bb8637110a22244388813067a237c0928c27010a05c20dfc1b723ce06f46768d29183621dc0df41bd836e08ec2e991e7037908ee0db823b00f6100c2b58efb03e60e043bd8193073e0e841ad94d7022e31a40bb80a9260619f41ab82b2847706dc03d856b03020f8405b8353111e004c2d541b7836e542411d41b7aa1206da06bc2010ffa035c5d341b780360a8413683cb00f606dc1218cc305460e6c9af829b0586103c44291f305aa1d7c15ec3cb081e0af427d42d58036527ca248d00854709b43af801b04da0a841218cc324f6006c1e5935f05360b0c15184fb081e33d415ec59705f5090e136875f036e0a8413687b100f649ec14d82c304850a8e16186ad013a285ca31424388060b540f98381048620048958d110ee21d44347876c8537006c14d41b784da006c0db42a1803609b43d8807b0ebe0a5c1508d2710021dcc1518d15182e38dc49388130f3219fc16a87468547006c2e381cf182d0a8600d826d0f620a5c03d82a119d249ec63782a328923452151c01b0ebe3a1448988710e02305a150c26d0f620a5c03d82438dee101c16a81f30702164c3bd82ab0efe090c37a83b6852f201403e426d8036479c650407baa1201ec1368cd500e6324c0d58bda80e754241368cd500f601cc14b82a105460f1415e81ab17fe19845f7429780e609b466a807b23ce17cc14b82d724f60b749a292f505c232f418742d799aa479c14b8bf11982030465d883510ae49ec6348c57012e252c15c8235122e3332039c26d19aa01ec195807305ae49ec81282dc85af33545f88cd107ee49ec62b809f05ad01ce195826d00f601cc1368cd500f606ac8f38bfc80e733545f88cd1199e17ac060807318ae0ae411a8ba3240e3332039d251012e33545f880b7298e01340398ccc865709b466a807b0be6101415082a324f6) (ReplayFast.packedGroup 6 0x178a2fdcb5f16b60b743d483d914422c3c2e894410c961b5403b8b4f0c461a6434d87870eea3bac8ef86e316960ffc98a85f129ee57c22f2ce0b05b9178e9108b568b8b2cf416e45c38a9e067c5ae86a716a9170673f86388b7f110c0cf82628b57542431c459d85a2164e0cf83b68af310240cf83be8aef05543a44541a35a38da295c3d9139d0f9e16e819f061d065e1e2819f05ad047e8fc84dc811b0b4c04682b3013f1124a8481a525910236a78809f011a0b4c5f5409f811a0b4ca78819f034a2dc4a848ad6811b0b64169808d13b2150416982d9011a540c62a9417287600fc5e285d3056a5914962902518960004955852b12e223bc8f9960b0da50236046854105a60ad40cb87e9023e1ec491081a107ce027c7058cae87cf047c3d8922103421aa44b8877311de23c447991f323ee204ca4088c528c6251c1f38e0b06ca53f45b44567983e23320cbc5cd28cd047e354811f123620544b887e9196502362a086a905a60ad43f985cd011a047c48d881512e25914659411f918a239c5b98e7f1931023615a82d30a820f3c354808d0dba443c812856717c6505ca1d95091cfe51b404b8103000a3254492875f06e65362046c2b505a60b7c2a084130832105c16c811f0f6206842f885cd011a006428b9551032e4bd4298849f0b524a74034855b08c9145e99e897d00d216a2046c7b1034217c42e686a91c3a234436b8ec3032e505ca1d934d2a1239fcac9808f011a1e3428985bd0a2e0eec29a95bf00de38541af4197813e159a08fc5f105a60b7c2a084170b9a0f3c35487b105b2151c08f902500021b5c76185bd093a129c9a68567013a065a2b3cbe3033e2da22b0c623275e231a2adc6112ad1150616f82d30a81027e7ea8395013d15065f4819f034a2dbca848ad48a571aa43538c4c863f1d4c04c8bb283db0c7c2958b0f0fe607b40f5c7cf0a821aac0f54541944634fa0f6c6dd0a56505c1ff85410a9e51b40d2819f124a00148fb91ed03da1544aec86ab16b915465aa86a91761153e5078bcf0d5230c22a0c52d033e14fe5208c2e8a5b2d6c5128bae8a57133c29586170c7114ae267852b078a067c30b82d68a57133c355830f033e185c16e4527825604b460545218c5a3a9a24dc3a316ed08de24d823685eb0b0415c82f481cf3bdc0738f6684930eec1b188a304910ee67b4815b20f50ebe2b3816702c63c5a1bac943285257621b8c3af06ea0ee41b8839b1cfe1d621dcc3af0772064c0da837105a10ebe1ba83af0a3f0c6c219ce7f03250dd61ba8373072639fc21944fbac660412272c4ef0b7909ae4b683e504d649420fcc1f917f5006e00d8cfa800b006c00241658036059219bc01b066d136600d8c3c899f006c69d44cd8036550a246c01b1559122600d8ac08903006c628444980362f9a221c01b177d102600d8b88880b006c61a43ed80362ed20e0c01b03810fa600d89b687bf006c5a143c5803630b21dfc01b18110ede00d8bf8875f006c58043ad803634921d5c01b18b50e6e00d8ae48727006c6654383803633821b3c01b163d0d4e00d8af286a3006c595433380362a52195c01b16510c3e00d8bd285f7006c63f42f58036322a16ec01b16b10b6e00d8bc085af006c5d642d180362df2161c01b0a590af600d8b6c84e3006c6544263803630fa12bc01b1881086e00d8d4c83f306945738bfb03f23334a84819f16fd07e60d58bfa83c7279492241c980362e242f781e3170207242cf8b8c83932ce400d81f9170a1a9c29181e317021ec45c485cd0e160694545922125fe59143f98b8300021a145c7811516c607248f98e3728da1dbc36e89670cba13e427a85950dae3b0a0e4c91316260ef40e441f9803640945c441e383562ce20a5c14b2bce0b344bb82a307c20f5411e92250c4a078c4f382570502077c10d81f3073e41f424484ff04c6093477d81f884c724dc0a1875883c7579c31284ff0296579c166897705460f841ea823d244a078c131875925fe07e636e81a10e0e07e2131d6810d7d078e00d81e303be052caf382cd12ee0a8c1ea862508ce4a2413180051df60932131c4670a12055438380c7010e1ffc13141e38296579c166897705460f841ea81f304520e0438387590ffe0a7a0f0cb49036a30720a5c2cd0c4a022c15e818107c2052c16189d103c5052eafc8403057a0f8411e8181117249ec31282cd2bce07cc19681e10e5e1ffc168806502960bc427f8509084a0eec4e8864d1d723a847438e2908d209c2168c2cd057a1cbc0f081a124f6579c36e81f30806291c0fcc01b000a06ec0d290cd18362fc46098c1d2bb248ec46641e1857a2634312808b028a0b3416881e103f2120a0f0c2bd08060f8411e81811172579c0f0842485a30af41f08403047a060445c95e704ae274421242bd8c4a579c15e83d512ee0b4216ac01b03760012168c707052e1ffc2f884ff28d50b1604595d2857b189404582cd047a0af4b1182c38d461b042d881e2857b0b34af3862503e608f404587152bbe09ccae9848d03be4d9c321822a854708f4afb922c8543306c00d8d25034a067c5828b9b0533174c90a819284f70044253844884af190c9b342078f5a1ebc029419d873a4f32052c06308c9007e052801e8263006c41540a587aa0e2493583a7290a029206dc01b0f910296098927b0c7227ac15982c124d6)) (q (ReplayFast.packedGroup 6 0x206ca36433ba3da3ac2119c3b7077e095c19d801f061e0f1c38f82328677200c400870b06f508ce1db891304661c6c2cb84d9111a479c13142339226215412b83b70b2217a44468405035e007c187823306920d0c1e24233876e095c4898591111a06bc3858803003e0c3c13183d90f5217a420283bf0eea0fd41b582e504661bbc11a81e70892023419d83ff10ea1d5c49387d10dba50f424d83bb0f52175c47689ed0a0e287a38dc913077e0edc1b582e504ae0fd43ba8aef0fa6249c43a833b03ce1c6c24686ef0f62489c400950907bd1bbe119890111de0efc1db836b04ae1dd40d782630e161ea440183d9003e0c3c1638235089202341ff82ab09361b741dd86ef2a2a56fc1e281050e421e6c33f808508e51c863ad956a8e370efc12b877507ea0dac17287d3124e21d419e81251202055438d8337035e251c515471f87ea1dd48f994ab07591c6e12b87750f621d7c1e588010da70c542c8859b0f6e0eb44894661a0fe15c48df453f847a0f541ff83ba89bb17bc330407580ea0412265d02500090726000819f03920604a0b95090bde4bfc07481a5000903a62659272813b0efc3f987fb181e302c04e80e90d4e14fc60240e99816137448d8815115a0efc3d892ff0a320b642d886d3167203a45ee82c129251b4e2a383bf0b9a302c2f787b1282e47a404b8c0526a6250c27e897889bb137459c91e91cfe3014aec8bee813b302c3d88bc901de027448d84dd11ce2ce473f8bee813b0b1c1df88ad102a25c4082853f180a1bbc04e89430dba127429a951e8a7f40941df40e99816246c40a85cd0a7e2f2407782c712e203a229fc9eb03622a8a289c54f0a7d0c9673f851286430f3c19283210eb607443db885b04b5144e1f3801b0da60c6c2df81971752144a38cd0e701b2403a376c3b516050c7e18f8c848d071a0c376458582ee31ec00240ff820a1614922963281f703ec07f86e782e21b9a33ad08102b63dc22c7c763251514be2e8801a892b16cc2a68095004511a603184ef0cfa11921bdc7b1035d053e0a792d484731254234810480371d242c78cb10f620c6c36a83850a263a4415c823501b60dec2bc81af0e161b8c03e88bf1c42006c3c485e9125208e440a80bb2a2a1bbc0828197010a14bc33a458f9962163c36982b306363a4406d84cd0e2e050c9f284390412260238bc6d505721ec42bc81af0dc652644948861102a107ca8a86ef0176041438681968da70e1418d458f850e0c6c1c285128907024c47c43c183263f120a2c3c11c7617640c084bd0da6151c50289fd0bea129c0a2858f0efa120a37bc09724ba198a289c08d10120aca18ac3f5062910b61b987730bd210b2063c49f0a6217c438393510b52144c0638e148deb151c9a946f19c160012377c6ab0a461d0a276c5ef09d91bb632a8b788dcf31d400240dd9fce037483746e1acc6112a237c46f1b3905b60b6814c84e354f409841a787121b7a04fc2b3013e112413886e1034e4b22370c2f903251b7e12586a9058e56f236ac3e70d87007c75845c1835e1c2c03e43ad8eea0fd43d2836b05ca47cc43881ad10f21f4419d8449011a08cc55341af826217040d783ad000a59047e246c188121dd416d43ad835e1b041c483ac8d8306bc09894fb07590ce619c8fe6875b479c18d41af835e098c2e0832b033e542422141af835e0eb22e0c5c11df11a7e32a869f05f517060d281310b821fdc13145c1834a17041314663813a0f122e0c131034a3fcc0aa85c107b253b4b2081b1061e0f7c1db83bf078a112411a82b9013a0f1c9b98d0b174e0b941b486a30eb6040ca7045c18cc63ac22d5c5c729a504c693b85c10b56064c098460987b2529223dc609233111be9e3847b08de3d5a31ec7730c79159e2b386ef19e51ab630a8e2687571ab41d546bf8e5a1ff207ac0f51f391ab61c186a903f11a7e04e809905ad0c7e125831e80b30164343469b8d0e1f9234cc66526b51a1e4ac80472c911a1629a80008cfb17348014661a6c6181a32ac09b013a084a10dc7a50f46086a194d28927cd0a061ed8281065209f21bcc3791b0518e63af912088df11bc7b6447b88f61e42313c5a327ad189686390d70ae2419223ac5d114a511a6234873308ea2512311cc150e3e30722b3c6ef025230aa23bc6e30acd11a6399862308ee11a47ac46239e9e11c48ad462193324b122fdc5fb000a069461745fb985e06ac68b8c2f2a12067c5d742dd86e60b722f2c7f32579178e2f7859e8b8b084438b45c3a18a45b4148901e894719543738d2087230a7c498860485bb17a43b9830884272ccc16e839104262d7c3f985e284270b742e685ed0bca2d5c2f792c50a3217ec1098b510b8a2d6c2518b4b184625ac2e144a384262d442e28b5b0bca2d5c2fd8b5d0a8e0b742e681a5150a4b142f786eb03fe0b4c5bb8b4d073e0e8c1d285bd093a04042518b550dae170c1ba80e5019a13cc8024101827a043c08042138bf61f3410945fb85ba17ec1c845e587220b742f28b5d0bf71fe42f145e587f6520449488150f9a1ec41098b510b8a2d6c3d882dd0b9a59148128b5316aa02d436b86a7196a03947e5421385ba17341c8840b04250e461c885e383562d421c8c2dd072217cca1782dc8723069454285e50b8a2d7c2fd8b5b16aa2d742e385e329ee0ffc1c88b4a8bc72d7416e8b4d039e) (q (ReplayFast.packedGroup 6 0x7b604c819c83cb57a427441e3899604c20e4c4c70ab106f69a28004833b08d415d898682d7132c1a8413d800a47a4285411b9e6225ec87b4113a22243dc6be90fe821f0e74998410d8fee0f6420e40f18dda0ed41638ab8813b40d47f485712041024e06c80f11e0d023e0318656808b407c8108d7d2059009e18c8045004e50eca0b8757021a044c045842e804f01140138319056a0e2421187f90fe62cf4072808f00f2021410e81e30e96067492080931c5e07fa049c0930b1613e4310409383424e140f784d70f263f3a047c045071214942404045804e0c6415a83891ace03640758045042205d40bb8d5700d603dcaaa815313d6046a022c02706320ad41c484230fe62cf406c804507ae50ec66a811324f62ddc6978227010a05a40f183390db20b1c1608c46808b0c6415a80eb01b203941c480271f0e359c59e80f1008a02148f181751e0e03dc29d8485016a1c540a9808f0cb9011602280270632036415a819f0712108c59e87f303c6404c7fb9035066206e40e486ba808b0ad418c838908462cf43f9802703c61fe406c9013206a01141988ff6808b3034607809d0e8d009e18c8093056a0e242118d67021e01141178079010a0f5493d926b07520394078813d204a009c07880d9056a27d481180d901ca3e1cae985ff0c02129c2de902d01b2407c6be90211c2a4a5209ec3d50e9640944fa8fbd09f204067e480e99f6e35f47dd409387120ad4022822f1372043c18c8423167a03c4072809307fe1bac5bb8865256e0e8415582a90e96409427f81ed1f81024e1c482b5008a08bc04280791372043c013831908461fcc6b380d901d205cc04992950f1215fc2f7813d05fe1472049ca610192024c33e40e987120ad402289b9021e0c6421187f31ace2cf44fc826d0f122794080404587120c64087820502ea01ac0bb80f702a6009c15a8d67008a27ac93480e8808b0e2418c810f040a05d40358177008a0ad421187f313f209b44f292690dd60792087c319056a0e2421187f3046208a4042800102d607dc0878789296e06f2087c31902d60e2415a823128e208a407880e5021e09b20ffc3bd02e506f64f583891ace046cb24410f871202140008d670b9a043c32e966125fd043e1c484230ff21bac2e68b3d13d635541ff8865010a359c0ff876d0ca2043c0b9868b02a5043e2e6800103961554087827f016a129c0de8fbc83ff0e2421187f90dd6173459e89eb1aaa0ffc4328085000201fc6b3854903fe15740e5810f04fe02d42538fbd0bfe0c4213fc2ff0bfe16820ffc549204a14720b5c319056a0e2421187f9298a557c0b5869d033b55048f6416b871209b2080c08f0dfa0792074c5cd0cba259c27a92fe811f219c3c485e30bde173491092ff0a8e023c2dc84fd10e64d4a047c8670f12151c97f922124f617342f185ef0b7a05ac1d383a90822040404780e909920672047c3d526a64f3c13f808f0e2a11b20b5c8670f12151c2f785cd0b7a4bfc2f189e507aa47b420d88b12c921a1c4ac816b021e131ca4882f708ba1a6a08dc11b0b9a17bc0ff92c50a8e16f40e592ab01890ef6b2487650ac50c6628f801f063254243ac43198e821cc42a081030a3e0ad41ff91ed0e1606bc1c48b7710ca108c1de859d0af21fc4172836b0ebe036c18c82328e831cc42a0851f003e0ad41bf89830eb22ddc21181f325260e8499787d502d22752398c51f003e0ad409882f5058e0ffc1c488650da915063a0851f056a150422483ff0e060e245bb86eb04c6108c43283a10b3a1fc41ef922701b608cc4898d8d0faa47cc8a981a08a830ad428f874101e203942a0837f27ca260c4d6842302ee027c1d08def0faa1d2c3988fbc8a83067c15a851f003e1d4c3ac840907121bac1f9842302e616743f8812505ca0dac06d86c10a811d0628f801f05721d023acc3e705720aca3abc07b09791d2e02e844713d63f72377c6ef03561d2a3a9d27b0326165e9e1832485ab1ca416a8596890746fc6be9170890303ac0728ef4834717342a39491090616f204fc09f03450bd609882f5058e12023a7c7770ee6340a3a5c1b516891d2670e872d1c15183e0e1866500aa1a5c42588530c1e4f2235fc5ef24e50b5635f829905a90bee17d81bb036a001414c82128e8f1dcc0d041efa0e244dc2b8914a824700e407b805f02d207bc09144d789ae462a3a1d53d05b51d06a8483e68a230d440d282568a1b1434288955128711cee1a183ec8e6b06941e240738ba601cca1884bc89f71aac51c4497892e13ea399c3d1079e084a396c647271d11ae3a6846a89af135c8e7409b9676026c609472b807a1b82394c1b50b2d1c962cb86bf83562cfa34cc03d0a3b173464f44678e52456221ec46708790b0e23382c2820b147408245298a520412238c471020911462288104889f113c08242a7859a0a9a330c66123090c7e3a9831e8b1f1f6435f429b80120a6a2a9c5d70b1d015602a869880e70a1c039452f8a5e58c222ac0470896154c000928e861b0fe4186424f879e093a0eac1c303a903e60c080f8854f101c1534207840e1152229c6470a35004e00984528db7213c36d4721a3d2001219cc72106723fac197901886730cc419c47219fc63fe2249c1f9092631c238dc8bf0852543c0d046ef9732067c60c45979826067c5c9449b836a06ac51d8b3e86f7) (ReplayFast.packedGroup 6 0xb6c2f6813107b21b54ae480ab0579005646983330886005403e817d057a09040b2417d87fa064c19d817d05a1064e18c801500fa007c399821306fe04c43d183df09b20ff4046841707ee030411a817d05a20bac0d4885d10f2064c49785eb02860fb20d4c6a910aa244c24394890f69064e1fb88aa82fb007c109823507be03041fb8319002a04c435484d907fa093c12e892510be240ca37841f05b61b742fc87e70ede53aa0afc2dd02ae10b200ac6c30e86084c1ef815f057a0ae4060801482bf0f7c16f821302fa14cc0af81e50c760fb20bec2d728c6064c48986f923e607a471b4015842600541f682df032605f416b419397520af20bec53303ca18ea00ac01502bf54f416d877307be0fec1fe82df06761f74168844307961d7c0e7948126f6249449391f7102607da00ac213057a08d4a9e82db07be0fec2f684d907fa0b7c19d87dd05a2110c0e7948126f6005434489250a661b74226825d0d4614320a3c15f028e02340be83e51821061e18781a5091105f64b6937307fe1fb400d9251174e035c051849082bf006c0c992d6828f051c93d8fc4828f49ec96b896d07ca060471987a9011a0ffc29f875113a210947358052820f1dd43af83cb0da502fe1eb80bd061e0ae411a80bf026228749a083bf035e095c1e781071faa4e9c1e241078206041c73f83b6820f0b940d6875f06d6501205fc30f046a0ae407a83d7017a1c2c73f807d076e0f1c02486a304c22154262891b0402098c3f68257035a30441df40bd861e102c1f482b505be02340e8813100fa08d407a86a30d521aac3528413082e10640af8263078a006c3f685db139e0edc12b84cd0eb60f1c3718107030e06045d38103035211f431f80bf017a249442b886d028e096c1cc817d03a60c2c4058373107607020a3c2570c7e24a443086e3061e006c1db83c7099a1ea411a8287125a2bbc17183bf077615849d781470c3655643c241a9974e06044e787a90bc2196a083c30f0dc61e941e38235050e1364aa881a90bd21c6c38689150a521c8c4779433020d06a626c86e30f4a0f1c23e892d0c7e02fc05e82e705d22494494885710da06a440a8e650ca60754294868083a30b7c03e841908260c3c07a808d02620ad411484d903a108a618782351cfe0edc1e3826110aa131448d820104c61fb412b86e30fbe06b42cd8106840339fc1db88e7061d057e07a808d02be36a40e8925d24a20f145d4826283a30b7c03e8419082603d4046823502620ad41ef8eb103da0f34131826100361fb442a825704661b8c186415f85be01f420c8413011a08d409882b50d521aac13183c500361fb42ed9251076e095c26c83c70dc6496448a85290e4623bc1d68107861a0efa024c30f058e012410080f51f461aac08383c481eb026437b83de80930c3c163804904c61aa431c830f0092098c35483c70eb61ed448d84c501ea025c4a0823081eb0c3c163804904c61aa41248fa3013208a2024c249061e0b1c1ec89cf03a20be424f92570aba01240af80f5060642320e8c70b00fa1fb412b824907b2273c18783c705f20b1c04b8231046a1334371849f04fe18fc492892910ae218440a825b052a07440f38d11044e19fc39185190a52123caa2427f893e095c3d285db0b2217a438d89ed030238ac17e83de84930c3c163870b00fa0f1433186ab1f4608c40278ba904ae1fb4131420185f20c3c16380970e1601f4208837d020e0f1405a86ab01ae1fb413182010c71041e1c4848d06fa0efc385807d082a0f1c17c82c704921d6c10087ed04ae1c7c3ba886b062a24ec08385e129320f7c122844884031d6c385807d04020e2420a837d0822098c7589573022206049ff4249939e098c354863884630c3c163844907fe023417c824921d60dac1df8865016a08c4890875f0a56098a124c44907fe023418786a904c60f6420d4231ab960ffc0f98d991a22089c32285c510ca111a114d25d07bd01ae0aa832d029a1dd409287cd0eb61c2c00d8d0b076e200c35088750ae6249c4d3927d29321f44035808d2b0a112210dc01b076e0da41728181078e0b1c38f886b11de0c2c3ad896d0d4618ec3dc8a3907890816204812907bd06f60068005091a06f40f187bf0436245429482050dba08a4558898b0a1508a639188f123ee04f454e88c511ce28545414205840a02ec2468e1d00090816102821b891a17cc00292f50919081600681bd0f7e078c48a82050e0e06f40f18529122a123400285cf0a62031c70e85a90a421112102c529091a00340028a9f0a62081436e8e1d0b5218b48ce4205954a0fac39188ef10ba107c09e8a9c837b06f4246400d8996003409ac20300090036265848906ce0014006953d05be59041a8832b0ee60f3c246960b124a249c8fb8813026a4b241ff81f70ebe0e6c0ffce7f067507de29987b50d4633c49b5413589960034a9e8351000a5904195836705be1234b05892b107224a4430892507f605ec24483cf0bd214cc0f2821b0baa127c14382350572067c0608015100e0a4c1998cbb127a1b7417181e707ae0d4c092925b07fa028c6dd85af049100362658367091a3ac403e81e3000a17542448e7f07360f1c9d3925b0206025c006832b02ca1d7c09a957306a608d412092c8801b0e6c0f18489001a0d44b058927125221d4430870106a61cbc04680c107b9))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c87480d920250b5e2738fac85a31c6487384e701ca3eaa100d13d04023cf403a80df01a6078c7d58525201d080609885310bf612ec7a0807501a6078c80985251f59054634780170c92191c322869102a2088c10082d705b601d416881e309f214940e0830501be3e4a16dcf25060a3dca168c2d1060a034c7f742d181a640ca100c68f02a2082c34880170c92190c32281f90a5e58bc3ff94df011a064c4f281f907a60c8c098902505a24a4405a959304023354289928101820ce2168c1f90262505c9f38a9682a31a3c00b86490c86191416886910d1e1914323864905ae0b6c0a88305211a03ac7924151838213e40a842db8c8e192416d8305211a425c16ec68f026240942fd84bb0d22192406c8f9309ce3fba16dc6450c92428c34786910c8a191c16b916f026240942fd84bb060604c4812864505b638bc5de8f8d01b2139c7f042db8262191c32286110c2a0b6c4ac88bf0f0a135a16dc131204a020c000846885af183409842d183f214bcb1791ef0ffd0af61ce944c841b083474f42a98c8619148ca8e9512f63df214acf8122fa25ec8cd420f865a2792106c0351b4507467a0913112f644da0e0d16f231625ec7b9402b97be067c5b24017805603640e88017038213e4015820f044a192432180eb1dfe3bf478580cf107a238c27b819b1e19074601580eb002e070427c802b044a191c06c8f028383191c11281c11e9a03ac01541c18d2207044bd80170056083c11286490c8618540e890c72132033c41e9209132e46248c784ff20420834461832d0cce44fc8c641c1802e00ac10782250c92190c30a82951e463ca47ad81c1019d0a56107822505520a5479542a9844a192441e8f250056089432180cf1edd0a56112802b002e19a402d92091182230c6e98f08838320f490488e303363d7427f8f05041a230c19686671ebe44fc7b0419b8e1e1a5c14586650dc9024e02d89d2802f192408282250c8e070484d802b041e0884321868f0d2218543178295057a066c7b38017108a225422084ab055204c438787311ed20014284809283370a54864919f002e20f4904899723421424811820d11860cb433391a5227e066a15ec29522ca3d2c8618017107a48244cb91670a12035480e4295852a458213fc27f22c900ae11081052206088411286470d2200ac27c811b823643fa15dc1a50a2505ee4028575063500ae3248221211a083c11286470c861914348862f02f6445c85b91131e6243dc015897b21fe0ae6800860f09ee4452154c2a90956191c321857508ea02d425a42a98b9a1a4415482b9041e0884112868f057636fc15e42bb855246d42558221044a191c32286910576034215ec0010be2191c284862d0a0e15ec2be84ed02f61ffc95384a912a6279a15cc5f10956088411281050c8e190c322868f0d22184c308838906fa001415c89e707aa274415e95030e1236ec281809380ea024c79742bd89560aee38a8959249d0ae625580050c8e190c15c80b500ea3bc215cd4172a0650ecac989e524fa259c92742a98d22041411282959ec625ec8bf42938c02227213fc973230507460e88f6e84bb1d7c4b0425b8fd61f0a082c68f0d22097412d81050bf509c617d8c6a84c31dcc2d6425d8d2214a212dc5190c8e190caa5425184a20d542388f5084a345747118f5a849f30540948ce684930e843ea42419ede11c48c3423b8ee65204a21879884631ef4a114229a372461c7238f6e840b3dfc8cb897b22f5080636c8a0d19ee1aa463141f79ede07a68b58abd237107965e5823b183107567b781d3a2d607464bd9186839f388c8b541c1a136570c01a8f4a81ff27942bf858301fd06b63a7893e835314b410986ab0aa1066e8b991a71c463dda0c9c37707a60bacabb82df248a082c4ae417da0ee0574898417ba1ee440c7118f30826710e4488895c815724543cf40158636005420480ab057a0fc40be82df026201f420c813302f63a4422184d907be1b540608235079e1aa40d487a30326220441a891f281a066a0d4c17d05be01f420c817b1d22110c05582bd0daa2ea416b813107be0f3c0608eb1082e005420482e305ca0b440d4883319761cea0c9c7a323ee57ec403413382f605f416f807d0832005420480ab057a3a4422183df1d621b540998ba907da0d0c16b417d82f609c4758817b0e1605f416887e308861d7c00a840906d6007c1c486df042505f62b4817b802a102405582bd07e20b6c3d2817b06d60dbc16883330036007c22182130e6613641ef82350bda52f4492817d100d05ee1ef8015081205ec16d85ed01560af4a1b817d925620e44948861072e0fc406086d505720cd40cd417b85b6005420480ab057a0fc40bd84430ef21c5c1f6417b85b617b40bd87a5002a102405582bd07e21b04a1b8925124e21d419e82050666007c10987330e3902ae1ef801508121bac168819302fa02ac48988710f620a1c0468eb10daa06b416d836b0ebe1c041f685f707121b7c09841ad82fa00542048193015657b41ef417d83260a1c04683ff079605f20c9c44307b22ddc75840ab81561b0c10940ab850e02341ff80ab0262239c0bec2d123da0f7c0d2833281570f7c143808d07fe0054204817b034a0ccc8f682d105ca0dac3af838908461fc444692d105b61644a5e8aef124a0944ad4401587be00543ae807d0fda) (ReplayFast.packedGroup 6 0x59c0ae8f1a80430b6405e4017a2d646e46be91868027190c32480170042024c45d8643015e035406780510d1e00843228649002e024c03e85310c8e1a4430986110846593c111808d05a61c240398005075e1ac4009810512b23d1489a924f12f644ea082c0b5020a0c7c0b38ef680e701f403980b5020a0c7c7ed4105816a04140fc86830dc63f5a082d151060a42b2057c0510d1e00843228017012601f429886430f8a108c16c808d0576001403980ae81ab008400b80930846008432286470d22088c14a868f0126191401086430f8a014403e853101aa0b6404684f90a26030482040d5819e1a3c0108645002e014404986430d22184c30884230446082c04682d30552437438484f923ae0a4481d40cf8042024c0288cbf0d1e191400b86470c861a4406783270409033e3e2807d0a62540c057c42305b209c2049c0930d22014401086490c8e190c32280af22f6476c856803527d620f490480cf207a13e427f8205232e4764111821122464f4c86f40cf819e448c06a8205232e084486f86691185035627b91d900aa437c10880d51efd033e111820b040a437c27b805523b102be02880210d1e01f429886430c8a1f0c0a840938042005c8a6405185ae0084347807c8043191432186470c92005c082817b00420844111862f00a24234889911721ee42dc01a93eb107a482496e809321fe13e415c40938c22185402d931101263a6c196856b0f164462028c6910d1e191432186470c92005c02880af020a05ec0108211044614c430087f3000218bc0e381c1019e45bc84b916b218a0c1412a840d0cd2075c249883d0e1e48244618188819f1a3c32286430c92005c02880af0fe604140bd82230d22191c01080010c0214c410881c70382066c06791c321a2427c8e2828b041907060e09186838f17e427c84f709de4e1403182b1278a12a42c082bd0fcd070684c918b081a095418284930e1e46243ec87932319033e34786450c86191c324801700a202bc082817b0042084411187f30336070406790a10e1e0b72067c05b0c221854067883d24124b7446093111d36024c196881f2395070686a908921a60c1412a870f081a124a0cdc7d909fe1c1c254824b03360704b3690d50f26435a0e0d0350f2640ca0cdd0a30f264292010c21104464514848913121d24304067883d11c6066c8a384f709fe44dc010901282f702bc08285310c021a4400080170c8e18440bd8f411cae07440c6817518ba00120bdc0af020a14c430086910002005c32386430c2205ec76181d5031a05d4002815d00ea3c7a0c6c4f52c6d05ee34786450c86014405781050a621fcc12d8151821e0a6400290cd034a06ec60d86a71825043e24d82d50dde1a9c15041058c8a191c13380af80a2005c08286470c86191434780af021e05443f696530b76133c8cf415186e244f2087c0170c92190c347810f0bae294a057c0170c92190c322868f0d22150c0579229021f080414b40af8d1e1a442a185d50d1e1a442a18051002e191c321864502f6127c27587ed0abe15942fe8547015e02f40cf81a5002a045c00640af807e100409891ef10ca3b94057936905361cc48899001013e0eac0608048818b067c05e4051838e190c0828051233e054432285f10c8601447618691002e19243238531021e50eca0b83d7007e031495595930526063460881d8831b088c0ea8547249d043e0a8864300a23b0c3488001002e1924322810f05a20762087c15100a2005c3218645021e0ff40ec410f8a62054402880170c92191c3218691021e031420d80b50446075427c8346821f191432180510d22005c323839f031a070408781d993ca1d120e0c0170c86191430886150f0a1d120c6c5650026256499c924f03a9054602880170c8e190c322868f10060aac3a2410f9302050c1088358818b0b64a2740518c861914347818d038e0b6c29881510a5e15d431584750ff202d40e0868300a2088c171810e80a314c40e08683002e1a3c2c28051041614c434180b5018a043e2548fa080a302d400b86490d1e089c170828703b218bc3c98ef51f263e647e7820f00a1031629880b5018a043c0f981f505c90b8e1118211021d076605a86451f9907061d0839d0c92191c322868f0d220764111820b05c20b8c0e084f913ed0b8e1828793214a0aae4ac86ac83b31a3c3228649002e14c40ec80b50d22184417189b3055612a40f981f5018a0b960e5863085c71a3c32286490422043c25482aba11a0c1488b410f87420e7408741d987420e742c2822304220764254810f821e0aaa0eccbbd2119054634787ff038e0b6c2988151002e041432486470c8619142b2867f05c60764289819f034a06a408b800485c70b640f58513022a023216dc1c705af191c322826685a34e9423c41c78c86191434781c684b3007c39880b50d3e3e7a0c6c6430c8a1a3c0c681c78ffa1824401418d802e041489e8151002e1924321868f0c0209643ff820104b214c400b81050d1e19fc0f5818d038e09c60d4819f0a25071e34894172a1258320c6c5310b0a09c40d49417031a4cf42898115034a023400281c70e5e009a138c531033e153a12cc531002e1924323857529e211d405a913121223eb425d825904e1043e27f810e84030b640ec415182a21a3c3488017020a191c1008223026240942fd82d10976)) (q (ReplayFast.packedGroup 6 0x168c35a88e9134e063a048c0bb00d20244a84800500ea14dc03e807101ae35a44d380be81af01a400280750a6e24ca05fc00507ae06042c291e518ea10442d389f329c902ee0349509000a0234045828718ba46cc0284091aa1201a4048807d00e2010400280750932116c2fa83d70222151ca4895572602163c085409180e2542400280750d261262045c2df083201f2034c0692a12132a035c0711ad101a652c807480cf0f2c3af842c80a3034c0b39012809f1d5c1bf931c8083008402082df057e01f2020c5df07ae00843d8842107fa51a42e04021804203e4010804f0bbe1ea41eb9317267a01043dd875680832e9c081804f0bbe0f5c99e87f5262e1fe401087f70262006c3f687a90a2201040d283b7061e57241df8963033501063dd800c80431fe43fb813100821ef40a3801b0042012402780bb0fda542405f40218ff21fdc09880410f7a051c160875b009e00843f683d724f61e540c480910e6a019402e8523034a1444028828f0dc6050c33a4041809e0064a0380210ff2006c2ef83d70f96010493d8ba724a206541a0805d00ce08ac3fc87f702621fb402783d70bbe1f2c02087950036062439a852300322e9c93d9407032a01743fa86b90e4e01a42a1848b0aa61a32034d2d70a221b8c1dc40418fee1fe417a86a3009e04c43f685df07ae494499e8fdd093e136c270806900ba08e433f87272a3a22fc3ab851108ee4b5a010c04f0fee1fe42ef87a907ae060404684190826494498b87f5050e022c7ee806900ba00843e5953504d60594706817f08de0bcc36486b702f90086010804f0ff2104c92887f5011a0a1c7ee806700ba1fb498b8ba70832006c3fb87a90302035c0208fd300d608b41af9559267d035e01087f9034a0622010c7f90041013e3fc87f700361fb43d48181009e051c4b6875b01ae062409980c1076e095c39b812308262e9c9288265028a0c5a091c7f90fee013c0a381330182006c1db87ed02620a1c06b818912da1d6c12b8737080a1e541e285230dc60dcc160814321da1bcc88485b301a6150c5d38f350432048c35a4143880a095c2ef87a90302137c4f689fd028a13c423583bf0eea4432099c7f90fda006c3fb8131009e051c06b81890f2a25b43ad82c1030206941db8257078a1b8c39b8523080a04cc8038fff09e227b2099c7f90fda006c3fb8131009e051c06b8189034a0edc4b6875b04ae1cdc20285f50f2a0f1429186e306e6177c3d481810832151c80a89c52021035ea8487f90fee013c0a3813100361fb402480c1017d01261db80bd009102fe1608511034a17b4371847d091101ae0c080d70cb606940a1404faa121a8c3fc87f702621fb4035824b0f2a04cc28881a524a203e41e28097009e4b5a035c7f90fee04c403582c7030d01ae2ef87a9030201ac0068da5000901ae5d3810324a21fe43f685110f7a1fdc098801b034a0c3c1db80bd017e4b5c39783ff01ae0efc26d83f512c606dc035819b843610120c4d27b000a49ec1014165817a06943d482df00fa104c928808d050e06043de826b0fda177c00d80d72b7e13442de81438bea1d5c006413b830200840d2800d0c760012086c2cd2add027e04f81430276151cad691b725fe173429e84ef000216040c280230396236c91540a98e521c9204fc081021a05944c1801f01520e040a18d67265e16fc1f381f3013e2ea431d8196821b02a44c083810286020416f818900f902a6040810d0f5226041c0814307fa007c16f80bd00fe01e4104835f2cb60d641788023094e067c00a92510bbe02a430b85811385043615780811306043409885290a8609620c8d16f231635f48de418985be1ff4104878082fb05ec3d3869482f7004c9224165a7ca02020acc37304b905460098992816f025c04c925d0029020618d8e7f0781016e50e83be80af174cb22805b0532174c2f8808100ae1812040c17d007a4d8202dce6f21ee02dc87f835522060204125927b044a084410e90e9216e4234334805b006a190496c883d24124b749ef931108b241a41969334816f39bc0318151016e02048da415180c64e140029339010e546411282112c9605641cf839d11d2160c1ad405780ae018c0a880b72a3220c202bd1110a7240042f88e3d0302044c87f84d30cbe015c0b28e2f0ab2045c83491b709e2001499c84bd03221c4c030812b20522fa20b2c03d0896194488b9289211a412434c872b0a9612f43ab8005010e4e04030830720d242dc41e812d273105462e985f11c7a060427780630b7a38540bd933902de3b62040c165200243dc2e98e3d03020874846803502f638bc0a8821120d213dc2779385044a0ab4814858101020d7c4b4417b853258349734151a00243fc02b821d211a070c717821102f60014b0693391f420894044815121d105ee2e9875712fe033ca18416582f600e40b2829926c105f687b9111022637d427c910282cb05ec9818fa10ba614d446c8165220505ee98192e682cb43dc01784b3012e05948468641087a224c44b88b310220b0c0ed8ddf0e16255436b87bd222e0c1487482252222348c388911482cb27e410c821d2b81054685b805f00c641a480d90ff262219a442588511016226c09384588267001424486cf0d8e0592082c15d1e8103566be817c819f004c9c740af80de04ca049c2d9016901ce128827e80a3) (q (ReplayFast.packedGroup 6 0x173400a40c58fd6005205fc7fb002902f63fc801481771fcc00a40b78a6a0052059c5310029029e14f80148147181c00a40a18c060052048c6010029023e2ff80148117174c00a40818ba2005203ec5cf002901a687b8abd1e61019e812801480b705847b740578d0a0052028c5390029008600a83e10ba60f24406400f802a259402881f5059a07cc4c6800f24f60f8411e81810c620e2c02d806900ae00842d985b507760a944ca854d00cd008600a8051047a0f8402d81f3001e0b340fa805700fa1e242f7927b0ba60084ac685868043005402d805103e61e242f7823d001e0b3402b927b071618c44c68583072249ec4ad802080fb005493d838b0c620f842e9958d002a019c2f7858880af49ec00284a100ad01a693d805103ea26341f0823d074e0ecc51e806880cf019c214405b802a0f842e991e5002a016c0c083e1111e101c2f981390f5601440fa82cd03e608f44238c2906ba0a8c953405b802a06041f0888f0be601440f982a72b6a30a49534051a4f601443904057802a1ffc3784051802a49ec028800f0716015c02d90872442053202dd27b00a2003c1c5863100ae016c0108c7b00a249ec0df927c80b7005493d8051001e0e2c318805700b60f840c087ff0be6223c01095bf029a03f46c8928080e3304c3538c1880af0144007927b0c62015a035ca590029015e02d805124f6263402b806b2a46017c07b8243010d01ae02b898d24f6151c25f4057802a263493d85d300ae256c962405780a249ec007838b002a263493d800f00a2016c166805714b24d8202bc015085249ec0a681ef0be20f842e981810d5e0ab432b85150dfe1c1437c80050546015c1038097093a13c406e812d025629242938567056e3032034c01507c252c202dc05124f6016c034952301ee2e9a034c985002a49ec007838b0c621ba400283e10272531c21482cd00cf1e240a6806720ea43c452482c90a4d019e0a684a3035a11ec164906680b7005452c927b00a2003c1c586310dd2001403a8f4080a3028c0c186bc809300542f781a2804331747a0400f802a0f8411e81812876505c16783ff287e02840538021118e0124af28869001e141402d835706c60bc41264049802a0084a0b80a103f650ea010c015282e0284a1d8905002a540c8f4943b02060ffc1679647246e0d94024805124f6132c4348a290a0a016c25e8021181a019c5f74021802a540ca1d941710d228a48f4850500b61e2425e927b134e040c1ff82cf2c8e48dc1b2804900a201a405084cb047a3c84a99802080b700542e981810bde151c49c85bc80a331145ff8c330b56303a024c01524f60242009c0130d2900de1fe91f11359007e2fc81508037493c0039394802b020400f953d05be00dc00a81b100e2067c0bc80db0daa0f3400d82b300d61c0c37c859d04c6489c48983ad0af209244d6401b806e005436a819f010203d400f82df036201c418c82350092006c1e9833b070a098c1d385cb023a0c82024c0370daa020400f953d099a00540cf80db05be06c4038870b0b3a01243ae89ad06fe098c1d183a5084656cc5d488bf1b56065a024c1af077e172c1a640378102542403881a51cfe007c04082df07ae4d0402083b704ae098c083805a80430bb401b83c90165007e04080492a120204024801f002a03140248021010207f40408049003e014405a869f002a0c6436b84cf018a3e8a028c0150102012400f807d026200841bf83fd01161fb40cf8051017a5714159408b8102012400f80c51355008603e8049002a008417c819f0466067c1df808100fa1fb40cf80210092007c17c813106d60c3c13180bd0ebe069a024c04900e30014040800d1ac618ea028c01f061e098c05b819c804300843d8829700a20124038808b259202341ff81fe811701c4024808b09120144010813103da39fc00a408b809204d4038c051004204c400f8597002a067c03581ed061d01ae1c2808d10121122028c59d00a20e4c024950907350086028807d00e20054035839300420e0a035c049003601ac1954071833e164c00d826280a3102c04040498362005477c804f0e5e06940d880151df20104131807d009222fc0aa8337077e1ddc1b78e7f076e0c241e5875f0b22094a024c577034a055477c807d00a21fb4758818104c60edc09885d9159a1274b2a809706ea0f148f484d1009101460aa8eb100fa200c02087fc809f0144a8484cb034a01c4028950909960104045943b282e00fca81804f05b202ec1be808f020a3c7407b84e30f1a130432b95928177023416c81a105be053405d8f1d025a149c60780ef0a5218a205dc2d9007e023a048c1a50995023eb069361011e021a045c05100e250eca0b803f0ba6060416c85ef0c0e18149558547052501c652c8051aa1204ea027c07100d2013c3ab800d0122022c63d8c5d0f1a019402840918122013c3ab872f029a03ac83440a3a3d2052a048c04f0eae056c006406ba786007c192404f80d601a4038804f02761cba035c069008206042fa806b0bba47a49d3849f2a12024438680750656122405192e508c2117c4be927d0a8e26a44f485890f5a1e1a051c49f24ba17742fa84db09aa14cc09880010d5226a432c81d28123151c035925d01464e9c1eb88cb001e127c2ee85f503023bbc0d985bc80d70f5ca84800500ea02ec048806b267a) (ReplayFast.packedGroup 6 0x17c03b858d086a1b4495488e1129e05b2008c0090416004400980eb139a066c04082308023082c004804b0022125c04a86d708fe05f40294095801200440258433092e49440be960d00a709d402280d902250046105804b0866022c0048011046e038c07e40118416012c00484f909ee014c2318e7f0022003c23f961704a9014e02581810002022c047820b09de16f4004808b0022152c2f3404b8a16082c004800b0122012c24b80530f7a04d42a9855f0aca046c69e816f04a1014e10580090016012c24b80790dae014c03bc091011e1a8c000823f09e6046c2de40538416002424b800b0122023c2c686d10c96504c2b2816f04a5012e105807700961c540b08fc901be3db2025c0770012082c00584f709de13e402986d7139a1ffc12a84650ec20b3413a826f134602541c3804b283e0812029c0770012082c029800a80ef0024105800b09ee13bc27c8091011e00040e5807f00f21194037836111d618744e68077021a16f408387bd0f82159405c854b02d205bc10b835f01e5002e11b810f01f2018c23289cd010203ba004d2890c9a4c8c0ee820b001202f420c841513921b5a004c9b104165084373864d2642087404782350dae27343ff86d126ce04649908007001226c4a1086e72c6e163406486e70296002a11ac9b12642001ca1086e703ba19343de81b7109e0e040054221a2223cc472390fe843b082c06b80fd033608c2105c739045904660fe81b70ec20ec41d1941f023223a20eed42113621612075c013139a1ef4337809101d6157a08bc84f25a9014e00887bd026a22fc04894230a9616dc2a986b90d96014cb2980bd020e045c0758496822f0244047843f0cde118c2f381dc802302444ff80770dae041c05e87bd0f82154c09a8785022e125c2328011117e4d340eec1c70dde074648a91be822f1b5c08380770aa61ef409a87850122508c2db8565000207440ee81172c1a49420eec6d7017a27fc45f8e2f0cc2058648a86ee8237151c45f80eb092e152c2a2817d02c21b5c30b8107017a046a0b0c0eb092e05f402e84ff02c202f416c83d513f6044c0ee8565004e4ce20eec64b283e07744e441618a96024407584971a7a01742f3817d0a8e22fc2a48545011e1a8c08d80c5139a05842b2864b283e014c0ee83db06f2560414087e7043e50620b0c4970a8a1554717933902de1bbc05489150416040475d8ebf230a41fc25784b90ade22f447780e51471046e24b805d0ffe1ef42b28039267209340b781c70dde02a410d82490f4a17a448a820b1256040475d84af097221fa075c54b0a8e190c92280cf13fe004c45f89cd1a7a041c05e87bd0f821594075805d043a00e410b40eb8026046c075819d044103ae16580eb0f1d046e0b080650026054c0e386ef0436579c11a91cb0486046a10ec223043a05f413e425989520b840894227844e44da12ac6a30b62096469e8091011e095212cc2590026096c052806f0455096e04880010d4616c40c68a1884b31a8c2d8808f251209e40ef825909de07ec12d8d0d0929096e00980a5090201a212cc64f2512023c2c686d10aa6014a034c0692221095e83c90771afa41fa12ac23126a5094e69e85470a921554128c35704d9090e3718242849317a4a618e3727762f7a121c2c9005508fe2d882cd1af108ce06e80d7047d08b606b80ee844319b4110867106be162c21481ef0c6239fc28541c78ee6086a0cec19d046a19b411c81c7018a10cc10d8773027610a20e3c2230cd6054411689cd046606740ea81a3886600520cec243045a19ac336822104460b640ba817701ee09249e581c70346168c20b855b03aa054469e819d04e1092616c8223048619b40a18235045a19ac06d815102f227340d081d503d71dcc0f542438cd61844110822302ee054428d42339cde08ca11cc0db01ae028a11ac66d04463dd4335918d12f645c40a8823388a608842c2422d8e7a1cfc0534227a28635f489841bf8396021403f8067037e15740b48204843707840d5819f173906160c282848353067c0d441cb81f2086c042807901ba151c0f681690396000495081850cf2074210dc54703da05a43d9421980a2004a107d561065e0cc4842420da0ae41546be9058841745a4898879722dd081e6be91c0840b04cc09a854701ba248435a81cb000209ec0db420384f6072a0fec0dd03f9080606e801302f6280a0ffc54703d907f606b86f48017002c0a980fb03e5043e087916122b239148b4410f821e45fc6be919c821f0d546fa9184802b043c00a41fb852600520fac749002907ce28e801483db4e8c00a41db8d7e00520ecd4f10029075ea7c8014818f031c00a41d3899600520e8c4690029071e26e801480b3016400a41c18d0e00520dfc6e1002906de34d8014836719f400a41af931e00520d3c5e50029068e2f18014833b145c00a419b8c4e00520cbc39100290656a188014831f097c00a4189aa0600520c3c8730029060ea57801482ff109c00a417d89ce00520bcc59f0029059e49b801482cb19dc00a416191fe00520a8c5a90029051e32b8014828b1fa400a41438d66005209dc65d002904e646a8014826b256400a4133ac920052098d6450029048e7058014821751a400a4107973e005207ed4c1002903e697f801481eb4bd400a40efa58a005206ec5ef0029036e2f8801481af)))) (q (q (ReplayFast.packedGroup 6 0x1d5c0258660802f036c0088017292210a200bc23900ce002400880730ad601ec377801702e60e049b2821f0e25005e03380010072005c03c8036802f00e40b7807300ce01ec025801101521bbc2b5876f0472002400b8015020e086c3d285e90aa61e1475d918520fe45a433d856d096e12b4013887d124a0922025c011008f01cc0b0403781b6080c22540278f12100c83e830100b226ba011c17b00964b6a009c8b5113d004611681d9016e004403380128023008c1118010802701cc07587570026009c36b86550bf6245414481a92371009e16c80228027004400984f309f2017407587570046024c06d806d00ae0e24080803d039a112c2ab80a68027004c00880eb0eae008c0498073034201b41c48027008e0d8405289cd05b200dc16c808d0512030494a4027802203ac01e844b0c221ab40528d3d03e605a405080cd0139004e00880eb0eae008c049838909ee13fc0138223008e00f40094027804601b401384170471011e02280cd0201009e0398023004e1b5c33980eb0eae011c1ff829d0f121e1445c82711d85011e07580732439009e0758073059e4872011c067004603ac0088389084622fc05d87572bbe02d41ea89ad0f12009c3d082cb270a3b62011c0eb0712108c05e875700e6032400493cf004600de1388fca804703ac1c484230eae01cc32a85fb122a03ac45f80bb0eae0c7c05e809901a21a0c3af823b07f60a22009c44b0ca209b2008c01101a6036c009837f135a05dc0ba8d67074a011c07b813f1342008a009c01300d201bc05b846f071200da037c0d3002603ac0378027044101b606b81d680d3004c0698472806f03ac0bb817501ee01b40a9401181a6004c0758497046e037c047809100ce02dc277801b00de01a4008817501f62444036803702a5037e0098237016e034c21180698026034c1bf802700d1034e06480db02f203ac00980d300de035c051841902ee05d407b891100da58dc0a9861d0c2225743b6826c81a7035c0338013092e036c07581d7014610640bb851b0aba029e356826c802701cc07e80a706fe034c01b86710192004a069c0ed0192037a053c06701da034c06f80eb0eae0ad407e867f00e60b6405a80a7017a1b5c05b80e681bf01cc06f40a780e6029c05b80df833a004a069c0fd0cfe03aca3a80bd071205dc45f806701d61d5c0a18073004e034c0d681b90c7a0f448fd826081a73ce406f80d31f4e402c01f827281fb08b403980b702f503b607984850459039e45f81431b6206b431e81eb0372047c07680e681e719bc039801281df02dc07c40eb837e0e240ba814101c6037406b8547030a27ba071c5a700ae03ba068c0d70262033e033807f870e483403f920d023a05cc02f807301ae042c004945901a21ffc067808f000207cc2a385490a96008c07185650ed609dc123843b0f41038e2db85b30aae0ca2068c11d07a60e14906817300be01fc0f985470a96054c1a293e4819f01cc06b810b0012516408e80fd03360e14a7481ed007a4832065c75f0796057a064c0d702610266064865501322ec2064c655190502fe06d819681433f3c4318fba80fb081c8b9407381ae060a02dc1ff0f6638bc24b40598f1219cc3c2875506b1015609180cf02a1014e9b081468077018c9c2806f007500a61048028808706940d88a97119e2cfa014c34f2bfd006e6b98ebd157a39ca003c01b0052001c238919e800f001c00d8241230500a6003801b00e600a40218f7f0e5a0542021c007003601cc01493950086039a014c01b000e00a47ad8f671c8a3de2014c029096211c48c84029a352391c8c1401b800e08a400d800703a9006e7b780df27e63f2a003c007003610dc0fb401b8cde08647b780071c46467a003cec30052006c003807d01b602cc24f81232372400c0678a64800f00a4003801b9da639f43238456800f00a4761800709de014c0d98ec3017e4a2427c84f700de006c02d805480a7001c028802900a645d2003c059000e073c8b2405980523b0c02c81b30141016601480590143006c8dc4055a15240e48e990db23aa417402a920b060d016625285010a061694014845f2372036c0508647272a0d2c021805903821d3417792410e7a0342003c0291d863d447bc8d7b0c8e032422580d7000e493c80184ef01dd03266bd8ec3093e076c31681f4805300a47b740bf81b613bc2ab405b81b613bc2ac4029817e00a4258919f1d8a3b0c06d84ef0ab2016c82d40298962467c064806f21a213e405984f7205e001494491c30eae427c755884b107e00a447b80cb049602d47e540c98962467c7628ec301ba035c2a384e4817f19fc0f440b9828e583204ac483231901de0b1815d20ae3a2483c400b9526002c5c340538cde004a025c66b002500460fd80a2801704b40948b408013002400880bf017a2734009800b00a6012c00880bf017a2734009941d0dae1a8c27c84f705b227ec2ca85b124ca01dc031822b045e1b9c189841104d101de0258011017e02f436b89cd13f602eca0e878700a656ac23240538096004405f80bd139a1b5c3518001045a02440c682d90b61012e00880bf017a273405d941d0dae002400989fb0f0e0b64089804b0b1622fc33084671afa463483c802708f5012e00880bf001202f44e68013021e02eca0e86d713f61e1c35182d90b62024404784970002) (q (ReplayFast.packedGroup 6 0x94007815500260b4c9618223056a1ab41b0801900050096007802302aa004c05d81a7022e00a2011c00f0026055416982232586008c0aa82328047002c0a19325008a0d8400cc1472815004e0aa800f0466004c00580bb0286008c992804506c200f4029940a802705541198117001e0df401d932f02aa01841088087007a0062005c00b000e004a00fc00703121cbc25e88b50015003e00381b103762cec046801f001e009460e806d005e245473f8bf106e6188c1fc809317bd0096007801f018a04e4012400f800e06ec60980c9000e06ec04681b1167600bc48a8e7f08522fc41b98025183a188c3b98395071a0fe40558bdf1206003c42b83491795009600381bb003e06c459d8e7f17e20dcc0468915005e0f940aa8165004e0e2c02c814d20e5007e00f806d000e007c0dd8c1b011a06c459d89151cfe47a45f8896f1795007e00381bb183602340d88b3b1826171c00f891502b2291200fc155006900460038099058e2f2a006c0650091001e003806b000e10cc0c080a50002245429481a5009a00140598095035e028c02a910500f6031c8d7809300b5001e0d280a5033e00ac0d58007001a10a403380a901922454008808102fe042c5ce800907f6582c11d89290eb62054a528073058e13ea008c91501522e6c35380d70216016c0048025003e46e2003c00700be18640088004800f00ac003801100ee0012003c915000206ac285809f00ce2e0405483f3000e17b43ba87d3125224ac40a8839005a13ec51c86a3002a01cca52875b23020dac0708b74805b1f3404e8067056a0364041893d024a00b2003c1ab00ce02a448a803904360ad407282c702fe499c383840704262e6c0049271003e1a9c00382c51fa100ae0d5802b058202e405f807900be00e203cc011000a01e40b54039922a06ac285821b020e019c5cd80bd007102fe0d5802b01720b04006850b0436041c0338b9b0072032448a80bda3f60f2c0678b74817303043e686e306f6049405c80b70f72003404e40b9922a14a408a402b950e004401540a5834a02940088433014101ce1f283e30425017e05b818f00bd01560798054803b157400e404181b60102017c073005d009e0398026804701cc011405781b6015a056c07303f9010e039804280e301cc038401580e60052053c07303c9029603981e2803f01cc00f40a380e603c2050c0730ddd027603980be813301cc215409581b602b2049c0db04890246039817a811f01cc54b408d80e63062044c0db0b7901f60398b4480f701cc170405b80e61ffa012c0732405006e03987672c6a07fc2a38025006e080400d88e4804b036c012807302f619e402d8018802f049400b40798176048a03bc0b301f101be48a879880db036c07a404380860012034c3430409018e008881c80bf01cc0b34017802e0c7202ec5cb0315014600b8170809b00440e9404586c20062014c37d0051010606b81d7001a0ddc63d86ad27ca0ad4064819308aa018a019c03300a203744f280ff0392112a01cc4330151002e01c800d0022002c096812b181e06c459c8041181a39fc0658bee801712f40d8800a807300440a68789210900d6035850a8067035c27a813a805f151c0aa8075122a08cc1008f6c801b0044006402d81ae286200ec037046d006600c8003021e014400e8003021e1d5c24b80d901ca011408080b305890076006813d01e1006600c849700060554106815704ae017ca8c80e50201006624b8003006e4ce402e80d90089000e0878113092e018c214821f044e006410a8497006e4ce40308e2f043e089c019801d00064cb44528d7d218d007683c8d7d20ed000e425883f092e087c1138e2f006600dc99c805d008a0184028801d01d200b46be90c5212e00bc0018199026d00be24b80372672017447b824b017100b624b8037007245647469099006a377c9f5918f04960644b0692ab0aaa061a00ec84b1122214424b8037267201740228061009a02240169159218e18cc01781c5101e049c00e8004805b02244268821109620fc6be90c5212e071431a802d10164b64097824b01860a1c12c4033892e00dc99c805d008a0184026909d230a45a483f90cf0386190401a88fd10962144448883f1bbe092c22084ab000a583409381010112203a00cc0630852125c089806920b246148b48451089e01b484e8303006620f44219209104e0824867806f11fa07c4143907f065a017c0a7875702123f240a995df0032051a037d1851d3e433a036c215092d01a624b8113021e0144036806900de42649608303107a210c413807720f2017c08480e92a32245406881f880ef482424b932d0412431a037c497042a044a034cd7d00da043c0318429092e044c02882150412425c03490c525820cb4198832f107a025483b92091d3e0a1c03e8a610b861f64669406da0aa35f482b40699afa197c2289097218a39a40f84063892e044c008800d043e089c03181630419018e08984970022087c113800d1c5e057483f80d500ed0166524824e80af1064051404b82b641a201bc169002d009e0628022802f032400b81bf06c2019c11c8063249e1d5c00884290012004403986ef02c207448dc81c7018a068a00bc073002e05ec00b8225042200442c587570b1610a40f7835f04460b2c312840d041e30040cf8b80802f004400b858b0852) (ReplayFast.packedGroup 5 0x2c5a3800d00262cd416483c323f6245454180850cfe148c25580b7046e10dc30f809705120b3430540138002001c0da807d00162d1c16483c3001a47ec589891f1032245433f8a83175200c443d899104262cdc1b28b39016e0a34175801d1d69003600381b500ce2cfa005c1070013001c0018009045a002c21980b7001a1dd43b98429013e30040da8b38801b000c003800b08660782005c00103a5002611680b3000e000c0058429001a307400980b70002001c001808d00222a9421980090d46005438783e3119a5294493875b102601ba004c001000e000c5528433008e035c0858009238e02448dc40138002001c001800d154a10cc59d808d0a32004c02d801518360514023811e802700040018007001a2a94219809b183a002c040810b002602dc0238017016a029c7e54017800e000c214808d07c652943ad823b00de0fe41fa890117be30048f988cd0dba579a009c0b70011003600080070006002c21481b50166001421981e101420b2437d80d1166d002e05b80010006001c00580b3000a10cc05082c903c20fbc0da8b3f0a32027c0238b3906da004c48089031212243443891f7102a20644248d950c6e103c5a386a3166e0e3c29780170679002e05980010006001c55284331676307404685190152026c2e480b7013e245460083f5001a1f4c3e88599001e004c4818909115220544a184c318361a8c387800a801f00040038003154a0dac0074013813e038c3cd875b0a8e06dc03481330382248428780370065003e03f8bf0801b00040018007154a10cc0548b3b011a249449491f7102a1b3460d8081032a00240058001000e000c552808d086602a459d892523ee1b3460d8081032a002415a82c100222f7c1f1823d294a0a0c38a801a801700040018007011a2454552843314721c8c05386e307c62f7ca9c823d059a077c0418283141602c2001c04d0003000406b800c8003003c0008899001605540018c7500ce05240a681d90106003c00088990006055402180ad086100360008003001e015c63d400b801e0df4000800318f500060068001001e08e405d8003019201d400c800b00c602bc6b98040801b0484000c00f0026007c04581812caa00fc2a380230002022400692ab01f100360118001001e007cb2a803f009e0f5c0c0801300060444010800d1ad1008e0778012803f004c06b813100330554017808e802708e400780bb001627ec00c82390006003c0aa801326d2120400f8c5d0832012a00fc003001e3c7479884190209004e009800e8033003c0aa86db0027013c00f400381920554009821f0412008c001835f0466045a001c1550466))) (q (ReplayFast.packedGroup 2 0xd948f1800e801b00040018007000a0234004800b02fe306c552843316761b3448d881507a247ec51c867f0019002e0008007000600145528433167602345ef82c100ce026c60985230016306c1e891fb0c3e19fc48a8437001b02dc93f40058002001c00684330012001436281bc801b000400381b500fa) (q (ReplayFast.packedGroup 1 0x10cc04d80090016101c59d817f26a21c1c60d876f07a201c4366861f1226247421b8871102e01740818051024a003415a8011248e052c0f38c01067e) (ReplayFast.packedGroup 0 0xce00040018007000a02346098523154a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35047 : (runProg 6 (evenMask 217) (s35047,get4 s35047 0) p35047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h64 h72 h79 h80 h84 h103 h106 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3313 u124 124),(R (R Z7111 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u84 Z1016 84),Z4414,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1583 93),(R Z5247 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,Z6384,Z2475,Z2475⟩⟩,⟨⟨Z182,Z3596,(R (R Z7379 u44 44) u108 108),Z182⟩,⟨Z1144,Z4731,Z1144,Z1144⟩,⟨Z1847,Z5477,Z1847,Z1847⟩,⟨(R u60 Z2633 60),Z6560,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z455,Z3858,Z7658,Z455⟩,⟨Z1316,Z5007,Z1316,Z1316⟩,⟨(R u103 Z2015 103),Z5701,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),Z6736,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4171,Z7770,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1447 84),Z5127,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2232,Z6024,Z2232,Z2232⟩,⟨Z3044,(R Z6882 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R (R Z7138 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1033 84),Z4476,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1656 u80 80),(R Z5271 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3653,(R (R Z7548 u44 44) u108 108),Z281⟩,⟨Z1184,(R Z4924 u79 79),Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5527,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z6600 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u106 Z504 106),Z3880,Z7679,(R u106 Z504 106)⟩,⟨Z1354,Z5043,Z1354,Z1354⟩,⟨(R u8 Z2045 8),Z5742,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2864 u64 64),Z6777,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4206 u79 79),(R (R Z7799 u44 44) u108 108),(R u16 Z780 16)⟩,⟨(R u93 Z1486 93),Z5151,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z6975 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R Z7171 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4534,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1737 u42 42),(R Z5306 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2532 49),Z6474,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3737,(R (R Z7581 u44 44) u108 108),(R u8 Z308 8)⟩,⟨(R u8 Z1211 8),Z4961,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1947,Z5587,Z1947,Z1947⟩,⟨Z2773,(R (R Z6632 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨Z547,Z4079,(R Z7711 u64 64),Z547⟩,⟨Z1385,(R Z5067 u79 79),Z1385,Z1385⟩,⟨Z2073,Z5816,Z2073,Z2073⟩,⟨Z2886,(R (R Z6832 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z800 16),(R Z4239 u79 79),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u16 Z800 16)⟩,⟨(R u29 Z1502 29),Z5186,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6128,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,Z7011,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R Z7291 u64 64),(R u65 Z117 65)⟩,⟨Z1119,Z4608,Z1119,Z1119⟩,⟨(R u103 Z1809 103),Z5443,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6524,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3816,(R Z7629 u64 64),(R u8 Z365 8)⟩,⟨(R Z1251 u72 72),Z4982,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨Z2794,Z6680,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z576 16),(R Z4124 u79 79),(R (R Z7741 u44 44) u108 108),(R u16 Z576 16)⟩,⟨Z1411,Z5102,Z1411,Z1411⟩,⟨(R (R u106 Z2184 106) u108 108),Z5980,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u60 Z2961 60),(R Z6855 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4336,(R Z7852 u64 64),(R u84 Z922 84)⟩,⟨(R u93 Z1534 93),(R Z5225 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R (R Z6208 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3259,Z7050,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7115,(R u65 Z20 65)⟩,⟨(R u84 Z1021 84),Z4427,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1604 u79 79),(R Z5253 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2485 u80 80),Z6396,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3616,(R (R Z7494 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1154,Z4908,Z1154,Z1154⟩,⟨Z1854,Z5497,Z1854,Z1854⟩,⟨Z2660,Z6570,Z2660,Z2660⟩⟩,⟨⟨(R Z482 u42 42),Z3862,Z7663,(R Z482 u42 42)⟩,⟨Z1329,Z5012,Z1329,Z1329⟩,⟨(R u103 Z2022 103),Z5711,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2835,(R (R Z6741 u44 44) u108 108),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z682 16),Z4176,(R (R Z7778 u44 44) u108 108),(R u16 Z682 16)⟩,⟨(R u84 Z1456 84),Z5133,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2238 u108 108),Z6046,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3048 u124 124),Z6896,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,Z7150,(R u1 Z38 1)⟩,⟨(R u84 Z1037 84),Z4500,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5276 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6448 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3672,Z7552,Z291⟩,⟨Z1195,(R Z4928 u79 79),Z1195,Z1195⟩,⟨(R u109 Z1917 109),Z5537,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6608,Z2749,Z2749⟩⟩,⟨⟨Z518,Z3884,Z7685,Z518⟩,⟨Z1358,Z5049,Z1358,Z1358⟩,⟨(R u8 Z2049 8),Z5748,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2868,Z6809,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z784 16),(R Z4211 u79 79),Z7803,(R u16 Z784 16)⟩,⟨(R u93 Z1490 93),Z5156,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6081,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6981 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R (R Z7231 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1091,Z4539,Z1091,Z1091⟩,⟨(R u106 Z1758 106),Z5420,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2552 113),Z6484,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3758,(R (R Z7605 u44 44) u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨(R u8 Z1221 8),Z4966,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1953,Z5602,Z1953,Z1953⟩,⟨Z2777,(R (R Z6642 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R Z559 u79 79),Z4101,(R (R Z7715 u44 44) u108 108),(R Z559 u79 79)⟩,⟨Z1393,(R Z5072 u79 79),Z1393,Z1393⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5859,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2892,Z6839,Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4250 u79 79),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5210 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3208,(R (R Z7016 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R (R Z7336 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1128,Z4679,Z1128,Z1128⟩,⟨Z1819,Z5454,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6532 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3823,(R (R Z7636 u44 44) u108 108),(R u8 Z369 8)⟩,⟨(R u29 Z1261 29),Z4989,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1974,Z5658,Z1974,Z1974⟩,⟨Z2815,(R Z6708 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z593,Z4136,(R (R Z7748 u44 44) u108 108),Z593⟩,⟨Z1416,Z5106,Z1416,Z1416⟩,⟨(R (R u106 Z2188 106) u108 108),Z5992,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u106 Z2991 106),Z6859,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z953,Z4355,Z953,Z953⟩,⟨(R u29 Z1554 29),(R Z5231 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6272,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3292,(R (R Z7061 u44 44) u108 108),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,Z7120,(R u65 Z24 65)⟩,⟨(R u84 Z1025 84),Z4450,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1639,(R Z5258 u79 79),Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R (R Z7515 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1167,Z4912,Z1167,Z1167⟩,⟨Z1863,Z5508,Z1863,Z1863⟩,⟨(R u84 Z2670 84),Z6578,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u106 Z492 106),Z3868,(R (R Z7667 u44 44) u108 108),(R u106 Z492 106)⟩,⟨Z1337,Z5019,Z1337,Z1337⟩,⟨(R u103 Z2026 103),Z5716,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2846,Z6746,Z2846,Z2846⟩⟩,⟨⟨(R Z719 u80 80),Z4187,Z7782,(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),Z5138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6054,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),Z6948,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R Z7154 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1041 84),Z4512,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5283 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6454,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3679,(R Z7565 u64 64),(R Z295 u72 72)⟩,⟨Z1199,(R Z4935 u79 79),Z1199,Z1199⟩,⟨Z1936,Z5546,Z1936,Z1936⟩,⟨Z2762,Z6618,Z2762,Z2762⟩⟩,⟨⟨Z528,(R Z4054 u79 79),(R (R Z7690 u44 44) u108 108),Z528⟩,⟨Z1369,Z5056,Z1369,Z1369⟩,⟨(R u103 Z2058 103),Z5781,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2874,(R (R Z6822 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4219 u79 79),Z7809,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1494 93),Z5163,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6990,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R (R Z7241 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1102,Z4551,Z1102,Z1102⟩,⟨Z1774,Z5426,Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6500,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3773,(R (R Z7613 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1231,Z4973,Z1231,Z1231⟩,⟨Z1960,Z5607,Z1960,Z1960⟩,⟨Z2781,Z6654,Z2781,Z2781⟩⟩,⟨⟨(R Z563 u79 79),Z4106,(R Z7726 u64 64),(R Z563 u79 79)⟩,⟨Z1401,Z5091,Z1401,Z1401⟩,⟨(R u106 Z2170 106),Z5954,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2928 113),Z6843,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4318,(R (R (R Z7832 u44 44) u64 64) u108 108),Z883⟩,⟨(R u29 Z1510 29),(R Z5216 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6156,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3233 u64 64),Z7022,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R (R Z7346 u44 44) u108 108),Z141⟩,⟨Z1135,Z4696,Z1135,Z1135⟩,⟨Z1825,Z5460,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3827,Z7641,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u93 Z1292 93),Z4996,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2006 103),Z5667,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2819 103),Z6719,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4147,(R (R Z7752 u44 44) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u60 Z1426 60),Z5113,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,Z6000,Z2209,Z2209⟩,⟨(R u60 Z3004 60),(R (R Z6865 u44 44) u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4370,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5236 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6356,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3299,Z7095,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,Z7126,(R u65 Z28 65)⟩,⟨(R u84 Z1029 84),Z4456,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1650,(R Z5264 u79 79),Z1650,Z1650⟩,⟨(R u113 Z2510 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3642,(R (R Z7532 u44 44) u108 108),(R u8 Z261 8)⟩,⟨Z1172,Z4919,Z1172,Z1172⟩,⟨(R Z1869 u108 108),Z5520,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,Z3876,(R (R Z7671 u44 44) u108 108),Z499⟩,⟨Z1345,Z5025,Z1345,Z1345⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨Z2856,(R Z6763 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z729 16),(R Z4198 u79 79),Z7794,(R u16 Z729 16)⟩,⟨(R u29 Z1478 29),Z5144,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2303 45),Z6062,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6964 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7158,(R u65 Z63 65)⟩,⟨(R u29 Z1051 29),Z4518,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1725,(R Z5301 u79 79),Z1725,Z1725⟩,⟨(R u49 Z2528 49),Z6464,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3719,Z7573,(R Z299 u72 72)⟩,⟨(R u8 Z1204 8),Z4955,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1942,Z5575,Z1942,Z1942⟩,⟨Z2769,(R Z6628 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z536,Z4066,Z7699,Z536⟩,⟨Z1380,(R Z5061 u79 79),Z1380,Z1380⟩,⟨(R u103 Z2064 103),Z5806,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2880,Z6827,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z793 16),(R Z4234 u79 79),(R (R Z7818 u44 44) u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1498 93),Z5181,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7001,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3530,(R (R Z7272 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1114,Z4588,Z1114,Z1114⟩,⟨(R Z1791 u39 39),Z5434,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,(R (R Z6508 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3795,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u84 Z1238 84),Z4978,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1965,Z5619,Z1965,Z1965⟩,⟨Z2785,Z6666,Z2785,Z2785⟩⟩,⟨⟨Z568,Z4118,(R (R Z7734 u44 44) u108 108),Z568⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨(R u106 Z2180 106),Z5962,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2942,Z6850,Z2942,Z2942⟩⟩,⟨⟨(R Z906 u20 20),Z4328,(R Z7845 u64 64),(R Z906 u20 20)⟩,⟨(R u93 Z1530 93),(R Z5221 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6170,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3242,Z7028,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3589,(R (R Z7363 u44 44) u108 108),(R u84 Z175 84)⟩,⟨Z1140,Z4715,Z1140,Z1140⟩,⟨Z1834,Z5469,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6548,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,Z7647,(R u65 Z440 65)⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨(R u103 Z2010 103),Z5679,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),Z6729,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4155,Z7760,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1441 84),Z5118,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2214 u44 44),Z6010,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z970 84),Z4388,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1568 29),(R Z5242 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6376 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3306,Z7105,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u124 124),Z7112,(R u1 Z5 1)⟩,⟨(R u84 Z1017 84),Z4418,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1590 93),(R Z5248 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),Z6386,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3613,(R (R Z7380 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1145,(R Z4904 u79 79),Z1145,Z1145⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨(R u60 Z2639 60),Z6564,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z459,Z3859,(R (R Z7660 u44 44) u108 108),Z459⟩,⟨Z1321,Z5008,Z1321,Z1321⟩,⟨(R u103 Z2016 103),Z5704,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2831,Z6738,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4172,Z7771,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z5128,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,(R Z6028 u64 64),Z2235,Z2235⟩,⟨Z3045,Z6889,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R (R Z7145 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z1034 84),Z4491,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1657 u80 80),(R Z5272 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),Z6438,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3654,(R (R Z7549 u44 44) u108 108),Z282⟩,⟨Z1186,(R Z4925 u79 79),Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5531,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z6602 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z506,Z3881,(R Z7681 u64 64),Z506⟩,⟨Z1355,Z5045,Z1355,Z1355⟩,⟨(R u8 Z2046 8),Z5743,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2865 u64 64),Z6797,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4207 u79 79),(R (R Z7800 u44 44) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1487 93),Z5152,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6977,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R (R Z7181 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1749 106),(R Z5308 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3738,Z7589,(R Z326 u39 39)⟩,⟨(R u8 Z1215 8),Z4962,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1948,Z5593,Z1948,Z1948⟩,⟨Z2774,(R (R Z6634 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨Z548,Z4087,(R (R Z7712 u44 44) u108 108),Z548⟩,⟨Z1388,(R Z5068 u79 79),Z1388,Z1388⟩,⟨(R Z2082 u72 72),Z5855,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2888,Z6833,Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4240 u79 79),(R (R Z7823 u44 44) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5188,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z6130,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,Z7012,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,Z7320,(R u65 Z118 65)⟩,⟨Z1121,Z4614,Z1121,Z1121⟩,⟨(R u103 Z1810 103),Z5445,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2587 49),Z6525,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3818,Z7630,(R u8 Z366 8)⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨Z1970,Z5648,Z1970,Z1970⟩,⟨Z2796,Z6696,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z577 16),Z4130,Z7742,(R u16 Z577 16)⟩,⟨Z1412,Z5103,Z1412,Z1412⟩,⟨(R (R u106 Z2185 106) u108 108),Z5982,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z2978 106),(R (R Z6856 u44 44) u108 108),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u84 Z923 84),Z4347,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1535 93),(R Z5226 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,Z7055,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7116,(R u65 Z21 65)⟩,⟨(R u84 Z1022 84),Z4434,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,(R Z5254 u79 79),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u108 108),Z6402,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,Z7501,(R u65 Z221 65)⟩,⟨Z1155,Z4909,Z1155,Z1155⟩,⟨Z1856,Z5499,Z1856,Z1856⟩,⟨(R u84 Z2661 84),Z6572,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z485 u42 42),Z3863,Z7664,(R Z485 u42 42)⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨(R u103 Z2023 103),Z5712,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2840,Z6743,Z2840,Z2840⟩⟩,⟨⟨Z696,Z4182,(R (R Z7779 u44 44) u108 108),Z696⟩,⟨(R Z1462 u124 124),Z5134,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2239 u108 108),Z6048,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3049 u124 124),Z6905,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7151 u64 64),(R u1 Z39 1)⟩,⟨(R u84 Z1038 84),Z4506,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5279 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6450,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3674,Z7558,Z292⟩,⟨Z1196,(R Z4931 u79 79),Z1196,Z1196⟩,⟨Z1924,Z5538,Z1924,Z1924⟩,⟨Z2750,Z6610,Z2750,Z2750⟩⟩,⟨⟨Z519,Z3885,(R Z7686 u64 64),Z519⟩,⟨Z1359,Z5050,Z1359,Z1359⟩,⟨(R u8 Z2050 8),Z5757,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2869,(R (R Z6811 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4212 u79 79),Z7805,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1491 93),Z5159,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6082,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6982,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z7233,Z87⟩,⟨Z1095,Z4540,Z1095,Z1095⟩,⟨Z1761,Z5421,Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6485,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3762,Z7608,(R u8 Z354 8)⟩,⟨(R Z1223 u20 20),Z4968,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨Z2778,(R (R Z6644 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z560 u79 79),Z4102,(R (R Z7716 u44 44) u108 108),(R Z560 u79 79)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5864,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2916,Z6840,Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4251 u79 79),(R (R Z7828 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5211 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6148,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R (R Z7017 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z7340,(R u65 Z128 65)⟩,⟨Z1131,Z4687,Z1131,Z1131⟩,⟨Z1821,Z5455,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6534,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3824,Z7638,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1281 93),Z4990,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5659,Z1975,Z1975⟩,⟨(R u103 Z2816 103),(R Z6710 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z594,Z4138,(R (R Z7749 u44 44) u108 108),Z594⟩,⟨(R u60 Z1417 60),Z5109,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R u106 Z2992 106),Z6861,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z957 u20 20),Z4356,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5233 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3293,Z7066,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R (R Z7121 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z1026 84),Z4452,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1641,(R Z5259 u79 79),Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,Z7517,(R u65 Z233 65)⟩,⟨Z1169,Z4915,Z1169,Z1169⟩,⟨(R Z1865 u108 108),Z5510,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2673 84),Z6580,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z496,Z3873,(R (R Z7668 u44 44) u108 108),Z496⟩,⟨Z1341,Z5020,Z1341,Z1341⟩,⟨(R u103 Z2027 103),Z5719,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2847,(R Z6747 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z720 u80 80),(R Z4194 u79 79),(R Z7786 u64 64),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),Z5139,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6056,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3056 60),(R (R Z6952 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R (R Z7155 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1042,Z4513,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5284 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6458,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3691,Z7567,(R Z296 u72 72)⟩,⟨Z1200,(R Z4936 u79 79),Z1200,Z1200⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨Z2763,Z6620,Z2763,Z2763⟩⟩,⟨⟨Z531,(R Z4055 u79 79),Z7691,Z531⟩,⟨Z1370,(R Z5058 u79 79),Z1370,Z1370⟩,⟨(R u103 Z2059 103),Z5782,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2876,Z6824,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z790 16),(R Z4220 u79 79),(R Z7811 u64 64),(R u16 Z790 16)⟩,⟨(R u93 Z1495 93),Z5164,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z6991 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7243,(R u1 Z92 1)⟩,⟨Z1107,Z4554,Z1107,Z1107⟩,⟨(R Z1786 u39 39),Z5427,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6502,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3774,(R (R Z7614 u44 44) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u84 Z1232 84),Z4974,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,Z5608,Z1962,Z1962⟩,⟨Z2782,Z6656,Z2782,Z2782⟩⟩,⟨⟨(R Z564 u79 79),Z4107,(R Z7729 u64 64),(R Z564 u79 79)⟩,⟨Z1402,Z5092,Z1402,Z1402⟩,⟨(R u106 Z2171 106),Z5956,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2933 113),(R Z6847 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z900,Z4322,Z7833,Z900⟩,⟨(R u93 Z1527 93),(R Z5217 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6160,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3234 u64 64),Z7024,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3574,Z7347,(R u8 Z154 8)⟩,⟨Z1136,Z4702,Z1136,Z1136⟩,⟨Z1828,Z5462,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3828,(R Z7642 u64 64),(R u8 Z376 8)⟩,⟨(R u93 Z1293 93),Z4997,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2007 103),Z5674,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2820,Z6723,Z2820,Z2820⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4148,(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u60 Z1429 60),Z5114,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2210 u44 44),(R (R Z6002 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3005 60),(R (R Z6866 u44 44) u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z967 84),Z4374,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1565 29),(R Z5237 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z6362,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,Z7096,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3351,(R Z7127 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1030 84),Z4462,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1653 u80 80),(R Z5266 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3649,(R (R Z7539 u44 44) u108 108),(R u8 Z262 8)⟩,⟨Z1173,Z4920,Z1173,Z1173⟩,⟨(R Z1870 u108 108),Z5521,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6590,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3877,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u106 Z500 106)⟩,⟨Z1348,Z5027,Z1348,Z1348⟩,⟨Z2042,Z5738,Z2042,Z2042⟩,⟨Z2859,Z6767,Z2859,Z2859⟩⟩,⟨⟨Z750,(R Z4199 u79 79),(R Z7795 u64 64),Z750⟩,⟨(R u29 Z1483 29),Z5146,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),Z6066,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6966,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,Z7164,(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),Z4519,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1733 u42 42),(R Z5302 u79 79),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2529 49),(R (R Z6466 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3722,Z7575,Z300⟩,⟨Z1205,Z4956,Z1205,Z1205⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨Z2770,(R (R Z6629 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z541,Z4070,Z7700,Z541⟩,⟨Z1382,(R Z5062 u79 79),Z1382,Z1382⟩,⟨Z2067,Z5807,Z2067,Z2067⟩,⟨Z2883,(R Z6828 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4235 u79 79),(R (R Z7819 u44 44) u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1499 93),Z5182,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R (R Z7002 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R (R Z7273 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1116,Z4599,Z1116,Z1116⟩,⟨(R u103 Z1796 103),Z5438,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3810,Z7618,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u84 Z1240 84),Z4979,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1966,Z5621,Z1966,Z1966⟩,⟨Z2786,Z6668,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z570 16),Z4119,Z7735,(R u16 Z570 16)⟩,⟨Z1408,Z5098,Z1408,Z1408⟩,⟨(R u106 Z2181 106),Z5966,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨(R Z907 u20 20),Z4332,(R Z7847 u64 64),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5222 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6186,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3245,(R Z7030 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z176,Z3591,Z7373,Z176⟩,⟨Z1141,Z4718,Z1141,Z1141⟩,⟨Z1837,Z5472,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6550,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3833,Z7650,(R u65 Z441 65)⟩,⟨Z1309,Z5002,Z1309,Z1309⟩,⟨(R u103 Z2011 103),Z5693,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2827 103),(R Z6730 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4156,(R Z7762 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5121,Z1442,Z1442⟩,⟨Z2229,Z6012,Z2229,Z2229⟩,⟨Z3038,(R Z6873 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z979,Z4402,Z979,Z979⟩,⟨(R u29 Z1569 29),(R Z5243 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6378,Z2435,Z2435⟩,⟨Z3310,(R Z7106 u64 64),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3316 u124 124),Z7113,(R u1 Z18 1)⟩,⟨(R u84 Z1018 84),Z4422,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1592 93),(R Z5249 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6390,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3614,(R (R Z7381 u44 44) u108 108),(R u84 Z187 84)⟩,⟨Z1147,Z4906,Z1147,Z1147⟩,⟨Z1850,Z5480,Z1850,Z1850⟩,⟨(R u60 Z2645 60),(R Z6566 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z465,Z3860,Z7661,Z465⟩,⟨Z1322,Z5010,Z1322,Z1322⟩,⟨(R u103 Z2019 103),Z5707,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),Z6739,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4174,(R (R Z7776 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5129,Z1451,Z1451⟩,⟨(R Z2236 u108 108),Z6030,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3046 u124 124),Z6893,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z7146,Z35⟩,⟨(R u84 Z1035 84),Z4494,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1658 u80 80),(R Z5273 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3658,(R (R Z7550 u44 44) u108 108),Z283⟩,⟨Z1191,(R Z4926 u79 79),Z1191,Z1191⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5532,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2738,(R (R Z6604 u44 44) u108 108),Z2738,Z2738⟩⟩,⟨⟨Z512,Z3882,Z7683,Z512⟩,⟨Z1356,Z5046,Z1356,Z1356⟩,⟨Z2047,Z5745,Z2047,Z2047⟩,⟨(R Z2866 u64 64),(R (R Z6799 u44 44) u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4209 u79 79),(R (R Z7801 u44 44) u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1488 93),Z5153,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6979,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7203,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4536,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1755 106),(R Z5312 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3739,(R (R Z7590 u44 44) u108 108),(R u103 Z342 103)⟩,⟨Z1216,Z4964,Z1216,Z1216⟩,⟨Z1950,Z5598,Z1950,Z1950⟩,⟨Z2775,(R (R Z6636 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z554,Z4088,(R (R Z7713 u44 44) u108 108),Z554⟩,⟨Z1390,(R Z5069 u79 79),Z1390,Z1390⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z2889,Z6834,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4246 u79 79),(R (R Z7824 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5208 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z6132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,Z7013,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R (R Z7325 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1124,Z4615,Z1124,Z1124⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6526,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3820,(R Z7631 u64 64),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1255 29),Z4986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5653,Z1971,Z1971⟩,⟨(R Z2810 u39 39),Z6702,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z579,Z4132,Z7743,Z579⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨(R (R u106 Z2186 106) u108 108),Z5984,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z2982 106),Z6857,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z934,Z4350,Z934,Z934⟩,⟨(R u93 Z1536 93),(R Z5229 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z6218,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,Z7056,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z7117 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1023 84),Z4435,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u16 Z1623 16),(R Z5256 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6408,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R (R Z7505 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1158,Z4910,Z1158,Z1158⟩,⟨Z1857,Z5501,Z1857,Z1857⟩,⟨(R u84 Z2664 84),(R (R Z6574 u44 44) u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z486,Z3864,Z7665,Z486⟩,⟨Z1333,Z5016,Z1333,Z1333⟩,⟨(R u103 Z2024 103),Z5713,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2841,Z6744,Z2841,Z2841⟩⟩,⟨⟨Z714,Z4183,(R (R Z7780 u44 44) u108 108),Z714⟩,⟨(R u29 Z1468 29),Z5136,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),Z6050,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3050 u124 124),Z6914,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R (R Z7152 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z4510,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5280 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6451,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z293,Z3675,(R Z7560 u64 64),Z293⟩,⟨Z1197,(R Z4932 u79 79),Z1197,Z1197⟩,⟨Z1930,Z5540,Z1930,Z1930⟩,⟨Z2754,Z6612,Z2754,Z2754⟩⟩,⟨⟨Z522,Z3886,(R Z7687 u64 64),Z522⟩,⟨Z1360,Z5052,Z1360,Z1360⟩,⟨(R Z2051 u39 39),Z5774,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2871,Z6818,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4213 u79 79),Z7806,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1492 93),Z5160,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6084,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6985 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7235,Z88⟩,⟨Z1096,Z4546,Z1096,Z1096⟩,⟨Z1765,Z5422,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6488,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3763,(R Z7611 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u84 Z1228 84),Z4969,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1956,Z5604,Z1956,Z1956⟩,⟨Z2779,(R (R Z6648 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z561 u79 79),Z4103,(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z561 u79 79)⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z5868,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5212 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6150,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3211,(R (R Z7019 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7341,(R u65 Z129 65)⟩,⟨Z1133,Z4691,Z1133,Z1133⟩,⟨Z1822,Z5458,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3825,Z7639,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1286 93),Z4991,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5661,Z1976,Z1976⟩,⟨Z2817,(R Z6712 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z599,Z4142,(R (R Z7750 u44 44) u108 108),Z599⟩,⟨(R u60 Z1420 60),Z5110,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨(R Z2994 u124 124),(R (R Z6863 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4362,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5234 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6352,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,Z7083,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z7124,(R u65 Z26 65)⟩,⟨(R u84 Z1027 84),Z4454,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1645,(R Z5262 u79 79),Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z6418,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3639,Z7520,Z244⟩,⟨Z1170,Z4916,Z1170,Z1170⟩,⟨Z1867,Z5512,Z1867,Z1867⟩,⟨(R Z2675 u124 124),Z6582,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z497,Z3874,(R (R Z7669 u44 44) u108 108),Z497⟩,⟨Z1342,Z5023,Z1342,Z1342⟩,⟨(R u103 Z2028 103),Z5720,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2850,(R (R Z6757 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z721 u80 80),(R Z4195 u79 79),Z7788,(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6058,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3061 60),Z6956,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R (R Z7156 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4514,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5298 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6460,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3716,Z7570,(R Z297 u72 72)⟩,⟨Z1201,Z4952,Z1201,Z1201⟩,⟨Z1940,Z5554,Z1940,Z1940⟩,⟨Z2764,Z6622,Z2764,Z2764⟩⟩,⟨⟨Z532,(R Z4056 u79 79),Z7692,Z532⟩,⟨Z1374,(R Z5059 u79 79),Z1374,Z1374⟩,⟨(R u103 Z2061 103),Z5784,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2877,Z6825,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4231 u79 79),Z7815,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1496 93),Z5178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6094,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),Z6993,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R (R Z7250 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1108,Z4567,Z1108,Z1108⟩,⟨(R Z1788 u39 39),Z5430,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z6504,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3793,(R (R Z7615 u44 44) u108 108),(R u8 Z359 8)⟩,⟨(R u84 Z1234 84),Z4975,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1963,Z5612,Z1963,Z1963⟩,⟨Z2783,Z6660,Z2783,Z2783⟩⟩,⟨⟨Z565,Z4114,Z7730,Z565⟩,⟨Z1404,Z5093,Z1404,Z1404⟩,⟨(R u106 Z2172 106),Z5958,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2934 113),Z6848,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z901,Z4326,Z7834,Z901⟩,⟨(R u93 Z1528 93),(R Z5218 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6164,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3235 u64 64),Z7025,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3575,Z7351,(R u8 Z159 8)⟩,⟨Z1137,Z4706,Z1137,Z1137⟩,⟨Z1830,Z5464,Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3829,Z7644,(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),Z4998,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2008 103),Z5675,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2821 103),(R (R Z6724 u44 44) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4151,Z7754,(R (R Z616 u80 80) u108 108)⟩,⟨(R u60 Z1432 60),Z5116,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2211 u44 44),(R (R Z6004 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3006 60),(R (R Z6867 u44 44) u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u84 Z968 84),Z4378,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1566 29),(R Z5238 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6366,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3304,Z7099,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3352,Z7129,(R u65 Z30 65)⟩,⟨(R u84 Z1031 84),Z4466,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1654,(R Z5267 u79 79),Z1654,Z1654⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3651,(R (R Z7546 u44 44) u108 108),(R u8 Z263 8)⟩,⟨Z1178,(R Z4922 u79 79),Z1178,Z1178⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3878,Z7673,(R u106 Z501 106)⟩,⟨Z1349,Z5028,Z1349,Z1349⟩,⟨(R u8 Z2043 8),Z5739,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2861 u64 64),(R (R Z6772 u44 44) u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4202 u79 79),(R (R Z7797 u44 44) u108 108),(R u16 Z778 16)⟩,⟨(R u93 Z1484 93),Z5147,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6070,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6971,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R Z7166 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4520,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R Z5303 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R (R Z6468 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3733,Z7576,(R u8 Z303 8)⟩,⟨(R u8 Z1209 8),Z4957,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨Z2771,(R (R Z6630 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z542,Z4074,(R (R Z7705 u44 44) u108 108),Z542⟩,⟨Z1383,(R Z5063 u79 79),Z1383,Z1383⟩,⟨Z2068,Z5809,Z2068,Z2068⟩,⟨Z2884,Z6829,Z2884,Z2884⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4236 u79 79),(R (R Z7820 u44 44) u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,(R (R Z7009 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7278,(R u65 Z115 65)⟩,⟨Z1117,Z4606,Z1117,Z1117⟩,⟨Z1800,Z5439,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6520,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3811,Z7624,(R u8 Z363 8)⟩,⟨Z1242,Z4980,Z1242,Z1242⟩,⟨Z1967,Z5623,Z1967,Z1967⟩,⟨Z2787,Z6674,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z571 16),(R Z4122 u79 79),Z7736,(R u16 Z571 16)⟩,⟨Z1409,Z5100,Z1409,Z1409⟩,⟨(R u106 Z2182 106),Z5974,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2950 60),Z6852,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4334,Z7849,(R u84 Z920 84)⟩,⟨(R u93 Z1532 93),(R Z5223 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6198,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3246,Z7034,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3594,(R Z7376 u64 64),(R u84 Z177 84)⟩,⟨Z1142,Z4719,Z1142,Z1142⟩,⟨(R Z1839 u44 44),Z5475,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3837,(R Z7651 u64 64),(R u65 Z446 65)⟩,⟨Z1310,Z5003,Z1310,Z1310⟩,⟨(R u103 Z2012 103),Z5694,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2828,Z6734,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4167,(R Z7767 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),Z5122,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨Z3041,Z6875,Z3041,Z3041⟩⟩,⟨⟨Z980,Z4406,Z980,Z980⟩,⟨(R u93 Z1580 93),(R Z5245 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6380,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3311 u124 124),Z7107,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7114,(R u65 Z19 65)⟩,⟨(R u84 Z1019 84),Z4426,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1594 93),(R Z5252 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6392,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3615,(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z189 u72 72)⟩,⟨Z1148,Z4907,Z1148,Z1148⟩,⟨Z1851,Z5495,Z1851,Z1851⟩,⟨(R Z2651 u20 20),(R Z6568 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z471,Z3861,Z7662,Z471⟩,⟨Z1327,Z5011,Z1327,Z1327⟩,⟨(R u103 Z2021 103),Z5708,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2833 103),Z6740,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z671,Z4175,(R (R Z7777 u44 44) u108 108),Z671⟩,⟨(R u84 Z1453 84),Z5132,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2237 u108 108),Z6034,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3047 u124 124),(R (R Z6894 u44 44) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z7148,(R u1 Z37 1)⟩,⟨(R u84 Z1036 84),Z4498,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5275 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3671,(R (R (R Z7551 u44 44) u64 64) u108 108),Z290⟩,⟨Z1193,(R Z4927 u79 79),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5536,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2748,Z6606,Z2748,Z2748⟩⟩,⟨⟨Z516,Z3883,(R Z7684 u64 64),Z516⟩,⟨Z1357,Z5047,Z1357,Z1357⟩,⟨(R u8 Z2048 8),Z5746,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2867,(R Z6805 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z783 16),(R Z4210 u79 79),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u16 Z783 16)⟩,⟨(R u93 Z1489 93),Z5155,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6980,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z7214 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4538,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u106 Z1756 106),Z5419,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2551 113),Z6482,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,(R (R Z7598 u44 44) u108 108),(R u103 Z345 103)⟩,⟨(R u8 Z1217 8),Z4965,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1951,Z5599,Z1951,Z1951⟩,⟨Z2776,(R (R Z6640 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z558,Z4099,(R (R Z7714 u44 44) u108 108),Z558⟩,⟨Z1391,(R Z5071 u79 79),Z1391,Z1391⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5858,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2891,(R Z6838 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4247 u79 79),(R (R Z7825 u44 44) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5209 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,Z7014,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,Z7332,(R u65 Z126 65)⟩,⟨Z1125,Z4619,Z1125,Z1125⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6528,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3821,Z7633,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u29 Z1260 29),Z4987,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z5657,Z1972,Z1972⟩,⟨(R Z2813 u39 39),Z6704,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 Z582 16),Z4134,Z7744,(R u16 Z582 16)⟩,⟨Z1414,Z5105,Z1414,Z1414⟩,⟨(R u106 Z2187 106),Z5990,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2989 106),Z6858,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z936,Z4354,Z936,Z936⟩,⟨Z1553,(R Z5230 u79 79),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z7057,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7118,(R u65 Z23 65)⟩,⟨(R u84 Z1024 84),Z4447,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1628 u64 64),(R Z5257 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z7509,(R u65 Z227 65)⟩,⟨Z1161,Z4911,Z1161,Z1161⟩,⟨Z1860,Z5505,Z1860,Z1860⟩,⟨(R u84 Z2667 84),(R (R Z6576 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u106 Z489 106),Z3866,(R Z7666 u64 64),(R u106 Z489 106)⟩,⟨Z1336,Z5017,Z1336,Z1336⟩,⟨(R u103 Z2025 103),Z5715,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2844,Z6745,Z2844,Z2844⟩⟩,⟨⟨(R Z718 u80 80),Z4186,(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),Z5137,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨Z3051,(R (R Z6925 u44 44) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R (R Z7153 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1040 84),Z4511,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5281 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6452,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u72 72),Z3677,Z7564,(R Z294 u72 72)⟩,⟨Z1198,(R Z4933 u79 79),Z1198,Z1198⟩,⟨Z1931,Z5542,Z1931,Z1931⟩,⟨Z2757,Z6616,Z2757,Z2757⟩⟩,⟨⟨Z525,Z4050,Z7688,Z525⟩,⟨Z1368,Z5053,Z1368,Z1368⟩,⟨(R u103 Z2057 103),Z5779,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2872,Z6821,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z787 16),(R Z4215 u79 79),(R Z7807 u64 64),(R u16 Z787 16)⟩,⟨(R u93 Z1493 93),Z5161,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6086,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6987,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R Z7237 u64 64),(R u1 Z90 1)⟩,⟨Z1101,Z4547,Z1101,Z1101⟩,⟨Z1773,Z5425,Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z6496,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3767,(R (R Z7612 u44 44) u108 108),(R u8 Z356 8)⟩,⟨Z1229,Z4970,Z1229,Z1229⟩,⟨Z1957,Z5606,Z1957,Z1957⟩,⟨Z2780,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z562,Z4104,Z7724,Z562⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨(R u109 Z2128 109),Z5871,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6842,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,(R (R Z7830 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5213 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6154,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3232 u64 64),(R (R Z7020 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7345,(R u65 Z130 65)⟩,⟨Z1134,Z4694,Z1134,Z1134⟩,⟨Z1824,Z5459,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6538,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3826,Z7640,(R u8 Z372 8)⟩,⟨(R u93 Z1287 93),Z4992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2004 103),Z5662,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2818,Z6713,Z2818,Z2818⟩⟩,⟨⟨Z605,Z4146,(R (R Z7751 u44 44) u108 108),Z605⟩,⟨(R u60 Z1423 60),Z5111,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨Z2999,(R (R Z6864 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z959 u20 20),Z4366,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1557 29),(R Z5235 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6354,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3298,(R (R Z7088 u44 44) u108 108),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,Z7125,(R u65 Z27 65)⟩,⟨(R u84 Z1028 84),Z4455,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1647,(R Z5263 u79 79),Z1647,Z1647⟩,⟨(R u113 Z2509 113),Z6420,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3641,(R (R Z7524 u44 44) u108 108),Z247⟩,⟨Z1171,Z4917,Z1171,Z1171⟩,⟨(R Z1868 u108 108),Z5516,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3875,(R (R Z7670 u44 44) u108 108),(R u106 Z498 106)⟩,⟨Z1343,Z5024,Z1343,Z1343⟩,⟨(R u103 Z2029 103),Z5721,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2853,Z6759,Z2853,Z2853⟩⟩,⟨⟨Z722,(R Z4196 u79 79),(R Z7790 u64 64),Z722⟩,⟨(R u29 Z1477 29),Z5143,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6060,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3067 60),Z6963,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,(R (R (R Z7157 u44 44) u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R u29 Z1050 29),Z4515,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,(R Z5299 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6462,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3718,(R (R Z7571 u44 44) u108 108),Z298⟩,⟨Z1203,Z4953,Z1203,Z1203⟩,⟨Z1941,Z5573,Z1941,Z1941⟩,⟨Z2768,Z6624,Z2768,Z2768⟩⟩,⟨⟨Z533,Z4062,(R (R Z7698 u44 44) u108 108),Z533⟩,⟨Z1375,(R Z5060 u79 79),Z1375,Z1375⟩,⟨(R u103 Z2062 103),Z5803,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,Z6826,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4233 u79 79),(R Z7816 u64 64),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1497 93),Z5179,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z6098 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R (R Z6994 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R (R Z7258 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1111,Z4587,Z1111,Z1111⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨Z2574,(R (R Z6506 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z360 8),Z3794,(R (R Z7616 u44 44) u108 108),(R u8 Z360 8)⟩,⟨Z1236,Z4977,Z1236,Z1236⟩,⟨Z1964,Z5613,Z1964,Z1964⟩,⟨Z2784,Z6664,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z566 16),Z4115,Z7733,(R u16 Z566 16)⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨(R u106 Z2179 106),Z5960,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2939 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z905 u20 20),Z4327,Z7843,(R Z905 u20 20)⟩,⟨(R u93 Z1529 93),(R Z5220 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6166 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3237,Z7027,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3579,(R (R Z7355 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z1139,Z4714,Z1139,Z1139⟩,⟨Z1831,Z5468,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6546,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R (R Z7645 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1304,Z5000,Z1304,Z1304⟩,⟨(R u103 Z2009 103),Z5678,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2822,Z6726,Z2822,Z2822⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4154,(R Z7758 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨Z1440,Z5117,Z1440,Z1440⟩,⟨(R Z2212 u44 44),Z6008,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3009 60),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z969 84),Z4384,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1567 29),(R Z5241 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6368,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3305,(R (R Z7100 u44 44) u108 108),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z7130 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z1032 84),Z4467,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1655 u80 80),(R Z5268 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3652,(R (R Z7547 u44 44) u108 108),Z267⟩,⟨Z1183,(R Z4923 u79 79),Z1183,Z1183⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5526,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),(R Z6598 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3879,Z7676,(R u106 Z503 106)⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,⟨(R Z2862 u64 64),Z6774,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4203 u79 79),(R (R Z7798 u44 44) u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1485 93),Z5148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6072,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6974,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R Z7169 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4531,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u42 42),(R Z5305 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2531 49),Z6472,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3735,(R Z7577 u64 64),(R u8 Z306 8)⟩,⟨Z1210,Z4960,Z1210,Z1210⟩,⟨Z1946,Z5580,Z1946,Z1946⟩,⟨Z2772,(R (R Z6631 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨Z546,Z4078,Z7710,Z546⟩,⟨Z1384,(R Z5064 u79 79),Z1384,Z1384⟩,⟨Z2070,Z5813,Z2070,Z2070⟩,⟨Z2885,Z6830,Z2885,Z2885⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4238 u79 79),(R (R Z7821 u44 44) u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1501 29),Z5185,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6122,Z2329,Z2329⟩,⟨Z3198,Z7010,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,Z7284,(R u65 Z116 65)⟩,⟨Z1118,Z4607,Z1118,Z1118⟩,⟨(R u103 Z1808 103),Z5441,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6522,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3813,(R Z7626 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u84 Z1245 84),Z4981,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1968,Z5639,Z1968,Z1968⟩,⟨Z2792,Z6676,Z2792,Z2792⟩⟩,⟨⟨Z573,(R Z4123 u79 79),(R Z7740 u64 64),Z573⟩,⟨Z1410,Z5101,Z1410,Z1410⟩,⟨(R (R u106 Z2183 106) u108 108),Z5976,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u60 Z2959 60),Z6854,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z921 84),Z4335,(R Z7851 u64 64),(R u84 Z921 84)⟩,⟨(R u93 Z1533 93),(R Z5224 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z6202,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3258,Z7041,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3595,(R (R Z7377 u44 44) u108 108),(R u84 Z181 84)⟩,⟨Z1143,Z4730,Z1143,Z1143⟩,⟨Z1841,Z5476,Z1841,Z1841⟩,⟨Z2628,Z6554,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R (R Z7653 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1311,Z5006,Z1311,Z1311⟩,⟨(R u103 Z2013 103),Z5700,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),Z6735,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4170,(R (R Z7769 u44 44) u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1445,Z5123,Z1445,Z1445⟩,⟨Z2231,Z6016,Z2231,Z2231⟩,⟨Z3043,(R Z6877 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z988,Z4408,Z988,Z988⟩,⟨(R u93 Z1581 93),(R Z5246 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,Z6382,Z2469,Z2469⟩,⟨(R Z3312 u124 124),Z7110,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35047 ok35047)
