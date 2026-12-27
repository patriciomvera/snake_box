import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s23226 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963869286907691038) (lf 90119) (lf 90119)) (node (lf 8781505959233624260750) (lf 1044920335097200652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778333) (lf 7969732112650693017622) (lf 778333) (lf 778333)) (lf 9445881521099197104318)) (node (node (lf 13758734477) (lf 918828887621337132) (lf 13758734477) (lf 13758734477)) (node (lf 12953559213) (lf 1107982275759226928) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 140748494864420) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260743)) (node (node (lf 963870385950048390) (lf 1135017069340753992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 1153011673687425032) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1107993268392165444) (lf 16040943787) (lf 16040943787)) (lf 107212987596830)) (node (node (lf 3288653833) (lf 9298077857433082495048) (lf 3288653833) (lf 3288653833)) (node (lf 13624729743) (lf 6051207674188580175886) (lf 13624729743) (lf 13624729743)) (lf 1684411689229664342) (lf 123158187999299))) (node (node (node (lf 2483134469) (lf 1135012669817847838) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 1062934734143586324) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 891795194960723990) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 1302671) (lf 98967724130350) (lf 1302671) (lf 1302671)) (node (lf 17114325167) (lf 140750776918086) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 8707655927592038826022) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 156136825323532) (lf 109964049170504) (lf 156136825323532) (lf 156136825323532)) (node (lf 57729796874249) (lf 882780299124572168) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 1153051260267364422) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 918841537910636588)) (node (node (lf 3154485291) (lf 1144031961552699476) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 7969786151448175050766) (lf 14430134419) (lf 14430134419)) (lf 135805189939383) (lf 112155823800355))) (node (node (node (lf 2617368583) (lf 9371954882630858309662) (lf 2617368583) (lf 2617368583)) (node (lf 855784546461073558) (lf 1130531060825522212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1024093) (lf 747687703466000420) (lf 1024093) (lf 1024093)) (lf 3391773)) (node (node (lf 1204243) (lf 1008911881324986414) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 1130533264412213352) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 882802289357127728) (lf 16443547813) (lf 16443547813)) (lf 3195253)) (node (node (lf 303139) (lf 117659958689876) (lf 303139) (lf 303139)) (node (lf 1044953874296258696) (lf 1153040260990173192) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976881) (lf 1153055659521900632) (lf 7449976881) (lf 7449976881)) (lf 1144009971319816227)) (node (node (lf 97318390292645) (lf 792718755695558664) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 6125057704176870785044) (lf 65426780905495) (lf 65426780905495)) (lf 140753999036632) (lf 1144031961552699459))) (node (node (node (lf 13490004101) (lf 100067101540396) (lf 13490004101) (lf 13490004101)) (node (lf 1548443) (lf 882802294390292528) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 7969876235535350530084) (lf 17114587351) (lf 17114587351)) (lf 3457325)) (node (node (lf 12080816274) (lf 9371954891426951331886) (lf 12080816274) (lf 12080816274)) (node (lf 56630687899719) (lf 8559955857719852957704) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 8707836077074692112432) (lf 16040911047) (lf 16040911047)) (lf 3359103)) (node (node (lf 1026915284114751620) (lf 112163071623244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 7969732107153134878732) (lf 59928820162573) (lf 59928820162573)) (lf 9224480056519836713138) (lf 123157516910659)) (node (node (lf 61026184060967) (lf 1098963530357309448) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777753) (lf 7969876226739257507860) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124) (lf 9371720695450234617886)))) (node (node (node (node (lf 1335429) (lf 105565331374110) (lf 1335429) (lf 1335429)) (node (lf 401455) (lf 1098963530625744908) (lf 401455) (lf 401455)) (node (lf 778315) (lf 7231871356900223533078) (lf 778315) (lf 778315)) (lf 141304359002305)) (node (node (lf 25840603750411) (lf 1008900880974118956) (lf 25840603750411) (lf 25840603750411)) (node (lf 16980091053) (lf 107762542051396) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1153040262869221412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 5972877333) (lf 1135019268364009548) (lf 5972877333) (lf 5972877333)) (node (lf 44535120453641) (lf 7969741112153366380552) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 1153040265016705092) (lf 68726792478797) (lf 68726792478797)) (lf 1008913529518686238)) (node (node (lf 7046750217) (lf 9298167929425630068808) (lf 7046750217) (lf 7046750217)) (node (lf 122059348295822) (lf 8781325797102559870990) (lf 122059348295822) (lf 122059348295822)) (lf 17114783975) (lf 139650862964862))) (node (node (node (lf 10000343173) (lf 7896125284738862252062) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 972859991139221526) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 972859988790345750) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 11745353871) (lf 1144013273076580398) (lf 11745353871) (lf 11745353871)) (node (lf 141300197744817) (lf 127553751547984) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 882796791798988838) (lf 7047258181) (lf 7047258181)) (lf 3539291)) (node (node (lf 1288063580368977934) (lf 123158188703840) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 128106595147973) (lf 8781532959386884407304) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298226494919463764140) (lf 140751984590928) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1008900880973979692)) (node (node (lf 11745452171) (lf 9298167937122211463254) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 8560172033800502018062) (lf 64327403610181) (lf 64327403610181)) (lf 16577896665) (lf 1008918479804039244))) (node (node (node (lf 10134560903) (lf 783720898799976492) (lf 10134560903) (lf 10134560903)) (node (lf 1107989974220062870) (lf 1130534359360454692) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138553499295948) (lf 8781397866791225835556) (lf 138553499295948) (lf 138553499295948)) (lf 3522845)) (node (node (lf 14161191059) (lf 900815588623450158) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 5460866824533992112136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1153029268558086192) (lf 7047274567) (lf 7047274567)) (lf 3211639)) (node (node (lf 1351843) (lf 1008923976489762902) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 1153052355618258952) (lf 15772262603) (lf 15772262603)) (node (lf 7315726417) (lf 1153052362329145452) (lf 7315726417) (lf 7315726417)) (lf 12080283715)) (node (node (lf 130304007577765) (lf 891797947497889800) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804250415303) (lf 738671708118220820) (lf 135804250415303) (lf 135804250415303)) (lf 2072827) (lf 1144037459110920259))) (node (node (node (lf 9597722763) (lf 1144014372453990444) (lf 9597722763) (lf 9597722763)) (node (lf 1564827) (lf 96767425773616) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1153029267752779812) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 2080563219) (lf 117659959459926) (lf 2080563219) (lf 2080563219)) (node (lf 98531217821732469624815622) (lf 6493929528659879837704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1153049059767681072) (lf 15503777959) (lf 15503777959)) (lf 3506559)) (node (node (lf 100617059360903) (lf 1144026468424073292) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871749) (lf 792710505600253964) (lf 130305886871749) (lf 130305886871749)) (lf 1675407238955417700) (lf 109964049014856)) (node (node (lf 91277957943850287122169894) (lf 140754333794312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510288983) (lf 8560181044298291658772) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902529118) (lf 7379481342685233922078)))) (node (node (node (node (lf 1597575) (lf 1008906382693105694) (lf 1597575) (lf 1597575)) (node (lf 12953460911) (lf 1130533258372415502) (lf 12953460911) (lf 12953460911)) (node (lf 1810643) (lf 7969786155846221561878) (lf 1810643) (lf 1810643)) (lf 17249050817)) (node (node (lf 1215997190170861578) (lf 9298122878036193493036) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8523341855) (lf 1062957274601717828) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 9076843009546522525732) (lf 1876163) (lf 1876163)) (lf 3375445)) (node (node (lf 5972860937) (lf 138550545711188) (lf 5972860937) (lf 5972860937)) (node (lf 48933703852101) (lf 7231916385199915925512) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792233005) (lf 972886377069412422) (lf 68726792233005) (lf 68726792233005)) (lf 1144021518340046878)) (node (node (lf 303113) (lf 1144026463994544204) (lf 303113) (lf 303113)) (node (lf 1071978770662473870) (lf 7305649321597894688782) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577781943) (lf 109956800512067))) (node (node (node (lf 11074117765) (lf 963857187447930910) (lf 11074117765) (lf 11074117765)) (node (lf 1098977826827436180) (lf 1130494776941264932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321741) (lf 8560262110191096102934) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 1171593) (lf 963870387493060654) (lf 1171593) (lf 1171593)) (node (lf 1153027620231151792) (lf 138004682096720) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 972868784883367974) (lf 15906709733) (lf 15906709733)) (lf 3473761)) (node (node (lf 10671546511) (lf 109963377279048) (lf 10671546511) (lf 10671546511)) (node (lf 128106595147913) (lf 8560181037701221892104) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718443) (lf 1071986461069115472) (lf 17114718443) (lf 17114718443)) (lf 107214598946862)) (node (node (lf 26941055082509) (lf 698134917183275016) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762089264516544363790356) (lf 1044913185855504398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248985321) (lf 117653516222531))) (node (node (node (lf 11208351879) (lf 918833291573428268) (lf 11208351879) (lf 11208351879)) (node (lf 1007677) (lf 91269867634726) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 792723699739787300) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 1220629) (lf 7896125293534955274286) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 7231763262812585050120) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 1153030368069730352) (lf 7986798663) (lf 7986798663)) (lf 3187075)) (node (node (lf 1351717) (lf 1144037462869262432) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 7969660049559096819724) (lf 1679437) (lf 1679437)) (lf 1657385143260479536) (lf 138550545711171)) (node (node (lf 8707709976289488486564) (lf 972862740790706184) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609976533143) (lf 1153011674492731412) (lf 122609976533143) (lf 122609976533143)) (lf 2072701) (lf 810742501530239006))) (node (node (node (lf 3020005381) (lf 963875884916981804) (lf 3020005381) (lf 3020005381)) (node (lf 2056371) (lf 1044931880975925296) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 8707755005684329529380) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821)) (node (node (lf 118209782145171) (lf 112163072409676) (lf 118209782145171) (lf 118209782145171)) (node (lf 13490512007) (lf 8707538817509052563464) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 891820483728162884) (lf 15638241481) (lf 15638241481)) (lf 107214598815774)) (node (node (lf 1035923583015338118) (lf 139650862661716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 8707754992490189996044) (lf 130305886822541) (lf 130305886822541)) (lf 16980549875) (lf 112163072270412)) (node (node (lf 131403519221903) (lf 747682759690207244) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973385289) (lf 8560262109091584475156) (lf 5973385289) (lf 5973385289)) (lf 115457101795695841518534718) (lf 8264925058224903012382)))) (node (node (node (node (lf 7158066364012550996100) (lf 918839887703670814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 972862741596012564) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 882787995705966614) (lf 1827027) (lf 1827027)) (lf 3187075)) (node (node (lf 1171595) (lf 9372080991117006307372) (lf 1171595) (lf 1171595)) (node (lf 12819292335) (lf 138001997496390) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 7231916401692590342182) (lf 1892547) (lf 1892547)) (lf 3359063)) (node (node (lf 1302683) (lf 1144031965176905814) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 8707655911099364409352) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590605) (lf 8560262136579375169606) (lf 139104127590605) (lf 139104127590605)) (lf 105564660326444)) (node (node (lf 860209) (lf 9371954907919625748556) (lf 860209) (lf 860209)) (node (lf 1513262256791060552) (lf 8781388847497343172622) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 135805995245751) (lf 1008916274136809507))) (node (node (node (lf 13221798021) (lf 8265105202209998159902) (lf 13221798021) (lf 13221798021)) (node (lf 135801968418983) (lf 1130512369127571492) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 1153051257046138902) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 11879424137) (lf 900825490267897902) (lf 11879424137) (lf 11879424137)) (node (lf 680003) (lf 1130531064315183192) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 8707908129171172032550) (lf 16443613413) (lf 16443613413)) (lf 3195235)) (node (node (lf 1581215) (lf 963882482657837132) (lf 1581215) (lf 1581215)) (node (lf 128107668906121) (lf 1062924286098538504) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718383) (lf 1153049062452035672) (lf 17114718383) (lf 17114718383)) (lf 918829992434565166)) (node (node (lf 90673421238059478307651620) (lf 738675560167014408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426915254343) (lf 675621313334919188) (lf 65426915254343) (lf 65426915254343)) (lf 1153056760913527000) (lf 139646433132611))) (node (node (node (lf 13356032135) (lf 1135006073687605292) (lf 13356032135) (lf 13356032135)) (node (lf 11585104751533025017898) (lf 1062940781927301158) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321431) (lf 8781442902787499622436) (lf 15101321431) (lf 15101321431)) (lf 3326245)) (node (node (lf 696341) (lf 1135002771931168814) (lf 696341) (lf 696341)) (node (lf 8412634141899923931268) (lf 7231790284410349322248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1071953475720052784) (lf 16577798375) (lf 16577798375)) (lf 3416479)) (node (node (lf 125906229502117) (lf 963880284305670216) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 6493992581253686394892) (lf 42336231399437) (lf 42336231399437)) (lf 16577896691) (lf 109964250497096)) (node (node (lf 8707709976289488437388) (lf 1062934733338279944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798002144061571222) (lf 792714903646765076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224719085) (lf 774706002963824670))) (node (node (node (lf 11610988683) (lf 7527172396562072010796) (lf 11610988683) (lf 11610988683)) (node (lf 499757) (lf 1071953478740197424) (lf 499757) (lf 499757)) (node (lf 17248821471) (lf 1044925280483409956) (lf 17248821471) (lf 17248821471)) (lf 3293509)) (node (node (lf 118209782145159) (lf 138551351476348) (lf 118209782145159) (lf 118209782145159)) (node (lf 8486466154191170060422) (lf 738665111048454152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1153030369411907652) (lf 16040960235) (lf 16040960235)) (lf 900827138461597726)) (node (node (lf 319525) (lf 1135030264285593696) (lf 319525) (lf 319525)) (node (lf 1062970472097464460) (lf 8707836057283482812428) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16980549813) (lf 13087801428)) (node (node (lf 8781505959783715651750) (lf 882790748511567884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272279) (lf 6493992586751244533782) (lf 15101272279) (lf 15101272279)) (lf 140204310388927) (lf 105565197156382))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008905283181477918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 1130531059214909452) (lf 1450033) (lf 1450033)) (node (lf 761939) (lf 8560027923010472411158) (lf 761939) (lf 761939)) (lf 9408965512754617893054)) (node (node (lf 112711552835717) (lf 8265060173910305767468) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980123837) (lf 140749300785200) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 8560262117887677497380) (lf 843877) (lf 843877)) (lf 3342663)) (node (node (lf 963870386419851398) (lf 1144024268595511368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 40136939708425) (lf 6494001586253917896712) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 140750642348100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 963857187447791646)) (node (node (lf 7046832167) (lf 1135017065582329928) (lf 7046832167) (lf 7046832167)) (node (lf 14966907023) (lf 6124994650483552600078) (lf 14966907023) (lf 14966907023)) (lf 17114783987) (lf 123158390112352))) (node (node (node (lf 4630618117) (lf 900806792530427934) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 1130533258775068692) (lf 16308920467) (lf 16308920467)) (node (lf 2056403) (lf 7969885235038023893014) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 1433743) (lf 963869287981432878) (lf 1433743) (lf 1433743)) (node (lf 17114325151) (lf 140754334302278) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 9002803832771928522790) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 156136825651220) (lf 112163072426060) (lf 156136825651220) (lf 156136825651220)) (node (lf 57730333745161) (lf 7969876220142187741192) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598572) (lf 1044953867785797712) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 94568939421740)) (node (node (lf 11745468587) (lf 1135030259721961556) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 7305793436785970806798) (lf 16309182611) (lf 16309182611)) (lf 9372058511608756486326) (lf 112163272949836))) (node (node (node (lf 4764852231) (lf 9372080983420424912926) (lf 4764852231) (lf 4764852231)) (node (lf 1107989974220161190) (lf 1062939682415673380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 7969741127546529169444) (lf 15101305037) (lf 15101305037)) (lf 3440925)) (node (node (lf 1543675923) (lf 1135012670891589678) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 1130534363923857512) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7969876242132420296752) (lf 15369543845) (lf 15369543845)) (lf 3277173)) (node (node (lf 319523) (lf 123157516910676) (lf 319523) (lf 319523)) (node (lf 1044953874296242312) (lf 8707908112678497615880) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449944145) (lf 8781713156148537688168) (lf 7449944145) (lf 7449944145)) (lf 1144021519413788718)) (node (node (lf 130304007577771) (lf 1130500272620437512) (lf 130304007577771) (lf 130304007577771)) (node (lf 103366625961301253300994070) (lf 6493992585651732906004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140753864818904) (lf 1144031966183538774))) (node (node (node (lf 109960357789828) (lf 963870387358842924) (lf 109960357789828) (lf 109960357789828)) (node (lf 2056381) (lf 1130511270421233712) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 8560172045895129923620) (lf 14967038111) (lf 14967038111)) (lf 3359023)) (node (node (lf 98966046916740) (lf 9372080992216517935150) (lf 98966046916740) (lf 98966046916740)) (node (lf 12027736550504451858498) (lf 8707529810309797806088) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 1153040263674527792) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 1026919682161262724) (lf 963882483328925772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 8560027917512914272268) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 138550679928899)) (node (node (lf 34637904994319) (lf 1130537656016338952) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287348821) (lf 8560172037099036901396) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513899808129212) (lf 810743601041883166)))) (node (node (node (node (lf 1597573) (lf 900819991636017182) (lf 1597573) (lf 1597573)) (node (lf 401453) (lf 747682759824424974) (lf 401453) (lf 401453)) (node (lf 680011) (lf 747680006884605974) (lf 680011) (lf 680011)) (lf 17249067233)) (node (node (lf 9961448981879698046982) (lf 1135001672419541036) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564735) (lf 138001863278660) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 8707908128071660404772) (lf 1892581) (lf 1892581)) (lf 3178833)) (node (node (lf 188425) (lf 1144026467618766924) (lf 188425) (lf 188425)) (node (lf 57730333745223) (lf 8560036922513145774088) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389501005) (lf 1153049061109858372) (lf 8389501005) (lf 8389501005)) (lf 1134993975838007326)) (node (node (lf 401445) (lf 9371954905720602493000) (lf 401445) (lf 401445)) (node (lf 130855441318030) (lf 6125057700878335901710) (lf 130855441318030) (lf 130855441318030)) (lf 17114783959) (lf 139650862661699))) (node (node (node (lf 11074084997) (lf 8265060166213724373022) (lf 11074084997) (lf 11074084997)) (node (lf 846776247694688404) (lf 1130522263792844822) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956932425629850) (lf 1044917583902015510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 9597722761) (lf 105565331505198) (lf 9597722761) (lf 9597722761)) (node (lf 17248559295) (lf 138004279394384) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 7969876236634862157862) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 1288081172555022350) (lf 138551351492732) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 110514274869385) (lf 1153029265873731592) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413527748780) (lf 1062977062656868432) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 1008913530458210348)) (node (node (lf 15772016811) (lf 9371954913417183887446) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 1153029266276384782) (lf 48933972254741) (lf 48933972254741)) (lf 17249001705) (lf 1135019267223158860))) (node (node (node (lf 11208302727) (lf 8264925065921484406828) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 140754334023716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1153012775078117412) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 12013723795) (lf 8265042160611307880494) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 630578719991365640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 891809488611885104) (lf 7986864231) (lf 7986864231)) (lf 3252619)) (node (node (lf 1368227) (lf 1135024766056366166) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 6051171644292049518604) (lf 13758980235) (lf 13758980235)) (lf 7315726385) (lf 117659824472131)) (node (node (lf 130304812916909) (lf 1130512367248523272) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311441649815) (lf 7969732111551181389844) (lf 119311441649815) (lf 119311441649815)) (lf 2089211) (lf 1144052852273938499))) (node (node (node (lf 11476770955) (lf 900825490133680172) (lf 11476770955) (lf 11476770955)) (node (lf 2056383) (lf 138000521101360) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 891802891542118436) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 5838725143) (lf 123157517598816) (lf 5838725143) (lf 5838725143)) (node (lf 12027736550504384708614) (lf 7231799291609604079624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 8781713125362212110384) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 127005875364007) (lf 117660629778516) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 7969786150348663422988) (lf 112713566560397) (lf 112713566560397)) (lf 1675407238955417684) (lf 109964048269379)) (node (node (lf 97318524477583) (lf 698139315498287116) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401673) (lf 972858889278717972) (lf 5973401673) (lf 5973401673)) (lf 14093884496544902529086) (lf 7527055295275178770462)))) (node (node (node (node (lf 1597579) (lf 1135007172259708958) (lf 1597579) (lf 1597579)) (node (lf 12953460909) (lf 1071941932995690510) (lf 12953460909) (lf 12953460909)) (node (lf 1810635) (lf 8781442895090918227990) (lf 1810635) (lf 1810635)) (lf 17248821441)) (node (node (lf 1215997190170861574) (lf 9371909854331165917228) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953575607) (lf 1130533261996294212) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1153049058962374692) (lf 1876131) (lf 1876131)) (lf 3391829)) (node (node (lf 729109) (lf 139650057355348) (lf 729109) (lf 729109)) (node (lf 57729796874309) (lf 792708306576998408) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 1044943972181082182) (lf 139104127639757) (lf 139104127639757)) (lf 783720896249823267)) (node (node (lf 860197) (lf 9298122895628379537484) (lf 860197) (lf 860197)) (node (lf 5436448841) (lf 738668409583337486) (lf 5436448841) (lf 5436448841)) (lf 16577650871) (lf 109964249694280))) (node (node (node (lf 13221601413) (lf 1008893184392724510) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 792723704772952100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 8707836062781040951318) (lf 8389402717) (lf 8389402717)) (lf 3195149)) (node (node (lf 11879440521) (lf 1008906383766847534) (lf 11879440521) (lf 11879440521)) (node (lf 565315) (lf 17181139024) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1062940778772955174) (lf 16443580645) (lf 16443580645)) (lf 3490145)) (node (node (lf 12819095703) (lf 1008916279908368456) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906181) (lf 1153030365385375752) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 140753326932048) (lf 16040943791) (lf 16040943791)) (lf 105564794544174)) (node (node (lf 59926672416805) (lf 698136016694919176) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 8560262105793049591822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248985305) (lf 117660831105108))) (node (node (node (lf 13355835527) (lf 98967589912620) (lf 13355835527) (lf 13355835527)) (node (lf 516147) (lf 137999850012710) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 7969786163542802956324) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 172051) (lf 8265060175009817395246) (lf 172051) (lf 172051)) (node (lf 125907840311429) (lf 7969633025762309292040) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 972874282441506864) (lf 7986798631) (lf 7986798631)) (lf 3219847)) (node (node (lf 3020201989) (lf 1144052856032051324) (lf 3020201989) (lf 3020201989)) (node (lf 44535388921925) (lf 6051207673089068548108) (lf 44535388921925) (lf 44535388921925)) (lf 1657385143260282928) (lf 139650057355331)) (node (node (lf 8707655931444491223180) (lf 1130522262853320712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804116066455) (lf 7231871355800711905300) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675216444) (lf 819749700784979998))) (node (node (node (lf 5167489029) (lf 1008911881190768684) (lf 5167489029) (lf 5167489029)) (node (lf 1400987) (lf 1130531061630828592) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 9002902910864219226148) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)) (node (node (lf 100615985488007) (lf 12886376532) (lf 100615985488007) (lf 100615985488007)) (node (lf 127008023060679) (lf 1153003977105915912) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 7969885260326791331908) (lf 128108541542600) (lf 128108541542600)) (lf 105564056305694)) (node (node (lf 1035927981061849222) (lf 1008923977160851542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464516) (lf 972854491232206860) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16443662517) (lf 112163071557699)) (node (node (lf 131403384971431) (lf 1130494775330652172) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288969) (lf 8707836061681529323540) (lf 6510288969) (lf 6510288969)) (lf 141304358953199) (lf 9297942726354516951070)))) (node (node (node (node (lf 1089541) (lf 105563720155166) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 972858891627593748) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 7969876227838769135638) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 11745222791) (lf 100067639148590) (lf 11745222791) (lf 11745222791)) (node (lf 12819292319) (lf 1130531063107223622) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 7305703377987562766374) (lf 1892515) (lf 1892515)) (lf 3408215)) (node (node (lf 1269907) (lf 1135030263480287328) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 9002803816279254106120) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 8707836089169320017990) (lf 139104127590573) (lf 139104127590573)) (lf 105564659540012)) (node (node (lf 7046832137) (lf 9372081008709192351820) (lf 7046832137) (lf 7046832137)) (node (lf 1728595) (lf 1153011674090078222) (lf 1728595) (lf 1728595)) (lf 140204310323415) (lf 1008916280780783688))) (node (node (node (lf 1105927) (lf 9298122870339612098590) (lf 1105927) (lf 1105927)) (node (lf 105015642742935) (lf 1130522264732368932) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 6494001601647080685604) (lf 761941) (lf 761941)) (lf 3244303)) (node (node (lf 1450125) (lf 918839888777412654) (lf 1450125) (lf 1450125)) (node (lf 1614019) (lf 1130533263338471512) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1153049059096592422) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 1843359) (lf 1008918478931624012) (lf 1843359) (lf 1843359)) (node (lf 1044953874296258756) (lf 140746615816200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1144045712696983726) (lf 8781713147352444665944) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 918841538044854318)) (node (node (lf 90673421184014633310388236) (lf 1130493675550572552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48934106488855) (lf 7969669061156398088212) (lf 48934106488855) (lf 48934106488855)) (lf 140753999134952) (lf 139651063988308))) (node (node (node (lf 1122313) (lf 1144013272942362668) (lf 1122313) (lf 1122313)) (node (lf 1564861) (lf 1130533259983028262) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1153018272636338212) (lf 1843423) (lf 1843423)) (lf 3227943)) (node (node (lf 5704425477) (lf 1144009971320127534) (lf 5704425477) (lf 5704425477)) (node (lf 1026930679425286276) (lf 7305577260705321746440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 1098975073886928944) (lf 15638257863) (lf 15638257863)) (lf 3473789)) (node (node (lf 125906229436549) (lf 1008916280579457096) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 7231862344203410636812) (lf 59928551710733) (lf 59928551710733)) (lf 16443662547) (lf 12214501443)) (node (node (lf 1433647) (lf 1130533257969762312) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 7969786154746709934100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224653501) (lf 7895981169550786134046))) (node (node (node (lf 13758472331) (lf 900814489111822380) (lf 13758472331) (lf 13758472331)) (node (lf 8389107757) (lf 1130534360165761072) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 1062939679261327396) (lf 15101305049) (lf 15101305049)) (lf 3162439)) (node (node (lf 819742003734659206) (lf 139650863104126) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1646665) (lf 7969732104954111623176) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 972885277557784644) (lf 15906726091) (lf 15906726091)) (lf 918821190502998046)) (node (node (lf 2617548809) (lf 1144037463540351072) (lf 2617548809) (lf 2617548809)) (node (lf 8707854107422429315212) (lf 6051198666989325418510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829) (lf 117660630409302)) (node (node (lf 8781442908838841073806) (lf 1130511268005314572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384969) (lf 7231862349700968775702) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106334) (lf 900818892124389406))))) (node (node (node (node (node (lf 1106053) (lf 1135006072748081182) (lf 1106053) (lf 1106053)) (node (lf 3288719405) (lf 1062934733606715404) (lf 3288719405) (lf 3288719405)) (node (lf 761931) (lf 1153011674626949142) (lf 761931) (lf 761931)) (lf 17249067261)) (node (node (lf 918828891447050372) (lf 9371864818334892130348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685058221) (lf 140754334122032) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 8707836070477622345764) (lf 942181) (lf 942181)) (lf 3408201)) (node (node (lf 1543675913) (lf 112162266316876) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852103) (lf 7231871349203642138632) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 8560262135479863541828) (lf 1941613) (lf 1941613)) (lf 963877533244899358)) (node (node (lf 319497) (lf 1144024264971288648) (lf 319497) (lf 319497)) (node (lf 16040648847) (lf 6493929531958414721038) (lf 16040648847) (lf 16040648847)) (lf 16577880279) (lf 138551351337084))) (node (node (node (lf 4630814725) (lf 8265042151815214858270) (lf 4630814725) (lf 4630814725)) (node (lf 99517816152213) (lf 792718756635082774) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 8560181045397803286550) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 11745222795) (lf 1008905284255219758) (lf 11745222795) (lf 11745222795)) (node (lf 9371810785588483047582) (lf 118757658394704) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8929278100447367282850) (lf 9076590809066900946982) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440987)) (node (node (lf 156136825651212) (lf 12886392916) (lf 156136825651212) (lf 156136825651212)) (node (lf 99135164195684672269221896) (lf 8560172030501967134728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1067481769849749676) (lf 1062968266563715152) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1008900880973791267)) (node (node (lf 11611234443) (lf 1144037459110920276) (lf 11611234443) (lf 11611234443)) (node (lf 1089988771729391762) (lf 882783597659455502) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249001717) (lf 963882483530252364))) (node (node (node (lf 4765048839) (lf 819750801236148268) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974220161174) (lf 1130533259848810532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 8560036937906308562980) (lf 16980386013) (lf 16980386013)) (lf 3473693)) (node (node (lf 10134659219) (lf 1144019870146347054) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 1130534364192292972) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 8560172052492199690288) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309941)) (node (node (lf 352291) (lf 138550679928916) (lf 352291) (lf 352291)) (node (lf 12175328511995280900106) (lf 1153049057083326472) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944113) (lf 1153051262549065832) (lf 7449944113) (lf 7449944113)) (lf 12215287971)) (node (node (lf 103915728511141) (lf 882790748243132424) (lf 103915728511141) (lf 103915728511141)) (node (lf 103367511432038939215151126) (lf 7231862348601457147924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024123) (lf 1135030259721961539))) (node (node (node (lf 1006739467) (lf 1008906383632629804) (lf 1006739467) (lf 1006739467)) (node (lf 1564851) (lf 891809493645049904) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 8707745998485074772004) (lf 2089183) (lf 2089183)) (lf 3457327)) (node (node (lf 12080816260) (lf 12886393012) (lf 12080816260) (lf 12080816260)) (node (lf 12027664485213765386246) (lf 1153002877594271752) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 8707908134668730171440) (lf 16577781959) (lf 16577781959)) (lf 3408255)) (node (node (lf 1368103) (lf 1008918479602712652) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 9076536751577721241612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727329415253) (lf 139650191573059)) (node (node (lf 61026184060943) (lf 1130538755527983112) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603593) (lf 1153029266679037972) (lf 48934106603593) (lf 48934106603593)) (lf 9335178535360133824700) (lf 819750800296624158)))) (node (node (node (node (lf 1204359) (lf 918834390145531934) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 1130531059349127182) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844770111562) (lf 8781397859094644441110) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 17249067201)) (node (node (lf 1215988393071165446) (lf 1144008871808499756) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4228243487) (lf 1044942876092203076) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 8781695104366632828964) (lf 1925349) (lf 1925349)) (lf 3211601)) (node (node (lf 729111) (lf 117659824472148) (lf 729111) (lf 729111)) (node (lf 48933166964745) (lf 8707610875103090622472) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389500973) (lf 1153051260133146692) (lf 8389500973) (lf 8389500973)) (lf 1135014319085289502)) (node (node (lf 3288637449) (lf 963882476215369804) (lf 3288637449) (lf 3288637449)) (node (lf 130856783528078) (lf 6493992582353198022670) (lf 130856783528078) (lf 130856783528078)) (lf 17114783927) (lf 139651064529022))) (node (node (node (lf 13221568645) (lf 9298077834343338311710) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319574692) (lf 1062934734277804054) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 1062931982679932950) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 1171597) (lf 918834391219273774) (lf 1171597) (lf 1171597)) (node (lf 17248559293) (lf 129752774836304) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 1153029267886997542) (lf 7852564549) (lf 7852564549)) (lf 3375457)) (node (node (lf 1288081174635470870) (lf 139650863120510) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 128107668906183) (lf 891787498379329544) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 1071984262045827152) (lf 1957999) (lf 1957999)) (lf 1135001675037114412)) (node (node (lf 8633859947400709554314) (lf 9372081014206750490710) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 891790796914212878) (lf 64327403610133) (lf 64327403610133)) (lf 17249001689) (lf 1135019269370642508))) (node (node (node (lf 13355786375) (lf 9371729710346070769708) (lf 13355786375) (lf 13355786375)) (node (lf 516157) (lf 792724804284579878) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 7231916400593078714404) (lf 6510338135) (lf 6510338135)) (lf 3408159)) (node (node (lf 14161207443) (lf 9298059828740921819182) (lf 14161207443) (lf 14161207443)) (node (lf 97926681115943859833552900) (lf 7969624018563054534664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 7969885249331675054128) (lf 7449927751) (lf 7449927751)) (lf 3277175)) (node (node (lf 1400995) (lf 1144031965311123542) (lf 1400995) (lf 1400995)) (node (lf 1925323) (lf 6051198665889813790732) (lf 1925323) (lf 1925323)) (lf 7315529777) (lf 123157382692899)) (node (node (lf 130303739076749) (lf 85221278613512) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 8560027921910960783380) (lf 135804250415255) (lf 135804250415255)) (lf 2056435) (lf 1144052856904466556))) (node (node (node (lf 7453250302387237781643) (lf 918839888643194924) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466539) (lf 972874286937866288) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 7969885242734605287460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 100615985488019) (lf 139650192015486) (lf 100615985488019) (lf 100615985488019)) (node (lf 14430052551) (lf 675614716265152520) (lf 14430052551) (lf 14430052551)) (node (lf 860233) (lf 1153051258790969392) (lf 860233) (lf 860233)) (lf 878296495940796446)) (node (node (lf 819750800901554310) (lf 123158187999316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306960629957) (lf 7969876222341210996748) (lf 130306960629957) (lf 130306960629957)) (lf 1675403390463279188) (lf 109964250579016)) (node (node (lf 131403519221927) (lf 738675560435449868) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287332425) (lf 1044916484390387732) (lf 53332287332425) (lf 53332287332425)) (lf 14093884496544902398014) (lf 783713202218582046)))) (node (node (node (node (lf 1335443) (lf 1144014371514466334) (lf 1335443) (lf 1335443)) (node (lf 105564995961004) (lf 1130534357884059662) (lf 105564995961004) (lf 105564995961004)) (node (lf 2056413) (lf 1153018271696814102) (lf 2056413) (lf 2056413)) (lf 1157564759124213952)) (node (node (lf 10671480971) (lf 9298167914032467279916) (lf 10671480971) (lf 10671480971)) (node (lf 12953575599) (lf 1130534361507938372) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1153051257985663012) (lf 1925351) (lf 1925351)) (lf 3424597)) (node (node (lf 729097) (lf 1008923976355545174) (lf 729097) (lf 729097)) (node (lf 44535120437257) (lf 7969786148149640167432) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1062958370958999622) (lf 139104127639725) (lf 139104127639725)) (lf 783720904101576748)) (node (node (lf 7046733833) (lf 9371909871923351961676) (lf 7046733833) (lf 7046733833)) (node (lf 6510223437) (lf 7969732108252646506510) (lf 6510223437) (lf 6510223437)) (lf 140204310421719) (lf 963880277192015907))) (node (node (node (lf 11074183301) (lf 1134993975838146590) (lf 11074183301) (lf 11074183301)) (node (lf 1098981675319459988) (lf 1130500274499485732) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794717) (lf 1153040261929697302) (lf 794717) (lf 794717)) (lf 3244301)) (node (node (lf 1450127) (lf 1135007173333450798) (lf 1450127) (lf 1450127)) (node (lf 581699) (lf 17181925456) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8560262118987189125158) (lf 15638241477) (lf 15638241477)) (lf 3514795)) (node (node (lf 14966579351) (lf 1144024268729729096) (lf 14966579351) (lf 14966579351)) (node (lf 119310502109321) (lf 972852292208951304) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 140753863868496) (lf 17114718439) (lf 17114718439)) (lf 900815587817930787)) (node (node (lf 59926672416781) (lf 698139315229851656) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726246480931749908) (lf 8707836058382994440206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443580633) (lf 123151745450051))) (node (node (node (lf 11208417415) (lf 963869287847215148) (lf 11208417415) (lf 11208417415)) (node (lf 1007679) (lf 1044926383417786406) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 8560081973902582349860) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 5704425491) (lf 9371864819434403758126) (lf 5704425491) (lf 5704425491)) (node (lf 1026932878649893058) (lf 5534689829625983565832) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 1044931877553176624) (lf 6912794663) (lf 6912794663)) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 918844288031883336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (lf 1990771) (lf 139651064430718)) (node (node (lf 8707709976289488486540) (lf 1044920334828765192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9076798002144061571270) (lf 747678907372978196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050138345532) (lf 864785697058684958))) (node (node (node (lf 5167751181) (lf 1135012670757371948) (lf 5167751181) (lf 5167751181)) (node (lf 2056363) (lf 1062946279485440048) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 1153030367264423972) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227973)) (node (node (lf 118208171532423) (lf 117660630548566) (lf 118208171532423) (lf 118208171532423)) (node (lf 15503909063) (lf 6125057697579801018376) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 8560181070686570725444) (lf 1925227) (lf 1925227)) (lf 105563720015902)) (node (node (lf 8486322024707295297670) (lf 1135024766727454806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 1062926485121794060) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104664576181) (lf 12886237268)) (node (node (lf 131403384938639) (lf 792718755963994124) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691792317210438565960) (lf 1153040261795479572) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 141304358887615) (lf 9371729702649489375262)))) (node (node (node (node (lf 4630585349) (lf 963875883977457694) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 1130522263658627092) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 8707745990788493377558) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 1171591) (lf 105565197287470) (lf 1171591) (lf 1171591)) (node (lf 17114325175) (lf 1130533262130511942) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 7969786164642314584102) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 1269899) (lf 1144037462735044704) (lf 1269899) (lf 1269899)) (node (lf 57730333810761) (lf 1153018270757289992) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497500845) (lf 1153040265150922822) (lf 130307497500845) (lf 130307497500845)) (lf 900827139401121836)) (node (node (lf 860169) (lf 1008923970718318676) (lf 860169) (lf 860169)) (node (lf 5839167571) (lf 7231916388498450808846) (lf 5839167571) (lf 5839167571)) (lf 140204310323383) (lf 1135017070347386952))) (node (node (node (lf 1006706695) (lf 9371909846634584522782) (lf 1006706695) (lf 1006706695)) (node (lf 135802505322663) (lf 1044925283906158628) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369933) (lf 7231871364596804927524) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 1450121) (lf 105564793897006) (lf 1450121) (lf 1450121)) (node (lf 1630403) (lf 1071975468972752984) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1153051258119880742) (lf 15906676901) (lf 15906676901)) (lf 3457393)) (node (node (lf 1843393) (lf 1135019268498227276) (lf 1843393) (lf 1843393)) (node (lf 972888033719779464) (lf 8560262102494514708488) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976937) (lf 1153051261475323992) (lf 7449976937) (lf 7449976937)) (lf 963877534318641198)) (node (node (lf 90673421238059478307651596) (lf 747682759421771784) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426781003847) (lf 8707538824106122330132) (lf 65426781003847) (lf 65426781003847)) (lf 140753999134936) (lf 1008923977362178134))) (node (node (node (lf 598025) (lf 105565331488812) (lf 598025) (lf 598025)) (node (lf 1548467) (lf 1071947981182058534) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 7305793448880598712356) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 98966046916740) (lf 8265105211006091182126) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878448541828) (lf 666607517010395144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 140749300170800) (lf 15638257831) (lf 15638257831)) (lf 3506557)) (node (node (lf 810742502000967812) (lf 1135017070146060360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162629) (lf 7305649320498383061004) (lf 59928820162629) (lf 59928820162629)) (lf 16577880275) (lf 117660831891542)) (node (node (lf 26941189349391) (lf 1071941932593037320) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061472918) (lf 7305793440084505690132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513900345131228) (lf 8264916051025648255006))) (node (node (node (lf 11610988677) (lf 8265042159511796252716) (lf 11610988677) (lf 11610988677)) (node (lf 1024061) (lf 1098975076504469552) (lf 1024061) (lf 1024061)) (node (lf 17248821469) (lf 1098968476817162276) (lf 17248821469) (lf 17248821469)) (lf 3211591)) (node (node (lf 963857191810515078) (lf 109963243061320) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120453701) (lf 8560027915313891016712) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1044942872669454404) (lf 15906726059) (lf 15906726059)) (lf 918841536971112478)) (node (node (lf 7046750245) (lf 1144052856703139964) (lf 7046750245) (lf 7046750245)) (node (lf 1062970472097415308) (lf 7231790287708884205582) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 139104664461493) (lf 117660629778499)) (node (node (lf 8781505959783715651726) (lf 85221547048972) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101272265) (lf 7305649325995941199894) (lf 15101272265) (lf 15101272265)) (lf 9445881521099734106302) (lf 918833290633904158))))) (node (node (node (node (node (lf 1204357) (lf 1144013272002838558) (lf 1204357) (lf 1204357)) (node (lf 3288719405) (lf 1130533258238197772) (lf 3288719405) (lf 3288719405)) (node (lf 778323) (lf 6494001593950499291158) (lf 778323) (lf 778323)) (lf 141304359002337)) (node (node (lf 1171471) (lf 963864884029325356) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 1130512371275055172) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 9076770951952484466724) (lf 843811) (lf 843811)) (lf 3195211)) (node (node (lf 188437) (lf 1008918478797406284) (lf 188437) (lf 188437)) (node (lf 57729796874311) (lf 747672310303211528) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501035) (lf 8707836088069808390212) (lf 8389501035) (lf 8389501035)) (lf 1008893184392585246)) (node (node (lf 860199) (lf 8265105225299742343240) (lf 860199) (lf 860199)) (node (lf 130856783528134) (lf 7969669057857863204878) (lf 130856783528134) (lf 130856783528134)) (lf 16577880247) (lf 138551351017539))) (node (node (node (lf 9463472261) (lf 918821191039942686) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460757) (lf 972862741730230294) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056395) (lf 1153030366324899862) (lf 2056395) (lf 2056395)) (lf 3416479)) (node (node (lf 11745222791) (lf 1135006073821823022) (lf 11745222791) (lf 11745222791)) (node (lf 12953575601) (lf 138003205521488) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 1153018272770555942) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 1302559) (lf 117660630564950) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 8707745983091911983112) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135037413930401964) (lf 1071975465952673872) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1008900885470511148)) (node (node (lf 15772000427) (lf 1144052852273938516) (lf 15772000427) (lf 15772000427)) (node (lf 64327135158293) (lf 7969876223440722624526) (lf 64327135158293) (lf 64327135158293)) (lf 16577896681) (lf 1008918477656555596))) (node (node (node (lf 9597689991) (lf 864786797509853228) (lf 9597689991) (lf 9597689991)) (node (lf 1107986125593821334) (lf 1071946881670430756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 8707610890496253411364) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 12013707411) (lf 7527172397661583638574) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 1130537662727225452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8707746005082144538672) (lf 1892455) (lf 1892455)) (lf 3342709)) (node (node (lf 417827) (lf 139650191573076) (lf 417827) (lf 417827)) (node (lf 1679563) (lf 1153051256106614792) (lf 1679563) (lf 1679563)) (node (lf 7449747505) (lf 1153052362060709992) (lf 7449747505) (lf 7449747505)) (lf 12886376611)) (node (node (lf 97318390243469) (lf 1130511267736879112) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 7305649324896429572116) (lf 119311441748119) (lf 119311441748119)) (lf 1040507) (lf 1135030264486920288))) (node (node (node (lf 5033271307) (lf 1135007173199233068) (lf 5033271307) (lf 5033271307)) (node (lf 1564843) (lf 1130512369932877872) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 9076680879959936892964) (lf 1826975) (lf 1826975)) (lf 3359035)) (node (node (lf 1237015) (lf 112162401321036) (lf 1237015) (lf 1237015)) (node (lf 12027736542807803314182) (lf 6051207670890045292552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 8781695110963702595632) (lf 16577781927) (lf 16577781927)) (lf 3473791)) (node (node (lf 10847144907794593103878) (lf 1135019269169315916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114947084) (lf 7305703363693911605260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13724936101522781798484) (lf 139651064447102)) (node (node (lf 61026049777679) (lf 140747891343368) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401685) (lf 891794095449096212) (lf 5973401685) (lf 5973401685)) (lf 2089087) (lf 864786796570329118)))) (node (node (node (node (lf 1335431) (lf 963870386419318814) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 1062934733740933134) (lf 11879702701) (lf 11879702701)) (node (lf 1827037) (lf 1153012774138593302) (lf 1827037) (lf 1827037)) (lf 17249050849)) (node (node (lf 1215997189164187654) (lf 8265105209906579554348) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8523341871) (lf 1130531062973005892) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 9003056033251550101540) (lf 1990885) (lf 1990885)) (lf 3244369)) (node (node (lf 172041) (lf 123157382692948) (lf 172041) (lf 172041)) (node (lf 57729259986953) (lf 1153012773199069192) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 1153052359644790852) (lf 7315497005) (lf 7315497005)) (lf 1144001175226966046)) (node (node (lf 7046832165) (lf 1135019264605585484) (lf 7046832165) (lf 7046832165)) (node (lf 130856783495310) (lf 7231862345302922264590) (lf 130856783495310) (lf 130856783495310)) (lf 16577781975) (lf 918844288233209928))) (node (node (node (lf 10000375941) (lf 9371864810638310735902) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574676) (lf 747687708499165220) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321749) (lf 140747555340310) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 11879440525) (lf 100067235758126) (lf 11879440525) (lf 11879440525)) (node (lf 17248559281) (lf 138004547862608) (lf 17248559281) (lf 17248559281)) (node (lf 7852564517) (lf 7969885243834116915238) (lf 7852564517) (lf 7852564517)) (lf 3408225)) (node (node (lf 1288081174635470862) (lf 918844287360794696) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735087) (lf 140753058463824) (lf 8523735087) (lf 8523735087)) (lf 1135014320024813612)) (node (node (lf 1417261) (lf 9372081019704308629600) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 972855590743834638) (lf 64327135043605) (lf 64327135043605)) (lf 16577798361) (lf 1144026468625399884))) (node (node (node (lf 10134610055) (lf 105565197271084) (lf 10134610055) (lf 10134610055)) (node (lf 499755) (lf 1130500274633703462) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 7305703376888051138596) (lf 8523620447) (lf 8523620447)) (lf 3440927)) (node (node (lf 7748434236364146507923) (lf 918829987132964910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 8559919828922833928200) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 8707755012281399296048) (lf 7449927719) (lf 7449927719)) (lf 3449251)) (node (node (lf 1466531) (lf 1135030263614505056) (lf 1466531) (lf 1466531)) (node (lf 1663115) (lf 7231790286609372577804) (lf 1663115) (lf 1663115)) (lf 7047094321) (lf 138550546030716)) (node (node (lf 6936768500368374268044) (lf 137997836746760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118211661586583) (lf 9076536755975767752724) (lf 118211661586583) (lf 118211661586583)) (lf 2056427) (lf 6420241643651337650206))) (node (node (node (lf 1155085) (lf 105564659679276) (lf 1155085) (lf 1155085)) (node (lf 1466523) (lf 1130522265537675312) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 8560181053094384680996) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 118208171532435) (lf 109964049154120) (lf 118208171532435) (lf 118208171532435)) (node (lf 15503794375) (lf 7969669054559328321544) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 1153052358302613552) (lf 15638257865) (lf 15638257865)) (lf 878297595452440606)) (node (node (lf 1035927981531652258) (lf 138551351017556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 1153029266142167052) (lf 121509793800333) (lf 121509793800333)) (lf 1675407238955302996) (lf 112163071557667)) (node (node (lf 131404458762415) (lf 1130493675819008012) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510288981) (lf 140747421122580) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102) (lf 7895990176750040891422)))) (node (node (node (node (lf 1597587) (lf 900825489194156062) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 792718756500865044) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 7305793441184017317910) (lf 1810587) (lf 1810587)) (lf 3162371)) (node (node (lf 11745222795) (lf 9371954890327439704108) (lf 11745222795) (lf 11745222795)) (node (lf 17114341567) (lf 140750642700356) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1153052357497307172) (lf 1990887) (lf 1990887)) (lf 3539285)) (node (node (lf 1261056275651919880) (lf 1135024765922148438) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57730333745221) (lf 8560081958509419560968) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307900154029) (lf 140750776565830) (lf 130307900154029) (lf 130307900154029)) (lf 98967590559788)) (node (node (lf 401417) (lf 9298167931624653324364) (lf 401417) (lf 401417)) (node (lf 6510223433) (lf 8560027918612425900046) (lf 6510223433) (lf 6510223433)) (lf 140204310421687) (lf 963880284506996808))) (node (node (node (lf 13221666949) (lf 1144001175227105310) (lf 13221666949) (lf 13221666949)) (node (lf 100617327796375) (lf 891802896575283236) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 1153049058022850582) (lf 6241820749) (lf 6241820749)) (lf 3162383)) (node (node (lf 1155209) (lf 1144014372588208174) (lf 1155209) (lf 1155209)) (node (lf 614467) (lf 1044953871208480856) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1153040263003439142) (lf 15638241445) (lf 15638241445)) (lf 3162467)) (node (node (lf 8191210140077751713934) (lf 112162400534604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 1044909887320621064) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 8707908156658962727000) (lf 16040911023) (lf 16040911023)) (lf 900827139535339566)) (node (node (lf 59926403915789) (lf 698140414741495816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 1153040261392826382) (lf 1761367) (lf 1761367)) (lf 17248887001) (lf 123158389325908))) (node (node (node (lf 13355901063) (lf 1008905284121002028) (lf 13355901063) (lf 13355901063)) (node (lf 417835) (lf 1130531060959739942) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 8707655926492527198244) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 172037) (lf 963865983540953134) (lf 172037) (lf 172037)) (node (lf 918844288368394372) (lf 6493920521460625080328) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 1062946276331094064) (lf 16040927463) (lf 16040927463)) (lf 3391869)) (node (node (lf 99517413499013) (lf 109964048367688) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710789) (lf 6125057699778824273932) (lf 59928551710789) (lf 59928551710789)) (lf 7986913395) (lf 12886392995)) (node (node (lf 8707709974640019669132) (lf 1130531058946473992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191327264458147414166) (lf 7231916391796985692180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852565098911132447113276) (lf 7527046288075924013086))) (node (node (node (lf 9887797121270128132100) (lf 1144019870012129324) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9224227824150015983770) (lf 1130533260654116912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321433) (lf 972867685371740196) (lf 15101321433) (lf 15101321433)) (lf 3260741)) (node (node (lf 118209782210711) (lf 123158188687456) (lf 118209782210711) (lf 118209782210711)) (node (lf 14430036103) (lf 6493992579054663139336) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 8707755023276515573828) (lf 7315742795) (lf 7315742795)) (lf 107215269904414)) (node (node (lf 3288653861) (lf 1144031965982212182) (lf 3288653861) (lf 3288653861)) (node (lf 1062962225558880396) (lf 8560262104693537964044) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980549861) (lf 12885590083)) (node (node (lf 7010555477762724118670) (lf 1130500272888872972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709622509769) (lf 6125057705276382412822) (lf 123709622509769) (lf 123709622509769)) (lf 141304358756543) (lf 100067639017502)))) (node (node (node (node (lf 1409392645) (lf 1008911880251244574) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1044920335634071572) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 1153029266813255702) (lf 1826971) (lf 1826971)) (lf 3227907)) (node (node (lf 11745353871) (lf 918833291707645998) (lf 11745353871) (lf 11745353871)) (node (lf 12819226783) (lf 1130534361642156102) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 8560081975002093977638) (lf 1925315) (lf 1925315)) (lf 3211609)) (node (node (lf 4093812749) (lf 1144052855897833596) (lf 4093812749) (lf 4093812749)) (node (lf 48933703852041) (lf 7305793433487435923464) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127393965) (lf 1153049061244076102) (lf 139104127393965) (lf 139104127393965)) (lf 918828892922937388)) (node (node (lf 1400875) (lf 1135024762163740756) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 792711605111881742) (lf 16309215443) (lf 16309215443)) (lf 140204310192311) (lf 1144024269602144328))) (node (node (node (lf 1543626759) (lf 9298167906335885885470) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 1044925281758674980) (lf 135801968320663) (lf 135801968320663)) (node (lf 761933) (lf 7305658340891777351716) (lf 761933) (lf 761933)) (lf 3375389)) (node (node (lf 96766553849992) (lf 963875885051199534) (lf 96766553849992) (lf 96766553849992)) (node (lf 1663171) (lf 140751984877656) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 7305793455477668479024) (lf 16443547845) (lf 16443547845)) (lf 3482023)) (node (node (lf 15033958558) (lf 1144026467752984652) (lf 15033958558) (lf 15033958558)) (node (lf 1044945627757707400) (lf 8707836055084459556872) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976913) (lf 1153052360986968152) (lf 7449976913) (lf 7449976913)) (lf 1135014320159031342)) (node (node (lf 90673421238059478307602444) (lf 1130494775062216712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65427317907527) (lf 1153003977911222292) (lf 65427317907527) (lf 65427317907527)) (lf 135256306680024) (lf 1135024762163740739))) (node (node (node (lf 13490004103) (lf 918834391085056044) (lf 13490004103) (lf 13490004103)) (node (lf 1548459) (lf 1130534359494672422) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 882795692287361060) (lf 1827031) (lf 1827031)) (lf 3375405)) (node (node (lf 10000416900) (lf 9298167915131978907694) (lf 10000416900) (lf 10000416900)) (node (lf 1630279) (lf 7969660047360073564168) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 8560262124484747264048) (lf 16577847527) (lf 16577847527)) (lf 3539325)) (node (node (lf 1026919682631049378) (lf 1144024269400817736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 738667310071709708) (lf 44535388872717) (lf 44535388872717)) (lf 16309182643) (lf 123157516910627)) (node (node (lf 26941189316623) (lf 1130534357481406472) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 882786896194338836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131196) (lf 9297933719155262193694))) (node (node (node (lf 13758472325) (lf 9298059827641410191404) (lf 13758472325) (lf 13758472325)) (node (lf 12953559221) (lf 1130537658700693552) (lf 12953559221) (lf 12953559221)) (node (lf 17248821465) (lf 1107975676206120996) (lf 17248821465) (lf 17248821465)) (lf 3227975)) (node (node (lf 963870386419851410) (lf 1008916279774150728) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 48933166964805) (lf 8707601867903835865096) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 1062957271447371844) (lf 16040943819) (lf 16040943819)) (lf 86867056287774)) (node (node (lf 401447) (lf 918844280784126024) (lf 401447) (lf 401447)) (node (lf 16040681671) (lf 666610815545278478) (lf 16040681671) (lf 16040681671)) (lf 2023543) (lf 123158187999267)) (node (node (lf 8781505959783715618958) (lf 972862741059141644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159866687688) (lf 738672807629848598) (lf 123159866687688) (lf 123159866687688)) (lf 9445881521099733975230) (lf 98966650388510))))))
set_option maxRecDepth 524288 in
private def p23226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3672244c4431c410e3e02b8ddc87070e0c2154173857a015c1e982f8807731e401d84db057a05cc17d838f1882050c340804d05f20edc6f78c771792129c25a84b30962317c63e8c7b05660ea40bf8c511bea31fc2ab8b5f09a6160436486d30d7219cc3608489059a14242b34b5f804602e45af4bc9807631e426d81730d9b0bec279468180760af40b982fb18f22be43408005190231dc18c8e028d032be463c8dfd00750e3e01d817305f637bc63b838f1792016470f43c1889e36821c7caf918f200ec02c8dfc8077389457c803b1c4e31da01dc38f1c4a2be40258c4100922ffc63584d500760ad463c85af0b6a31fc63e83c10aae160434086cc9c4f0e3c024810d17fd38961c78005002231ac0b982fb18f20c0c701ce0318bd0e3e6358def02e631dc17f8c5f05f60c341c78af89beb37d463c4e21868e10aa1c7c02d00c50e2e1c5841b071d37be6408c788d77049c07e46818d761a0417546378da218da098c13101f9199e371866704b105ce6f781729c2302ec0eb4e0588b612026f7cdef009638426f7caf91bde01540c28c409ae712c47024b9389060b9a0b9cd7315f231e40b98331172637747134d77829635da5c9c3311c410b2e2c9824682e735cc57c8c7918d6389416584ef067231dc708814b02e605c411f81db18fe02dc5af80b11726010c70dc0651c350b2e63582cb1c4f31dc03180291793044c5e442cb856a16bc2da8c7f18fa155c031801b005a00a462f8bc9095a0ebc16586210ad938965ff8e210672043463b4e23817a3142710cbff020e2f2470fc02900c538762c983da85b70aec16d4e1b9c2e37da70cc2e71c2f023c70ac63b0cfd384e210841b07a9384662080bd02fe3142703c6730da601147034e0f868e0e326eec4db057a0cb46ee4e0d83d6364a6cac2bd09b20cb46ca4e0b899a0b9a11ec583094908e611c823d04ed35ce6b98c789c130ca42794679829605ca00ec01d0752379c2b386218c4219e26b9cd73190316dc6404e078cfa17d26fdc4b51bf5381627c85249bf70aec6fd4e03896a0b6a6fecdfd1ae53806320864c9bff06ac13b4dfd89b60af419682f9079637ba6fdc03706660b6a6fcc02f1b6137de15a84d107720ba26fac5ab190137ce0f68d928d6f001400886b69be335e433e4def82162ffa6f6c005001a037a6f5c41b06e519ee33d86709bd3127429d4de7856612b41d482ca9ae7045463b42e5856a0b921eec2bd065635ca1edc3db08320f726f2c2bb0d6d09260248062848f091c13282489bc700ac6f0c04d00c518ee365863a9bbf128c24b8ddd87960be26edc007000a03ea11ac00501f908c611a825d0461376622f82ed07a935de02c8d769b070a846c14dd791f209ec4274103882a103c14e85fe81ff040c00680fe9b2f16346cb4dd5829200c40ae452b868e0e22293c52b091a149a6e9c6db0cc31afc3304dd189f214ea6e7c2990481373606280fc9b97122c246853a9a4f349c691853d1a49372625d8d6c8cf71b4433d82e69b8f03140714cd999ae336429e8cd49b570a546d546eb8576110c16e466b8dd60964337866a9b8b0aec26182dc9b8705340d280188be717cc29d4dc1801e12922fac4d505cf0ad417341ef83de17d429d46c38d761b0a6dfc21904ed36f601b80de9b77052c27184a4878f03341e383a49b73116c1c4468b9b6e1a2a367c1a303ed1a5636786949ae700b416d46d7828235cc0aa46278dae189c357846e85930acc16442e3856a0b8a6dbc6d10cf536d620b842906e9156e2e6855a9b670acc25483130591156e2ad842a9b63031406f4daf88d20a8c3004dad8b9611842cf85fe8a2309ec28885d49b57068c10681fc9b530a5c3004da7878a18a43274da588de0eb409145e3888e178a2acc34d0b9e1194298860104ce140a072c5c90bc2178c2ac84b909490386070800701c9187601b82d68c37000c30e861a9b47172c2c185ff083215826d0c4710bde367e37086ac8c7b1b3c31e4d9d8542180a6cdc4b505a9366625b84f29b2f0a742fe4d9587920be26c9c14b09ba05c2110c22104ed364610c82428c07172c3014a158576052401c80188d8b12ec1b682d48c4318843624a13942a284c21546ab898600e416c46598d5619e2063c0c704ed1896312865880db04740364d8f888636161a383748c9736143254d8d8a5a07f2317c64b0c5e1ab42384d8b89ce05ca6c4c0c501f5361e05481fc9b0b1b8c356469d8d3a11c26c1c5cb08ca14e43004175829613a40ba4d818c16183430289789aff19d431ac6cb0c6935f622183749af717242f14d798da619ca6bbc4e902e51a6637186989aeb1904357469d9aa21aba314c6290d3935ce33c86ab0cad35c6223837a9adf0a046b1469f8ce61b4c34f45fd8b9617f26b6c4f90a4535ae0d181f89ad311cc36e480b80de14146b146bd8522202a315c62b0d79356e13c8d5a9acf1b8436a4d65829a053c13b4d63834607526a9c5c51aa5190636c86409ac30afc160842a9abf020c0ab81d69abb14340de4d5b888214342ea4d598432355e0d1828504ed355622081229aa711042e946b7897e0b6a30cc6190d6e1222332c6bf0cc9198e37186629aa31b6436b4d4f8dc6192a6a6c6e90ca31ad432846e18dc61b82323c06f03a918b612e824288eb0a140e844738c5a191a200c475080211ca6a5c34d070d) (q (ReplayFast.packedGroup 6 0x22c05e820503321e560838bcc840b31546268ddd16b1022e01f8c6f18ba2d745e382b303c60d7c03280c30ce219d431b86170c6a1e5403b80eb011602f41028c4e83c7008c0f14b9180961ad4031802d004e36ca263c4c7017a2e345cd8c771722077462444c79736047c2638bf7021a37c462144c7898e010c15a811f03ba2e6c05e8c77028613542fa867d0d0619746fa80b70cb603a41c5816709ae077c0448b590c36008c62684b509e537d62fa867f0c76010c5fc81df011e019405b8b52898f2e6c63b80bd098d37c62db8c4a9bbf02dc5ae4c0588ce0a6c09b46d1820e04345e54623820e2dea0eec6d1023e00ec602804b0d6a07740318e1f005a377c2db8623020e2f1a0eecc0500961ad4368803b03ba00b41ff8df505ad301601d86d11be22e6c08f85b7180a37f417e8e03187a37ec0838bc09c071b445cd85b7017a05fc62d40038006023a6fec5b718e937d623b852a9be301343598b9b817a1b8a368c03b17361b440168def8096018a5cdc03b1bde02f45cd4def8da200b46f04ddf97fa0bf45fd40038c76000a174c0230992078c6f882e89bbb008c0f184c90cf5371602586d89b672d4c6018bfd17f6132402180230cf6078a368c6d1009a1acc6d98c610626320a6aec4bb16bd31de02686b29737131c1828c5302fe310a5a5c469026d28fe1a5806c823f00ec0248249000e006c01680270052047c51f80fd024e2d2c05e848316f6044c5ca85b71735312663b8b8b0bea1354341865d0412059a241c0430cb62e6435c84dd02e2076c04986390c7635e433f82e7090613446338b6506be0b225ccc04316ae30f46e38065011a2e4e31c863b1af219fc5c982c896970924003804901fa049c51f811f0d6600a4013802d003600ec5c88b5d18ba2f1c032835f017a04ec26384dd02e2076c5a582c70ce218dc0484b8f896213ca5a5c3ab07fe31b251fc049023e1acc124802d00761b442db803b18ea188e17e8c68898f30fc0bf8c4e823f188c01d8249000e00b401384c70036012408f8b9717222d2c5c781e30ce236dc2fa8b8b0c5b153c2a18b8d0db22e6208fc0490492001c07e81270c4600ec0168027098e00a400d838b017a18b435c84e302e2076c6ae8043023e024c264863b0cfe0b9a316c62d0086196c5ab8c3d188a01940f181d90119196e02185f50cfe18ec046809300ca077c5ac462d98de30fc0c18c4e8c4700ec1248007005a009c26380490d6a36bc07e81010536119c05e838d03fe0d1c3118b971716060c5c646238c46371c6248c3b03ca231a311c62d0306077c631862316c518b662c8c4d16b2079c311c35f118d131e0248a3f1b8a077403282f90d6a131c316804101fa049c05e808d0c4618ec0ef865b02cd371e5ab835f187907760ee8c6f062631726e2cb6306262d6a6d9c31d0622318a6d7c4e105f128fe5cb8313171d18b662283131879188e62a831318990efe2a785471919096631682b083c70d7c6d941dd860e0bf4631411f856a039c62a8b97147e32445b18bcd00861344032801f05ce19fc341863b011e02340ee81e3024e03f40608623028e1e541df812d0c9a047c12c4dad89760b626d4c01f0c35369620c84210711368625a82da9abb313c0cc8c6e9ab7354433746e38dc631540bf8c448dc7061c0cc8c3a8db307b4369c4e302e11b463688c6d05fa3182368c311060a3172354c40f0d511b2e627854f18dd1afe22d852a8d6b13a417c46b389b60be2354c41307111a9e21a8da48acf35842b3401d86320072352c0391b891a8e13d8d5c8a23171428845d78b8a175a0aac14102a90b1e15982c6859b0acc16641678286059a174c2b505d117ae2e385ea8be3171c2f845ed8b8e17b22f4c5c70bd119be2e28d5a8ba717142e942eb856a0baa2eac5c50ba917be2e385ee8ca719bc32946498cde1922334c6b50cd119b635a86b28c4719b431146898d7e1a2230fc6d90c3d096636c82588d0f1b8c343468f8d961a3a1a2c6d3068918ce36986328c2f1b4430b440d8d521032350c6a508191a1e350840c8cd31a9c206461f8d4610321a2c6870689096633482588007187c00146178c2e000a311c6230005367624e85229b37010c7054d8b80ae377a1e3c2c1078d17d602285f48bc717242f1461d857618726acc5cb1b511b1615d86c49aa70aec6cd4c8189ba3662067c11b019d15862e68560835b05340d645fb8b9617ea2ffc5cb0bfd18062e5860082e3052c0b8416f829605ba0b1c14902c5057e0a4815e82c305240b0416d829605b216bc2bb05ad0b7615d82dc8a07173c28145e18b9217822efc5c90bbd17762e485dc85f30af417c43a585820e920aec14902b904de08c81368bcb17242f24c7f84fa354a16cc2bb05b10b5615d82d48d73015435c44d388ca134a0b9c4e502e531f60288e0c98f70a746d64c798b9636ba0bac05902e91aae15d86aa98ef010c0228b8a98d709b4133824298bf006424c8170844f089c6e34c51805236c20ecc6370ce1025604a801883a7074c12f81d8988312fc1ee4bff80ca023a5e4c4f90a411a0614c8d588cbb19b432e403b8d02388c0cc803a96bf0d1c1bc4af9805a0cd412446c989f2352a360c4df09f2129235cc14b047e362a349c42107bd1a0601d819d15f119ce1a383868b031b6434945678ab610ac06683a48a13029400c44d38a72) (ReplayFast.packedGroup 6 0x3445cb4c8f892e37a2646c43d0ba9321e0438d8c98ef11946ac4c7580aa05b2639c4bd02bd31be0d086d50db6198c330862b03d206e40be855098cf068410381bc8a2310f42884c638c1e31762bc85e098b30d3c04c806c989305942bf8246987f05a46e74bfd80fa2ff261ec1a3041e028c29c82a103f92ffe29785ee97fb01e400c4bfb843208ba5fbc4bb05b52f46144860f179f11142f04bcd89c605ba5e3c6e10bdd026e0b4809b03ed2f060e784bd02c52e6e13e84410a0a17525ccc2f509492e5e2b1822e972b014400c4b57891e2d5a5c9c0a31b552e4602b8d88971714343378dd303712e0633281e896f735340974b6584da0742204c26703a10d9e204836696c713740b74b5b839e069c2904b57893a14825a9c0e70afe09125a6c4b702bd28e625b887b80560582369c33118ed1b2e25a8e088d4311742ff408d80a20232114c035098208a40b1468f80660b5a346c32705b519fe25f82dc8cf7130c01c82da8ceb00dc6f2438387020e0a31dc3490a0518e626d84f28c630864122461789d205c203bc6170c6201da31bc6950d4118d601580628c5b0a146b145db81020372268c4d709e5120e25b816086fb0fbc43d437784ce0752113c4c302c10576015815c83b3117c70740dd86ee104c1be40c189d2028c0b840959b0a0d1c2078386811f031404a8dcc811b07d4369408b8ae21292000c00101822e04045810d1729022e000808b06722e5c01d808f01190306000808d011600ec0608b95022631445bd40c186722e5c047c04b0c59000604681d9009602dc26e817103b6022c19b833106720bec01d80c10086000406e808f16c201941af80231721023e02584dd02e2076c05b80dd0c72010c0328023011e2e4c31d83bb0cfe0b9206ec0430cf618dc70a82e480030304021803b011a076402580b709ba05c40ed808b066e0ce417d86b90d1a37cc0008b61190e01942688e188003010c06e82271b9a049c00084830c76008c33f8df716c9089e11381131699089e02180650046023c319863b075619fc6fb8bce81bb010c5ad8e1b18cd030604681d901160cdc1988c5d009602dc5ae802300760d7c03284eb018213740b881db05f60e2c6f981f3189e1b4463884f901ba2ff401f8633075231cc2d88c7481bb12c402580b706622d7419b8c5d147228dc27580c109ba05c433c829906720bec01d86b9046e09dc0308635044e03142de80dd0bb61a04291463580460d7c5e383ab058e19d463a86350bb601dc0d785228d1b022c0ec8331071519ee63083bb17f518ce032835f17990efe14982b0840b11bc30f86ae83b300ec33d808b05f6023402586330d1a0cd41028c5518c6010c1df84e3192602dc0b88b6303b60194011835f011e076416484ad0b66323a102c0430a9e02dc102437186e20b72346c67b0c66010c046804b01160bec3468c8318aa02dc5b180650d1e323427181710cf2076c047863b0cfe0b946fb83bb192208fc601468f8086366c0f28e168d1b18cc045867b008600ec046804b05f61324173867f0c761a3427180b702e2076c04780650a9e2d62346c2df07151a0e2a7854318b119ee31982df011a012c36c838a8cbb0864115465b89ce05c2319c0bd00761b2c0468d77009613a40b8829901160cac15e80bd02960bec01d8061016e18cc5208a3d18c631545b1802306be1b4464583bf06fe07cc299853900da006410f827719260ab42ed861508d6363c1cc85210d1a129c6bc82c88c67023404582fb0076153c3194639821a2d4a31bcbfb16b600fc5ff46338532076c6268a3514662d6403281e306be19c433a86370d1e00040478399024e00fc235854317f204fc62d8c59046e0ab40f98276812706ac2524091883210841c6400181260004048461b8d160b9a26ac41f08520e22243c4950a41059e233813680d7140403581ac81830304637833918d903061978331190502360468b8b017a05fc5c6408d817a022c01d80c11876023462183391735023601d80bd018230ec31c804301160bec0468bf707760b9433e867f0c6618ec0b38337016e30f45ab8dc700ca008c03b8207011d059e01d80c1017a2e6c61d408d85f6012405b808d066e2e6a046cb57008630f46e380231732049c6e68bc10756023416384870cf5030631c804301160bec2fa86830cba13540b380c0828702dc5ac40c18c7202f404582fb01822fe45e88337189a02dc2fa867d0286010c15a865b16b2019401180e90c352f4604582fb0c7217d4341865d09aa010c5e8816783be059a5e8c0bd030e3152060c5f50cfa050c02182b5009202dc32d8b59024e01946e680fd178603046d44639817a022c01d8639187630fc1988b9b8a9e3112368c4ab00ca008c0da80771afe0b2231cc03b011602f436886cb066e31746278ddf03be010431c46d186621b8a31cc06500460d7c04786390c66082c03b46bb88d604fa311c34706e5131e14e8276823f1aa4702408d856601941af808d023d0776343863e823f19c4163408d8c6e185c04680c10d75022e08f84c70096022c5c080630052188a045c03b023e0774263804b0d6a022c031801b005a009c26e817103b62e4c01486d10b6e2e6a5e6c08f03b20b1a5cdc10717a12e4e5fe8bfb16a6010c032835f17232e4c047408b898e012c35a81dd023e00ec5c8803f00c6006c01680270052))) (q (ReplayFast.packedGroup 6 0x13d40158e23003113d60c789ec81831b0c1398269018213d238ac2bd070d1b0e391826104e61e840e78333003627ac3618a0b1c4a10a420f84b11ae636d41ee83888d87006c4f0826904e607dc36182610f42073c19989e709261c540d88075146e1ce41ee8db493cf0ccc4f389f18236047415d802d0031279e00d827304c21e840e789eb0852107c20b83751c4a35cc1c649e18f4227b400d817713e1271630285e0936310a416f89f88f430ccc214811b083e04740a4802b00320af41c4872381620cca361c2df066610a420f84a981620e22199c3330d862732199c01b032e0ccc1a8801b09521e844ff89eb085209cc08d8261083e04744d8835f138a28540e78a08866727ac00d84a90f4227fc25884290236107c20b811d0d8626c44e48333137228541ba89c500460bf427a84f90a420e244f385d913c212b416486711b6e17d404689bc875b028c05f433384c209cc0a881cf0d86006c4f584a90f4227fc08d8333136a13d46b98dbd1b690cce3d08429083e0e1c130827302a2073c4d8801b036227ac25489ff0962046c08e84f909ae35cc2918db5057613cc19982d113a2006439183ad13ce17644f04a099ae60e1a4ffc19713a927d625882bd09f236ec2748429082e09bc2128d770d96161c1ba85610ae21482060c617018207f24eec119027d1e8670d86c3139a006c2a389dc8d87065c00d46778b56279a254c01b033612a227ac429083e0e1a254c01b0a9e273200ec4f91b75006e00e8a09003629c4254801b14e2007427a83e10236047400c82bb057a0cec15d8a61003629c400e867713ea10a420b8a6906ea0d7c3c74677863a29a200ec01b14e200740ce89c109eb00ac27a4569823604641e580fc8aab055c0e744f5832628ca00eca6d0036047408d801d003229c4254c1491466052c0be8a4c803b29a400d8a7113ea27ac21484170576124424f8a6106ea078c33b86c30a422a0c2e885d914fa0aec53084a90ad216b42ab8a80803727d44f584290236105c08e801b003a006415d8a6114d20dd41af84f5150616dc53644f58576298424f84b1150614842ec8a7d07521e8a265c33109e500760a48a33029605e4526401b93fe298450989c1144229b418c801b0012002c4f584b113ea29a46da835f142e132c27c84a50a4215542e8857114fa12b400e44cb94da298415984b104de109453c8a830b6216ac53e8561150212b41d48de70aae129426587a10ce213d430c4a178852107c26b84db070d284e4ff8a1314da0ce4530802b0052285c4fa8a691b6a0d7c5288a6505fa03644bf4a5184c209a4137838f1b2a091411588e6942729840148a1713ea0eac5348db506be0c44030897e941304544e049ff9442284a4f5ca5113d627fc5308039005a2822510c5b71505284e01b8a17005a28844e049ff93d627d453a8a5113fe06dc5098a329443044453649ff93d629444ff8a13805600d44e0810f142d27fe4f589f514ea0d8c2558a5113fe28264e08191146527fe519801b0052285c0aa86570cb2036416649f9883e0e224f5c9eb14a227fc4ec802b04c209cc0ea8a09152228145098aad082e10a41bd835f13f127fe4f58a51031a290c01a89fe941300b401b89d913ff043c51049eb84c209cc0ea8a51032e27ac2a689cc93d727ac2148417005a0dec01681b513fa27e2440c0d9110127e6014802b04c209bc115885093d710a420b89b1005a00ac014837b142627b40c78a01141227f42da89eb13f227fc1d58880941327ac4fc826104de282270dc385017d37f62a6803a8da30d8c3684a09941208cc1d7885298bf11446fe4a5d8296317a509ca131c362812509c1b1036a290a505ca0b03ca077c52e4a0b8852107c20b8425141607845094a5184c209cc0ea8429082e294453a89f51c5a0de451981b71c4e0d845344e2d84c209cc0ea8e1e9c53107c711c2bd0711387e08d811d1c512946711826104e6075470f8429082e0de452889f102ee060c4f684831401294608d811d036a389c4fe8361142a2944715c177007538a60b0814909220062713c11b023a1c7c390801893fb27f41b0835d13f127f64fe836315113896712818f030628ba712ca3d02ee2952711c26104e6075470f811b023a29647118019029205dc5214e2384c209cc0ea8a050852105c15d837b152238947118a429c4b12440b04e1f8852046c20b811d0296006415d849106f6387c5028e2502c2290a712c2bb1522388e0d8872106be2ab270fc41708520aec1bd8e1f082e10a415d837b03661c8471189f906ba27f2711c2bb1c45387e24882bb1c3e06d43908e2386c60d845444e1f82c227b270dc1b313d93866075812a9c2f01d409244ff8b9e13fc2154e15829a052c0fb4e0d81de03d400c4e0b889e171c21a861e9c1306a40fe457d85760afc1b945758aea15f42524e03889a113c4bb441b8842106c1ec4dfd825e06fe325846e837706fc12781ba9bf71b846a782911afe04bc296808707211a4e22f8693072137de1a3837a9beb33f459b83031a2537c604e82f707150ece1ce83e707650d4e2058353076137a615081ff8b1611842ff41fb83fe099c0fd4ddf8b16134a6eec29503f1139e273816e9b9f0bdc2954dc7850635ea6d9c2070342143c03a81bc9b5305cc35a82429b1b14bc6bfc29108ae17ba6bcc34f00d9324625e8160972f) (q (ReplayFast.packedGroup 6 0x38c22cecd5518fe03442ce4e3184321a0414c85cf1519040e302858d020617825cbc1ab172d140e1a685310a0538be176833c9c5b35840724e2984ce075a713c2ed071501a6132826d00d138966a6812c96a729345a9812c9c47053c5ca4c879afe321c4f84e1f8b9e069c13b4e1b850a056470cc57b0459385e296808703b1379e2c68d5c9b8314340d081b88a1315ec11840a7814e14226dac11b0436355a6d3c44104fa048c6b48c7e9b4719843224d9580aa05c2112c28504da08940e74a7d87f629f26b9c51d0989357623285fe996709b412f822c992325240758810991b08742b0472b845a08bc01a81608e4f1c9c39584a4980b14344414bff843a15cc6d14b97869a140a5cac21b003116762b182328b2f16742cb41ad86920d2c0d640939aca024c13b4b8b80a219e25b2c21d04ed2a0e5418232969b09dc6b281a709491c5615f8714936726cc659455d8aba12925a5c4690546180a2cbc597094918ee0d3863a957b290c4874aad853609da548c50b1919131616784c4951b12942c8816b04852a0e13681d68b23161c2c884a49503117c1c64a7d85da0f6a50fc27d17150f062e383c0880b116c50f4353880a0d4a174c30705d129e61478bfe94670d1c5194a7588aa3862098c04f02610d1615b834494e309e45284a4d88ae2932536c45b1c1d29a622d8a2494130a1c50449ff84fa27fa2c4c4650b1129962218b5e8d97136c3654a6180923732346c0370d1928de2338a36844f00e411346b580b21ad2360c2971ab21b042ff4a598522353c3708457149a04b42bf80e707b12956218839508e1294621f8e16949b0a442f64a4784fa11043208d5102462e5c63f4a438872036413e8122947b117414e85fe946f0a7c0548136946735741ba4069843601a2517c44d086a11ba516c0f71809289622184809443369c0964a1f871a104c2404a1788aa03ac0964a1588a2171c23883c10d5a14b46a78dab010e04ba509c347088e147c1bc4a0f9b3e17b2505c469054617fa504c5790bbd01a60fc81fd00d22e52502c28516ca08b24ffc4410249162629a85890bf527d609286490dbe17524f5c03717ed272628f85e2938314c425249bd8c5e04ba11ec589047926e61518b4a86db0da41b6842a936f12d41ee45d9823604742ec456980ae15a23d0c0810a411ce60088dc08d8702b41c4469d815a006a2ecc149006200621b8c4bb00660dc2212c41f04d209bc21285610bb217fa199c69d0ba9057e042815f066619dc3d086c30e72065c0858a248e731e8419986770d86006c02a8738936b15cc2b04739830a065c5264677806227aa199c7a1066627040c589b8866706440cb8a3282bf02144de833302be1e84500415f8666276401a89f5096207240af89d913f200c42bc8db50a4d0cce4da83330e7219dc4db8191148d0cce26e86d903da004402a833302dd26de4ec80051be6045455e49b5883e14b44e48429071919de4da87a1139219dc4db80551be610a420f838c8cef26d426e89c90852107c33b8d7702de07b41c846778f42039c134826f0cee09124dac7a1136a280401a89d893f300e44ec49b58f4226d439c89fe93eb1e84130826f140208bc0e48b4c937b02143d089bd13ea27e44ea49bd8f421ce44ec8035137a26d44ffc11313a126f60ce8115156d1ce63d0826104de281425e89d9039200d40af822f0b6a26f44e48738937b27fc4ea818713791ce62148a0513b2001420f8738940b1e84214841f1402272450489f9140a2752504c7a114022724214841f13ea28164f6832d0711280650089b902f226f2500c191030a28ba4fac19d13e927fe0ce818514a927e60c9819d137127d64ea8191147927b626e8b8e93d712f40e681608c7312c431c47a1817a1e8405b801a8f4310a420f80470f4127660e48c90831b00a406f4085810a27ac05b8a04810b276404289ed09a902164f68085148610a420f818d02f629d452c80590e731b641c6408593d62814214811b082e04740188739142a0dcc04281c714ea27d4055819713b127d64f58a05023a00c4214811b0e72052471480188e731ce4214841f071227ac50289f5015e29d24fac04713b227d40c08a588e73015c026873913b127d6214841f13ea01444ff49f593d6281401881490852046c20f811d00320af41c489ed93d602b450249eb93da27644fa8a0f00de27ac0278738939307ac02886d9139127ae05a89ea93db27d4507806f13d927d6214806f13ea276420f80870712013405e89ea93eb021c214806f083e27d44fc801b13ff01641c449f9810e10a420f838d13ea1b6402a873893eb061452c49f188ae04ba4f6c047016627aa4f3c0351c3d278627282f8939310a420f8617070d26ce0be803a9363110413e85d48c2f016430b47a1809a0e2239cc10b14591b0e00d86c3013a26ca391c4b109a11b0e4e0801b0d86272402c817f13791b0e04389b089eb0d64343433389f209a413784b11b76161c12240c18b160f5200dc9eb0d860304199801b0e462aa200dc19900350cce00d854f13d61b0c21484170666052c4f8837501821c8c046801b09ea09cc08d8261023a2a341af84d5057a00640158029039e28f450f81b111011c8e0468429083e1c8a27ac6c3018227ac214841f011a13d4500872393ea0e2227ac01b0d8603040468333029610a408d841f023a) (ReplayFast.packedGroup 6 0x31be1048c6e9bf7115c6fd408f809e023a199c433066536a602b8da89e6b0fcc1f789569e6710bc5e3c44f178e11ba798c3cb1e393cbe23380a11c1d3cb6591831316793cae13c812495fb06640cb818b15f93ca612d82449e1f09e4787485d94e22172793c44f08a2113441e4f25883a0e22791cd690a213c8602a8dcc8c8f291c4ff826d0c8d0e4622f83909e3f1074213838c87af117c1eb4f1d80ae0be278dc4e909491426352850905b93c6624582f89e2f09e40914f15850e1792507ca0f08e12f1e5e386ac9e27099412d822c9e0f05247834f11883a109c1c34f0f84fa21d2786c31b19f52ab608c8aac9e1719ec0e380dc9507020c54180dc9e1316cc1174c9f948e1aba585cb0b193d3c1e0a681d09e0b10c421789609e0710c421788ce9e032c540c88c5296eb06cc0d88b749823042c6084eff8d560b5430e84bf04613bf60858c289df712cc25b822c9df30fbc1f4896a9def0fbc1f4899e9deb0fbc4d34a8380722a0a779c431085e1e8a643c40f190d2c2e0cc819702fe2c2a317c28d037d04ae228862f02553bc603f801890f712f443d4b4d850a2d32769c641024939be3208a70988b3444691830f166927f64fe80848c9712ec16a44c78c9604b20dfc451037e04b20cac5cb0432131a0bec17d033a061c737417d82fa05e40c88e6e82fb31140c28afc82f705ec769817d032a2c22769cafb0312310a0bdcc83167a05ec65a4a83850a00cc01b8a82993f3b4c64f819d16053b4e0c28187162d3b0617c849707493a86219843112cd2e566b28b9504ed321e209838696d72dac0db8c52989311440954663886610c4217898e8b132c540878bda8ab31b846a781a3041e0a6464341bb80ea143c0dd8a708a2716242328ea10a2615620f4c4571a9e1b84331812d0be207a40738c489d43022c769825b0bfd294603a850f14a12af655e88ea9ceb0a3450b4abd9bce2af26eacea10dcd2af64758293123a375455e828305612af655e8281077d2af648d88570cde1b742398abc9bab04e440184570522084c1088857114a37542978e749bab09e47604c73844e31cc6ea80dc9ddf05ac29b81fa9ddb29e46b38a909dd7359c2ea4d6d896235b2774c54919b915766b0855d08553b9e28d85770bbd3b0e14c8ec29dcb164c07e4ee385060a4c76a4ee18b0a0e7c1ea4edf980a265c2878894980b142c60249c98512272276ec28904ed3b6e25e852094170a8c2e581191aca35ec28a8a0a9db3119425285970a6a180a405c2970c1a0ac22b0c20d052a0a0440543a38746158276bcd4f0dc2321a12bc2ed0681059612b821702c93b5630882b08403353c37089f11afe021c1004ed3847a146622385189c7b0d1c0f6838c8bc711544d542018a5a080228cc5190aee1772045c4470bc6178428985190115368e26d84a498cf181471e4a5198ce368c5284ed1853a1634767c60d0bfd0966149860d0b1a09626f3c29d1bcd357614e858d0c1a35720b2c24302ca07a2766c60d1b0517a6296857f0bd13b2e0e784bd1d893b2611b81f69d8f087c13b41638346358c0e88031096e058a762c02b02c53b0e6a786e116a609b4643480b8346202c372864d190d3b06716890e9d7f12dc0e94ebd8a7e175275dc50501b93ae62b185bc971713745c5480b84fa11043208d511015321e1488c86901727fc40585d49d6f139c5e686029d6b1904091456f841a0ac22b5c031005e08aa242c56f090a15aa2bac287001615d4759c22f006a08b2758c457052204b24f8c29113e13abe01680dc9c9b39341004ead830e2c3a755c6d518fd3aa623480a91d4f0d1c29c838c9d4b12dc25982309c670bb422f8e32987f03cc61f4ea38972148a6bcc1a91af13a86315855096f735fc148845716f53a7e25e85229ceb39d42f74e9d843215ec2b98a8c9bff173c6ff4e9b8a6614dc2524e99892a148a74bc0f301da006274ac05503ed3a4e1178e91845a00d46d84b658b9a2d92747c1fd03ee138c33c49c5850e15e44e24e8d93720f4c1c54e8b874210aa72cc45f1cb12e661c6838b069a2e6271bc29b1c6d1e9e3d387a900312d4e22b82911a9e1b845a94e89845613041174e878536090a742c05702012ab610c8aac9d0708b413b8151033e06e2510c45507ce28822ebc43d0a16175a740c22d097a1caa73fc0c901bd39f63748651142d06f66d181bc9cf712f46b64e7988c604da73bc58d048939d623986e89ce7064c64f4e71851a0a3c4204e6f95ea064c58541bb8c8a19840dd4e6d87f616fa732c5311cc938b621d8e2c9c9b35dc1c84e2d81b2048a63cc1511c99282e2e48a0b18f211a426f8e2c881310241584e6b81b20eca734c4e30a75399e23286010bfe14c42cb4e658a6a15d26aac27d1aa9398e1cf85850ae63232510c39d1441398629c82009c4b0a4422b8e251afd397e1808b2c9cbb0864120459d84fa16724fac27d088227d272dc40f08260e4272cc3470721395e5278185138539561768e5388be0e1a728c26d039d393e06f822a9c9b034411549c188ca16244e086009c971b742398a429c932c3c0c88c4a9c8f30d40858b409c8b08642c682428bfb2f3427385fc9c87012c32d4e41809619e26a6cd4d14f138fe6a68d7e9c7b16345054e3b88a629e271cc29f1aad38de2c980f7048938d621e83610ba938ce6d283d69c63086470d86810b9a)))) (q (q (ReplayFast.packedGroup 6 0x2be16f85cf084e10742e58655015e135c0cdc53b0167028c1c440af8caa2c6430c898101662b0405781898a9a29ca057c981158212ac023863514ae2eac05782c9140502ce32a819b0c6a18644c082df084e10742a48a5b0312276c0598388833718644c0865516320b7c0238b61011a066c0f186711b6e17d42a48a5a833702344f98b1b149e066c05589be963706240c180ab138527ce4fb818313e50b2670382c8963318642e785c916362a3c25b8b1916362a3c54582df0b9e109c20e85cb0a7e153454a8a6303e3135c29d81f107112eae16f8b61884e3c9258dca8b0c3206645318b1b0a53173c2e484bd039214a258dc54915252c662908a9294f702341c44a5f89ae3c42511cedb155d28166dd8f108593008c16449818b9e172476d46d7816e281a32ac2df1e2118d62e785cb03da39a22b6c2af0c29011e17d80470c6a1aac2b6865506120c0c5454655939e0bf44e3456d808e0bec31a86ab0ada272c32a8a868c6b0bec33d8619884e10541ba867706e5011e30c8047083a15b421383888c330bec31a456d85f618646f1856c8c331b5c2ee82fb0c3219ec54746578bba195a0a0c427082a27e40a083788c331b5c17d83210c3115b636b82fb0ad91b5e36b831306360bec6f189ce89cb090427246d78bba1b5c4eb82fb1bc517760a484b70c4113962e685cb09ca177236bc31515551b362a78a668d73173c2e682bd1e351a362a7854314f519662a789ce8caf14642708ac314e6151c5554655862a2a62310c5cf0b9a0af46d145658a3213842b2818714bd159629e8115157615940878a2285930d8c16446198cf62a2a2eec3c90b4515b633d89c68acb130c34644a9884e107425445198b9e17340a482bb09861292283c1b316c113361ca850b066512b61d484ad0ad9129e1368ec8878314bc1e044098812136427943ed850e111463143bb8d4e31fa1bec0d91aaa35d443f42eb852e3b3a166c26f04d209020e3c02109b21b320aac10d15e5054e0bc8ca68283071c11340b98a9a338a010c409096a12dc27884d90b5e16ac0108d351cb60c6417f8f3b1602164c0bc8e491666016433c40218b5616bc2d384b1096a054c0108d09056612dc25384d91912350469e8141031605e4012850b0a0e14346718cb702aa371472086550cae34fc2c986590da60b3468e8565099a1862010c153096a12dc25384d90b560df428683ed18d2062c0bc8cc9195a31f405c8dc50d7239045d58b6f1a1e307c2c9803f00421b4c0aa8cf90caa0eec2668db705d50fb60a9837d0a1a142c20484b5096e129c2d385ab06221b5a1bec409096a12c425b84d90b56343465e82ff009619e469085930da5054e0a983ed08120df425b85af0b56396c1f589750b2624aa0a9c0bd07da10241be84b1096e054c105818b10ea074c0408f4312cd054e1f6837d096212dc2d3815310ea281447c4153896e12d420485ab0b5e0df41f68ce30c42054c2ee88f882a712d425b85a715ee14640a9462183220c6462645dd8b4e12dc789823107da0df4278802900c601240258e5d12551216012815482a7102425a84b1096e129c2d385af0b56054c6708cc7180a0bfc0bc8b19199e328479e86d282a7054c287848519920c44671448599b6330416686210909146658883a916350fb6204837d096a12c42d385af0b5628245cb85190bba111442788f307da143c47843ed87da0b1447843ed9a0e0fb447b440986fa12c427885ab0812257450488ee88130df425884b709e2169c2d785ab081223ba480c2911cfa2932204c4091241233622a821c8813164c10c89591c3608b443584090a1a34f46908cbd07761ae461c487f87c628ba204c25b04ba05cc35a824086fb12d425884b709e2169c2d785ab06fa102242cc45108e2367c52644099d76102442c887f119a3ce448048cd8422233479b827914a2260242cc4091d763d047a3813d1e923ce4780820b10b13d2679b8f49072e0e4c4cb4f498076064459a4f47827a3aec05e8f3912360e5c6944f43872600ea7a0cebb027a0fcc1f889a29a6b34d45954f3b9e763cfe0bc8b009e77392459586b505fe2cca20cc41909013ce613f8f13056137ae6f58df795fe05e45864deb832206146234c05832e064462b4a0f816e03721bec5ab096e12c41be8f410b5612dc258837d1e7e2d1c6028df719790df62d585af180a13c425b84b1096a0df479d487d889e283a1bec50d1e7237ac7a1837d10f93d0e1f983f1111134d60c88c68980b3cec25884b709e216ac7a1813d0a1a142c602840907e621e2602cc050813084c20446d78076340c69a802507521b5c1664f43896212dc2d58f429e8b012c0b84cbd992a05e465e4f439e7e2d1c05e8f4199da062c64a4f3f8322325279ec5931aed3cee25b85af0b563cec72dcf3d191137de26c804b0cf2164c36984b5096231f46e280b91cb637da79ec19116813cee6448179031632dc671804b0422196a204c28108113ce6040821303a53cde05d80dc9e2b04846ba846c9bd7110c6f584809d770a0c2ef4e018d5e19046a889ff136201bc75d421d9aaa38040964069843a3a6c0344ee78c22371a358c5791e29154e2a9862b0d61144e30285128cd7171c0d0866b14f135e60288d92972f0a2477343a3814a35e2111c223074509ce2998b9684c309cc0af850504c2075250ac2911429) (q (ReplayFast.packedGroup 6 0x100423881f10896113422783e1057a0b043d980c10f750d161d38345057638021d3c067074e1abc3208d5113fe0d8c4d843a783f21104200847107c215f21adc2bd05821c140608710868b07e4220835b08e2112c1a2435b80ce1abc1d787a2868b0af4160840108e20f84226844f0f4a03043d7406783f20eec164827d08820af415d82c11a0633c4033852919f60cec2d58d01077237643de4067857a07e415d8cf115122a2c1dd82c9088217442e285e708e21ab43578d4f0dc219046a88d5513fe31fc4d8806f0a0a03742248d6108ca117c1d38467077a1a1c1ad806709ee0d1437e87af0cfa27c46cd8d7e877b0e741de8701149a1eea1d3c7a50f660d6c1d386868bcf0af4160844b08a2113422782f30e0a1c441fd80c087770aec6818a8b151217a21d5c47f1a0507e6164827d08820eac0fc83bb0a530f841fd83fd0f7a14a43db42f3857a0afc23382f28bbb0af415f844b08aa0bcc3844529873a38b406c84a38c861a541d843bb87560f8422084a3077614a2251c3ab07c2110425185298d5e0fec2b244a3857619046a885dc83f30b241d58441057614a425181f90f6e179c35786411aa227fc4d8806f0a0a03743d145e787c20af415f846f08961144179870083f307e43d144a38a520b241d583e104fa110424f84990922128c15d83af0d5e179c1fd85650f5217d471645658aca11ba2f3c3fd07570eac15d82bd067a18642f381f9888607e22f3c5d1093e124429080170016037c13e82bb0bce192436f89b1152215343d180d90c6607c405e8bda8c6702f45eb45e793fe01bc52187a30a52179a30cc27d0ba2127c24880170022002c15d80130c3214843d385291522142c36e8d0708e6044c6aa4619893e126424884a305761edc52185f58c921b7c4d8866f0a0a176c39345e788b60aec4fe85f506c2343454985e68beb0aec5b789fb0bcd17a623c85e788fa35821d5c2bb0afa0eac35786411aa20eec2eec9ff136201bc28280dd14861e8a2bec44b05820af42b283d5089e162c2c987668acb1134228844b057a0afc17987048757110423783ab0ab30fa4255c3ef0f650eae220846f057a0b041d584ab03f2103c1ea858b07de1eea255c2bd05820e543d7846101810eee13e86411aa238d44ff43ab8bce0eac15e849f09320afc1ca87a31caa117c29580a30a750eae1d5827d0c8235441dd43ab8dca0afc1608dd90bd23952164c4ab0f360b2422082bd058215641d5847108961134227879701821e7a2acc55904fa0aec3208d5113fe26c40378e350a0a03743c7455989561e6c16482bd057e0b0432686af0f2621fc3cb845f07ae0e2407380870142312437c452986be0d744fa45199ad226c21d7c6411aa235541d78c7e895704f43b644a98ac603446d342c989560f84164878f095209f42e8849f0922148428584cd152202143cd86d50dba11cc538871d0a321e7c23d84c08a331b8471d87370eb2156409d86f88983172c22e8d6089570f84164878f095209f43cb83f9099a1e6a254c2bd057e112c255879707f21e6c22884a88957112c15e82bf08aa12a637c82f381420e22164c2f305910eae35786411aaa03643c942f388960af40fc84430f36114437c80a10a550b2622082bb03f2110c3cd8e0108dd07e615f82bb0afa0dd4282806f13e907c61d483ab1b4d066e15e82bb063e0c34678419989f213f40fe4189891612542924141821e2fca057c27b0a1a10cc2ea40419af6111409f402380460104352814114d602bc0cc8aaa815f02bc01140478b1e0f52020c0410952008c1958de28083010402380230a32062432b8a9b14ce135c2a38a9e8313010402386cd00461464270868c8083011c0208023098605244fc8a9d13b6177435c85651581011e011804705be173c01182bb0b9a130c50280230a3206244e186590a8e275c26b89de8313065c72b40af8a32177452f404782821a92020c023044e1a9421384150a0a02041bc40238082008c30b80590c6a010405785dd0336011c0c44023808217740118047030a295a057c0410bba186402389811581010605780411536011e0ce80228083008c0578a8700b6066c30c80470b9e17340a484b70caa2a741ae853f153e135c252878f154616dc19e4023815e008c2ee804114ce066c30c854d13022a72020c023015e17740cd86190b9e109c20e85cb0a522a7429f81f1153d008e0578023139602f40cd80af0d9a2a6a011c619059207e4011898113b5008e32a86d7095617d41798655157605242e685cf057a2b1427084a509822b1c1d4804d0336011c2e580230a9e14ec53b838503b61b645088a5b008218ca32ac619130117d615e85cf0b9a05245498a95097a138425244ab8a86066a179c04d005612aa0fcc2c9057a066c30c80470b9e09d42e6826b02922b0454789d70cee12f42948a030d721294539835f14ae138456181f903c2231c19782f3157223441f388ce8593011c16485f5151e02c450680bd016e29cc3688a028c6b1b640f58f1e8beb15240cd44ab865e018a164c19b0a92275a0cdc5cf0b92186451180af1532177455582c9015e2a642ee819b15550b2629e8ab0833706640ce818714d6273c6e28a52815f1864057819b15560b7c1648aaf084e10740c38a530a7a29ec55842c98a520664535419b85be3c4416f85cf09ae109c20e85cb0335) (ReplayFast.packedGroup 6 0xd8e00584bd00390d7600585d9003508d6003823485e70bcc1b18b7306ba2db21b1c36106c633ea179cd2516f20d7c68342eb92da0f9c4b942bf87de223215eca710ff904ae0d1812a847308645a940a98346083c0fe400b81520eec005412b853e361a005c2f3001604fa033c45d0bf5002e1c3868d0e7e15f409c82eb080611c435686e1001604ac03385650e1a29e450a873682570e1c346873f0afa04e4175840308e21ab4370800b01521724095871114f22e4c377412b870e1a3439f857d02720bac20184710d5a1b846a780a9057a0afc09586b9051a29e4096812f01d6021c1c887c282570e1c346873f0afa04e4175840308e21abc32086ad1a9e002c14080a9052a36ac0d1849f142a021c095812f01ce09343b38755024618c411c81050162273235ccd4f057a0afc3a182911bf6285c22f873c8d1b1cfc38442eb8e7e0baa1c3c73f0afa0e5415e80a90716028c04382bf070e1194225813900161ae434686ed0f5e1b8c39d46b98d72159439b86e39a9a27c2335c2930c61195e2278a7887830a3c1e0435b852e0d6a24fc295041a35aa24cc6091ab1124613c8e2c8593184450442c18522285a15dc2af18aa064458b419b833a064c58041618dc602560c581791ce5005e147866a80270a0c76a4011814607ea005c00b01520af415d809501520af4164400b8e7e15f4160800b072e195a005c2c109321244279849f092214940cd80a91a6234ac005854519ad002e24880170022002c009821114ba05844d9419b8a0a02a415e819b190e3b9a37ec1b70362335a376c3950df90b0615e80a90716021c15f838708ce11942258e5505820f8439f857d086a11bc35686af1a9e190439789f10dfa29c437642c181520af41c582bb0581189e31385d48ebb008c01d81b314d5074613a81d08eb30c1c1908b1e8e7f02a41dd472f8e2229d43e1469d8046073a1a9c39d01b20d4c34345f59a06345c1818b3a8bd309fc1df456f87de17d22a9ceeb1afd130605a869c833717a4397850f0f5902a605482eb0152066c22e82bf057a0e2400880ad08f6130405a801a86e702046c740b38aa61002054c0b30932127c29d80a903360f842968491057a0afc15d80a30d520e241ba83730896116c03780810afa148c384856f027e02ec77187668e1310d42be456f978e11bc1268ed30d5d02ce24c849f0a760af415f856f08b602ca0e8c02303a115be2b7857d0e12126424f853b0152066c1f0852d0d721594382c291178d1bc66818d17060234ba2b7c49f09321bc422d857d0896103c29d80a9033614b42b786f78c2204fa2b7c56f07c23bcc37b456f893e124414a82831b8e15bc29246f788de1ab4370878d1afe1bda380c28718b91bc624c849f0a760afc15e80b28bbb09e4528456580ce1f32201c44f08a21c42175c2eb0af90d6e14186090561066e0cd857d0a5a127c24c82eb0a76066c2be80a906b60bac15e82bf01460e2422f843508061ab43578d4f0dc219042ee87110e0215942f745dd9afe1f0c3dd8a170acb093471640a9857a0afc23380a90711156610685dc85d70bcc17544ab821e2eea201c5590aca113425542eb85d61aea1e2c27f05610bae6ae86f10c1a360c6ae870508a21194175857f0c1a0a5c0ff873f0c9e353c31486ad0eba0fa407583c5080611ba39fca170eb91cde033873e8e630c3c590472787d203ac0df47219cde1aba38ecd751c591c5615181fe8e1310cc21887ac8e0b0a3439846b980ce1c322bec7830afa1f1c30886b9157915f62e8857c8df326c46b38d7e8db306841038a1e8d7309fc00b800b01be1ae42be85790d9e2824118826513b20ac236bc16104611b4613f8bfa8d9f15e4143822e8d9b086414e8e768d7318442be468d857e0aec28f80811ae119f610c86778526090232ccd750801195e1ca878e8cab0a3c5e345598ab211ba1adc44b089e1144226835a8c6b0a7472245f581b23c520cdc45b0336127c24c82bd057e0aec1c483bb014614ec305848101620cf42fa4633888a117430384808c3308346b745f5888a019c3ce45e98a16143439045e7999e313c0db8b668bbb0a54367457d80ce1f1a294c459090114660588bae8337066c17d80110016018a27bc1b116f111de230842a8337066c15e82bb08ee2c8c59782fd166911de15e82bb08ee0c2418a8cf288ef0af415d8cfb060634421ddc45b0e29066e0cd82bd05760eea224c31b1cbd0ef628283579c9626c2164c0ad0715019e03382fb0022002c0318067057a0aec1ab82c907770eec58f830516410eee18882ff16590b2615e82bb07762cd45908b3b165a0c0416443bb857a0eec17e8313165e2ccc2db8b3087770af415d8b2b16462c7c18385b71649066e18c819a86af017403342c98b6e37d20fcc5191aa907c67918a7081831abc3208a4280cf07e403380c107761edc0f882c90f6e005c00580df01b22faa164c0c107761edc06c80c107761edc03381f9059211042e282bd002e002c15d8d550c7e19241fd86df0f7a037c4d8839d0bba2fbc28286870b6e0d5c19f8a0f0f510eee0fc83bb08fe11dc23d8ab3156a35821ddc1f9077a11245538aa5077634a2224c06703e204f43bc43bd802e002c06f81f9077a11f40898bee877b11f469443bb88f235821d7c64d074f09fc1a2c219148d0b06058833c8183019c0fc8441068a))) (q (ReplayFast.packedGroup 6 0x2600485748d8709ec6e046778512282a312c29d0c4918ae23085950bfd039630480e5093117de14b860d03fd0dee140837a8b23172476e437b8942124c0a68149039e1e8478342a985da1642152c25b029a052470884a1093607bc05a838b0cee141410782a90516080c152829d06f515462978e2486f71ccc379878908ae14bc53c86e70dd218ac328855109da1da4176837a854b128424982a50bee0e341a386050a4119de154829b0ead166e6ea8d7e8457166c115827f0e31176632086af0f2516a630581fe8b370a1411544af8b5208c2115c14f029208b4254822a86f7285c3bd4241814228b2112c3ef0e6d0056112801504b609020a9c14b0292054c62d426384f614341cb8332844b00541498744802b098c00a84a109261724291871706f612bc2e4822514ed12be05b84ae84c70054131824083fb07f4396850b0e3d07f6286850f0f55005600a82b1029a053c15681fd04ed074604f81f6802b09fc09c81d10e89003e0a5800f002a053c07e8e87020107460a5800f002a053c14981d10296053c33b449f8c161c5223ac13d0e8d107e20f847517ce0c545ee447586060c245ef441f95b62b6417e8adc8577183c3b3426f87360ec20fec1fd04821d120fec2690232052c0078015029e07f2120c009002a053c0a48e4e844b14343a741fd848207467728242823b166c3b64051809e015c354401d8236047400c84c11c29002e14a827f03460894005826f083e10a4130822b0bb21e74361400b83a20a540d1827f1aca355c028801d0015029622884cc806300c4576810f177100c6083810b15b9007614a827f044a01440e6823103462d9425c80ad03fa00740fb400b88ea0564018800a80a3074434082951aae068c13f81cf02ae014437680a51d1d014613f81a3039e0a540e8862d097a2d946b286931b56014424f42258346074413f82950576089413082768f3b014c02c81f685770a540e8802f1b6a037a13acafd0576064c0ce8af683a30a5413f82b1027a1e741388023045a173c13a85c90b6616c42d2879f03a21e840e7479f84e2008c11580d1045a173c13a85c91d461e7c1bd856b1bf202b406f8631001a3a3a3cfc5630b921e7c6d3889507de222a3cfca6f1572152c55d479d84e2008c70c479b88be0bb4295440b8b8a10e430f4365887e036420182c50c8a190c344869506ca102c1d8479787d211ba072c0e50bfd16562cd859509491e4e1f48a2e8f1f14e474684d28e87116c1ec841109010ece1d98743142d1e3617683d68ae3162c2b884170ed91de60d187788f07068c054820f0ef307dc6b18363039d1db623085fa8ecf1114702475d8c0e0a1c2f0475581d628823a1c6950c9d105e29a8531094908f62f0840f082e17fc6b2823c8b2336946ec4495892a086424b848b0b211cfe113887b01b9039626f8d7b09f2039239ec58d14791cee27c84e109491cde217846e8e5f115c38647118c7e1b544ff89b100de1414532470d8522353c37089f10bde021c2968a6c898f0e7422683c288db1144263846c8e1311941a68531071901a625f85e48017002c03446ef80162d32376c00b1c451b8e0058b948a27002c28946c780163a5a360c00b1db1022e005808a8d73002c74e469380163a6a346c00b1cc9196e0058b988c4f002c4e046258016399a053c00b014d024e00580928c43002c71845978016165a11ec00b0479176600585d8803b002c00e459180162a322bec00b0b2115b600586c08acb002c706455780162ff2047c00b011d13660058dc281cb002c07244a58016129200cc00b003112b6230858b0bf51216219844f0c4d109e23f856c883b00b416b416d8cb609140b642bd883a0af40c98023007606744dd84270a9e28d2213c0231b8a150c524441d857a008c0c9818714610af615e80bd0aae136401182630b9209c420e89bb0b6e274c1c885b113ca08b44f1842709ba27b427989db096a271c1d484851221109e01189bb02f226fa20ec55709b216dc0c88023022a28ea15ec55709b20af42db84d9083a16c425684b5084e12be01184ae895b12b424d84f2895f062c0cb89ba895b18842688f10884f29bc53f8a6b14c6270c1d4831f11f91076011826304e216c4116437b804612b451a89f7036e29da15ec00b0aae136401185cf04ea1734131826b04e202dc20e80e70b6e15940a584dd094a365472084b509623bec05881fd0a5a2d8435a80f70afa0af41bd8a6f031628ea1bdc27504c6008c0e785cb06f612bc256831114c50dee1f8888c857b1054213837b04ea098c01181cf0b92389415e863f0c8a1924370862b0dbe189412685ef089e200c3098f0e8c4b1724312882d0cde1f5a312c5c915221f7c256850f0aa10af620a842706f609d41318023039e0af43e8457d8ff638942e589028acb136420e826b04e215942d582428acb01242b280630276376a2b2c5c90b9609246ed81390c29107626c85b709b216ac20e442389ba390220ec0b1083a108c1ec86d316c1155e2ab80231482062c53945578046290405e819113ad12be3ae8aae895b008c25784ad148912be0d981b1140d12b60da89ee890b155c25784ad0d8e1894286848489b3008c52584d9032227a226cc023149602f40c58a848807036409043bb85ea1a4a12fc26d04be08aa1c8c4d9004213ca1c3c00b00f63bc2175cef905d5) (q (ReplayFast.packedGroup 6 0x9560ee84350bbe103434d86770b8a09540df80e70f0e03ac3df87510ec6167c335440d8bbe077422880f7086a0ae415b87cb0b8a09f420686690c4e192436e86af18fe1a9c3dc4691864a04fa2efc69103ba114409380f7086a0c9434d867708de09443578641027e17dc71687b8897f0a244e482d50c9612fc2ef469b824e0c9409f868d81ee1a340ee469183ba1a140ee84350cee114412a872701ee077421a82b50f821d2c30289c5141219cc5508abf064e1b1220dc3e1083503de0ee843505720adc2e3844f040a0fbc34d869105221bfc34287490eb603dc383c5930cd51a460ee843505720adc2e3844f040a0fcc1f7879105720adc0ee844f086a171c102868503ba10d415c82b71c16171c227820507c21a4234dc1dd089e10d415c82b70b8e1a1c10242b381b20aca309c5e108221bca2f7c6430d2a0aca0eec3250f020c943da8325087617bc3e485c70c2618fc09c870708ae077452187290f8a084c77187608c270c942f787c90c261a6a37ac39f191917be1928781064a18342f7469b82721c1a34bc2ed068e394a348c6e50bd9184e15c82b70b8e184a2f7cde70ec104de231814b026d106e20d8a808bdb0bb42f785ed0a5a15fc39b468d87de0fa43dc85f70f611a1e1f787768d0b0fa41f787b085670acc15c842f076119de15c82b708a20812339c2b305720adc54b82048ca71194072460782721c2a1ebc325072a1c1a192c13d0ca60c943be83d70ed60f9415982b9087603641d886910d2e353c32486730f16290c24881230f0e1c6c12684450c0e19dc50b86f48ce70ae415b85c708a61a1a329c13d0eed0c961fc832483bb0ae415b843b03ba1242192c13d064a1e2c3bb83d70ed60acc15c80d907e210ec1d886970c92290c3198786864b0f5c09e876b0ca61dcc1c9813d0ca61dcc2e383d70ed60acc15c82b5056e04ec37a843f08ae187c342805d064a0fc43bb465387ae04f43b582b3057204ec37a84570e1a1ddc348843b07e21a3231bc72f0e21184e22b86868bf30b5c16a80051e3115d631b83b08adb086471b43d7827a0f5c09d86f4885b110415982b901b2128c5214413841e15d21ebc3d70c1e0f5c222840b87fa38121ebc3d708261a6c205813d0ef9102e2e282b9056e115420587b908821a1c31f87170e75102e22a82b9056e0f9c205867288270f5c34d85c505720adc22b841301d61ec421c86870c7e290a209c4570522184c1fe869b0b8a1c6432943d78c260ff434d85c508b21204208842d05da0f5c07384130522115c329441387fa184c2098459090210446ec85930ec9104e22c848105da1aa42088dd90826395429885f9016215b471784b506811cee521875a8ca70ae415b840d0ca604b234dc13d0f0d184e34d86130f0d1cde7098e548d37184c305869b08ae1e2a34dc60b0b8a0ae415b844104fa1a1c30f863f0daa19346aa85d30ac61a6c0838eb10f151a6e06881071d621d4c36887648ce71a6c3394719885a3812379c58b1bb11b1e28286188d73142c4d8469388ba182c240468d81b20ec2339c2b9056a03ac1e1465b84fe36fa081c2870af2040a32cc4db071518ae5a281851975189e15b82b90c3d0cce13e83328c4b014c35945e5888a1792263cb75098d18862278451106d165e52183ef0cb1039614b8283088e03922cacb1d030a329a2bec11315ad019e30580668117116c339400f801e022a2bac00f0e6d15c6007874481cb003c072456d801e18aa2b2c00f0e791576007873a882f003c20b4557801e1652289c00f0ae112560078494870f003c1c344e7801e1572252c00f0a25128600786c68937003c2ba4493801e1ae223ac00f0d250dee007868c854b003c32d42a1801e189a115c00f0c49029e00780a68403003c31041fd801e165a0a9c00f0af9053e007856c8297003c2b24149801e155a047c00f011d006600784a4802b0064007c1fd02a6003c0a5814f0292090c3ab80150c220dea0a4c00f029605240b081530b623c4c23a82010eae0a6c09f42018556054a0fec00f029605240b085ab02a7052c0a4815302fe062c625417d82fe062c57a4153801e054a0a6c58b1695003e05e80b50ed2128424d82af02fa0854007829f03de04fc536860f03fa1e1427389f4801f1da4157817d042a0a840a6800f146d05360a5814d0e321bcc3c48279040218fc716877482fb1da415282af001e059c115813e801f126c249814b029205f427985b70b560aa4007422b835e052c0a6814f029228042c8847504561e123b4c0bd029605243b4876d030a312a3b6c1910ed305240a58f3f161d17ee0bc8cba89cf1c6403a87708543052c0a682a11cc10656142819481171844141808a8997111c2f2423b979a139c2fd423782ae1bb2032c23b046e09da001c03f00ca000a25bc4b709b6132a0e3c5bd038e170a3b3c007000a04023a7c02b1bdd1d1e26b8d988e8b046c2ab82608e7b1b1c51b47378532068c0fb81690b920a2439b855702363b1a39bc2890b920a640d1826104421e0a399c2ed1c391bf6230858b0c0a0a842ff44c78dfa2da21f1c3e3098d100e21d84028e5b046471c444986261122253c265094d1b0e10386c28e3f0a4c6c847178c161cf231dc4b71d89094e28b863a83d30a3c0f4416584a6059235cc2990d71196e22f865a8d83072478541eb83d638f22bac29d0d81) (ReplayFast.packedGroup 6 0x138e3c28788897f138c6ca43bb8a16143c3ef407381ce021c29683ba808f011c346843100e61a6c39b83f307de2322039c395009e011c346813900e61d043798213050618441df84bf126a251c162820919911bce09c84010d5e19043568d4f08621e24228828d0df604b404380e70302164c12386c58c2e1b12039c07301d310c41e04073827203a4109807281d303a43088283077e22bc03984bf058a340a074c70f0fd101ce20086af0c821ab46a787851d6227c40748a710de61c4c03980028e1f232439a8738830329c443440478302013c30883fb05da1a3402383a101c20e545f780b102222cea0c0c04f0d1a0bb41fd8611074202c405a8b410682338c0c0870e8f1329c43f047858862113c1e082050f9d1db63fa884d08a208123a0c7f50e821ce446d470f9af232da379c40310911a362fb804e8c270fec1d0455d991e157208dc54d02351036232840c8a630fec37944958532125211ec605047909d61578274803b09a400e451392fe14bc1f78f3289bf0e5c46344d5810e024452c441b81420e8671384d509be0aa219dc4510dca19343578a4d1afe3ac44f8846f0afe14b407380870835013e387804f0f0a0e5c4aa404f8e1e144c309804f1d420e5445d881912d20a343468786809f117c17683fb1dc2162c3798a7d1c260aa41d08e55009e14c4277833b01320052309c3fb0e1e1db430987148d8b117c362478798be2f1c04387448a27144c3b6870e8f0b0e54387404794121c040238dd1190d1db61ca88bb12d2113c32b86e90cda08944b0461381421db2289c70f0c0a07fc12d8397072a255428983fb0c2515de53888768a2715dc28947838186000a3c0c3ef104d1df654886dd0cda10041f787ec8ee70fbc41a470f8e1e1aea39cc451086211c435786410d5a353c2018e2d00e6093437d812d01d2000a387c70f0e72230c2cb88bc8adf259c4be896f10ea113c2b747398efa1c3c75087730e711df63878781014228b43be87148f03259c2cb89608efb24ac3be877b08011df61f0876d1e691dee3578d510d7115be218856e8e1f1c3c0508a2d11551c3e38780a1145a3c141e0892c8eef29c44274775850a16622b7c0750add1dce1f783c112e11dc606c88f28edb0bb41a6476b87de264232dc50b1131191e731857b003115766e5855c8b33354432344d98502086432d8e1f09b203e42cc47458a5a389a2ccc5990c61133613e84cc8b2b16540cb87448c8f2e6c32347498a5e19522f9c52f0e09135617684d505da117c71385f31b4a1d223b4c54b1a651d960cd8b448ec713e426b853a8ec301b411b81d688ef044c56e434f8b9611da0a5c16701de04dc1a7814a8c3312c475f45f385da1aa21a6c45f07160e24709834d09be17ca2fdc4f90549011e208840f008d16262c481870326312a2c4c5fb1925083610681a305022f0430c457d8b1204542be44878916121a3adcb15021a2ba23abccd9023634ac2a28d30823715042a58d2c818f046c063475396b6074a3a8c4fb15011d2e1a0833d00420b723a4c4ff0a751d160bf8b0e8e7b075425e81ce8dff323c29d851d0dfd1cee19183171641047629a811c8e7310d420086af0c821ce41e088bd1486230a39cc971148625f239bc3950781030606082248e6315e474886ce86770cec01683408e5f0a146af47298432164c14c8e930c611c866ed8db08e37056420b42b7856e282238cc1590af613c46b947118cf6074a387c6050e291c361f7882284a700b46d640838a3a020c1c280dd04a60b4c00c470b82363a2a381c4b505b91bfe0d381d48df711444de46c59b4a0f7a33bc0f901e20052125c08d0495168665981ce84970864125451d8a3a145c00c45998b42166439c462b8cee18aa353c37513d60de22d2c5a5045d1a8e6fa84490e6233c20a5c0f50296136403644ef89de13c400c469b87e60fbc4c24691834e075a346c3ef12c1038e006800501c51a1e0668e84856f146c28a80188543119415085ff004214742bd82b68813123c6ce41c78b7a071c20485c28d0b19bc6e986a28c8f19043234677833a3ab2339c1c1038a09da1ebc491133d08862e6822084ab09546d740e587ae0b6a001c0e5000519a65328bf71b1d189e15e838286cb0fc41b2426f868e188c21582c304dd181e06c821c8bdf0ff434941019b6a1a04080400b841a002a2efc3ef1341167e1f788308b07039c2bf866b1145131676186ac895319ac790871e885b1194150440d8c0a2e5c15043d7800e0e92150c5ff0b060a82044c4a9045901de10c8c9e807f00fc04486411aa2039413e84411aaa049454880c3003e01da192c27f0573086452381dc856b15e43088f3885670be412ac00d074908163908a5483bb19343728a4d1d6215fc073866a81ef0a4c11c40e581ca03dc3c580e50eee081412a87150c0a0ad413e80e503ba1a1c71680d90bdd095607281dd04aa1a14357858105661dda15bc15909890ad6072878684ab03940ee8685145e1df2102c69101cb1a3409c82b503ba10d415c82b701ca10342e28205089a09542fb8702856b039420680f7085a1ee2072c59f0d1a03942cf86090d1a077421a832505720ad415b82050ce62afc55083270bee0ffa072c25503ba039420086af0b020acc09c86fe85670acc0ee40e58896039412a813907ae1bea2cfc25501ee04e4387440d8c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x4040c08e0312ee04fc3c982050d5e21dc6a888fb0d7225f449681538b920a1408c829b04322ab470f81a50af2386c7598153094218c20c0c013086204e479383c107d211bc1ef841311da002c0c04413827210c41e088b7014a20521efc4311e4e0f041f4846f0d5e19045388d5107be076c35c862104223b8a1efc4311e4e0f041f4846f0d5e19041ca83df0eda029427143df88623c9c1e083e908de1abc320821307be1fd4393824d1c5a236a1efc4311e4e0fa423786af1aa20294771868c87833c9c52a82050d5e224c6a882130d72253477189ac820310c4009846b089e0f7c09f811908da0fa423786af0c823544209885d072a0f0435c88e5115624ac14f809f0346083c0b385c9020100260048564882710c422783e908de1abc6a886410232160c04f83950d72104c2b787770b920a1c10c8aad0352144c2b244138826080610088f88b0710c422783e908de1abc3208a710536354408c839507821ae444e88c3108e0a1410c85910142059c0d28513094111b62278431072a29541e082050d5e22fc4388d51013e1ae44ba8413124d0f7e227843102720f7c1f4833308de1abc6a88583072a0f0435c846d0fc9160e218844f07d211bc3578d5106661ae42368431089e0fa423786af1aa20ccc35c839507821e143f9857784263b8a1efc139089e10c41ef857707de0e5452a83c1040a1abc6a888d70d7211b450a886287bf04e4227858314aa08141ef87db001620022c1c44f08620e5452a83c10d5a1fbc6a788590b063ac2080ce950201188648f88e3001622622bbc431099a17442bb8395078211b43f74577886211bc35686e10522317c6bf80870a5a0e541e08205116236ac43144cd899a252a26fc09d00be02fa199c2910e4d02961468726808f16644d64013808e029400983330dfa028c027841312450cce00980a5008e137c4b3844f0665137e6ef8968809f25a44368961089e013a199c0c112c102a63088700802704e402380a50bee004c41785f708a208440548225132102a6357893f12163b8c13f8219148e266a009c0a5008e0844009880d089e3b8c41680c1104d004e02380a5052a0844051843509be15dc1cb833b0c823544310852d01520ccc43c80130cde12444c746219c4a1c1407383e11c6624ba2bbc4df086a113c14a8471142a1abc6a8885f0cde004c49e44df886a113c77185931d861ab436a822508de0f841f982a9131e1584337887881d31f5c2488826814b03a40528047013e1e3a07ac6b911f103a61ca8047014a03d409c843109be21dc2bb850f040a01d4074864489bf011c05280f509bd144e2bc8eb289bf10c409c809f145a113c23886af0c82217207ac29f013e39e407a8a2d0346083c74744d9853236fa052c0a50d7513160688bfa8667028c71340a58bee02940238211052a0ccc26288430c220f1440344c584220ccc236c44f04220a5423686111dc60f143fb446d898a002c40243338bee0ccc228829508da184477183c511d911b610288990016247a199c2950026114414a83331dae09b40d18b5308d90cce228833283031abc3208180802314b400844c5840a1f7a236c20510cd0f7e10884c4814b029402343338d5a2952052c5f70ba207c405283df0fc2113c1ca83bb06650f7e05285f7001613342278806814b09f405242b784fa3bb20dec701081e104473185790506084c15b83c50b1e09942dd873109b60f7a07cca7100ea06f2027c2251aea1242023c0f91e06011c02780f908da17dc46a446d808e013c09c80f90fd60a4426c88c709be0fcc43e846d0afe039c456866b113d1366148878707de233a07cc43501f2013c09c804709b217dc41744d981f2013c02385f70ed6013c2fb80f9008e18bc49f80e70526164c318890a81f310d4147804f0272011c07c852f0f022f1a07cc28f008e195c1e086e9072e1944336851308a20a34097812d08de021c07c4047872a011a165c0c1111903a63448366808f03a41658047009e04e43f9827d0ef903a602785f7059603a4023813907f610c426c8471089e210c2cb862089b31ab435786e11aa21a34227828f0bd90b2e07480470862013c22884710d5a1abc6a78d5109b217dc1fd82cb04261bcc4f88eb1010e039c71946f391c6144442642cb809e17dc26c843108a211c43578d51008e1b14149843108a211c435786ad024e0b2c13f821916a6238c2cc876c8d8b1ae445a44d98862114423886ad1a9e03a414686fb025a021c07383fb1c6503e607380f888030fbc41b40f987c238ca074c04f01d2136407c84d9009e011c074840102721abc6a886b90fe51366218845108e21abc6a8804f008e03a42fb84d90d72238a26cc04701d2136445a843108a21dec23844d98862114423886ad0dc229342bf8d4f1d62039c027804701d219ac165c43108a211c43578d510d72229a07cc13907e61fa2074c04f0bee03a421883c10d3503a607c804f0bee011c165827f08021abc6a8864101d229c44a989b10de6084c32d42cb81d223b207cc4010d5e190402785f7052604e407c82cb0d8a0f1410984e281f3013c023813908021abc32085f7057a0b2c36282af0b260a4c31880f101f2086413f81390bee138c70d857102921d4c0ab84d88d8b10c41e088068597164c218862f01ce0b2c14686fb010e1b12379c6410b320602346c6b91085) (q (ReplayFast.packedGroup 6 0x242bb813e83f713d447b41ad814611d40fd41ab824e04fa0cfc0811425059e04b8e08828f1c2c1c340f98142059a035c2791b6500260a38009027221ca004c147027224a40a3806b013e145428985c9050e2ab40d481ab033e086413c850f01f2080c777800880d7051c28a806b118217744b28181888e0e8a035c181028e145446085dd12ca01ac0d6824080d711a414385c900d62ab228ac147027223da281c29f013e04642338a37068e140c21f451392ca111c07941818ba236046c14147827e144c0a38211052a18441e241478a26060409f86110e02111c0a3893a85070abc55e4181827e144c10c82830301144e09f84f58c222af21d1c6b1053702842338e0f0aba14aa120c447054613d20d6c0a1069d03ce04f8a2d08ce28dc1a3838d01e603b429583871b5e0e8c6c282d10ac901ae2e48447023206b410c8287053602840b38241071a03b42b3806b1b0a36f41174379868e0de2281c42b079e14aa27ac5c9087f119c08c83470142059c21586871b49109622b85e286f31c2c22f81d90a56157417b843e869f118422385c9068e383c295870b0e120bdc1c383791466105c2ab839f084a0d3a271c465099b028c753443f870e2d7a1dac09d00290d6621f85810c3e0d641d883b507c23ae225fc1a70a05126e20b8602811305640448e888933155c37a4471834a31620a3c8650bba22ca0a2c145028e199a229c27d08a63bb2236c52f0aa5113607f8c14886318941c640df9d66037a206c20f1ac50eee1fb8e2e872b33f46918319166d0d6e30583f90b161d0a14ec60b1bd1019e2c5806681d300840748923032b0494074804f0042004c14b860d02720f1407f80bd042217f449c819503fb2bcc0c28c0e832b03ac406412581d20084473410381b22412074c0e9024a040c0274125804223c46ae804e81d310d40098021009e03a44b18101024a06544b386af1aa207f4057886c83fb08640fe82850539065601080e911e1049607486ba81eb086408c80f5032a069c70d8573093503a609c8435002600840748125043209fc08086af0c820084523882d0e4e0934716898e824b10d4009802101d204043578d510c821ff439380a5049a227c092890900de02bc2ea86c710a103a64c980e9027220a2074c45106b5013e010804f12d20084027893f009e008400980e9072a20bc4ca87930d5e190448589910922054c4424395932a10d43c987270d5e09343208e2d132103a60098021009e26544cd843302021abc3208d5118fe35542b180d10da2242a027c0e9009e0084491404f877603a41ca8021081a104c0a9804e88270084478440d886a0ccc40c43bb81d20084009896281d304e4010801301d224e401083bb085e24da1ddc333101903a61ca8021077610d419981010d5a1abc37086410cae1ff43f5800b01d10eee0108013086a20a4771898d04220fbc2f988d0872b198c0098021072a0eec08086ad0dc21abc20689671246354408c8657015e23c445d886d04321a0414280230539103609c8394877704e44b14395886a00841ca8333020220b43578d510ffa19bc40687d7050a0d121cac44f0042004c1ad899286cf113c31f86410c921b8435786df1afe3af4238435b818226321aac14f08060d7c1aa8574829f18fc0a7864286a7360c46142519b2e18d425f86cc849708441e2423d852e084c1e2423b81d620220a7c69506a50406226879681eb04640ca81fd196502ce1428aac804303d40098021016610c422683e908de1abc3208a71086211341f4846f0d5e160432086ad04a221ba059c43110e20d9c53840218272040411e80f50042053c30483e9052e0e541e289c51412080c2078505016614b424c414f8202149c14b860d078a08440a783bb072a34ca0a7cde70825008611e81010496182414b8103078a27145048bff0422103c0a7823b0bfe008425e8588849704040098d5d049508f607a8431002608f409c835b11e90d9e322864100ea1a24357839514aa143c1b3423d88d608f409f435b889a0fa423786af0c821dda11ec0f50202004c11e843107d2113423786af0b0219043568a7104a2214a11ec4651da223a207ac0f506b61034080843100261aec151823d08da11341f4846f0d5e3544266425f8382097a11ec2850b9618142bc8a09172e145411e44cd8d7224aa250c0b5137111b62718974881b084c0808297050a0ac430681008497092c41d83950b2e20c21adc0f511ca11b407a810104260d6c0098101081a104c09c843107d2113423786af1aa21ae4402441388620fa4226846f0d5e354405286c4881b104c14b840c8827092c09c88008497114426640f58202172c23580f50432092c005872d027d092e20980f50202004c27a8101020610c41f4844d08de1abc6a886ad04320a1412581fd0b021904128896f053b3544320859c849710c435c851283fb172c1428aad034a0a7410c81191c3e05640ab81fd09422d2c12589b88a27230c052882089eb138c081897489c70e542cb896a81eb03d4236cc3d020103d6080843108da11341f4846f0d5e354420984e318ce03d2209c413020111b6080801308d9138e3fc80a5113909461ce8e2d08060364128446d91ea104e14082130c1a0efa1efc28503461a7439643c19122030444342518762094427a420586c22b320c0c2c90af23a02080c01308d6) (ReplayFast.packedGroup 6 0x71a0dcc5c30b760f340dc876706b10f8e009857b0ae611d479743d7890608c21accdb10dad0d160098ea9002604e423580f30c290ad603f82b485d709e421a812281e71724079412b813e0a7c08c820f03460a14095808116ca1de215fc20f03460a142aa40f3888e03cc28142b5805a0dd20ecc1a9147d06e6247848b0b4506062558aee8027004c039804701d206040108073002602a40dc83e9056a0d643a4837d106d06e607480a9056a040435786411aa2076415c837d03710ae641a84910fbd08f62e584651c4106e605787d8808f10d4052401380e600840c08013047a0ae410981b908a209fc21a81d9008e177c32b86e50b323bda023c46f0e92011c35742b9833e03a211ec02100e6060400981b908a203a405483c104fe08f421a8ef704f2068414685c50cde1b5436d86dd0cce198423982170d8631e4091423d886a114423786af0c82354405783d6837303a4054883b03721f6c13f82130b321b9432b883d03b3183411e41b984fe02a441d827d0342081c337850d0db61b743308473037235540a880d10cba203a0dfc66100d503de6a8833a80270ae40c0807304fe17dc1758433037e004c34d833b07de0fcc1a2893080270a3400985f707c2114413f879b010e04bc32686511aa21ba405785ed01ee0afa0dfc2eb0866004c2fb828d074e06fc04380e703b214b432a84510e0e03044a342eb84fe17dc00982eb051a11441f783f307c61ba4328812f010e04943cd898287c702a46c68ef485d7004c22f8451074e021c09281d90a5610d429682f508de195435782eb0426020437f43a7851a10d462f43a388a210d423786af0c822514248886686f30d9c09142b9830201cc01085f7002602a41bc82b5072e1d2432b86e51aa202bc13f80f705710e5e0098401106e290c06c80c10c86192420386950dbe0ec405789b105861f8428285da86f30ad43b983598e92210a1a7c3f30e190ae61f787d8856b10cc217883481070204238834703b237c4729801505ea020a150c52f0b350a1e286827b08d9065604081d2824b117c2e48447069e0de2077c45f1b9d01ce0ca80ef00421f8c03988a3024a229c21983331152357444d412581de00843f181950c22228421783331152379c44d407381de04940ca80210fc617dc454829100e6229c219828701e901ce01080ef0fc606542fb88a90522049400788a10b1e10bc1f78705037e01cc62f428787de22820cac89d01df00840c0819501520a1c15082b507de065405480ef11b60fbc13f82b9115d0ad6077843308a211bc15a83a70d5d0ad6228843308de1abc13f82b501ef084c2cc40ef88a2238c07780f711690a8614387f5089e065405487f301821fb2143c195015217dc3068287054208f41288513056b10cc228846f108a356c35742a1832a02a46ae88b4850f09fc3068297056217dc3f987ef086604043578d51015e084c3e741a58c8e16e202fc05f017d060601086ba81eb1c1470b8c5e81df1ab415a404f82da19f2010c04f004204e444e402181de04e401040ef8272060446180ef0302230c0d28847117a0df407a88be834b02bc36e8473092222f20c0c287088e15e44e283588153111c0544021804222ea077c8c5089e030445e404f8272013c07781810826020450988f908260284479837d0b2e23d41cb879b11dd06064278413094a23cc47c8dd70a29013e09c80ef11f6113c0b080ef009e23ec32b86e90cda1e4c23188f482c323cc06088f882bb043c0858bbe829b05840ae8b0a82972bcc0838ae481df03bc0c040f98412337a07ac2a300260534731814b0af6105a077c0e908d202847078535054603e41a3838900ae1c242e580ef050a02040d280f507463c7421f876705421c642088db10dda16944da84168747398c323814a81df03a4252834708d202841c482df054603e4073813901de0e8c3c986ad0d5e1a646a883e310de02bc4b743a392ea21c44b58e4b0cdd03be07484690142383c29a82a301f20d1c1c480570e1204e41d18e6301de0f2c3238417070e132c27a45678e3a089228ac5151c5915965b2851c8a030bd472c42eb8c823544175841b934e124444c42eb886a09f406085d50a1a22320c0c181009e14041478435027211ac797852d178e0f84175841b1e69140609c897d0142119c14d8f2f0a56372c270853b0a0215942ed872f12e20b6c1be861312ed15964be8565015e1b742398a4312e1159609c887688c7111c2e4846301420de228acd69015d144e1f483ef11ad13d610a80bf0e7e08c20a5c463014214ac17a851d0295132e06280dd096216fa1d1c4690546028429580f90f3605ca0a5c08101422a0c0a543598536132a0c0c18101d106960d28a3e85b30df444642c98a5a1a5a15ac22511b10a0e14188f6837b07ec0de4193856a064c0bc8cb8856b322c0c38c46830b06140c3819d1619061665c818516850906120819103262d0a120cc8b033a2bfa0fdc1fb0e760e520fdc311063a0c7c59241cd966e31141858b2c837b3cb459a4153806e0b6202fc06100be0052004c009033e054a062c0c51b79054e0de8139001207ec0de8153125106f60fd8009027e002c004813f042609040fd86f705920ad40de823d078a0734132828b0d9e034464880ff116624ec408894312a2252410484571d62171c3aa839d16aa19342bf83588483))) (q (ReplayFast.packedGroup 6 0x3c09182ed12f210442108da50bde395404382eb12f9048e007897907fa003c4bc816112de003c4bc8975037a048c2f7412781b210ec1f3839d08aa0d52091c00f12ea0f9c0758979088611f44b38c3501b210ec1f38455024e03fc11a8a3d1b6215fc5f58a1b0eaa053c126812283b737b46e641bd801e25f40de882103b61ba44bc845b0522285c32686411afe14b429788c30146383c1c68967085229c4495820110e9076e32882c0837b003c09d897881eb0d4c4be4075801e25e422186a50586259c17d82d505ae1a3c6a9864b0916001401681bd10ea01d45bb8acd064203d20dec1d3041e05c40bd419b89622f220b0c13b1041049616b868f005a2b2a07accfb0d1e2dca079c4450c1e1202074c5cd0b9e006206bc92d124620244958457056d030e27883fd0c161c5c702842d0c66104414582a3052e14c44958925124e202406c823b1199030638b88aa815f096c1bb40a7809a0be2052c00f1072210471d87f0813302045324073837a07ec0398395062a3412039c3211e19017e0078802808f25741f2896e8043116c21540138a1a142c436400f80be003c09c8021089e004c13e856711e5008600781390131004e007813911f2003c07480f30025003e052844f008e003c1a48804801f011c07a807301d2004c0518021001d01ce00980e9069e1f4413c88010f261abc3208e2d0ffd011e05280f50026011c2b0844f018209f421a801303b6029c1b380d701a627fc05486d5015e214a023c0c301d2004c03983ef07e6011a039c0a5018610d403940c3886a0294199844f01d2004c0ed8917069e2154061822512190296052880708a20d2c052812507de244a092c0a5002603a448f834f10b609e421a819b01b2244a07ac0990ff210d4074801305220ccc47a83591e6a03d204cc0a511f501ce14880f501d1011e1ac88fc804314dc2804013804201cc04c8047002610d40b087fe8133011c00980a5100d011e0398013008e0264219833307460cec3208d550a5e1d240848e248133011c009845101820294489404786fa10d4009804701320584488409981d2111c2e48013068e0e8c077845f024a1c2c0438099070e00541d38d8507de0fcc16888fc874710d40b0890c86fb004c02380a506fa247c07484470b9202941a380ef08be0494385808701320e1c00a83a71b0a0b4434d437d814a24620b0c3ef0e9102961be8021014a03a400987f908a212940b040a5814a0df627180e8814b029432980e8814b004c0108073086a17dc1d180a510021144060890c814b02941be87fe874720140528916872f02c4000437984ba3ca21a7c0810a3e0a24206434b8182244a1a4c0c10ffd0bae4f8852d1c7d0b6603c83b48597009c75742bf887639aa0fdc3e103f50ae6011867284c7123c24c424b80fa0afa077c09d01dd086e228842483d701cc452407980f211c20eec26d0ec10766263803a835306a45b581b50a0d06a664284f719c1066e22881d908dd056e76186d4820314344cd40f785220a3446240c38d5a353c75886af0c8210d413c82eb1e5601c406180a99a9e171c14881450005025e0f58e828127196c44240039d62000c4f840778eca06440cd8c9280bf004c03b846b0016017c09f407780ee03a203dc34909dd01de02f846b027e004c03b82950c1a092a03bc09700ee01ec0498451086a0f0419982d91131024e03d807708a2025c0498435015202bc36e866d044a04044d040a9935a176420d409380f601dc04b8451002610d4108809303ba3b0c6a886ad015e3bdc2374093852210d4393809304f6143424283ef1281024e77b83a280f701dc2288097012601ec165889880f71144009829504fe025c03d821904c607745a9872b1aa21ab42b18225086a222c13e85d280f7025c03d8012814f10cc13e837880f701ec22880c110c1024e73180770026025c053809308a202a405786dd0cda08944a340a99dea0e8a053ce630026029c049c4950b26098c00c85cf0125029e04b8013086a01ec07b80ae80f70e8c1f783f306b2260a03bc27f012e017c21a80a7015201ec3ed87df00ee040203dcf27086a01ec0ad88428153029c04b805f002602a422782630352086a131c27f0af61ca2053c05f012e10d40538f2710261f4c03dc0af0dba19b403d415b82b60ae413d850d090a0fa42cf40a780be025c054844f014e086e3ef80c10fb1029e22781a900be025c21a80a701a2056c6aa82b882b7190432486af0dbe08940578834814f117c1a3857b089e004c14a827f00be3a24118826d0436056c053879b1c9a0d3c2968bc70d7a098c40941a99cc6025c02f8013086a11d434b834f08de1abc3208d51015e0ae2054c05f012e10d41cb8842812f03a4054805f0d7501ee1128101106101b60d48097069601ec036416b816e2c2a049c21904220a5413f871f0cd605ac0b480f101260e1c00d435981461e6a1a2c21909b207ae011822c83b33ad4357405f80be03a20e3c32102570c2468c405f80260d146c18013025615b410c8345053e027c02f80bd146e119c79785330a5607ac6d48d910b0e13bc315405f80260a7c095809f043230fc2b68a3708ce14ac0768da9070e076402f41b99bfe124a0aec5b50461052e233852a826b05740a5412b802604ac1a2801307c628dc0dc81350ece36c41eb4135826a027c295879b0796) (q (ReplayFast.packedGroup 6 0x116c24080990d4a02cc09d81c5042607240208047017a02d410784050d5213840a580c31032255445d89611c5e0696146828312c5030e05e80990d4a02cc05a8405029604ec0e282130392010402380bb041e080c17980c3034a205a061c0470a160d0c71784eb01860ae415088be834b09f40e487471172255c255828d01b2257c09b88ef097e162c0d2414b85f61d1c039413792b21154075821c826704ac1838b3c807b00f430d84ca82570734067831d060a2cc2067c321063e04aa04cc0b3088602d405d820f0d7e29b46c780991466070c0e585170aba105c365834708b6033c134860b0859033e27080e908860db4273855b0abe09dc0f785ba8167084c0d5839b026e136410989dd001e0a1405a814b05de02cc15180cf03861592067c21313ba04dc26c80b502960bc403c800f01660a8c11b84a1050a02ec79b81d7018a097a059c13709b202d40a582f105de083c797879b068e01e410989dd001e0a1400480bb0c2a0a6c6e58c8f0a762d7c79b81dd01d2069c70f841105a21b2c19380b303ae04cc00a85a3019e08a42dc413789b2003c14280b50176083c10986c1027e119c797852b09c204dc14d86910a7504de26c8213001e04fc79780b508ce14ac27080790e120a8c2508f1d026e398c323851d15051366109800906af0e341be83e30a160d5a0d5c213035507360e68c4506460c3468944cb86120e62259c25b1c51125611a82488893125435184490eb10f261e4832713c112ae22b8eec89332b6456e831315c1114e40488ab124a0a34141892685730f9c45e845312e108de11b82b8854325dc150881c892b1a8c24a831505fa2cc224acb25061233d2244c06518e91216222875c80cf0fe473180670b1617042de84b3082d11c60a48618855f14340fc42a799da3ba46744241827604e41bb422782ae1d4a0ddc64b0e21007e285801e82df002419d4077842201da069c29504fe08640dc822c815312e4116407784060a9c1578213085e02a40a780bd0176003c004807702a2089c0dd82b71e6e39ec74f860109f6103c1ba4077885e0024212850d00ee09046f584dd04a205ba03bc00900ee35b463b40a98152143400484248153084c0048139085e1094214827900e319bc4fa81f90daa01c406980a888df122c74c446d8886188a0c0c181177a043c57841818216041c5714101830204540898ad480b7016c2fa8309062a33e2049c0930a1e04020a2c00b00bd04be28581f8803f09f435c81f913ea1b5400f8d4f028a04b43c1812e8237046c3ab85470a9e350a235c2250d720e8a12ec25d1ca1118e04080dd0cf60652141c45501d6181a007c00f05050026007800888a3003c648444f801e2af2223c00f1dbd10fe0078e70886b003c3af4433801e1c92217c00f109510a600787f0884b003c46f4399801e0e6220dc00f132d0fd600783f48827003c4ce440d801e22ca203c00f11d5100e007893a8803003c49943f7801e24a21f9c00f129d0fbe007895087d3003c41943e5801e250a1f1c00f12d90f5e00789a2879b003c4d243c3801e223a1e0c00f130d0ed600789a88763003c4d543a7801e20921d1c00f10550e7e00788108737003c40f4395801e1dfa1c6c00f12f10df6007896486ef003c4ad4369801e1d321b3c00f10ad0d96007890686b3003c4874355801e24521a9c00f11ed0d3e007891a8697003c48e4349801e219219dc00f11290cce00787dc85d7003c44142c9801e21ca161c00f11110ade00788d2856b003c46e428b801e2302112c00f107d07ee007898883b7003c4bd41c7801e21020dec00f1331058600789ae829f003c4704127801e225a091c00f131503d600787988107003c47f407f801e232a03acbdf17da0c045f34047801e25e4023807507f225d203ac00f12f2058400780eb08aa011c1f0812312ba25e423f80750c9a193c2c0863d0c5201fc4b7839d087603641d88303022d01fe1f083c3073a25ba03ac2c11cea03d2023c08300ea25d4091896f008e01fa041c00f00ea25d44bc813b01d6208203fc00f12f2116c03a89750276208406c807f029e37b40418a1b068e049c4b3414f801e01d44bc813b0246036403f882108b625d40a78a2714522eec515812712ce110c1a386a7085603241c3414f801e0364410897908b625d46e680fd143a286450d80cd024e12244b340839bda02745dd8057071101fe61481db17d501d6091895d00ea25bc1f8807f12ce0b141c98cfa80ff003c03f897900ea363a03fc00f12f225bc06c812312ba0fc421d813b104201bc05b84030c7e190c34a8083088601fc0a7839b1cfe0ec45f5831515bd053e007897908b229640fd408392de01bc4b3839306c901d64b7800f12f21164091895d07e2036433d8075057a06f41008a1917d62d445e5822517b6053c0d8864b17ee0da41b68875000e0ad41cf851d01062b7c17a84d7038d0896007897901b2048c4ae83f108b201d415e81bd040202f402e8ade8403187401b8668837b02dc347803306d60b6c38584b51b7a2fc45f5832115bd053e0d481d310e9048e007897902460fdc0a787331255053e007897902460fdc0a784430276208407381bd03f71a4c4be41bd859238920a7c00f02460bb44bc83f7027620840a7878d1bb214c4073857f0b2625f47588ddb08ae0a44328874b0dd202c43a285f0829f) (ReplayFast.packedGroup 6 0xfb40708de100ea040c1c986f0813b008c0b282610272002422d819f0136172404e82d901620fb45e880c301e60ff407085b5002a03f403f810307060e4c066803080b7016c00a4107820e04340858ade82cb04e40ad80b702c9059e26b865882cb0024144809b0bc2116c24080230b6a0fe41fe807f0d6a2c2a0adc60f001103f600a80fd0d66107a0a6c4d7071504e60cf81390a360b720a5cb35021a2bb209cc2890012067c33f85e48247027c09f4119889e0a5c1e240fb8bd2113a07ac0d910a5033e2f380cf16ba06cc5b840cf836206d463840c9892608c202ec05d0029020e1a080cf002901fe19f8449002901461628014802f115c2978d8d002e081c373866502c9005600a837700fe257c06489590b52096c132829d1172182c38a8717095a162c1fc89570106257413e8e2d0c921b7c534835b0d26255439080510bba175c07d88ef10d6158c111871b0465032600a807f12be0324041895d0d7207c436a886b0482353c61e88171cea22e2064c01512aa00541bb8443076e020c4ae844104fa01fc4af845d0b96255c06c83e71c5a18fc3218d4f0d2a03d408c82a311de08f4137860b17fe10b434986a1074a12f406484ae81eb005440b837700fe257c22e8e75099a22e2041c01502960dda03fc01506ee01fc4ae83ed11dd01fe1208015102e0a441bb801f0c6e255200ac13d027200240fd8241074e03d400a807f051a03dc091814d18f60f0450b83af0105053607a8241074e00240fd801500fe03dc306812282970fb409e88ee8293104420c40fd893203f45ef832117c503f618d831517d901d60a480748197185c123824300ae032c07e414982922fa417e8be282930c1c1898bdc8273248409e84008267153c6a2404f84320a4c027412b84fe197208ec60d078903de2208287007d03b613d82c8819f073409580cf02662cba01ac13d0029007600e8366802b00d409c805f002a15fc2c6859306aa24041a540d399ca14fc673409b888a002200ac211002a00d409c813d0012017c04d8b9306cd026e1a7801d0136134c1a5409b82b626c2032c2910439005600a8035027a113a030c3331c4a049a00ec50d069d00561088065003a0ab400a402188860d1c010401d8532026a00ac13d0012019401a8015000e007403080d280cb07cc63540618422005400383870036007401a80ed18e6084414c81f7027a002409c852d006a03dc01482cb00c214146b682bd00ca020c306834b09da04742cd805e823b062c3ca8c0281ef084405f40ed802a001c1c3801d027a0024108803503ea03b406e82d105a613440a640ed9ada053200ec2990422068c2b881490442358c0e7873d06c606b200ac035003a087c00a806d01da052410640ed827a0024069c34f06ce07c41b2401d8422007409e81390a5a0a6401a8243048a07cc07382770b96017c712834a806b0844005827f0bd203dc076871f0cd600d40f9814b045216c46288274806b03b438f8169027203dc254866b0422086413f829902ce19dc2b580350036034a076c13d001208442f481390016047411f80ed06760ccc192860d024d052e0b48219045a279c1a2411d81ee04e410885e9053239742c98a610b562c2a07bc27f042217a410c85a504fe0864117865d04220a6438f816906ba06e2076c0ed043219ac13f85a501a20aba076c66b027a002409c822501da18340b040ed8afe0a4452686e90b26194450b83b481af008c10a406985aa192c034405b80b617d459582fd16650306060810d022a2b9a060cc0102162bea059c13b013d028606c8358813f04e4059809f01820b2204fc13900120d5c0598139013e11a406b83bd07c5027e04f80a108ce0a6c02040d78142010204fc13907ee04e406b82c9053e008c0d181d1013e05a451b80ed094e05241ef835281af02cc09c80c18cde1b742398a4307c502ce09c809980120e32020c023010214ac05f85db0656118a011c21301ae011c04c80b30276083c0d7802300821c5c4924041903603dc4b8801f0ede00fc45d401f84fa12ac00f40238426035c023827d013202cc09d8a430c921b7c08e8213041e02ec05a80b30276026401180d7008e09f452186490dbe02f4060814b0c7e1b846c6804112ee1c5c229404187f201041d0896912be01741c983f11669052e54888ba8183290c32486df0c7e353c13e811d050639d406080f6823b2a4440c40d7816604ec10983ed17a21dc42b183ed11e604741f686430d2a0afc06b411d88760fb471687f9049a0ecc06bc8f50187116c1fc80f280830fe430581ff095a162c08e84b317920aa45c784b90b71008e04c80b30276083c10981af0082008c45d88190ede183c023803f0c1625a201fc52f1b1a38945bd803f0dc9008e01180b3008204ec10782130fce030c46280f7003e183c023401f88ae171c00f40c38166182c02040238166010423f81c50382072404c813b017a02ec10782130406030c023850b0c16008c06b81850296060447d41858ff2060626281f8829714bc147850b026f3634255859b0dce093c0c38b80804702140118229030212242d881848187179411486a505e6044c08a8ad915ba0d7c5644041816604ec0e282130392010404c80bd041e011c06183f907fa04dc02e814b103222ec0d289608297142c1c98b38826f255c45c881701b20a3409b40c38166)))) (q (q (ReplayFast.packedGroup 6 0x496050819f08fe0782042c105083a1a3c3258d53020602840428125032a11fc0ac4125883a192c16a84c300762ce409281b701ea05a60118168820b0384081841d05aa122c0f1809d1676054c08281cd185e34a47988d1683c7354c081809d1a5d07865bb8d3706c2348a042c0851685056659a8205167d054e08880150346075c5ef8d5317d9052e0a58d091a5207bc5a0414b8296340c0eb8b2a8297059400a8b3a80cb258440c80d908ae019206fc14b01be11f463d847b027a04ec04d840f0822054c08c806b0b2616f42b1804712e2296475541539a5234240f781dd03562d0469c8d1d017a12dc671818b1911052e06f84431dfd03de5cf8b9d02ca2e82021c0431986334c0f78b1481e300d409140df813e000c07b809b0432103c20880670b261854335871f04fe00d4078861707aa16cc06f8f0881ef17a409f4089850a0222057c09f073e02bc06c83e4815f027c00483f308a2101c0fc850d0692000c282850b0806020405781531b4e158c21a82850c5a05640ea840d034e03dc1f784610296155c24d41338a9a04ca0efc443017602d45328a330e12148a0cec1a10d09064e22c8d4f09aa27c20a1c58505da095c27785331a95031636587230c4502ae5d881f11749010e02181d702ca2c42021cb13002a3302000c04315ee000408a8c528087010c0008c53021a044c5fc80c51785010e0218c4c811f02ac1074043828600ec0478397016202dc5c68b5906be010c1768c4e8087010c0df81f682870edc1cb40ab8d3e084a047c00118a6023c62781c10075023e01d800118a605940ca8c4d136e3152000c1df0002313c1978af70326067462a4001811e313401d819305be01fc0a180010156064c62a81e1011a1a0a0f0c19318aa078c3388db70992077c61d804503fd02ae0558b588287023c0c982df00fe0edc626803b18aa07845c6804305d2050a0f0c1df076e064c62a84c901562d640f186711b6e07ea047c1df0326315419a8af70216043c5fc8bc3006e07841fd808e83c300ec05f854906e2315a0efc19318aa077c57b819f0075077e0c98c55007607740e18c4d189e0f7425d854918ad06fe3458214832716dc62d413792d2035609e80028133026406a81e503be303206acb8303c22e2204ccc071826079c5c24085966e0d845674077845e39fc646406b87d204f440d400f9a2a06d467f4003801e021400180090046080c223809f00d60b240b782eb0666084403b8233051a049c297813680d7000c004809f001e021406a841b044a011c108807700d608cc04c40db84e6032206ac02300060024223823d087209ec06d409789c23c72042c3f7000608f4004802300ee027c04b808506920fcc06a8439050e06f206ac3f3086e0a1c1f740998cbe198437086db1b1a14440b0409788d60e8c19981bf0db502160118349047a008c00480030422111c29383f3001e080c03b81a1087209ec2ea86db0cc21b0c0a885c5051a1b543338217052e021413f8c6f0a5a119475b86030326169c04b400380060264011800900060cec11e8077013e10ec06c82251e2e18fc6a786e11cea36341da806702c1000e11e8023013e000c11f80d484833794118423f8a1a0ccc1468433050603dc1e18067024d036e06d85d481ab09f411e84390baa1b7423980d481b71b742398e2c81ab38b411e400380ee000c04f839a800708f40118077059219bc36a8d4f0a1a07e44fa80d501b60a2c1ca84e30006076a11ec023047a019c1f1823700ed08f611f823d07ed08fe11e809f042208fc14b860d0bfa02f40fec45101fe07f211fc077004608da11ec00f00460f8c01a8077046608de04f800907ae0b0c1f483cd08820a1a119c60d04a108b636c8433024e00fc19942298762071c73a814e84471bac349422183b206a40e080ce843f019c1e1421585f60e62109c2fb058d083e17d83f483ff0bec17341fb85f60b8a0fbc2fb05c9005618c801483eb13b400a41f3863600520f8c317002907be18a801483bb0c4c00a41d7863e00520e8c3eb00290736187801483970c3400a41c9861600520e2c3090029070e183801483830c1400a41bb860600520dcc301002906d617f801483570bf400a41a585c200520d1c3230029067e1908014832b0c7400a4185850a168201ec30900790606011846282db008c23841698d1e06ea0a9c0230329052e24e826282930dec242800881d303a4377411b896a054a033c11b093e0fe438b860b00ce17dc2c5835b14d2052c6ed87210cfe1dc40a48bf517de2f946ec8165862200520a5c11b07f2182c2c585bc80cf019c08dc5f70245019e305806682330fc400a41078c1a0462069c11b0eae041c0694139879e0f441b641078eae150c2a48cea8203044c08a8df915b9018e0838100801b001c0068062819b1d6c08a8c10812b052c08a8efc80eb13a426e807e80e701cc1a1801480d302540cf800901360a2403a80690c1e102a04ac00908b62f442da80f280fb0fb40044075804601d403e8289019a01fc30b8b0a80fb0a2403a80cd0046002403e813b000a116c01581cf04ba099c5e880c301e616d411a839702da0252066c07d0046092c6b181a31d960eb204ec393002901d6004845b01e600241fe800908b6026c144807502b612042da85e080eb002422d80f300120594011809d08fe00540cf80bf0272) (q (ReplayFast.packedGroup 6 0x48c0088001003a18340c58011147237f410480111472027c0018009006e12c46b6852309fa377401d80d70852053c2a386f8803b28e4004818b007615342a38c951ada325a000c0111472000c0048001003a12c4293846f1ada0d442798331004a329c6778cdd19a2133c02280b4804b004419c83370662000c2d885ab02f2326c64c8c9d194632941dc80250752023a00ec0111472000c0008123001202f40bc8a4f194e16c400e827f1e26031e6598231018e063205ec0111472000c0008179194102ee04f80ff000602ec2db80cc808330e457885b7022a30ca008c123008200d405780111d9a0fba008c09f002202f40a28332817b027c00482250006143405e89f48023000c0088e248083000c020825901aa16ac12380e70e3e027c08b805e81df027c00480ef0449035600180fa8083027c02080670c1a07f2020c105013e03f406d85b7008203540a8822d0819035600180d4808302bc08d80fd013e000c3ba864d008210a4758814e808303f400187750c9a027c104857d01a207e4282850b073e027c21f812d02523ac42258087008206f208dc09f015e0e7c08bc34b0aa207aa06dc00301b5041600182ab0b2903f600483f281df05842a8842481b70ac413f844e81af00240b782070849035606b80d50001035e0cb817c81ab05e40c88b028177027c0018451089902d60df81fe80fb0f8c09d806b08b601f40378081015a03544378e0f12e214e445e8207033a02ec4b7407d87c604ec03580b512e218dc03e896e816b0f8c2218a33016a08ac49240d587c618dc4b785c9068e110c22d80ad1c1e14b471280eb12d603bc0a3407d80fa23ca05ec06f075902ee0a488f2816b182c1f140a183520bcc428409383ae07040b28b1e80f701ec0498aa903462732049c1d7032a275203dc07b13a10246148801e80cb01940b281f119a9019666081951989015e1488282807b04640e88412801f003c25b8003007a32140c58ce0807b000c01e8165198e062c632403d8076000c0c58cd6801f00f40078165038233da01ecd251a0e06ac68d403782fe062c623403186de051a011c02319f62c840e58cf08047008c00a81bb1a21008e59681b51669004e0b281ef168e11fc59f40038062008c00980d510e225ac248863f024a20740018977124e00dc14c823911e900de10188bf034214bc0f44003800600c400980d50e2e249a009c00300ae02f401b8073077602d40118093007a149c00980911b4a1d1c17b83cf1be6025405081528027000c01b8057017a01cc00985ab00ce0eec049803d08b20f6407380a1024a03540118105026e0194023403780ae000c05e8459006e108405d80d70286376206bc093007a028402b8003006e108405e8023012600f4293801301ae11641ea85ab0105035e1bf86cb01ae34dc69385431a7502ee05e80b50046024c01e852700ae004c1a682ed0176035c6928b3f033e043c69b811b17e5035e0868113022a2bc457183d30cea046c2df40bb812600f40504037800602d46dc82ed017a024c01e80d50176046406b84b512c2027401b40d7800602d46dc82ed012600f416a40bb80ce000c02b80b51b720bb454080bd012600f405d8dcb05a902ee35581ed0d9605ea01ec0030046110c1a380b5017600f41ba40938006183c009c057000611645128093088a03540238023017a0354009409380ae14a400140138a4e004c5a381151a7901ee552819f156d017657081c315b5015e1fc8002806f01740fa8b368063069405e8003006e0ff4011811700fa00c4293816901d60edc09281e1046a36c416b807b00fe015c07e810f164e05645a1407b8906057201bc0bd0126000c03d8031022e01f40b4812501aa008c050807d0a4e03ac1db8037022a2bc201bc07d0a4e03fc11a803700ae373406b850900e5035e24180db01ad00de11a80368127000c03d811700fa00c40ef816901d60edc0928093046a050401bc0370e06020a0a0c3b7024a045c0b480eb00fa077c01880930046149c02b8dcd034a050459f41a58062045c03e80a08127008c2938c29012630ca03dc3b7022e05a407581df0062074403d802300fa149c0d281b70127024c29f8e24836f06dc59f41a58046149c0508d2480f717e403984db1e3a306c61481ef15dd00de1fe833c8063000c08b81df00fa05a40758125004602d405e80bb006200dc01eca651b9229b201bc3fd01ba35f4039840900f500c61a883b71b1e19ec01882351b620902018c1d1076e19ec0f18da1000a00dc359803102ba308c5778b87034a00f20f1c07d03c630a42138c2e83c701f40f18c31084e30da0f1c19f15de109c57941df822e01f4011800303be0edc09280030e2e03fc305816901d6008c08b807d0a4e028461c41e1817a2bc461681e1033e07142fc8d531849078660e80bd185a07bc57841b7838a346a08bc0d502d2045c02380d50ee203ac22a821d052206da08bc1b7000605a40f083fd07c203543b880eb0582193c31e805d022d078615d8002836f035400188fb0e2e23920b4c16901aa049401187d500fa011c28681f9024a03640354169824a03543fc415983ba07cc59c41539bee07bc0eb8d06824b04ec001410586a202740fa805d16722cdc0c48b8e814303540118013008d021608180a101c2354c325868f020a02140a98169024a03d4287847f1a49) (ReplayFast.packedGroup 6 0x32c464084dd1bde035c2798b8f004a009c263861901ba0bcc4364065800601940ee8cc2813b34e468481dd1a51004e68380131a4901a607380690139039e0348d44813b35242a28cec80d301a429e854b19dd01a66a3854119d1012660f81ab185d007604e81028013007400484b100921b2429280690a41007631c801101d2007425c80e6803b004431c80f3097601cc245804d05f212f40ad8527003a000c0088073016e00942c9818511c903ce31c801101ce03a6325807281cf0134058804105f2039c0348525093a17ea073c52117921d42004c01101b6094c00440db81d2036a071c0e701c503c605880a881df02cc24a40939bf22faa011c0230126008c0778b2303562cba077c023038a07bc67940ed8a9e153469b40e981da065407440ed81da07040b28cf481db33f40da8d1281d3036c0e481f119e103363708d7f0a5a0332073c0e70382059465f40e7999606d4660406580ca337a071cccd19a606ac66140db81b633ec67981c31a09036e06d8d110372348a06dc1ab03ba346206bc03b035631b2000c46d0001004e009800081ab0aec00040d184460002066c1930001031e5e78000818b047c000402180420002061c0c3000103061b98000817b03cc00040bb8402000205ac3ab000102be33480008117022c00040a98d7e0002052c7170001028e7028000813f101400040998c660002047ca6d000102365128000811329a4000407994ca000203bc6eb000101c61fc800080db116c000406187fa000202fc45d000101563058000809f11f4000404988f20002022c443000101060c48069090d00fe15381330ed234ba01ecb490a8e2cea01bc00108860d1c0518a6d1b720cb40624025827a000200ec4b1097216fa00bce47022a0552008c47f0001002e6c780008013000423f80828003002409180010081002600081eb00160024000834e8017002c000809f00bd002e0058001002206bc1b4803f0695002e008800302460a0440540018246007400580010006005c2f482930c6219f42d68e430c2e020a00bc02501fa00dc00b800b013e002432686511aa21ba435c846b056e36340de4037804a02bc01e8eb107dd0076012800b0022000400180e701de1dd4372864d008a007463a816b006d007600b801d00220a140018009043219dc044856b044d011604f80a51d6208a201bc011006e055c001800b0002027c07f8c75161602c43098248807b027c1cf4037802e004414280030012074c12e80a90ea500960018024802f048c0018017004b0a5c08e4017804a002c00b828d0522053a00bc025068e00440008003006e060401e845f1cc6147417a8e530712023400b403d83ea002c0008003001201141ff803d01f2109201bc02500220204005800309be00dc02280fd01de039c02740458436002c00880030eea1b943268a17076229e415a403780021e6c17683fb01620d02012c00b0022000404f8003001208940838429038e1dd421f852f0dca02942f5857f00d603640fc8da70a0a158c7368180803b01e4008401781622c2a005c0110016048a008c001000600442828009088e034c296801701e2138c04f80af00c214340124011802200dc00e80170146000c05f809f001203c409f829501b6066415685231d463a7c5198415018e101a00ec017016e007201bc011006e005c1a98041806a101a01bc017003a01b40af80a3013e04fc16580b7052a09fc5af80dd082a1aa402683dd18821b8c2618cb2803b027c0018009075a01bc09f89f5006a0fca008c01d002e000404f80030012149c008803501a614b40578037075a01bc4fa8024806f00dc00e809f002e004400180090002149c069852d006a02bc03085371c82082c0c38ca0806f007404f80170022000c00480010a4e034c2968035015e01841058ce4804b08947128160802300242938001013e000c023839b06fa18540ed80ed087a33b40088d44803b005c0008003001214e4271852701a5005e091801d013e002400b8429084a00940a7827b0a1a01c2012c003052e18341e281ea802f000c083801d013e002400b82250a1a1b640fc8151073e0344095805e802f007413c80170a1a07e406c8236802f002407e816101de0a4c07580170b260ed200ec42f013e0ccc146843300120cec01f8127013e0ccc00e864d142e087a00ec009067609f43208e2d058500462a285528003000426e80030246004401a81711b2a0094071844f09ba36547a2801c804b17a42d5866a8023048c00084dd013e000c2118b63171635dc33c8295000a01540088483006e00941e285b70b5618341ed84510176030402085410366018201bc003001212c40cc8522804b000426e867900aa108c09180e3089e00762db80628023000426e8679000a2e2c5b1812300060024140800b1b5608340b180810335000601283f70002004405885590502009405b8003006e074c0e78267056218342d88763003a10340578098806f000400880b10ab20a040128003016e1864130863b005600dc1368267034e0f142d885ab00ee03a427780af09ae092404c840c806f004425b80010162156414080b70006075402282b1052e00da022c001002202dc001828103aa12dc05885590c1a00de3b1838a804b004405b80010006048c14083bf052616ac6358d910c76073a00ec09f0092362411884068003))) (q (ReplayFast.packedGroup 6 0x2e000800b018202b4017400d80c201c4002800d00fe1ad4007400d816e00140058007800e0184038800d0d6a003c0308071001a001c001804d1b5e0044053400f80062c2a003c06100e20034003800e80230104069400780c200341c78006801f1acc36985b71bda04d2006c00500c2003c00685b7002602cc00685b70b5e16d4007802500c20f8400880eb047601ac1bc80d9018e00544104011801a16dc2d785b5001e0094038892712c62074052837912ee031c148801f12e9003600280610022003200ac0eb00d620641ce8439148601442514011800a018400d400f800a0184008805b00e20184077400d80220062002c061000a003420e8d531dfe1874042800e801b00440028061002a03c4006401580c200146d0803301161c8c03c4005803a01c403085f9004200145fb82bd0029008603880610bf2011417c8daf092e122c04780e50c4d007603880610bf200746d784c1011d0076030801d000a1adc6d080110b75007603880610bf21ad433d802502e60f240028bf71bda12bc00e8015059a239200ec27104d61392009c049184d003e009800f17d207145f6400f8026003c0cf8be6800f007457c800700220032003c3cb1e3a025c2fc848b011e0b6c0038130803b000c00e807f079605cc78e8d8b012e1ad42b4848b078e06b401380b3019609ac0108011000601040344027803a01fc1e580b301fd007605980710929006e008801b0356077468f4019816a0064697400d804e003400e81c51689009e6978d17039a2cea00ec1c30019006e05a8cf90386342a00cc1b91a2d005603c802100660b6c247848b0565004e02e8adc801f07340e18adc801b347c0cf8b3280130034004802d083a02dc057400d8012000c00680bf057a00cc34782db1b4202a4047848f00f6008412a836b00da0bdc018400d815a000c006805300360e14004806d070202ec007804500f202bc00382bd08563b0409c8062801f00240018d530c96034a006c0ad0012020c25a82d50012020c25a808b00f2135c27c800d0032017c02a8099011a2d5a006c003075a1d8a004c015001a000c00780b7016203dc5d7800b0a9a2edc0048bb4801f0054006800f174e2ebc0f78ad2801f003c01180030086005402984c1015a002c00e814b00121534009401d804618945538095079e052c0278382802b003c00e80b3004e00a400a80530982189404a8113022a0f3c56e89cf0706038406f8b908053007400680b10052044c5bf4027803a003401180b1175a06d45d2401d801a000c0b281d7003a008c0218ad1070a151c594401d8382059400680b11746009c0898b7c801f0034039800f003a05940ca80b1175100760078073001a02c4055400f80e6003428c8073001a02c45d981dd174d003600e800d013a003401a801d00ca003c0278d85001203b2007c0b700550036006802b007600946cc801d000602dc005800905e606a40e9886c801b00ac00686d3018600d400e80870006027c044819b0172003a006c03b1b320074006800301c6012c0bb8c608097000c071803b1b320074006817701ad00ee0438166806b00ec015801d006a003201dc00d003a000c66981831a4500d60438035029a000c6698d991c5500d60018cd3096e38aa017cd6d011d00ae001804302fe003200ec0870006007405f801502ca075c015811315b100ae6fc810d15d5005600180bf002a37e404a401588ee00540888bde803b0074017803500b201d40da804b005600ea03ac11317bd0166001811317b100ae01584b704922f9c0848c20809705dc0064035805e007408980a0805f0074014c027021a314460c81b5184100760b281c1003a00a4013810d1b62305a013c0291bc1007600681650006044c0bf8bd6801b021c02c800d003a009c0b2802f02262f4a017c0291b6204346044027803a044c5ea80291b620434605401d803a32a400a8b06803b05940eb8b04801b000c03a816503ae00340398023017e1ad4036802f022637e456c400d80ea06540b2800300961d3c08c8093019e13742118def09e62e3c0068d93006a009c246816d01ba032400e8bd7178a2d3c0d8886e819f044c5f14093805237ba03ac0750232024c08980a1021a00a406781f11b6230aa067c0291b623062050cbdf03e22fb2049c74f0096000c26e84231bde13cc5c7800d1b2600d4013816d03b221ba03ac003017e040404a4059810e000c06780751962016405f8b35021e024c04a405989d20164001874f014237bc2798b8f001a009c014816d1d4a06a407a8bea81431d3c01d800319a6063c6914075819e021c06d81dd03de01d40508cb500ca1d3c0c58c828143033c04380db03de01d426d84b70006039c6f784f3171e009c01480a081cf000c64e818b1885028630c8ea501ba028203ac00300e602fc584807513a6274435a806d005e0f3c6fc802115be00747318ea5054a006423a84ff01be05d2017c063005e39fc1c883d881b7033c04380031956036c05f8b230216043c60d8df917c1036e27480031986036c2a78d0481b71d3c0018def09e62e3c006818d004e186406e82f3035222045f040cf8006036c01180cf1956320426e8def09e62e3c01280270c320374179822110d9033e07380230006036c0d58caf190213746f784f3171e0094013861901ba0bcc067886c81cf008c00180db19f6) (q (ReplayFast.packedGroup 3 0x94059800f00de02b404081210c7e353c00980030faa21dc160879b10e1000e000801501b210ec03781210c921b7c05b80250cde011c0ad800f0006002c194803e8027004c0074015804a01f2009c2cf05a20342005c00b022a0052005c083001612d472d803900250056041800b096a000c58e8b3b007a15345a380a3013601145e4401380ee028a004cc2f0026000c60a800500120054198854f186d0056009800501620312009c005002d004600280d4801f0014004400d8476249a005c33d0045001e05e8005800e00140308071001a0004007800b094a00dc3b1400b801a001c002800a801f0d1c03684310115) (ReplayFast.packedGroup 2 0x401280b300ce029402a800d01fe0022000c02500da001c0238005001609f40018001004a0364716812f0c7e25a4066805712c5002e0018001004a25c40488960800702cc035800101b2009440c812f0022011a000c0250022011c000850513621b742398a4300f90006002804516be005421d80d90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23226 : (runProg 6 (evenMask 217) (s23226,get4 s23226 0) p23226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h56 h64 h72 h76 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u20 (R u12 Z1421 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1427 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1430 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1433 12) 20) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23226 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5241 u26 26),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,Z6078,Z1200,Z1200⟩,⟨(R u45 Z2297 45),Z7313,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3261⟩,⟨⟨(R u72 Z289 72),(R Z5474 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1528 93),Z6486,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),(R (R Z7545 u64 64) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3647⟩,⟨⟨(R Z562 u76 76),(R Z5615 u26 26),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,(R Z6805 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z7746 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4228 u106 106)⟩,⟨⟨(R u20 Z995 20),Z5759,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u103 Z2016 103),Z7054,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z3023 u27 27) u60 60),(R Z4535 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5266 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),Z6214,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),(R Z7362 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z5514 u26 26) u106 106),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1594 93),(R Z6599 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z7573,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3733⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5653 u27 27) u32 32),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1837,(R Z6840 u104 104),Z1837,Z1837⟩,⟨(R Z2781 u120 120),(R Z7790 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4336⟩,⟨⟨(R u29 Z1044 29),(R Z5842 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),Z7111,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3045,(R Z4593 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5306,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1407 u92 92),Z6380,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7493 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3452⟩,⟨⟨Z406,(R Z5537 u32 32),Z406,Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7644 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5687 u27 27) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1869 u104 104),(R Z6868 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2844 56),(R Z7831 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z4417⟩,⟨⟨Z1122,Z5982,Z1122,Z1122⟩,⟨Z2209,Z7202,Z2209,Z2209⟩,(R u124 (R Z3103 u92 92) 124),Z4691⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5447 u27 27) u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1487 93),Z6454,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z7524,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3531⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5580,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1773,Z6758,Z1773,Z1773⟩,⟨(R u113 Z2613 113),Z7668,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩,⟨⟨(R Z932 u84 84),(R (R Z5718 u32 32) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1940,Z6952,Z1940,Z1940⟩,Z2942,(R Z4495 u27 27)⟩,⟨⟨Z1155,Z6018,Z1155,Z1155⟩,⟨Z2242,Z7250,Z2242,Z2242⟩,Z3207,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5247 u27 27) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z6090,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u45 Z2303 45),Z7322,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3294⟩,⟨⟨Z314,(R Z5489 u106 106),Z314,Z314⟩,⟨(R u93 Z1535 93),(R Z6538 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z7551 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨(R u12 Z569 12),(R Z5623 u26 26),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1825,Z6811,Z1825,Z1825⟩,⟨Z2742,(R Z7753 u64 64),Z2742,Z2742⟩,Z4236⟩,⟨⟨(R u20 Z999 20),Z5781,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7064,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u124 Z3030 124),(R Z4550 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5279,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z6267,Z1353,Z1353⟩,⟨(R u109 Z2326 109),(R Z7370 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R u103 Z346 103),(R Z5520 u26 26),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1641,(R Z6606 u104 104),Z1641,Z1641⟩,⟨(R u49 Z2525 49),(R Z7589 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3741⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5658 u27 27) u32 32),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1847,Z6844,Z1847,Z1847⟩,⟨Z2785,(R (R Z7802 u64 64) u104 104),Z2785,Z2785⟩,Z4351⟩,⟨⟨(R u93 Z1082 93),Z5855,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,Z7131,Z2150,Z2150⟩,(R u124 Z3081 124),Z4604⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5424 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1411 u92 92),Z6388,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2381 u78 78) u106 106),Z7497,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3458⟩,⟨⟨(R u65 Z441 65),(R Z5544 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1735,Z6714,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z7651 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3852⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5693 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1905 109),(R Z6880 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2852 56),(R Z7845 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4443 u26 26) u106 106)⟩,⟨⟨Z1134,Z5994,Z1134,Z1134⟩,⟨Z2223,(R Z7207 u104 104),Z2223,Z2223⟩,(R u109 (R u93 Z3141 93) 109),Z4707⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5453 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1491 93),(R Z6462 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),(R Z7530 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3591⟩,⟨⟨(R u12 Z513 12),(R (R Z5592 u26 26) u27 27),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1789,Z6767,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z7677 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3885⟩,⟨⟨Z979,(R Z5724 u32 32),Z979,Z979⟩,⟨Z1956,(R Z6974 u104 104),Z1956,Z1956⟩,(R (R Z2968 u26 26) u60 60),(R Z4514 u32 32)⟩,⟨⟨Z1170,(R Z6028 u64 64),Z1170,Z1170⟩,⟨(R u12 Z2249 12),Z7259,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3232 u64 64),Z5225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5253 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z1235 72),Z6152,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2314 109),Z7336,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5497,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1569 29),Z6550,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z7555,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩,⟨⟨(R u12 Z580 12),(R (R Z5636 u26 26) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1829,Z6819,Z1829,Z1829⟩,⟨Z2754,(R Z7769 u104 104),Z2754,Z2754⟩,Z4252⟩,⟨⟨(R u28 (R u20 Z1003 20) 28),(R Z5801 u106 106),(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨(R u103 Z2029 103),Z7086,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 Z3034 124),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5292 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1357 u92 92),Z6352,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2331 45),Z7377,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5526 u27 27),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1654 u92 92),(R Z6616 u104 104),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2549 113),(R Z7605 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3761⟩,⟨⟨(R u80 Z755 80),(R (R Z5665 u27 27) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1854,Z6850,Z1854,Z1854⟩,⟨(R u103 Z2827 103),(R Z7808 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4376 u27 27)⟩,⟨⟨Z1107,Z5954,Z1107,Z1107⟩,⟨Z2158,(R Z7146 u104 104),Z2158,Z2158⟩,(R u124 Z3089 124),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5434 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1472 29),(R Z6418 u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R Z7504 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨Z459,Z5553,Z459,Z459⟩,⟨Z1751,Z6738,Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R Z7659 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3866⟩,⟨⟨Z883,(R Z5701 u27 27),Z883,Z883⟩,⟨Z1924,Z6910,Z1924,Z1924⟩,(R (R u56 Z2862 56) u64 64),(R Z4463 u26 26)⟩,⟨⟨Z1143,Z6002,Z1143,Z1143⟩,⟨Z2233,(R Z7214 u64 64),Z2233,Z2233⟩,Z3158,(R Z5209 u26 26)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z5458 u32 32),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1495 93),Z6470,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7534,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3632⟩,⟨⟨Z554,(R (R Z5599 u26 26) u32 32),Z554,Z554⟩,⟨(R u103 Z1798 103),Z6774,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2668 124),(R Z7733 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4208 u27 27)⟩,⟨⟨(R Z985 u84 84),(R (R Z5737 u32 32) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1969,Z7004,Z1969,Z1969⟩,(R u124 Z2973 124),(R Z4518 u32 32)⟩,⟨⟨Z1184,Z6050,Z1184,Z1184⟩,⟨(R u12 Z2257 12),Z7272,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3237,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5259 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),Z6206,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z7354 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3318⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z5508,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1590 93),(R Z6572 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z7568,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5642 u26 26),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,Z6824,Z1833,Z1833⟩,⟨Z2777,Z7776,Z2777,Z2777⟩,(R Z4326 u32 32)⟩,⟨⟨(R u28 (R u20 Z1007 20) 28),Z5810,(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨(R (R Z2052 u8 8) u39 39),Z7091,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3041,Z4569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1401,Z6368,Z1401,Z1401⟩,⟨(R u45 Z2335 45),(R Z7391 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3384⟩,⟨⟨(R u72 Z391 72),(R Z5532 u32 32),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6632,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z7618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3767⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5674 u27 27),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1864,(R Z6858 u104 104),Z1864,Z1864⟩,⟨(R u103 Z2833 103),(R Z7822 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4386⟩,⟨⟨Z1117,Z5974,Z1117,Z1117⟩,⟨Z2197,(R Z7180 u104 104),Z2197,Z2197⟩,(R u124 Z3099 124),(R Z4671 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5441 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6430,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2409 109),Z7508,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3496⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5570 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1761,Z6754,Z1761,Z1761⟩,⟨(R u113 Z2603 113),(R Z7663 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩,⟨⟨Z927,(R Z5711 u32 32),Z927,Z927⟩,⟨Z1931,Z6947,Z1931,Z1931⟩,(R u113 Z2921 113),(R Z4476 u27 27)⟩,⟨⟨Z1147,Z6010,Z1147,Z1147⟩,⟨Z2238,(R Z7230 u104 104),Z2238,Z2238⟩,Z3195,(R Z5215 u106 106)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5464,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6478,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2471 80),(R Z7540 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3639⟩,⟨⟨Z558,(R (R Z5606 u26 26) u32 32),Z558,Z558⟩,⟨Z1815,(R Z6798 u104 104),Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z7740 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4216⟩,⟨⟨(R u28 (R u20 Z991 20) 28),(R Z5745 u32 32),(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨(R Z1974 u104 104),Z7017,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 Z2985 124),(R (R Z4528 u32 32) u106 106)⟩,⟨⟨Z1196,Z6062,Z1196,Z1196⟩,⟨(R u124 Z2274 124),Z7308,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3255,(R (R Z5236 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5242 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,Z6080,Z1201,Z1201⟩,⟨(R u45 Z2298 45),Z7314,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3263⟩,⟨⟨Z292,Z5476,Z292,Z292⟩,⟨(R u93 Z1530 93),(R Z6490 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z7546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3651⟩,⟨⟨(R Z563 u76 76),(R Z5616 u26 26),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1822,Z6806,Z1822,Z1822⟩,⟨Z2731,(R (R Z7747 u64 64) u104 104),Z2731,Z2731⟩,Z4231⟩,⟨⟨(R u20 Z996 20),(R Z5772 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u103 Z2021 103),Z7055,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3026 124),(R Z4536 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5270 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),Z6216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2323 109),Z7363,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5515 u26 26),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1595 93),(R Z6600 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),Z7575,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5654 u27 27) u32 32),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1838,Z6841,Z1838,Z1838⟩,⟨(R Z2782 u120 120),(R Z7797 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4342 u106 106)⟩,⟨⟨(R u93 Z1070 93),(R Z5845 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),Z7128,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3051,(R Z4596 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5312,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1408 u92 92),Z6382,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2357 109),Z7494,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩,⟨⟨(R u1 Z408 1),(R Z5540 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1712,Z6660,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z7645,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5688 u27 27) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1870 u104 104),Z6869,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2846 56),Z7833,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4420⟩,⟨⟨Z1125,Z5984,Z1125,Z1125⟩,⟨Z2211,Z7203,Z2211,Z2211⟩,(R u124 (R Z3104 u92 92) 124),Z4692⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5448 u27 27),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1488 93),Z6456,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z7525,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3536⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5586,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1786 u39 39),Z6759,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7672 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩,⟨⟨(R Z933 u84 84),(R Z5719 u32 32),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1943,Z6953,Z1943,Z1943⟩,Z2946,(R Z4507 u27 27)⟩,⟨⟨Z1156,Z6020,Z1156,Z1156⟩,⟨Z2243,Z7251,Z2243,Z2243⟩,Z3208,(R Z5222 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5248 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z6118,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u45 Z2306 45),(R Z7324 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z321 u8 8),(R Z5492 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1553,(R Z6540 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3689⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5624 u26 26),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1826,Z6812,Z1826,Z1826⟩,⟨(R u56 Z2748 56),(R Z7758 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4247⟩,⟨⟨(R u28 (R u20 Z1000 20) 28),Z5782,(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7082,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u124 Z3031 124),(R Z4551 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5280,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1354 u92 92),Z6268,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2328 109),(R Z7371 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R u72 Z380 72),(R (R Z5521 u27 27) u32 32),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u80 Z1642 80),(R Z6608 u104 104),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),Z7590,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5661 u27 27) u32 32),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1848,(R Z6847 u64 64),Z1848,Z1848⟩,⟨(R Z2786 u120 120),(R Z7803 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4352⟩,⟨⟨(R u93 Z1083 93),Z5856,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,(R Z7136 u64 64),Z2151,Z2151⟩,(R u124 Z3083 124),Z4614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1412,(R Z6400 u64 64),Z1412,Z1412⟩,⟨Z2382,(R Z7500 u64 64),Z2382,Z2382⟩,Z3460⟩,⟨⟨(R u65 Z446 65),Z5546,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1736,(R Z6723 u104 104),Z1736,Z1736⟩,⟨(R u49 Z2586 49),(R Z7652 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5696 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1906 109),Z6887,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2853 56),(R Z4447 u26 26)⟩,⟨⟨Z1136,Z5996,Z1136,Z1136⟩,⟨Z2224,Z7208,Z2224,Z2224⟩,(R u109 (R u93 Z3147 93) 109),Z4731⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5454 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1492 93),(R Z6464 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z7531 u104 104),Z2435,Z2435⟩,Z3596⟩,⟨⟨(R u12 Z519 12),(R (R Z5593 u26 26) u27 27),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1791 u39 39),Z6769,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,Z7678,Z2628,Z2628⟩,Z3886⟩,⟨⟨Z980,(R (R Z5732 u32 32) u106 106),Z980,Z980⟩,⟨Z1957,Z6975,Z1957,Z1957⟩,(R (R Z2969 u26 26) u60 60),(R Z4515 u32 32)⟩,⟨⟨Z1180,Z6034,Z1180,Z1180⟩,⟨(R u12 Z2251 12),(R Z7265 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3233 u64 64),Z5226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5256 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u72 Z1241 72),Z6154,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2315 109),Z7339,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5498,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1580 93),Z6552,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z7556 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3708⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5637 u26 26) u106 106),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1830,(R Z6821 u104 104),Z1830,Z1830⟩,⟨Z2768,(R Z7770 u104 104),Z2768,Z2768⟩,Z4313⟩,⟨⟨(R u28 (R u20 Z1004 20) 28),Z5805,(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨(R u56 Z2042 56),(R Z7087 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3035 124),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5293 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,Z6354,Z1358,Z1358⟩,⟨(R u45 Z2332 45),Z7378,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩,⟨⟨(R u72 Z385 72),(R Z5527 u27 27),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6626 u64 64) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7607 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3762⟩,⟨⟨(R u80 Z756 80),(R Z5667 u27 27),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1858,(R Z6855 u64 64),Z1858,Z1858⟩,⟨(R u103 Z2829 103),(R (R Z7811 u64 64) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4378 u32 32)⟩,⟨⟨Z1108,Z5958,Z1108,Z1108⟩,⟨Z2159,Z7152,Z2159,Z2159⟩,(R u124 Z3090 124),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5436 u26 26) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1473 29),(R Z6420 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z7505,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3467⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5554,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1757,Z6741,Z1757,Z1757⟩,⟨(R u49 Z2590 49),(R Z7660 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3868⟩,⟨⟨(R u20 Z895 20),(R Z5707 u27 27),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1925,Z6918,Z1925,Z1925⟩,(R (R u56 Z2864 56) u64 64),(R Z4467 u26 26)⟩,⟨⟨Z1144,Z6004,Z1144,Z1144⟩,⟨Z2235,Z7217,Z2235,Z2235⟩,(R Z3181 u64 64),(R Z5210 u27 27)⟩⟩,⟨⟨⟨(R u14 Z265 14),(R Z5459 u32 32),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1496 93),Z6472,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7536,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3633⟩,⟨⟨Z555,(R (R (R Z5601 u26 26) u32 32) u106 106),Z555,Z555⟩,⟨Z1799,(R Z6778 u64 64),Z1799,Z1799⟩,⟨(R (R Z2677 u84 84) u120 120),Z7734,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(R Z4210 u32 32)⟩,⟨⟨(R Z986 u84 84),(R Z5738 u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1971 u104 104),(R Z7009 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 Z2976 124),(R Z4519 u32 32)⟩,⟨⟨Z1187,Z6052,Z1187,Z1187⟩,⟨(R u12 Z2260 12),Z7273,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3242,Z5233⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5261 u32 32) u106 106),Z35,Z35⟩,⟨(R u93 Z1286 93),Z6207,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),Z7355,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R u72 Z332 72),(R (R Z5509 u26 26) u27 27),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1591 93),Z6580,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z7569,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5645 u26 26),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,Z6826,Z1834,Z1834⟩,⟨Z2778,Z7777,Z2778,Z2778⟩,(R Z4327 u32 32)⟩,⟨⟨(R u20 Z1008 20),Z5816,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2083,(R Z7094 u64 64),Z2083,Z2083⟩,Z3042,Z4572⟩⟩,⟨⟨⟨Z88,Z5301,Z88,Z88⟩,⟨Z1403,Z6376,Z1403,Z1403⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7489,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5533 u32 32),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6636,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7622 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5675 u27 27),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1865 u104 104),(R (R Z6862 u64 64) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2835 u120 120),Z7823,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4388⟩,⟨⟨Z1118,Z5976,Z1118,Z1118⟩,⟨Z2198,Z7181,Z2198,Z2198⟩,(R u124 (R Z3100 u92 92) 124),(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5442 u26 26),Z141,Z141⟩,⟨(R u93 Z1484 93),Z6432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7511 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3501⟩,⟨⟨(R u14 Z477 14),(R Z5571 u106 106),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1762 u106 106),Z6755,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2604 113),(R Z7664 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3877⟩,⟨⟨Z929,(R Z5712 u32 32),Z929,Z929⟩,⟨Z1934,Z6949,Z1934,Z1934⟩,(R u113 Z2927 113),(R (R Z4487 u27 27) u106 106)⟩,⟨⟨Z1148,Z6012,Z1148,Z1148⟩,⟨Z2239,Z7231,Z2239,Z2239⟩,Z3199,Z5216⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5466 u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1509 29),Z6480,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),(R Z7541 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3642⟩,⟨⟨(R Z559 u76 76),(R (R Z5607 u26 26) u32 32),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1818,Z6799,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z7741 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4219⟩,⟨⟨(R u20 Z992 20),(R Z5746 u32 32),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1975,Z7039,Z1975,Z1975⟩,(R u124 Z2987 124),(R Z4530 u32 32)⟩,⟨⟨Z1197,Z6064,Z1197,Z1197⟩,⟨(R u124 Z2276 124),Z7310,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3258,(R Z5237 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5245 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1202 20),Z6082,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2299 45),(R Z7319 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z298 u78 78),Z5480,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1531 93),(R Z6492 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z7547,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3653⟩,⟨⟨(R u12 Z567 12),(R (R Z5618 u26 26) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1823,Z6808,Z1823,Z1823⟩,⟨Z2734,Z7748,Z2734,Z2734⟩,Z4232⟩,⟨⟨(R u28 (R u20 Z997 20) 28),(R Z5773 u106 106),(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨(R u103 Z2022 103),Z7056,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3028 124),(R Z4546 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,Z6246,Z1341,Z1341⟩,⟨(R u109 Z2324 109),Z7364,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u103 Z342 103),(R Z5516 u26 26),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1604,(R Z6602 u104 104),Z1604,Z1604⟩,⟨(R u113 Z2521 113),Z7576,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3737⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z5656 u27 27) u32 32) u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1840,Z6842,Z1840,Z1840⟩,⟨(R Z2783 u120 120),(R Z7798 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4349⟩,⟨⟨(R u93 Z1076 93),(R Z5846 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2133 u106 106),(R Z7129 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3079 124),Z4600⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5419 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1409 u92 92),Z6384,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2358 109),Z7495,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3455⟩,⟨⟨(R u65 Z434 65),(R Z5541 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1723,Z6676,Z1723,Z1723⟩,⟨Z2574,Z7646,Z2574,Z2574⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5691 u27 27) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1894 u39 39),(R Z6873 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2847 56),(R Z7836 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4422 u26 26) u27 27)⟩,⟨⟨Z1132,Z5990,Z1132,Z1132⟩,⟨Z2212,Z7205,Z2212,Z2212⟩,(R u45 (R u29 Z3115 29) 45),Z4703⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5449 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),Z6458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7526,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3540⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z5587 u26 26) u27 27) u32 32),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1787 u39 39),(R Z6763 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),Z7673,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3882⟩,⟨⟨Z936,(R Z5720 u32 32),Z936,Z936⟩,⟨Z1946,Z6957,Z1946,Z1946⟩,Z2952,(R Z4511 u27 27)⟩,⟨⟨Z1158,Z6024,Z1158,Z1158⟩,⟨Z2244,(R Z7256 u64 64),Z2244,Z2244⟩,Z3209,(R Z5223 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5249 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,Z6148,Z1229,Z1229⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7328,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5493 u106 106),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1567 29),Z6546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z7553,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3690⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5632 u26 26) u106 106),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1827,Z6813,Z1827,Z1827⟩,⟨(R u56 Z2749 56),(R Z7762 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4248⟩,⟨⟨(R u20 Z1001 20),(R Z5796 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7083,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u124 Z3032 124),(R Z4552 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1355 u92 92),Z6274,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2329,(R Z7372 u104 104),Z2329,Z2329⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5523 u27 27),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u80 Z1648 80),(R Z6610 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2530 49),(R Z7596 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3758⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5662 u27 27) u32 32),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1852,(R Z6848 u104 104),Z1852,Z1852⟩,⟨Z2787,(R Z7804 u104 104),Z2787,Z2787⟩,Z4362⟩,⟨⟨Z1091,Z5862,Z1091,Z1091⟩,⟨Z2152,(R Z7137 u104 104),Z2152,Z2152⟩,(R u124 Z3084 124),Z4616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5430,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1468 29),Z6402,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z7502,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3462⟩,⟨⟨(R u65 Z447 65),Z5549,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1737,Z6724,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z7653,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3855⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5697 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6903,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u56 Z2856 56),(R Z4449 u26 26)⟩,⟨⟨Z1140,(R Z5998 u104 104),Z1140,Z1140⟩,⟨Z2225,Z7209,Z2225,Z2225⟩,(R u109 (R u93 Z3150 93) 109),Z4732⟩⟩,⟨⟨⟨Z244,(R Z5455 u32 32),Z244,Z244⟩,⟨(R u93 Z1493 93),Z6466,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z7532,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩,⟨⟨Z550,(R (R Z5597 u26 26) u27 27),Z550,Z550⟩,⟨(R u103 Z1796 103),(R Z6771 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z7681 u64 64),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z4196⟩,⟨⟨(R Z983 u84 84),(R (R Z5733 u32 32) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1967,Z6994,Z1967,Z1967⟩,(R (R Z2970 u26 26) u60 60),(R Z4516 u32 32)⟩,⟨⟨Z1181,Z6046,Z1181,Z1181⟩,⟨Z2253,(R Z7266 u104 104),Z2253,Z2253⟩,(R Z3234 u64 64),(R Z5228 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5257 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6156,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2316 109),(R Z7342 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u72 Z328 72),Z5501,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1581 93),Z6556,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z7560 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5638 u26 26),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1831,Z6822,Z1831,Z1831⟩,⟨Z2769,(R Z7771 u104 104),Z2769,Z2769⟩,Z4314⟩,⟨⟨(R u20 Z1005 20),Z5806,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u56 Z2044 56),Z7088,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3037,Z4565⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5296 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1359 u92 92),Z6356,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7382 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5530 u27 27),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6628 u64 64) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩,⟨⟨(R u80 Z757 80),(R Z5671 u27 27),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1859,(R Z6856 u104 104),Z1859,Z1859⟩,⟨(R u103 Z2830 103),(R (R Z7816 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4381⟩,⟨⟨Z1111,Z5962,Z1111,Z1111⟩,⟨Z2161,Z7153,Z2161,Z2161⟩,(R u124 Z3092 124),(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5437 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1476 29),Z6426,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),Z7506,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩,⟨⟨(R u14 Z466 14),Z5558,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1759 u106 106),Z6748,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),(R Z7661 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3873⟩,⟨⟨(R Z908 u26 26),(R Z5708 u32 32),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1928,Z6920,Z1928,Z1928⟩,Z2893,(R Z4468 u26 26)⟩,⟨⟨Z1145,Z6006,Z1145,Z1145⟩,⟨Z2236,(R Z7219 u104 104),Z2236,Z2236⟩,(R Z3182 u64 64),(R Z5211 u32 32)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5462 u32 32),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1497 93),Z6474,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7538 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3635⟩,⟨⟨Z556,(R (R Z5602 u26 26) u32 32),Z556,Z556⟩,⟨(R u103 Z1808 103),Z6793,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,Z7735,Z2681,Z2681⟩,(R Z4211 u32 32)⟩,⟨⟨Z988,(R Z5741 u32 32),Z988,Z988⟩,⟨(R Z1972 u104 104),(R Z7011 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2979,(R (R Z4526 u32 32) u106 106)⟩,⟨⟨Z1193,Z6054,Z1193,Z1193⟩,⟨(R Z2263 u60 60),(R Z7277 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3246,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5262 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),Z6208,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z7357,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5510 u26 26) u32 32),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1592 93),Z6584,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z7571,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5646 u26 26),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1835,(R Z6828 u64 64),Z1835,Z1835⟩,⟨Z2779,(R Z7781 u64 64),Z2779,Z2779⟩,Z4332⟩,⟨⟨(R u28 (R u20 Z1009 20) 28),(R Z5838 u106 106),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨(R u45 Z2084 45),Z7108,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3043,Z4584⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5302,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1404,Z6378,Z1404,Z1404⟩,⟨(R u45 Z2337 45),Z7491,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3434⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5535 u32 32) u106 106),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6638,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7626 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3829⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5678 u27 27),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1866 u104 104),Z6863,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2841 56),(R Z7826 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4400⟩,⟨⟨Z1119,Z5978,Z1119,Z1119⟩,⟨Z2203,Z7183,Z2203,Z2203⟩,(R u124 (R Z3101 u92 92) 124),Z4676⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5443 u27 27) u32 32),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1485 93),Z6434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z7522,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3506⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5572,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1763 u106 106),(R Z6756 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),(R (R Z7666 u64 64) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3878⟩,⟨⟨(R Z930 u84 84),(R Z5715 u32 32),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1936,Z6950,Z1936,Z1936⟩,(R u113 Z2933 113),(R Z4492 u27 27)⟩,⟨⟨Z1151,Z6014,Z1151,Z1151⟩,⟨Z2240,Z7248,Z2240,Z2240⟩,Z3205,Z5217⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5468,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6482,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2477 80),(R Z7543 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3644⟩,⟨⟨(R Z560 u76 76),(R (R Z5610 u26 26) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1819,Z6800,Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z7742 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4220⟩,⟨⟨(R u20 Z993 20),(R Z5752 u32 32),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1976 u104 104),Z7043,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2990,(R Z4531 u32 32)⟩,⟨⟨Z1198,(R Z6070 u104 104),Z1198,Z1198⟩,⟨(R u124 Z2285 124),Z7311,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3259,(R Z5238 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5246 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1205 56),Z6084,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z2302 45),Z7320,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3293⟩,⟨⟨Z300,(R Z5488 u106 106),Z300,Z300⟩,⟨(R u93 Z1533 93),Z6536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),Z7550,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3663⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5620 u26 26),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1824,(R Z6810 u104 104),Z1824,Z1824⟩,⟨(R u56 Z2736 56),Z7749,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4235⟩,⟨⟨(R u28 (R u20 Z998 20) 28),Z5774,(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7061,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u124 Z3029 124),(R Z4547 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5278 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,Z6266,Z1352,Z1352⟩,⟨(R u109 Z2325 109),(R Z7369 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3331⟩,⟨⟨(R u103 Z345 103),(R Z5519 u26 26),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u80 Z1640 80),(R Z6604 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2522,(R Z7577 u64 64),Z2522,Z2522⟩,Z3739⟩,⟨⟨Z724,(R (R Z5657 u27 27) u32 32),Z724,Z724⟩,⟨Z1846,Z6843,Z1846,Z1846⟩,⟨(R Z2784 u120 120),(R Z7799 u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4350⟩,⟨⟨(R u93 Z1077 93),(R Z5852 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2146,Z7130,Z2146,Z2146⟩,(R u124 Z3080 124),Z4602⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5420 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1410 u92 92),Z6386,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2363 109),Z7496,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩,⟨⟨(R u65 Z440 65),Z5542,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1734,Z6680,Z1734,Z1734⟩,⟨Z2575,Z7647,Z2575,Z2575⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5692 u27 27) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6877 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2850 56),(R Z7839 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R (R Z4426 u26 26) u32 32)⟩,⟨⟨Z1133,Z5992,Z1133,Z1133⟩,⟨Z2219,Z7206,Z2219,Z2219⟩,(R u45 (R u29 Z3121 29) 45),Z4704⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5452 u27 27),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1490 93),Z6460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7529,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3589⟩,⟨⟨Z512,(R (R Z5589 u26 26) u27 27),Z512,Z512⟩,⟨(R Z1788 u39 39),Z6765,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z7674,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3884⟩,⟨⟨(R Z962 u27 27),(R Z5723 u32 32),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1948,Z6973,Z1948,Z1948⟩,(R Z2967 u60 60),(R Z4512 u27 27)⟩,⟨⟨Z1167,(R Z6026 u64 64),Z1167,Z1167⟩,⟨(R u12 Z2246 12),(R Z7257 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3211,(R Z5224 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5252 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z1230 72),Z6150,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2313 109),(R Z7331 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5494,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1568 29),Z6548,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z7554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3691⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5633 u26 26) u106 106),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1828,(R Z6817 u64 64),Z1828,Z1828⟩,⟨(R u56 Z2750 56),(R Z7765 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4251⟩,⟨⟨(R u20 Z1002 20),(R Z5800 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7085,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u124 Z3033 124),Z4556⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5284,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1356 u92 92),Z6350,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z7376 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3341⟩,⟨⟨(R u72 Z382 72),(R (R Z5525 u27 27) u106 106),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u80 Z1652 80),(R Z6612 u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2531 49),Z7598,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3759⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5663 u27 27),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1853,Z6849,Z1853,Z1853⟩,⟨(R u56 Z2796 56),(R (R Z7807 u64 64) u104 104),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4364⟩,⟨⟨Z1095,Z5868,Z1095,Z1095⟩,⟨Z2156,(R Z7145 u104 104),Z2156,Z2156⟩,(R u124 Z3086 124),Z4620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5432 u26 26) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1470 29),Z6404,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),Z7503,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3463⟩,⟨⟨Z455,(R Z5552 u106 106),Z455,Z455⟩,⟨Z1750,Z6725,Z1750,Z1750⟩,⟨(R u49 Z2588 49),Z7655,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5700 u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6907,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u56 Z2859 56),(R Z4462 u26 26)⟩,⟨⟨Z1142,(R Z6000 u104 104),Z1142,Z1142⟩,⟨Z2230,Z7213,Z2230,Z2230⟩,(R u109 (R u93 Z3151 93) 109),Z5208⟩⟩,⟨⟨⟨Z247,(R (R Z5457 u32 32) u106 106),Z247,Z247⟩,⟨(R u93 Z1494 93),Z6468,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7533,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3620⟩,⟨⟨Z551,(R (R Z5598 u26 26) u32 32),Z551,Z551⟩,⟨(R u103 Z1797 103),Z6772,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2662 124),(R Z7684 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4200⟩,⟨⟨(R Z984 u84 84),(R (R Z5736 u32 32) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1968,(R Z7000 u64 64),Z1968,Z1968⟩,(R (R Z2972 u26 26) u60 60),(R Z4517 u32 32)⟩,⟨⟨Z1183,Z6048,Z1183,Z1183⟩,⟨(R u12 Z2255 12),(R (R Z7271 u64 64) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3235 u64 64),Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5258 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,Z6186,Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z7353,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩,⟨⟨(R u72 Z329 72),Z5502,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1583 93),(R Z6567 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R Z7563 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5641 u26 26),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1832,Z6823,Z1832,Z1832⟩,⟨Z2770,(R (R Z7775 u64 64) u104 104),Z2770,Z2770⟩,(R Z4318 u26 26)⟩,⟨⟨(R u28 (R u20 Z1006 20) 28),Z5809,(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨(R u56 Z2047 56),Z7089,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3038,Z4568⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5297 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1400,Z6366,Z1400,Z1400⟩,⟨(R u45 Z2334 45),(R Z7387 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5531 u27 27),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6630,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7617 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩,⟨⟨Z776,(R (R Z5673 u27 27) u106 106),Z776,Z776⟩,⟨Z1860,(R Z6857 u104 104),Z1860,Z1860⟩,⟨(R u103 Z2832 103),Z7818,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4384⟩,⟨⟨Z1114,Z5966,Z1114,Z1114⟩,⟨Z2189,(R Z7157 u64 64),Z2189,Z2189⟩,(R u124 Z3095 124),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5438 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1477 29),Z6428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),Z7507,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3495⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z5566 u106 106),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1760 u106 106),Z6752,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2602 113),(R Z7662 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3874⟩,⟨⟨Z926,(R (R Z5710 u32 32) u106 106),Z926,Z926⟩,⟨Z1930,Z6946,Z1930,Z1930⟩,(R u49 Z2895 49),(R (R Z4470 u27 27) u32 32)⟩,⟨⟨Z1146,Z6008,Z1146,Z1146⟩,⟨Z2237,Z7228,Z2237,Z2237⟩,Z3183,Z5213⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5463 u32 32),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1499 93),Z6476,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2468 80),(R Z7539 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3637⟩,⟨⟨Z557,(R (R Z5603 u26 26) u32 32),Z557,Z557⟩,⟨(R u103 Z1809 103),Z6794,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2687 49),Z7736,(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R Z4212 u32 32)⟩,⟨⟨(R u20 Z990 20),(R Z5742 u32 32),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1973 u104 104),Z7016,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 Z2983 124),(R (R Z4527 u32 32) u106 106)⟩,⟨⟨Z1195,Z6056,Z1195,Z1195⟩,⟨Z2273,Z7307,Z2273,Z2273⟩,Z3247,(R (R Z5235 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5263 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),Z6210,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),(R Z7361 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3321⟩,⟨⟨(R u72 Z334 72),(R Z5512 u26 26),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1593 93),Z6588,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z7572,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3726⟩,⟨⟨(R u14 Z688 14),(R Z5652 u26 26),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1836,Z6839,Z1836,Z1836⟩,⟨Z2780,(R Z7786 u64 64),Z2780,Z2780⟩,Z4334⟩,⟨⟨Z1042,(R Z5841 u106 106),Z1042,Z1042⟩,⟨(R u109 Z2121 109),(R Z7110 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3044,Z4588⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5305,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,Z6379,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7492,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3451⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5536 u32 32),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6651 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z7643,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3830⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5679 u27 27),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1867 u104 104),Z6864,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2843 56),(R Z7829 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4416⟩,⟨⟨Z1121,Z5980,Z1121,Z1121⟩,⟨Z2206,(R Z7187 u64 64),Z2206,Z2206⟩,(R u124 (R Z3102 u92 92) 124),Z4687⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5445 u27 27),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1486 93),Z6436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7523 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3527⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z5579,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1765,Z6757,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z7667,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩,⟨⟨(R Z931 u84 84),(R Z5716 u32 32),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1937,(R Z6951 u104 104),Z1937,Z1937⟩,(R u113 Z2939 113),(R Z4493 u27 27)⟩,⟨⟨Z1154,Z6016,Z1154,Z1154⟩,⟨Z2241,(R Z7249 u104 104),Z2241,Z2241⟩,Z3206,Z5220⟩⟩,⟨⟨⟨(R u72 Z286 72),Z5471,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1527 93),Z6484,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2480 80),(R Z7544 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3645⟩,⟨⟨(R Z561 u76 76),(R Z5612 u26 26),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1820,Z6801,Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R Z7743 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4227 u106 106)⟩,⟨⟨(R u28 (R u20 Z994 20) 28),(R Z5754 u106 106),(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨(R u103 Z2015 103),(R Z7045 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999,(R Z4533 u32 32)⟩,⟨⟨Z1199,Z6074,Z1199,Z1199⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7312 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3260,(R (R Z5240 u26 26) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23226 ok23226)
