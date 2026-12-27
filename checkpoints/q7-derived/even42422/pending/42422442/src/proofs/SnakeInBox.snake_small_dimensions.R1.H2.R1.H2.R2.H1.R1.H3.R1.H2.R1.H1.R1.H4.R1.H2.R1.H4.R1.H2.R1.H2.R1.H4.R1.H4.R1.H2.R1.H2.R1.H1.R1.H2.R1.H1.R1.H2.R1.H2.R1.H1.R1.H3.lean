import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38486 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304157569216) (lf 9076680864566774104072) (lf 155653)) (node (lf 105014031999119) (lf 8855139800492854706200) (lf 7674728341350577111096) (lf 105014031999119)) (node (lf 4094074925) (lf 1135023662652096552) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 936833944040112140) (lf 6241755165) (lf 6241755165))) (node (node (lf 2751668233) (lf 3506479) (lf 8560226075896518934540) (lf 2751668233)) (node (lf 10920940896786378424328) (lf 8855148809891132719132) (lf 9076861048134287851600) (lf 10920940896786378424328)) (node (lf 47834058006599) (lf 112161863598126) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 663565) (lf 3375473) (lf 9076870019049658892302) (lf 663565)) (node (lf 16308953267) (lf 9298239962830412316700) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 138550679928886) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 1130517868833275972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 131954482479144) (lf 6789149506826970382372) (lf 100615985488019)) (node (lf 135801968320663) (lf 10603839518) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 8855401042256591503444) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566579) (lf 8559919828922833928200) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 9076861008551869251592) (lf 7158066364012550996100)) (node (lf 532505) (lf 963853888912687128) (lf 9076734934150581715000) (lf 532505)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 828747553117241358) (lf 15101321375) (lf 15101321375))) (node (node (lf 5033287691) (lf 3506491) (lf 6051198666989325418510) (lf 5033287691)) (node (lf 11068532857727317475340) (lf 6641602571436743295004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259987013) (lf 7527136372163099492404) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 936838890701586468) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 3473789) (lf 9002839851673342902292) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 6641602572536254922782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117504253868195217548) (lf 138551351017536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 1071965573368102982) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677910025) (lf 954870335466537012) (lf 1153022670682914852) (lf 1677910025)) (node (lf 3825655849) (lf 918828887084204072) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 138554572243056) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 5534689829625983565832) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 8559955859918876213260) (lf 10000375941)) (node (lf 810742502000967812) (lf 8264961083723387158552) (lf 7674737355146901635140) (lf 810742502000967812)) (node (lf 141300197744825) (lf 7896125292435443646508) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 1098963530759962638) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3227975) (lf 1153011674090078222) (lf 112710479093899)) (node (lf 1433647) (lf 98966515908636) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 963869282075787316) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516071190661) (lf 878288799225069596) (lf 7305649325995941199894) (lf 99516071190661)) (node (lf 134702322458773) (lf 6715425577628246376478) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965263) (lf 117661166649416) (lf 7583965263) (lf 7583965263)) (node (lf 1657386792662171728) (lf 1130533264412213352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84122774184073) (lf 1080973874818842696) (lf 9003056033251550101540) (lf 84122774184073)) (node (lf 105565532897460) (lf 12080021544) (lf 105565532897460) (lf 105565532897460)) (node (lf 5839069209) (lf 1130504670667014152) (lf 5839069209) (lf 5839069209)) (node (lf 974953) (lf 9076473698983914684424) (lf 974953) (lf 974953)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 7231952416195958210572) (lf 4764917767)) (node (lf 1035927981061849222) (lf 8265105198911463276568) (lf 8560226107782356140102) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 131952938975276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1130533258775068692) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3473755) (lf 7674737325460087685134) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8855355975473992138780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747592) (lf 7896107283534492270646) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478765) (lf 140748629696550) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447000599) (lf 878307491057238046) (lf 1153029266813255702) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 7822284265248361283614) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 1108016360619688046) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269899) (lf 14228414548) (lf 7305793449980110340134) (lf 1269899)) (node (lf 1564851) (lf 1008916274136809512) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1130538755527983112) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 8560036922513145774088) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138821) (lf 1157563658807279808) (lf 9076689871766028861448) (lf 1138821)) (node (lf 999903581552459926) (lf 7084261376612771282968) (lf 9076680890955053170744) (lf 999903581552459926)) (node (lf 8389107757) (lf 14362001448) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1062934733606715404) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 1153035863212032012) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 783712100156768284) (lf 9003074085033454960744) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 1080959575597367342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3482023) (lf 1153003977911222292) (lf 1543675923)) (node (lf 31339638579237) (lf 783713199668396062) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 112163071557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 1130533261996294212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532423) (lf 864785697394393132) (lf 8560036937906308562980) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 9298113863140357341214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 9298167936022699835476) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 1152998479547695112) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 1153056753664835592) (lf 2483101701)) (node (lf 319523) (lf 7084324427007554584600) (lf 9003056044246666379320) (lf 319523)) (node (lf 4228309039) (lf 7527091331768779194412) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1130511268139532302) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11476787339) (lf 3408193) (lf 8781325797102559870990) (lf 11476787339)) (node (lf 11611234445) (lf 8264916049926136627228) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453641) (lf 9298023803242437673012) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1062939682415673380) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840616371656237074) (lf 734172511369134104) (lf 8560181044298291658772) (lf 83418980840616371656237074)) (node (lf 99517816152213) (lf 8855211861385427648542) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 9298077857433082495048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 1130538759688732742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1677910025) (lf 1080971125167358006) (lf 9076680879959936892964) (lf 1677910025)) (node (lf 31339638497305) (lf 1135001672419213352) (lf 31339638497305) (lf 31339638497305)) (node (lf 122609976533143) (lf 698136016694919176) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896983) (lf 8707529810309797806088) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 1153003977374351372) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 7896071238244798824472) (lf 1153030369411907652) (lf 8412526040113556504708)) (node (lf 17248559293) (lf 963864884029276204) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 140754333843470) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3391821) (lf 9002758783581515202574) (lf 112711552835717)) (node (lf 11142328850567594852366) (lf 8264961085922410414108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 110514274869385) (lf 8265105214304626065460) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033582820) (lf 936839992360697894) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108525670533) (lf 878307490923020316) (lf 6789149499130388987926) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 7822230222052832739358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7584096337) (lf 9298239987019668127816) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363565) (lf 1108013062084804712) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828746454143238280) (lf 954875276826345507) (lf 1153051257985663012) (lf 828746454143238280)) (node (lf 105565532881048) (lf 100060793061416) (lf 105565532881048) (lf 105565532881048)) (node (lf 696345) (lf 1130512367248523272) (lf 696345) (lf 696345)) (node (lf 7852597305) (lf 7231862342004387381256) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208302727) (lf 3375401) (lf 8707691942095406694412) (lf 11208302727)) (node (lf 57727112241189) (lf 123155503644696) (lf 8781695123058330501190) (lf 57727112241189)) (node (lf 117111747322053) (lf 819750794927980590) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637))) (node (node (lf 95667109314694) (lf 3162467) (lf 9076689875064563744782) (lf 95667109314694)) (node (lf 16174817453) (lf 1008892084881047580) (lf 16174817453) (lf 16174817453)) (node (lf 13758980235) (lf 7822338321638029361206) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1130517868027969592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546408279848181778) (lf 1008895937332641822) (lf 1153030366324899862) (lf 84023517546408279848181778)) (node (lf 135802102669491) (lf 7896107270340352737310) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 123158993305676) (lf 16309215443) (lf 16309215443)) (node (lf 17248952529) (lf 1108019657007087732) (lf 17248952529) (lf 17248952529))) (node (node (lf 6241361941) (lf 14362632278) (lf 8707908129171172032550) (lf 6241361941)) (node (lf 1466539) (lf 112155421147176) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1130481581190922252) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 1153012773199069192) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8781587002582412951560) (lf 1138823)) (node (lf 4362330141) (lf 8855148807692109463576) (lf 8707755016679445807160) (lf 4362330141)) (node (lf 12953559197) (lf 1135039055815114792) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1107970729880502284) (lf 14832803997) (lf 14832803997))) (node (node (lf 900803497552822404) (lf 3424567) (lf 9076842996352382992396) (lf 900803497552822404)) (node (lf 15772016811) (lf 918820090991149084) (lf 1153055660595642472) (lf 15772016811)) (node (lf 1035945575462789314) (lf 116559910174766) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 1130494776941264932) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161191059) (lf 3424633) (lf 8560027921910960783380) (lf 14161191059)) (node (lf 31339638464533) (lf 918821190502776862) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960662733) (lf 12885540928) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368016167116) (lf 1107993270875504708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 1135014320024813612) (lf 7231952429390097743908) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 8855446048566051340318) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 138552693194836) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706483601589) (lf 7305550239107557474312) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 7674485122781442850828) (lf 4630618117)) (node (lf 1466531) (lf 94568200896536) (lf 9003074058645175894072) (lf 1466531)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 1130517865209397262) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1155085) (lf 3178821) (lf 6789140487533087719438) (lf 1155085)) (node (lf 12684992677) (lf 6715398554930970476572) (lf 12684992677) (lf 12684992677)) (node (lf 5436416069) (lf 8855337974269622157364) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266164902) (lf 1098968479434702884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 810737553325326360) (lf 9076734914359372414996) (lf 99516071190675)) (node (lf 103916265447573) (lf 7379481342685233922078) (lf 103916265447573) (lf 103916265447573)) (node (lf 100948774286038799349235726) (lf 1080973869248528456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268718) (lf 1062963871671484496) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 204821) (lf 954868685058244672) (lf 8560226089090658467876) (lf 204821)) (node (lf 4362543129) (lf 11677319208) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951382) (lf 698140414741495816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805928259798) (lf 6124994647185017716744) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 7674584201973245181964) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 9298059816646293913624) (lf 8707908145663846449220) (lf 88859811084653856798556166)) (node (lf 581699) (lf 116559775957036) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1130494775867523092) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3408207) (lf 8560117990604973473806) (lf 918828891447050372)) (node (lf 12819226791) (lf 8265006121918684200988) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035269) (lf 9298167918430513791028) (lf 128107132035269) (lf 128107132035269)) (node (lf 131957033566408) (lf 1062940781927301158) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7822122132367603810436) (lf 1008895937198424092) (lf 7674674279463350894614) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353741) (lf 1008918473160114252) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363537) (lf 1130534364192292972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101165338640520) (lf 13691805772) (lf 7305739406784581795878) (lf 101165338640520)) (node (lf 516139) (lf 1135007169977434152) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 8707601867903835865096) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 1153022669072302092) (lf 13355835527)) (node (lf 31338833158153) (lf 6346391615862070296604) (lf 9076861042636729712710) (lf 31338833158153)) (node (lf 125908377247941) (lf 864786791201767470) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 828747553654112278) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739465) (lf 3178857) (lf 8707908115977032499214) (lf 1006739465)) (node (lf 16107700398) (lf 9298113862040845713436) (lf 16107700398) (lf 16107700398)) (node (lf 59928820162629) (lf 12214452278) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 1130533261190987832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834835) (lf 13087522846) (lf 1153035863883120662) (lf 100615582834835)) (node (lf 101717107859607) (lf 8265060166213724373022) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1008923970718318670) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 5239505895649074839560) (lf 16577896691) (lf 16577896691))) (node (node (lf 846763051944411276) (lf 16107462768) (lf 1153049059096592422) (lf 846763051944411276)) (node (lf 2056363) (lf 1080976068271767592) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 738667312957390860) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 8560117987306438590472) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 8781695088973470040072) (lf 1204363)) (node (lf 794655) (lf 819738698689347608) (lf 8560226100085774745656) (lf 794655)) (node (lf 16980091061) (lf 7084360466799689891884) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 698140415144149006) (lf 6376054863) (lf 6376054863))) (node (node (lf 109961364447364) (lf 3359035) (lf 1153051256375050252) (lf 109961364447364)) (node (lf 59926403964965) (lf 1080949679992406044) (lf 1153055660864077932) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 7379517383576880857140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7305739396888977145876) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 1080950779504033822) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121509793800333) (lf 117660629778496) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 1044943975603830854) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 13087653934) (lf 8707691955289546227748) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 131951999451166) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986667591) (lf 138552827412566) (lf 7986667591) (lf 7986667591)) (node (lf 134705544077493) (lf 8781289765007005958152) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 1152999579327774732) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 7896017195049270280216) (lf 9076870042139403075640) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8855337969871575646252) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1130533258372415502) (lf 843877) (lf 843877))) (node (node (lf 5167620109) (lf 3293509) (lf 8560027918612425900046) (lf 5167620109)) (node (lf 15906218125) (lf 95667980976156) (lf 15906218125) (lf 15906218125)) (node (lf 4899512329) (lf 8265060178308352278580) (lf 4899512329) (lf 4899512329)) (node (lf 7584161865) (lf 140748495478820) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136283283) (lf 1134996726496591896) (lf 9076861015148939018260) (lf 117110136283283)) (node (lf 134702591025301) (lf 8264925058224903012382) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434573) (lf 8855392028460266979400) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 1130538760359821392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825410057) (lf 918844280247222307) (lf 9076734923155465437220) (lf 3825410057)) (node (lf 101717107974297) (lf 98961281417256) (lf 101717107974297) (lf 101717107974297)) (node (lf 712789) (lf 747672307484549128) (lf 712789) (lf 712789)) (node (lf 135805122822326) (lf 7674521149379438624776) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1153011673955860492) (lf 1543626759)) (node (lf 127005875364007) (lf 1080947480969461784) (lf 9076861041537218084932) (lf 127005875364007)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130517865612050452) (lf 1990819) (lf 1990819))) (node (node (lf 3154370575) (lf 3178841) (lf 1153022669206519822) (lf 3154370575)) (node (lf 16040583343) (lf 918820091125661724) (lf 16040583343) (lf 16040583343)) (node (lf 1044949476249747652) (lf 138550545711156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 1098969578946330662) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 13087506460) (lf 1153022669743390742) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 131955422757064) (lf 7896161338824648720460) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 1130538762238869612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253979) (lf 963886874261880867) (lf 8781478932684030279718) (lf 253979)) (node (lf 1548467) (lf 12885426216) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 1130534357481406472) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3522861) (lf 8560181039900245147660) (lf 7305658333200028598407)) (node (lf 10920724715757726105608) (lf 7526983236581629083676) (lf 9003056057440805912656) (lf 10920724715757726105608)) (node (lf 8412634141899923931268) (lf 7896107279136445759534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1130517865746268182) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435940873) (lf 3244397) (lf 1153049057485979662) (lf 5435940873)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 117659958689846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1130538758749208632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171548823) (lf 112163272884264) (lf 1153049058022850582) (lf 118208171548823)) (node (lf 135801968418983) (lf 963857187447881758) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 1135030259721961550) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414155484147122316) (lf 702645107438092312) (lf 9076870032243798425638) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 639016) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 828747552983023628) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686273) (lf 1153022668803866632) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 155655) (lf 141304157438144) (lf 1153029265873731592) (lf 155655)) (node (lf 122606218043535) (lf 9297861658262689251352) (lf 8560172056890246201400) (lf 122606218043535)) (node (lf 4094074909) (lf 14227767336) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1130517865075179532) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899151881) (lf 3522863) (lf 8707800028486463782924) (lf 4899151881)) (node (lf 1400875) (lf 9297870667660967264284) (lf 9076870055333542608976) (lf 1400875)) (node (lf 98531217821735768226848834) (lf 954858784151945262) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 663561) (lf 3408241) (lf 9076897040647423164430) (lf 663561)) (node (lf 16308920467) (lf 131951865233436) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323595) (lf 8265042170506912530496) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 1044942876092203076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532435) (lf 1335336) (lf 7231871364596804927524) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 7896161313535881281566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 9298122900026426048596) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679253) (lf 8707493781512778776584) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1153051256106614792) (lf 1089541)) (node (lf 794649) (lf 1008889885857480728) (lf 1153035866164822072) (lf 794649)) (node (lf 4362592311) (lf 8855247897879028072492) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1130504671069667342) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3522875) (lf 6051207674188580175886) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 6715389547731715719196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 864790089736650804) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1130517866685792292) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3506557) (lf 9076626827968315326484) (lf 46732801187861)) (node (lf 101716973740197) (lf 7527046288075924013086) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707800064226900869260) (lf 918844280381472840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 1130534361642156102) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3825410071) (lf 1080971125033140276) (lf 7305793448880598712356) (lf 3825410071)) (node (lf 3825655833) (lf 963864884028997672) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 129752774959212) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 6789068426640514777096) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 7305586270103599759372) (lf 11074117765)) (node (lf 1026919682631049378) (lf 100065759117336) (lf 8560181070686570725444) (lf 1026919682631049378)) (node (lf 17248559295) (lf 8265060173910305767468) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 1130537656418992142) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3260743) (lf 6789149494732342476814) (lf 112711552835723)) (node (lf 61026049777679) (lf 7527091322972686172188) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028745) (lf 12080234548) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 1130511269750145062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108257235077) (lf 89620666974236) (lf 7674584207470803320854) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 7084360459103108497438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 8855446071655795523656) (lf 5436448841) (lf 5436448841)) (node (lf 1657386792662138960) (lf 1130534363923857512) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715094462613) (lf 1135017070347386952) (lf 9076843009546522525732) (lf 101715094462613)) (node (lf 864792845495992472) (lf 864791188308672552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 712729) (lf 882790748243132424) (lf 712729) (lf 712729)) (node (lf 7986815033) (lf 1153003977105915912) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 7305739392490930634764) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 9002947965552190685254) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130534358286712852) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3490139) (lf 8560181040999756775438) (lf 96217938911367)) (node (lf 12953444525) (lf 9298077833243826683932) (lf 12953444525) (lf 12953444525)) (node (lf 1044949476249731208) (lf 8265042165009354391606) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930637) (lf 140754334040102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832447049751) (lf 918823944785068062) (lf 7674737329858134196246) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 8265006123018195828766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 117661435084876) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314385) (lf 1130538762373087342) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 8560172046994641551398) (lf 1286173)) (node (lf 1564843) (lf 1080973869248479272) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 140747891343368) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 8707610875103090622472) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1153030365385375752) (lf 1204357)) (node (lf 999903581552459918) (lf 711652309242986520) (lf 1153029269094957112) (lf 999903581552459918)) (node (lf 8389107741) (lf 1080987063388209192) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1130533258238197772) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3473717) (lf 8707908114877520871436) (lf 110511187370119)) (node (lf 11611234443) (lf 810733698323644444) (lf 9076861061328427384936) (lf 11611234443)) (node (lf 127008023060679) (lf 1135002771931119662) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 747687700647411739) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422740499) (lf 3539313) (lf 6125057704176870785044) (lf 3422740499)) (node (lf 31339638579221) (lf 810734797835272222) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886871693) (lf 963875879145553984) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 8707610890496253411364) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 116558836432926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 123159530176596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 6051171642093026263048) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 6051171644292049518604) (lf 4630585349)) (node (lf 1351843) (lf 7379472332187444281368) (lf 9076843020541638803512) (lf 1351843)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 891797947900542990) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3473729) (lf 9076473702282449567758) (lf 13624270987)) (node (lf 15906218155) (lf 8855211860285916020764) (lf 15906218155) (lf 15906218155)) (node (lf 7047028807) (lf 105565196386356) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 1130533259848810532) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 734173610880778264) (lf 9002902902068126203924) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 9297933719155262193694) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028331806791) (lf 112163608428616) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268774) (lf 140754334302278) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3825410071) (lf 12215148598) (lf 7674737337554715590692) (lf 3825410071)) (node (lf 3825639465) (lf 11543085096) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1130481580922486792) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 9002677715489687502856) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 6125057699778824273932) (lf 13221798021)) (node (lf 1368103) (lf 8265006119719660945432) (lf 8560226106682844512324) (lf 1368103)) (node (lf 17248559289) (lf 1008900880974069804) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 738675560972320788) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3457357) (lf 1153012773601722382) (lf 112711552966797)) (node (lf 11142328850567594819598) (lf 100066027552796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035271) (lf 8855401024664405458996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 1130517866820010022) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136348821) (lf 900809546141335580) (lf 8560036930209727168534) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 7896017198347805163550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461298487368) (lf 131954818023496) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419363561) (lf 1130538761970434152) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84122707067016) (lf 963882483530252364) (lf 1153055656032239652) (lf 84122707067016)) (node (lf 516157) (lf 963870381587218472) (lf 516157) (lf 516157)) (node (lf 794697) (lf 936833943771676680) (lf 794697) (lf 794697)) (node (lf 958521) (lf 7305649318299359805448) (lf 958521) (lf 958521)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 8781478918390379118604) (lf 13355786375)) (node (lf 31338833174537) (lf 131951596797976) (lf 9003056051943247773766) (lf 31338833174537)) (node (lf 125907840344261) (lf 7896026214343152943150) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 738675561106538518) (lf 7315693605) (lf 7315693605))) (node (node (lf 95668115988618) (lf 3195235) (lf 8560226076996030562318) (lf 95668115988618)) (node (lf 12886327468) (lf 1080949679992717340) (lf 12886327468) (lf 12886327468)) (node (lf 15772246155) (lf 8265060179407863906358) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630988) (lf 1044936279022436408) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84023517546404981246148614) (lf 1080971123556745246) (lf 8560226081394077073430) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 8265042151815214858270) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 131955086458956) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 1130538762775740532) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85837127663780156267462668) (lf 15033720928) (lf 8781695105466144456742) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 954875276826345512) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 1130484879725854732) (lf 1728715) (lf 1728715)) (node (lf 139104664527037) (lf 7231952413996934955016) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 9076734907762302648328) (lf 1204359)) (node (lf 6509813789) (lf 9297870665461944008728) (lf 8781541992974418231352) (lf 6509813789)) (node (lf 16980123837) (lf 16107044904) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1130538755796418572) (lf 16980353229) (lf 16980353229))) (node (node (lf 109960357789828) (lf 3473719) (lf 1153049057351761932) (lf 109960357789828)) (node (lf 15771984011) (lf 85767141785628) (lf 1153056760107286632) (lf 15771984011)) (node (lf 963880284776317062) (lf 117659421818926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 828752501791981604) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 3449251) (lf 7231871355800711905300) (lf 12013723795)) (node (lf 64325255864357) (lf 86866653413406) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510062301325) (lf 8265096213702441074752) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007368016167084) (lf 1130538759554515012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026205551489900690) (lf 11544059948) (lf 7305739405685070168100) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 9298167906335885885470) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 7674485120582419595272) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 8559928838321111941132) (lf 2483200005)) (node (lf 1351717) (lf 783709903281045528) (lf 9076861034940148318264) (lf 1351717)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 1044920335231418382) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 3195205) (lf 7231862345302922264590) (lf 42333143932939)) (node (lf 11611185293) (lf 7084333436405832597532) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874309) (lf 9298059832039456702516) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1130537657895387172) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 864780748853870616) (lf 8707908119275567382548) (lf 117108257235091)) (node (lf 134702859493557) (lf 7527055295275178770462) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465358) (lf 13422411848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436235950) (lf 1130533262801600592) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 31337759285257) (lf 1080971125838446656) (lf 8707800041680603316260) (lf 31337759285257)) (node (lf 3825541145) (lf 819754091852234792) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 1130485978969063432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805928259766) (lf 6789077433839769534472) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 8560027917512914272268) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 109961363914776) (lf 9003056050843736145988) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130504671472320532) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707914) (lf 3457359) (lf 8781478919489890746382) (lf 918828892453707914)) (node (lf 11745419407) (lf 105563585773596) (lf 11745419407) (lf 11745419407)) (node (lf 114912455598217) (lf 123157382692916) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 1080971123422527516) (lf 8560117995003019984918) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 819741998834958366) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 1080976068271784012) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952559) (lf 1099008061853302892) (lf 17248952559) (lf 17248952559))) (node (node (lf 101165338624136) (lf 131954482479182) (lf 7674674288259443916838) (lf 101165338624136)) (node (lf 417835) (lf 12214255656) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1062934733338279944) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 9002749773083725561864) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3440941) (lf 7305793435686459179020) (lf 11208417415)) (node (lf 57728185999397) (lf 6420178592157042720796) (lf 1153056757825585222) (lf 57728185999397)) (node (lf 117111747289221) (lf 7822284274044454305838) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130511268676403222) (lf 15906709733) (lf 15906709733))) (node (node (lf 122893) (lf 3211625) (lf 8781695092272004923406) (lf 122893)) (node (lf 16107700396) (lf 116558702215196) (lf 16107700396) (lf 16107700396)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 1071957876786708536) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118207768879251) (lf 94568939094056) (lf 8707908120375079010326) (lf 118207768879251)) (node (lf 135802102669479) (lf 8855355976573503766558) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433477) (lf 1080981565829988430) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 5460866824533992112136) (lf 16443662547) (lf 16443662547))) (node (node (lf 990878240020267148) (lf 16912769148) (lf 9003074048749571244070) (lf 990878240020267148)) (node (lf 2056347) (lf 1135019264605519912) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 747674506507804684) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 8707691939896383438856) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 9003056017858387312648) (lf 1335435)) (node (lf 237593) (lf 864774695634141208) (lf 8707800052675719594040) (lf 237593)) (node (lf 12684992669) (lf 7379508371979579588652) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 3391803) (lf 9076870017950147264524) (lf 1138699)) (node (lf 59926403915789) (lf 1134992876326158364) (lf 1153056760375722092) (lf 59926403915789)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3391869) (lf 7674674278363839266836) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1134993975837786142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130305886822541) (lf 9298167925027583557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 1130531063107223622) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 819754099167117364) (lf 8781478931584518651940) (lf 1253401)) (node (lf 35737953558553) (lf 138549069316126) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839052823) (lf 9298240000213807661152) (lf 5839052823) (lf 5839052823)) (node (lf 1135041812513980628) (lf 9002650693891923230728) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 6789068428839538032652) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 8264952076524132401176) (lf 9076897063737167347768) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 109962706092076) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1071941932995690510) (lf 843843) (lf 843843))) (node (node (lf 5167751181) (lf 3342661) (lf 8781388847497343172622) (lf 5167751181)) (node (lf 103915460010125) (lf 7527082315773431414812) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 8855355988668131672116) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 140754334023716) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321931657349) (lf 10939990040) (lf 1153055654958497812) (lf 86321931657349)) (node (lf 103915996881045) (lf 8855220868584682405918) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465229) (lf 9298113886230101524552) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 140751447654427) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 204809) (lf 918844288233209928) (lf 1153035864822644772) (lf 204809)) (node (lf 106115288719513) (lf 954862082686615592) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167513) (lf 747682759421771784) (lf 5839167513) (lf 5839167513)) (node (lf 1112522164304265398) (lf 8559964864919107715080) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 7674593209172499939340) (lf 2617368583)) (node (lf 819750800901554310) (lf 10201186328) (lf 1153051260133146692) (lf 819750800901554310)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1044920335634071572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301854223) (lf 3211609) (lf 7305793436785970806798) (lf 5301854223)) (node (lf 16040452239) (lf 7822338307344378200092) (lf 16040452239) (lf 16040452239)) (node (lf 936859236700815496) (lf 8265006136212335362102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772246187) (lf 1130537658029604902) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 774708756708950046) (lf 7305793441184017317910) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7379562407478526738462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131956429430988) (lf 8265096220299510841420) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177961) (lf 140754334613612) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286299) (lf 963886881576763476) (lf 9002839861568947552294) (lf 1286299)) (node (lf 1548459) (lf 918844280247222312) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1098963530357309448) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 7231871349203642138632) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122313) (lf 3359023) (lf 8707754992490189996044) (lf 1122313)) (node (lf 10920940896786378440740) (lf 7822131141761518780444) (lf 9076843033735778336848) (lf 10920940896786378440740)) (node (lf 8412670170696942895236) (lf 8265042160611307880494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 663567) (lf 3309933) (lf 9003074035555431710734) (lf 663567)) (node (lf 12148170899) (lf 8855446047466539712540) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 8855446061760190873654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 140754334187576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834823) (lf 13086867496) (lf 9076861016248450646038) (lf 100615582834823)) (node (lf 135801968418967) (lf 1008893184392675358) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 15033172046) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 7231754255613330292744) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 7084252369413516525592) (lf 9076897053841562697766) (lf 1302559)) (node (lf 4362575917) (lf 963886874261880872) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130504670935449612) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 7305793433487435923464) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1157563658807279808) (lf 7674737322161552801800) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 85772107743256) (lf 8707746009480191049784) (lf 855771350710796430)) (node (lf 8389107765) (lf 1008923970718318632) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1044920335097200652) (lf 15101305045) (lf 15101305045))) (node (node (lf 4899282953) (lf 3375413) (lf 9002947933666353479692) (lf 4899282953)) (node (lf 3154485291) (lf 86871887822876) (lf 1153055658985029712) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 963865983540903982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080049508360) (lf 3441009) (lf 1153055654555844622) (lf 1225023080049508360)) (node (lf 8929043885775664726162) (lf 138548935098396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 109964048269376) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 1130531062973005892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145171) (lf 548904) (lf 7305658340891777351716) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8265096195010743402526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 117661971955796) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 8781280757807751200776) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 872488965) (lf 3383707) (lf 9076870015751124008968) (lf 872488965)) (node (lf 794689) (lf 1080947480969150488) (lf 8707908139066776682552) (lf 794689)) (node (lf 4362592303) (lf 9297969755648862617644) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 882790748645785614) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3350935) (lf 7305586271203111387150) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 7527046286976412385308) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436416071) (lf 7822284277342989189172) (lf 5436416071) (lf 5436416071)) (node (lf 16577847527) (lf 1044925283906158628) (lf 16577847527) (lf 16577847527))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 8560172037099036901396) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 7895981169550786134046) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 8265060189303468556360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 1130537660177088582) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 204823) (lf 1135006073083625524) (lf 7674728330355460833316) (lf 204823)) (node (lf 35737953542169) (lf 1008900880973791272) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 698134917183275016) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041811574325428) (lf 7305577260705321746440) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 8707538819708075819020) (lf 13221601413)) (node (lf 1026915284114751620) (lf 7527136356769936703512) (lf 9002902928456405270596) (lf 1026915284114751620)) (node (lf 12953559225) (lf 9298077842039919706156) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1107970730014720014) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3293511) (lf 7674593210272011567118) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 7822239228152575868956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614661) (lf 8265096207105371308084) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 891803996086911014) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 8560027923010472411158) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 7527082316872943042590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 9298167929425630068808) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792527921232) (lf 1099005862830047336) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 101715094462601) (lf 13423370312) (lf 1153049058962374692) (lf 101715094462601)) (node (lf 101717040857240) (lf 900819985864507432) (lf 101717040857240) (lf 101717040857240)) (node (lf 794709) (lf 1130511267736879112) (lf 794709) (lf 794709)) (node (lf 974905) (lf 6125057697579801018376) (lf 974905) (lf 974905)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 7674674273965792755724) (lf 9597689991)) (node (lf 31338833174565) (lf 8855446045267516456984) (lf 9076734941847163109446) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 7527082325669036064814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3318163) (lf 8781541969884674048014) (lf 783713206178758790)) (node (lf 16174669997) (lf 112160655638556) (lf 16174669997) (lf 16174669997)) (node (lf 5302231115) (lf 109963377180726) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930605) (lf 1130511270958104632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84022336846697872777953286) (lf 918841536971112478) (lf 8560181045397803286550) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 9298023791147809767454) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309199059) (lf 8855446073854818779212) (lf 16309199059) (lf 16309199059)) (node (lf 17248952553) (lf 140754334629998) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946329101) (lf 1135024766928781398) (lf 8560181054193896308774) (lf 1946329101)) (node (lf 1564827) (lf 1135017065582231592) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 140754333794312) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 9002758780282980319240) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 8560226073697495678984) (lf 1335429)) (node (lf 8191210140077751713934) (lf 7895918115857467949080) (lf 7674737348549831868472) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 1135030259721961512) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370117) (lf 3359031) (lf 8781695091172493295628) (lf 110511187370117)) (node (lf 15772000427) (lf 819740897712603164) (lf 1153051262549065832) (lf 15772000427)) (node (lf 118210990497927) (lf 11677581358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3252619) (lf 7231862348601457147924) (lf 10134659219)) (node (lf 29140480991253) (lf 819741997224230942) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 1008911876090347584) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1098986071620747332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145159) (lf 918841537910636588) (lf 9002758795676143108132) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 8855401012569777553438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 9298239993616737894484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 6124958618387998687240) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 6124958620587021942796) (lf 1409392645)) (node (lf 1368227) (lf 8264916047727113371672) (lf 1153049060304551992) (lf 1368227)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1130512367651176462) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624500363) (lf 3522881) (lf 1153003977508569102) (lf 13624500363)) (node (lf 95119232770189) (lf 9297933718055750565916) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 7822320306140008218676) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 1071946881670430756) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371656237060) (lf 89620398538776) (lf 8560226080294565445652) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523106831) (lf 963880277192065096) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 1044949473161969744) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677893641) (lf 918839888039215168) (lf 8560181053094384680996) (lf 1677893641)) (node (lf 3825639449) (lf 918829986595848232) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 698139315229851656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 1153002877594271752) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 6789140486433576091660) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 9298023787849274884120) (lf 9002947964452679057476) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 7896161321232462676012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130493676355878932) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3490125) (lf 7231952417295469838350) (lf 774704907278172292)) (node (lf 11745452199) (lf 7527136358968959959068) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614601) (lf 117659824472116) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 1044926383417786406) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283269) (lf 900827138327379996) (lf 1153012774138593302) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 8264952079822667284510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 138551887888456) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 140754334580840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101165338640532) (lf 1080976073842098252) (lf 1153056755543883812) (lf 101165338640532)) (node (lf 499755) (lf 1008906378532012072) (lf 499755) (lf 499755)) (node (lf 598041) (lf 1130517864806744072) (lf 598041) (lf 598041)) (node (lf 860217) (lf 7674584199774221926408) (lf 860217) (lf 860217)))) (node (node (node (lf 10134610055) (lf 3457321) (lf 9002839847275296391180) (lf 10134610055)) (node (lf 57728185999399) (lf 138548666662936) (lf 9076843028238220197958) (lf 57728185999399)) (node (lf 112713432342661) (lf 100067235512366) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1130493676490096662) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988614) (lf 3228003) (lf 8781587005880947834894) (lf 95668115988614)) (node (lf 16107552940) (lf 10469621788) (lf 16107552940) (lf 16107552940)) (node (lf 1053954476615417994) (lf 112162400469046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 1130531062167699512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517546408279848181766) (lf 1134996726899245086) (lf 8781587010278994346006) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 109961766567966) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309182611) (lf 138552156323916) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 140754334679156) (lf 1990771) (lf 1990771))) (node (node (lf 103914386137229) (lf 15033983072) (lf 9003056034351061729318) (lf 103914386137229)) (node (lf 2056371) (lf 963882476215304232) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 698140415009931276) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 7305739390291907379208) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1153035862943596552) (lf 1335431)) (node (lf 253977) (lf 86871619387416) (lf 9002902921859335503928) (lf 253977)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 140754333827084) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803497552822404) (lf 3522871) (lf 9003074034455920082956) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 954848888546983964) (lf 9076870070726705397868) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 123156980039726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1130504672546062372) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 3187075) (lf 8560036929110215540756) (lf 14161207443)) (node (lf 64325255864341) (lf 963857187447570462) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323533) (lf 9298113881832055013440) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 140754334285892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 7674674287159932289060) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 123155906297886) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839151127) (lf 123159664394326) (lf 5839151127) (lf 5839151127)) (node (lf 139104664461493) (lf 8559928836122088685576) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 8707502790911056789516) (lf 4630683653)) (node (lf 29140078370853) (lf 95667712540696) (lf 1153051259327840312) (lf 29140078370853)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 1130531059349127182) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217674763) (lf 3227973) (lf 7305649321597894688782) (lf 42334217674763)) (node (lf 15906218149) (lf 7527055294175667142684) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 109963242962996) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161895) (lf 1107975678689460260) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516339626131) (lf 918823944382414872) (lf 9003056024455457079316) (lf 99516339626131)) (node (lf 101716973625493) (lf 783713201815928862) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929432590) (lf 7896161336625625464904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407344877742) (lf 1130534362313244752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677893641) (lf 12886237248) (lf 8781587017975575740452) (lf 1677893641)) (node (lf 94298575369917379513745432) (lf 900818886352863272) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108007568553853078) (lf 738675560167014408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805928128694) (lf 7231799291609604079624) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 9002749775282748817420) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 8855355973274968883224) (lf 9076843027138708570180) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 8855401020266358947884) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130511268542185492) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 3539279) (lf 9002839848374808018958) (lf 918828892453707908)) (node (lf 16040452263) (lf 8265042150715703230492) (lf 16040452263) (lf 16040452263)) (node (lf 128106595131529) (lf 9298239976024551850036) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 1135014318951071772) (lf 8781478923887937257494) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 7896026205547059920926) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 1135019264605536332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 1130537662727225452) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 1335374) (lf 8560118003799113007142) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 1008911876090232872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1130533257969762312) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 9076536749378697986056) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 7674728317161321299980) (lf 13355901063)) (node (lf 57727112224777) (lf 7084261378811794538524) (lf 8707908152260916215888) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 105564793733166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3309929) (lf 9003056021156922195982) (lf 5435940877)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 1130534360702631992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301511) (lf 109962102112296) (lf 8781695096670051434518) (lf 87421443301511)) (node (lf 135802102669463) (lf 9298077834343338311710) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704818709) (lf 14362001486) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 6051162634893771505672) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873428) (lf 16913031292) (lf 9076861025044543668262) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 13690830888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 747682759690207244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 8781478916191355863048) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 9076842994153359736840) (lf 1597579)) (node (lf 532509) (lf 900803493189976088) (lf 8781587028970692018232) (lf 532509)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 747682759824424974) (lf 6375989279) (lf 6375989279))) (node (node (lf 1006739467) (lf 3440955) (lf 1153055654421626892) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 10469310492) (lf 1153056760912593012) (lf 11068316684945203691532)) (node (lf 44535120453701) (lf 8264961099116549947444) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 936838887815544859) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3416479) (lf 8560117993903508357140) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 10603528222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629901) (lf 123158187999296) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1062958374113345606) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 864790095440904244) (lf 9002839860469435924516) (lf 1677910037)) (node (lf 4362543159) (lf 810742494416699432) (lf 4362543159) (lf 4362543159)) (node (lf 7986667543) (lf 131956428636256) (lf 7986667543) (lf 7986667543)) (node (lf 1135041812513980596) (lf 9076437670186895654920) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3162391) (lf 7305577262904345001996) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 98966247473176) (lf 1153055657374416952) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 918828887218683948) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1071934784895041550) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3162439) (lf 9002749776382260445198) (lf 42334217805837)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047094345) (lf 9298077846437966217268) (lf 7047094345) (lf 7047094345)) (node (lf 62129453998121) (lf 828753601303609382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516339658901) (lf 13087473688) (lf 6125057705276382412822) (lf 99516339658901)) (node (lf 134702859460773) (lf 9297942726354516951070) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465225) (lf 116561655005256) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 140754334384208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 466969) (lf 954873085252239432) (lf 8707908128071660404772) (lf 466969)) (node (lf 106115288703129) (lf 1008905279020367912) (lf 106115288703129) (lf 106115288703129)) (node (lf 794711) (lf 1130494775062216712) (lf 794711) (lf 794711)) (node (lf 7986913385) (lf 8707538817509052563464) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 8560036924712169029644) (lf 4764852231)) (node (lf 1035927981531652258) (lf 7896161310237346398232) (lf 1153055658179723332) (lf 1035927981531652258)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1130531059751780372) (lf 1876069) (lf 1876069))) (node (node (lf 5301985295) (lf 3277145) (lf 8560172033800502018062) (lf 5301985295)) (node (lf 96218744414351) (lf 7896125283639350624284) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 9298023804341949300790) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 1107976778201088038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 810737553727979550) (lf 8560172038198548529174) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 7527136360068471586846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131956429430984) (lf 8855392030659290234956) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419347153) (lf 1099009161364930670) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302683) (lf 1080980471888609364) (lf 9076626837863919976486) (lf 1302683)) (node (lf 1548443) (lf 109956397858856) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 1130537656016338952) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 7305658325498614562824) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2751537159) (lf 3408175) (lf 9076689873965052117004) (lf 2751537159)) (node (lf 89464347826474012186542088) (lf 7895918118056491204636) (lf 1153049061915164752) (lf 89464347826474012186542088)) (node (lf 8412670172895966150788) (lf 109962840309806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933))) (node (node (lf 106505) (lf 3342701) (lf 9076861011850404134926) (lf 106505)) (node (lf 16308936883) (lf 9298167905236374257692) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 123157516910646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 891820488761327684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118207768879239) (lf 116561319460904) (lf 1153055655092715542) (lf 118207768879239)) (node (lf 105015642742935) (lf 1080950779504345118) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 16107044942) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 7305541231908302716936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563215) (lf 7895909108658213191704) (lf 1153056755678101542) (lf 2080563215)) (node (lf 4362575901) (lf 1008922871206674472) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1130511268005314572) (lf 6241820701) (lf 6241820701)) (node (lf 141303419248833) (lf 7674728314962298044424) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 1106053) (lf 141303352131776) (lf 8560181037701221892104) (lf 1106053)) (node (lf 999886538786652302) (lf 711652306692849688) (lf 9002893914660080746552) (lf 999886538786652302)) (node (lf 4094009373) (lf 1080981565829988392) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037))) (node (node (lf 40134926082057) (lf 3391797) (lf 9076734909961325903884) (lf 40134926082057)) (node (lf 7181033515) (lf 774704900767809564) (lf 1153056758496673872) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 1008901980485697582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1107970730551590934) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3457393) (lf 1153056754067488782) (lf 1204243)) (node (lf 1482805) (lf 774706000279437342) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 8265060184905422045248) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1062957274601717828) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985488007) (lf 783720904101576748) (lf 7674593222366639472676) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 8855392005370522796062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 8855446078252865290324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 9076428662987640897544) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1153055654153191432) (lf 1409359877)) (node (lf 303139) (lf 10200875032) (lf 8781695115361749106744) (lf 303139)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 882783600545136654) (lf 794705) (lf 794705))) (node (node (lf 13624254603) (lf 3375425) (lf 7674521152677973508110) (lf 13624254603)) (node (lf 11611234469) (lf 7895981168451274506268) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874311) (lf 8265006135112823734324) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1130531060825522212) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 9076680871163843870740) (lf 83418980732527781374738436)) (node (lf 134702591025331) (lf 8264916051025648255006) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 8855355999663247949896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 1107994370387132486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 12080930868) (lf 8560172045895129923620) (lf 31337759301641)) (node (lf 4362543157) (lf 1080958476085461032) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1130480481410842632) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 9076473701182937939980) (lf 11074183301)) (node (lf 1026919682161262724) (lf 864774696573861912) (lf 9076689904751377694788) (lf 1026919682161262724)) (node (lf 141300197728441) (lf 112161729380396) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 140747018821646) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3342663) (lf 8560036925811680657422) (lf 112710479093893)) (node (lf 11142328842320922066958) (lf 7896026204447548293148) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595147973) (lf 116560312827956) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 1130512369261789222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 1153011674626949142) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 810734799580200990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965257) (lf 123158724870216) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 1130537662458789992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 112163272900684) (lf 9076861023945032040484) (lf 101715094446217)) (node (lf 105565532897432) (lf 918834384642424872) (lf 105565532897432) (lf 105565532897432)) (node (lf 696393) (lf 891797947497889800) (lf 696393) (lf 696393)) (node (lf 958569) (lf 6789140484234552836104) (lf 958569) (lf 958569)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 8560117989505461846028) (lf 10134560903)) (node (lf 22542605918217) (lf 9298167903037351002136) (lf 8707908146763358076998) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 7527091332868290822190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1107970730417373204) (lf 7852630117) (lf 7852630117))) (node (node (lf 86871016292486) (lf 3514795) (lf 9002902898769591320590) (lf 86871016292486)) (node (lf 16174817455) (lf 963856087936253980) (lf 16174817455) (lf 16174817455)) (node (lf 15772262603) (lf 918834384776822838) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 1130512370469748792) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517438318590189256710) (lf 963877533244899358) (lf 9002902903167637831702) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 105563719991326) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 9298167931624653324364) (lf 14295916691) (lf 14295916691)) (node (lf 16175145169) (lf 1108019656671526939) (lf 16175145169) (lf 16175145169))) (node (node (lf 4093878293) (lf 14362001443) (lf 8560226090190170095654) (lf 4093878293)) (node (lf 2056383) (lf 13422362664) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 698136016963354636) (lf 2056415) (lf 2056415)) (node (lf 141304224719037) (lf 9076545756577952743432) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 8707800026287440527368) (lf 1597573)) (node (lf 253981) (lf 8264852997332330070040) (lf 8560181064089500958776) (lf 253981)) (node (lf 12953559213) (lf 15033172008) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1130537656284774412) (lf 16980353237) (lf 16980353237))) (node (node (lf 83572078723204) (lf 3408183) (lf 9003056020057410568204) (lf 83572078723204)) (node (lf 11745452171) (lf 864776894657396764) (lf 9076897090125446414440) (lf 11745452171)) (node (lf 127007083520135) (lf 8265096203806836424750) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 747687706351681572) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3375481) (lf 7674584206371291693076) (lf 12013707411)) (node (lf 64324987412501) (lf 864777994169024542) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724033677) (lf 1135012667535769664) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 1130537660042870852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6715326495144419672198) (lf 1080971124496269356) (lf 1153012775078117412) (lf 6715326495144419672198)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 131955623329876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 6789041405042750504968) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 6789041407241773760524) (lf 2483134469)) (node (lf 1400995) (lf 8855211858086892765208) (lf 8781713129760258621496) (lf 1400995)) (node (lf 12953575607) (lf 7379562415175108132908) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 936833944174329870) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 6125057700878335901710) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 94568469331996) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1098968476816801819) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 107212584583192) (lf 9002947938064399990804) (lf 86321931657363)) (node (lf 103916265447589) (lf 6715398556030482104350) (lf 103916265447589) (lf 103916265447589)) (node (lf 61028197523471) (lf 1008916274136858696) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 1130531063778312272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3825410069) (lf 105564055650368) (lf 9002902910864219226148) (lf 3825410069)) (node (lf 4362543145) (lf 95662746484776) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 1130484879457419272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 6051207670890045292552) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3408159) (lf 7231862344203410636812) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 105563317338136) (lf 1153035866970128452) (lf 88858040197222780681601030)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 747682760227078164) (lf 1892515) (lf 1892515))) (node (node (lf 918820095354028164) (lf 3359055) (lf 7305739393590442262542) (lf 918820095354028164)) (node (lf 11745452175) (lf 7822284264148849655836) (lf 11745452175) (lf 11745452175)) (node (lf 128106595147913) (lf 8855446060660679245876) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 1130531060959739942) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 7305739397988488773654) (lf 6641530511650192507012)) (node (lf 1499191) (lf 9297969747952281223198) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 954875276826361932) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194345) (lf 1071986464089030764) (lf 16175194345) (lf 16175194345))) (node (node (lf 828746454143238280) (lf 1135019269370642508) (lf 7231952430489609371686) (lf 828746454143238280)) (node (lf 516147) (lf 1080963973643681832) (lf 516147) (lf 516147)) (node (lf 12691792315561036808216) (lf 1044920334828765192) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1693418338862825528) (lf 8560027915313891016712) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 9076626823570268815372) (lf 11208351879)) (node (lf 57727112241161) (lf 711654505716105244) (lf 9003074066341757288518) (lf 57727112241161)) (node (lf 117111478853765) (lf 7527136368864564609070) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 747682760361295894) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3309923) (lf 9076734911060837531662) (lf 783713206178758790)) (node (lf 131954281660588) (lf 8855392004271011168284) (lf 131954281660588) (lf 131954281660588)) (node (lf 1679437) (lf 963870381587415094) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 1062950677531951160) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 87421443301523) (lf 10940039198) (lf 9076734915458884042774) (lf 87421443301523)) (node (lf 135802505339063) (lf 7896125284738862252062) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 14227767374) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 140754334695542) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 1135039060579942512) (lf 9076843010646034153510) (lf 121506572181645)) (node (lf 1400987) (lf 1008918473160097832) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 738675560435449868) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 7674674271766769500168) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 8707908112678497615880) (lf 1597575)) (node (lf 532511) (lf 810731499300388888) (lf 1153030368606601272) (lf 532511)) (node (lf 12685058205) (lf 783720898397323308) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 698139315632504846) (lf 16980353181) (lf 16980353181))) (node (node (lf 109961364447366) (lf 3277113) (lf 9076861010750892507148) (lf 109961364447366)) (node (lf 1417261) (lf 1008892084880736284) (lf 9076897092324469669996) (lf 1417261)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 882795697320525860) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161436819) (lf 3219847) (lf 7231952420594004721684) (lf 14161436819)) (node (lf 64324987297813) (lf 1008893184392364062) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 116561118134336) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 1130517868967493702) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7896026205551489900678) (lf 11678277678) (lf 8560118002699601379364) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 9298239963929923944478) (lf 3825655861) (lf 3825655861)) (node (lf 6376054807) (lf 131955757547606) (lf 6376054807) (lf 6376054807)) (node (lf 139104664330421) (lf 8707502788712033533960) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 8781289767206029213708) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 7379508360984463310872) (lf 9003083065844430651448) (lf 88255274414894044227608610)) (node (lf 12819292319) (lf 8265042159511796252716) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 1062934733740933134) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 3020136461) (lf 3260741) (lf 7674584203072756809742) (lf 3020136461)) (node (lf 12684992653) (lf 8264925057125391384604) (lf 12684992653) (lf 12684992653)) (node (lf 7047028805) (lf 918833285265195060) (lf 7047028805) (lf 7047028805)) (node (lf 7047258185) (lf 1130538757407031332) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525670547) (lf 1080971123154092056) (lf 9076843000750429503508) (lf 117108525670547)) (node (lf 134702591025317) (lf 7895990176750040891422) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1130537660848177232) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 13087801408) (lf 9002947946860493013028) (lf 3825410069)) (node (lf 106115288719541) (lf 918833285130780712) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130493675550572552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 7305586267904576503816) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 9076536751577721241612) (lf 4764803079)) (node (lf 100617059360903) (lf 112160387203096) (lf 1153049061109858372) (lf 100617059360903)) (node (lf 1663171) (lf 117659287601196) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3244369) (lf 9076626824669780443150) (lf 1171471)) (node (lf 12819226767) (lf 109961632350236) (lf 12819226767) (lf 12819226767)) (node (lf 128107132035209) (lf 131953475846196) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 10940022812) (lf 9076626829067826954262) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 8264961087021922041886) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329734856) (lf 13690847308) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419347177) (lf 1108015261108060268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 237595) (lf 1597518) (lf 8707691956389057855526) (lf 237595)) (node (lf 1564861) (lf 1080969471201902632) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 1071941932593037320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 1153011673687425032) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 8560172032700990390284) (lf 13356032135)) (node (lf 57728185999369) (lf 7379409283991684235292) (lf 8781695128555888640080) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 900815588220796974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477))) (node (node (lf 122889) (lf 3342697) (lf 9076842997451894620174) (lf 122889)) (node (lf 3691421747) (lf 8855401011470265925660) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 8265105215404137693238) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130537659237564472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985504407) (lf 109964249595944) (lf 9076843001849941131286) (lf 100615985504407)) (node (lf 100617327796375) (lf 112160789856286) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433429) (lf 1080987063388209230) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 6124949611188743929864) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873420) (lf 5829873772398985314328) (lf 1153051258119880742) (lf 990895282651873420)) (node (lf 1548349) (lf 117653516173352) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1130494775330652172) (lf 1810525) (lf 1810525)) (node (lf 141304224686305) (lf 9002839845076273135624) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1153049057083326472) (lf 1597587)) (node (lf 794653) (lf 954846689523728408) (lf 9002947957855609290808) (lf 794653)) (node (lf 16980091037) (lf 7822230229749414133804) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130494775464869902) (lf 15101321431) (lf 15101321431))) (node (node (lf 2885804043) (lf 3473723) (lf 1153056753933271052) (lf 2885804043)) (node (lf 11068532865973856059428) (lf 6420241642551826022428) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4899528773) (lf 100067638165556) (lf 4899528773) (lf 4899528773)) (node (lf 16577798375) (lf 936838892849070116) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 3441021) (lf 8707691946493453205524) (lf 46731190542357)) (node (lf 93091568007182266614972436) (lf 6420241643651337650206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854109071898132676) (lf 131954281152576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929839) (lf 1130533262130511942) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677910037) (lf 954862087988478004) (lf 9076626836764408348708) (lf 1677910037)) (node (lf 31339772715033) (lf 900814488306286632) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 138553498501216) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 1152999579059339272) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 7674512144379207122956) (lf 13221568645)) (node (lf 99517413499013) (lf 7084369463003828371480) (lf 1153056756886061112) (lf 99517413499013)) (node (lf 12953575609) (lf 7822338316140471222316) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1130534357884059662) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3211591) (lf 9076536752677232869390) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 9297969746852769595420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416009) (lf 112162266251316) (lf 5436416009) (lf 5436416009)) (node (lf 7047028777) (lf 1130504672680280102) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525703317) (lf 734173611149213724) (lf 6789140491931134230550) (lf 117108525703317)) (node (lf 134702859460757) (lf 95668115193886) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223439) (lf 8265105225299742343240) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 1062977065811017832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410057) (lf 963880282359513160) (lf 8781695104366632828964) (lf 3825410057)) (node (lf 864792845495992472) (lf 1135006070465789992) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 712777) (lf 828747552714588168) (lf 712777) (lf 712777)) (node (lf 974965) (lf 8781325793804024987656) (lf 974965) (lf 974965)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 9076545758776975998988) (lf 2617434119)) (node (lf 1035923583015338118) (lf 116558433779736) (lf 1153056757691367492) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 9298239971626505338924) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1062934734143586324) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863667727) (lf 3391835) (lf 9002893891570336563214) (lf 43433863667727)) (node (lf 131403384938639) (lf 8265060165114212745244) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 105565330604086) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 864780749256523806) (lf 9076680872263355498518) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 864777995108745246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 9298113888429124780108) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952557) (lf 1130537662861443182) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269907) (lf 1135023665269669972) (lf 1153022670817132582) (lf 1269907)) (node (lf 2056381) (lf 954873077803057192) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1107970729612066824) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 7674593206973476683784) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2751537157) (lf 3457327) (lf 1153030365653811212) (lf 2751537157)) (node (lf 10920940896786378440712) (lf 8264852999531353325596) (lf 8781713142954398154832) (lf 10920940896786378440712)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1062934734277804054) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435924489) (lf 3285391) (lf 9003083042754686468110) (lf 5435924489)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 131953610063926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 1130512371275055172) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782161559) (lf 131952334995496) (lf 1153056754604359702) (lf 118209782161559)) (node (lf 135802505322663) (lf 1134993975838097438) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 16912449614) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 7674476113383164837896) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 8264843990133075312664) (lf 7305793459875714990136) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 1080980466318344232) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 1130512367516958732) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 8560172030501967134728) (lf 141304157569248) (lf 141304157569248)))))))
set_option maxRecDepth 524288 in
private def p38486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118a9c7c2ab07e94e363b985f4a7170c44332803304754e263cb87f081ab04340a840d381a6002406a4b5b886e2d6a9c3c60d08d214829c2c7930f1a196a27fc4090dd21f82104c1dd041113ee27d85d309fd4e0e2ff86e325654e06500821515014dfe502937d842a2a129bdc223043e08644fb5379a6f227fc10e8a4aa6f3086c1108ad08fe7184c3f941598fa61fc43f987710cf6196a0a9c153001605629bbc22b007a1a0c19b8246813302640038096a6eb019c04b5373809211da408c0051022203a9b8c0a70a0a03429b7c07508aa16ac24cc6ab09314db633b8474a6d7199411c483b845a0dc41304815902a20ea9b4c7690ab94d9e3b384cb0d9d4d9611686a304bd4d8e3b293618cea1b229afc6ab0ee20dd43db535d86020fd29adc60d0a494d663e687c523dd4d5e17c8384a4f749ec90c87c1244149ee3e687c524f54d5600c8190a6a704340ca50f7a6a643dc3e690d6a6a71f143e090d0912f23fc44b535188a608ac0258020a69f14343b0855aa69b158c2fa534b86560cf41fa53498cfa145c23e5347922e20da71dce3f1c7617d29a2c685009611e29a1c8e511714d063b382f090af245c42b533f8ee21eda99ec4cb26771a8499a485d821e0fd240cc81910b902be0f080aea6730b4416683f491bb23fc46e53378156039a249c45509254cd622a8494a66308b4998532d88aa4cb2999c32b0d061dd43d1533184c21a8c35784dea65f1b54395532d8d5e1252995c6ad04c14ca6086818ea64f153431748498c162122992c41b03e94c8e0a4813700414c86099814300414c7e328879c83eb18440fa531d8c1a162298dc6ab2633115424c531788aa1abc24c52e983b64ba2131c22d0d5e098a98ac6070a9a1482954c1db2551233e49388cea62722dc988c8ff107123e648688f8a61f1dc43cd530d8c0e1482985c7d30fe54bf648b88b2a5f71abc13048d391f2243445a481f903e234a438c91d10e128ae0ed8a2aa5d31854954c41103ed4a9e45c88e510b534ce459891711b532ce30a92a698fb18f495488b09457185c5154a779166245c479487b83ba078407346d18aa2153431486070a6e21ec36880ed1a9631f4699872314ee0bbc68292a71933087456b4a77a5d2181c3fd8d4d103630ec9538ad708961b3c5f3821b25f21aec529922716b60e846724a2b883e07da406c787080a1f7a368c5510a9a352c303854d0aa229dc3fd92fb101a103422582e30d9e2b5c5f392a30d7604f436883b314a520362a6880d17ce0eac65a480d9456181c314854d0aa221ec53b87fb25f6326422582e30d9e4bf47768eeb25a64bb43688ad71dd613bc95192ef03ee04bc12080c10a1e00848cb9203009e05ec12b8671006e113c0e8915323aa118c03588b1241e203434d859b117a121a368ceeb15ae4bbc0fb80990a2a1b42515c54d14ee4bec5158c9988222b5a515c54d145632cc64c83ab178932ce1d08be69457153497d8ad70c0e15342a8887b14ee1fec0ed92a725de07dc28a844b0d9e2f9c35d8eed244a4bb4120919718761b9411a8cb28da348947f881bb0da228aa984c8891226247a983c6a526061eca982c69f0d8d294631f87b28da31b9452846cf8d9e18fc36853038c96194439553018c7e190439552ff8d4a1eca97dca770a9a15443fd92faa5fb1aec5f352fba5f6352a483c81f120d4b2e20392caa5f714dc6a687d10c06102c1718be718761aec37292cf0fc14be61078b6ca5b7100c96d4a7790f615442a686290c0e200453b92f7843a341253bcd0525ee076c0ee8a76a5ef2b5c3e992d3083e07dc95192ef25da141406085f50222008496c92f5842e2db2979c38d25e30fa417052ef818e07da976c22f04620fd2975c11300414ba606b80db256e2db2973c4e90be94b963e9841d0e1e1fd2971c6bb0e8530be3e88c2ea5c3072c19281d0a5bf0194049800901cd4b7603680e6a5b71f4430187870fbd210e48e8842904b209421e52d981c6082a96bc11504114b564548887923a221a969c45708b217d2968c0c9047e0afa967d2b10e894b3637282a2a597180c37287e0a5930be4955c289082a0fd253bc21714ed246e3e883a70f0e10f43ee8825a55e22a240dc7d108121b943a089011206209440d88cf12361f842e892aaa58f105c09e92a2a58b07dc0f9841702a94b0617b835e985f180c3ef4c1b828a074a5adc1dd02ee0822456c68108f51cce42a8731922a217a076c7310c921cca075c0eb002203b243dc54d088621ec10b8d0490f7153443d843716d921ee2a6855110f6352a411c823115921ee2a6887b19c9220e411888290f715342218b5b1a0a087443d843916d921ee30384211a0a0e7421e88a7104a21ec2108d3318fa037496048e9901a23a431e4b5b8c0e15342a88b5b15ae0ff46824b5b87ae4a9c60d83fb16b610e41774c1ba54e30bc11083f918354b0e0bd81d090ff242443f52c18e460b241428ad7254e30ea60dd2a7254628ac09e8c1aa57f10c440052bd8592240495dc92710f54ae60868020a56f077410552b58ac6162a959c7410fc24ac648192af923a246a956c06501cd2136493884c90a7239c42952ab8ba614ca954c91511d14a9e0ed80cb1093106c0fb482190422122952c6510c82107c30b92a303ea1fd409e87a083eb076c09f81f4a547076c0fa52a18e461d0a94fc4e70a3d) (ReplayFast.packedGroup 6 0x161419c87a0a97f121c45f891711d61db43d954bd8d9252ee3b291baa91b51fc1e3476d8c861db4364863d0e9e5232a5cc75b0d4252de33986c8a78b08a402a8699278952d636a8714a9674afc1fa54b1898e1b1aa57c37304c152b6227802b08c952ae4329492a6a7070c9a954a98eae1b22a53c7710fca1e6a31dc7572375118e4148917116618ec99d84c7234a113c015846508c616d42ba94a30ae213dc8db910f2372414419c83590082450c0e193fea947113ca5154a58b5217d231dc055045220a4416891711ca22cc43282530c761a648dc933b098e4694a51c02b08ca16d42ba87b9236e0ce488754a19052245c459882d11ca219402a87c5237646e4a51834f06a252842d59142a94708a4129824f0d2a0b048da874b01d952863508455092e1edc2638771234a52748db549fa34a131c24a53aba75622caa4ec02b0b691ee601584650b6a15c48db86750f71526e2c987b0a933522416991b50a5e42daa4bc7710f61525635187650d91524e114869b04a55246351883a8e5f1a7c34d822908a220a4417882d0e5e245c45288e50e9e23ac4638865236a5244369876d0c79524622882290d36094c243834f0b261eda397c69b04521144414882f105a245c45288e511d6231c432848704a2164c160872ea91f2314a3e82508e5f1edc328876d0e5e18f4a46c6d32369522e22886970b32121aa44c2d526c9521e2c987b490bf08a442f546184de1a3c0d48089105e20b445288e511ee219436087370e7251848da5485856e520e15483f4a9034bf445f547f889646eaa3ec8e510c951ee0cd81c7221e166c084945aa8f3179428f54618452094ca308251069e46e416086a525fe51de328872ca8eb4e64478547386ea46e2a38c027221e043401591a508a651740118ea31d3e03dc85b80a3004208c411781ed07ea080416b93f883db0adc0f69422a8df1c4ca36c6510f3516d6227866d0ae611922d9c5b30bc616d2a35c077265951a62b185b0a8cf1dc4340865aa8cb15d42325463a8ae51640b548ad88a622b2a30c359288d517e3e687c7232a0ce48db545d80520094828545b88a2121c0b39459a88a230aa2bc6970b3e121aa2ac08907172394416438987120f841c5545380724fdaa28c05903fa059aa27c6750d994e2e113938aa89b1e6c17e879ea88f08a4a23544b8016001c0c75449845209ac12893ad0111511e347805f04a5124622a8490a88b23fc41f434d80e212521a4c34d07b20d22a21c6052883187c31752fb80ee4beaa1fc1790c4616c2a1ec13f0c22162aa1dc54d0f49065e01c808f002203420c9c1970026064aa1cc22b00860902a1bc10d029d1e96302862e8f3f1e94321879e8e37006406092c48e2f1c6c3208716a86b18242a987f70c6550ce2a686070a5150c63e885ff017613fc374942f854650b64908875921221d268ac7870f123452a15c8010c6921e64578878a5af088c96b485f90be22f412880dd278150a614282c8a84f1a1412454258afa17d240dc5411035508e05180cca8431dc43ce541f8ee25076340879c84170f741eb86210415506e3048800a8330dbc1b483f4a82f505c49982171255505e10a822112bd505621a8382a81f1964010540da81a503aa09c10d03214bae97583f4a8075014a019066a82318fc320872ca8131504a04540fa1a21f1c86a540d8f9a1f2c87a540ba432487439c921aa7fb4f949fe48d191922474468540981ba1c8c8764d518a8215242a28d50a80f02ec56f54058f9a1f2c84754038f8e41b211cd40324f21f2c90c402f844e00bc14d8238a8071f343e3921ea8031dc497f53ff821a05529fecd1d044229a29fdc0a301d14fe605180e4a7ef028c06853f58fa6200a3dcc7710f411ed63da864b0f714e069c093f38436088c57f538194d24b5e10f8a049423077496b85f494034e0410d8a01041e28429bfd37f041e28529f7d3ef149e4fc610a8b66a7df08849f6c21714294fae10e8a04a7d3086c56953e781d20a2c05182bea7cb08949f1c223149d4dee22986050c0e11f24ffc2230442347231bd37b13fd18d631b85d90c69228e1ea88af114522464898890a7c31eac5214a0f88a61a0423e86110b0a4a8a4ffd3df13fe083c50753df842a086c53f53dd88a61a149a8813708f928269ee93df044a086450453dfa7ba283c10b8a4aa7bb0854111822116c54f6e3d987b1070216ba9ecc3750b5d4de61ba87b283ef076c0fb49fba6f20894111821f13f54f5e310862e93ef4f5c1108217043a27da9ebd3d713f6083c50453d7842a086c53a53d58146033a9e9c1e103b6033a9e8c5650ef94f3e05180e6a79b0c940a753cb845e0a2c01053c98f7e376a9e3c69d0e554f161a98252a787005432d53c18d364ef29dfc2d50d521cba9dec45109094eee3e387cd24754ee60819086a76f1a9c39553b588a2018c24353b385b603b29d8c2f907e94ebe0248150a75b1cc441353ab922e20a29d4c73111e14e9e45e8915104d4e96009801901cd2e1e77b83111cc92bbe577820f170d4ace3e892b2a7471dec1fa53a18cb61f543bb85f4a73f2bec1078b90a73b1a743644911884a10f240ec81d12214e6e2278462890711442415399922a22f29cbc5e10be614825e2c35317894e5611382388fbb1f443ee47db8fa21f6a9c9c7d1080a1f729c6c7d527194e4622786630966)) (q (ReplayFast.packedGroup 6 0x46ac9aa91870d3608a442f8451009e450c2cd8487118a2394432936323720d6412a91bb0582112c3b282f0a6c71a7ca5d94e8a6ab3f3451cc06f29b9163607b8fcc812f166c04b410b8d2614bc9de409788a209ac34d935506a2524a03ed1b100fa3f3446c809681674c4c13e409780fa3f348d891ab08a2217c51c8097011e13540058023007600e48d2910f20a215d405994910216461c031869b090e22fc48b88b30b1a118423291b709de13dc32e91b30eb61b2432487110fca46ea059c07d1f9a46c442f8a39011e00ec887809709aa46948a1819f016528e68d8807d1f9a217c0cd81c526c6024c26a8a38a6c701f47e691b110be07140cd803f147302cc8d24a218ee21eca46cc4550d42133c24a480f845a4bea2c8c1c101291636011803f0b6a469218fc03b011d084e2c685db0b21042e2c9859928e60652059c07d1f9a46ac228914300c2166c08582290d36121c45f89171166203c41b8213011e008c01d8039221e41440848575000a049c05984608427166c2288061090e22f448a88d9117e245c41b81c728f6443c08480350aea049c10985ce821746ac8a1859b00c246c403e8fcd08a2461c085822d0d4609840e3834f06e6443c8dc810928c509f601881090aea0794093410ba356450c2cd8061236201f41c78451230e08b43518261069e0dcc8dc85b328ae2884461827d0f7e23fc43691b7107e24240b5888b0216042418f910f067228e223dc45308f54d56a3e848690bf217c8ca52eb8c2207ca970c67518fb1a7c36448eb8bd617942d6485f8f8a1f2c8dc91bb236e1ee634f93628e5f1354a63463b806a15d4084846502d622c4231c915107901f68d8807d08c61a8432e863a8d330d44129463988a601143dc4463837646ac02b807d00f63a8c74f846329be461c135919501ee03f485b9051014618e48dc949f0e5e450c326864f23761d9422586cf05e20bcc97584da8c7346ac02b865d0c7201ec34f94cf0d9a46cc26d8667236e1dc4a60910f0d324de48a1476d859e0fd2397c65d29791a662cd810926aa516a231d1ab00ae01f432e863908c60004a2e94c5230e03dca3890b72286527c2cd91b928b61a7ca44433186620c941fa446380ae01f431c808908c620bc8c388a529324d92231c0570112209c48a885f216e539c051872e80fb01f4397407f8da61bb203ec46300fe537c8c3822911d61a84a6491a500fa46e434c80f7216e028c07491b905b646d4a5e844f0cea19cc8db91b30ede16d43698c7c80fb118c47594c9234a537c8c3826b232a01f403d94cf2366528c45c88e511de2194a6e947f2992469422786a104524fec16082d705b646d434a876d04aa0d3c1e083c70f6e52e42d592e091d7118ca6f918704d64654040807d00f63a8c74f91ab01ee42dc05188eb2372527c8a191bb0eca112c36794e905e60bc426d864d0c9e4bae15b82a905ae0114975549f8d36114411483590b3e515c46288c311ca23fc432883f04aa05b4a4dc2c103f64fe2475c0a3235609ac8ca807b0d3e533c8d988eb29d2526c17380e8a93709ac8ca83750d3e526ca5f82d7293e52e2a74c6c90d9e19dc26d54b99d463a7ca4294b8a97f4fe40bc87b491d71a7c34d84510452450c475859b297d52e6a5d82f2a93f1de43d948eb81463a8c74f834f06d20dbca4288eb088a0fd416780e891d71a7c34d8451045223aaa4dc26b232a0f1c1a783c905f21a6c22882291d463a7c34f94cf06de46cca4288eb85d60b0412a886110ce245c45288eb118e1db4a4d8486a6ab07ec9e7446388c6015402894e9230d1cbe07e905088c74d548d5949f0e5e46e4a6f91870d3208a40dd8089105a2394432825306a6465423194b92365527e35084550056527aa74d0b729cb0b4c9b254e18c9a193c010535580ae1cbc8dc94df230e53848a194710e5e46e402b94df230e53848a182290d2e3a8c74f80f701fa42dc82880a329ce02240cd81b9035a4654887804103da04349aa94e511894d56228848726aa164c10080e9032a0b3c1b383f4a9cf08a441694e591ca219412894e3858203a29aac451090e164c9aa80e6a9c311441ac9457292651f6a3e88c4a9bf4d9416994dd81ee42da397c69f0e5e536e33994cca943006400580cc8f73146c23c472fa3661ee48c380550e5e46aca6d94a1232a06ec2318088a9b7115434f8ea31d3e008c015945d234a19dc263849708f216842d385198a3214242fa54a180aa06fca508088a96319dca5854ab8b4217d2397c7b9230e01548d9869f0d361cbc07b80fd037642dc8288089000200aca3891a5228619dc2cd945b29131b240fd821704321d949fc863505ce2f52397c82d0e5e23941a794aa8f731a7c7518e9f045a52248d5825f04c253241b98379070246948ca9143089e00ac0df8053011220a448b88b30f7216d423291b70ae219d43b8879b08324ce2a44c22d0d3e015c12f8261069e0dcc1c091952286069ca6d80890002166c0b5883f11fe230ca4454db80ae20bc4529499918e5226a449499236a1a4c9de463ba99218ec36454d9859e0aac05482948c774694334863b2365535e0bf81d0a9ab015ca4554d38eea0fd2a68c37906fe0fd29c7c91711d618f23f5c7110e2a1fac9c754cf8ce61a7ca66c75b0d91532e1168260a9931a8426394c78cee1b32a62d4952375530ea5d86cea983) (q (ReplayFast.packedGroup 6 0x24244364833921220ca444c913111121ae489886a913b247444e4813923a204a464c91d11912236493888c91af243446b480b922a202a31ec8ef0c79237e476863c8baf23842eb489f91c6175a44ec8df0bad0f5644e83d49137227c1ea481391360f52002c8130009202e4058004902f205c00251b18fca19eca3751ab8ca21c4a8d2c69b00c614b49de519583b64baa8c3c6a70921042e02e810aa287182c9eb510f80c6524a85bc4ad29a90d3622a834ca0a308aca134ea18faa4f42017c66b005d3a7603193c08fe71f4c3f94c2f84e64e2a47fc45326e522e622993489167114c9b6483b80e620ea424c1db109104660ef81188efb1f543be4295845e0a5212fc22d04bd0976116825c89db115c27641f183b607c20f9c1db03e507e60ed81f8849308ac12442478456091a121c22b04850916115824484b708b412d447788a611da23ec45308f91b763eb86dc8fe31f4c3f847ef8fa61fba3f6c7d30fd9125e22a8496860b08c4182456f88b215ba120c22b0481081e0ee8206841b0774106420583ba08123fac7d30fe920f62058c2e88f3114c23c447588a611d241cc0731165165e35591b08b2b01cca484499845e53121abc06f29c9098e03b826286ab114c9a243338c264b920b2c05d00c642ba095c50f08f1026e1f483e3070901f603e91ab0666018c8c3812b0136019c0b2805d216e023c00481e985a603a20f3c5630b59059604d812b038a52ba093c16f004102ce0e2937480fb026c03e87cd0f821f1c8ca91b9236e16ac9af40a1865a0fd204fc069045a0b4c12f409ba95e04ac04d9379297d026e8a181a52286461ca57809f221e026c8dd409f80be0ccc095809b00d604ac059808e813701f402f83330256519426491a5089e126c03584550d1e08a47508e9d038e443c084857528c200d445c88b1116e239448a88ff10ca202c41e8839000a09f4093809b20a207a40f3809f216e02840b28359093246e20b2c05f04520954a4d81648143164c0b381fb01cd027e02f81fd28a2028404f81650b2e16541aa83571143175c1ea88a111c502ce095803f007251ec8d280b320a151ee095807d004600fc8d2882d896e20b2a3ac6ab2669519602f8333025601ac99a807d0d5652f2a30c0351059517e3539334a37701f43e6945f232a4cac8dd545980d2023a31cc67d0c714fe617892ab05e54b2621a92c89143239c4504333825601f435983330f9a1f043e39195237246dc0e3949f09b202629bcc06908c9219e4528866a657112c1e4469984da1a6297dc5db0b593a8e27485249d3f0d941fa433380fa46ac346812b1d463a7c88794af09561f043e391b9236e46ec99592fb038a450ca3d9379089607ec85b83c100ca0ccc19393f905ae1db29fcc0e505d64fe417880a927531d7c15f532b80fa12ac3468451069e0dd48a1859b28c6516424352fb88960f1a8dac06511ed46ce35287b0922f019c48b4fcda7521b0251cc195003203a248bc1950016023a47bc08f117b002407448b3845a0e049954837a8ea1b02408c811117d16362f585b6825701f47e6812b04de461c51c858c8e3708b41b986ad04b9163603e8fcd025609bc8c38277232a1194a5e4261845a098412f83652671121630a871a88cb08b4a4c412b9f9a01f42618fcd0b1a461c02a858d230e1194a5784851f9a164c03e87c10f8e46e48db91bb0b561dc48a1812b221e517ca4f91a50cc600aca3091b30cf61f943ce458d88ca4beca57412b83521dc403e8027297616340848829105e0d3c48b88a525fe22cc41b88f7236a1a2c41691a5025646cc32f87390d8104ae34094a70fca15c4a0f8307025520b6227866328c91196a5784850b263f3403e91ab08a21a3402b8487117e22f448b89151166209c3e391b72976443c03e87c12372527c8d28663005602242e48464890b52bc7e6807d0d661f043e391b9236e46ec3b894eb230e08a4347805529da450c1ba933f25fe1aac8da91ab09c2523c22890b700da4d4c88794bb105e20b445288e5118e23dc432848504a21c8c360865f23661d7c5f154ed80fa1f048dc87c7236e53ac8c38055035253b4a5d8089221e00aca4f91a4a9db01f4a7591870d1e20bc41688a511ca231c4329447069e4cfc35591ab29731144a5c54eb8d5a0dcc99f54e9a71a17d408a856ea9cf0ae417954df85a64feaa6ec077262d509608885f48b07160ca1254d98af2531e227846484a708a4129469984521a3c34c54c58db25362a61c41907e9523e114810b0586523aa60c67b294d52fea5e807ca95f52bc03e458d80a652ec2c69462a95708b4a5552fb80fa08b497d8373297b1f048dc54bb804e51faa5cc59b090d52be3e69194a9570dc497d54a3814e17d2a4fc7710d025302a4cc6ad295d523635687b0a9131b5c2fa547f835a0222a39c7e50e2151c69d58088a8c704240cf816aa6ab169ca5551b188aa01d42d5849691331a8424ac45500d6125242fc74f0d9501f68d8807d0936530a41fc01901dd20ae493889907a9163641f88ff105501f603e885f00e242dc035858c90bf01f402791b12356114442f935500ce01a40329143230e42dc34d93790b36121c46188ff107e07f40d2816d069e5232a2ec69f0d9a190c3d954578212067c2ba803502554de60fe947aa6ab46c49aa807ca6c70b3c07553559f9a4d5403694dca6ab) (ReplayFast.packedGroup 6 0x4a2a5e5c065121a42ec945835723ea024c26784d724e2519405187b91162546c89c81c122f616cc2cd9349071e0e241a88bcaaa3700d42ba8461298e13bc33894530566471aa7fc6890d1e027c8fa50bb890642eca32d345250142ee85d927100ca4f6e2668092a177243434693db273252e48bd81c521651a663dc88b08a271f2494b4483a8ca144c94090bb014600e403280930936546c8e386650d32496422984c924e21a3436088f127321ee4a5c91f522f608b4169848304b51a66a8d91c700ca00e4049849b28ca144c94090bb0d3253fc8fa8689013d546e03280390126126ca3285132502028c15980d1048a18fc235809f24b21a648fa5465814600e40329465011e471c159943901a20334a8cc13d082e538e30a92a28a27028c01c806529c6023ca3291c7056650e406880cd027a105c28992a2a8cb01941349464a9c7019401c94e3012553fe01b86650d8223cc97e885727364e54277829728a5538e051806500721334269927124b24f6c3dc9465a9be47d29edc065116222bc89c808f26d71f349a4c1c7246542ee03293488d331a3c85d9345011e1a649a494488d3323cc47892fd0e6222bc89c81c7038248cc34c917aa6931cf494a82db27f54d160809096a17700f401d8039238e44e484b93df05a222ec39e8819252a4a6c61782db29fe48ca859c7cd2465428e134826d238e48cc850d3771a7f1f1c94b4d0b8d1e09bc128430d9052209c42b873104764e54128825308020c3414284291026223c1af452980aa09bca5d45238a46177429447b98d36018c39894e304a10b7e16f9344890700840c080e485a351949ef416582ca01a4a7782d1262e42d2168d4ef02ca01a403e8483298a4dac69f90a30b360b443138b791ae21ee410b86352162112c6854d3f838a1ee48584483a9de05940348d3f093601f40478023007e00e401d90b320564284279934921764dac349857508c222c49cc8483297216649ed90a2a9730184a5c55178b3644fa157c3f5055e1b64a82551590ea226aa89c2f906855446356825e85230a4432d550f83fa167c5bc550d8fce1e7aa85c58508f954263248710aa0b029414a533f8bc61622530d30127391d1e34e86730e8e1b22524c61526e90596a7790af1a7e01f43139509216a05943dc90b1267e5414851859b034a298431a94af0896283410b8a48a67f1a6c24d819b011a07140e390a32142166c24388c11186235ca2288dd28c6173c1a783590ae215d42bb90bf216642f426a8681267e42e423e86a509de42ec9b5873d0a951ee63e687cb0f8a42e485e90bf0f724302a84cd3f099e01ac85c87c1263642faa83c59b22794e462789390aa0b019c489936caa071d3c9ce550185820bb2a7fc44b0ea60bc2a7ec44b05e533be5bc815d19dd53ee0f289f8a9f30d9c0ca469980be1a62a7bc3390b0d53d63539318a93318142c4546f8c0e147a69fcd3f01314f7e01893dea8cf19b4a6353d187ae0e329c1c03f0cee11e2366c69f0d994dd620892a2a5cb10cc1024d3fa93653bc85a94672146166c9ba92e500fa189c69f86351a5a4f449b55375a9364b94a3780390336519c03e937529de428c85c90b50d1a166c03084871186237431393830b9e42cc2b987c10f9a42f485f94eb21614dd6a4d92e528de00e40cd946700fa4dd40e394ef2146428485c90af216a1a3c031859b0c4e121c45f88c325fa2374457938321654dd6a779375216150c617d8118a5cb01f4a77949900d64b94a184c69990a058c63454f380d2024aa78c69f292d53be07d807ca9db00e404954e98c2a07caa40d481090d53962c485eb0a4153562f2862ea98b01a49a454bf83e6185423b53838b9e1f1c2b89382a97b11e423b86810b1552be3108206a94f46b43e69192a93f1614456549b80d6124aa4cc4a52169524e03592e4a92300fc04942d1840a0b4421b825aa91f13a4057547d9d323a6c2fa4005a88a0012979c43525e52d061d083ab168151ee0fe913ea8df4db403e546780fa518401c936ca8cb29dca24546180ce024aa2dd4490cc600d447992fd298d514634693bca893198c3605431897a42e2a13d47d221d4f7e2799390a6bf4d7c74e53dd8cfa11e29edc839217d4f463a586cea79b1d9436753c1a60646ca9c5c4372713188495b538388f61a0485e53758f9a42e29b9c60b03e54db607d810120554dae296852b21754d7e463886704a14d2616a93458d52097a977d31100092b561078ad4a5d71abc24b52e58d42125a3f5c67b0fd518ee0cf863aa5b34b4ca7452cd8d5a4f6a965c06128b54b1602a9448a54b1f449c151bb83b64b128dcc693291d09f60d8827c812f018c04b51b7881250c2493c04b27b924763eb92a4922b1024966412b88a604aa489c039011d2436032808e90bf1a7442f490988a6519a477c10f279923b6113936a91cf088c9ef44ff8fa213fa472c7d32711238e30a92ee8fc71f443f14237844e08da11ec227047908ee113823a83d7075c0f5445f889e117a230c44f08c1119e227846683ff07640ff425584520952127c229049d121e228848684a308a412848e188724b62466c7d1259520363e8880c8fbf1f443ef448988a212223f0c7d10fc122be25b9460912b22bc44a484b915e212a44fc8e7113d229647388cc902f229440b482f914a20ba462c8e51189232e48488ca90db)))) (q (q (ReplayFast.packedGroup 6 0x5aca93927082d70014810816b0946011492c5527800a4084350834d27b54d7e160935eaa4b00140819020aa470014810952182064a02a27c6a1098e513aa8fc0052042008c0148245238d0d9612891f483d300148108f591eae0d9400381e92516546c84b8043238e099c13891f524661a8c1ab826121fa111415b951d01f24a02a8ec76705e5546e00280fd2041536600281b5204152960df923283d3001c0048005204209bc13a91f5238e010c84b8005204203c40f490fca68b536494b4365a68a0d9484b54918936001481086cf29221d9c93884a925015246002902129924d9c92c84b525015196357825e86cb00148108f591eae03fc94080f121fa5194945826f04ee09d48fa9233238e01bc169825b04be0d941b5863f048e091419782a707e9519600290211eb23d5c1ab91f504ce09ac8e392330cf2091c12282b1054e0c8c1fa82d7087e4d020b5c0052042126c25484a302d54d160029021268a471c13391f504ea4a2c002902106ae4f6e07b90fca68b0014810946524664d148fa826f27b55196002902104ee4f6e945936b856621629a2cf591eae089e11382b3048a50e431f86410646098499c801104ba0a541b583f4844f0cbc1134837906e4ef2977c035062208ea85dc05f06a2094a851c683048d42862ec85b09a5b051495a4c7982e6046204ac067038a025242cc67904891a6630285890913178c31744838aea531a15dc5a32949089e15d824082d74a0492c8677025500ce3428246800b00cc8fa8069000a05ac13e9259096e127c94580b5a6ce49c2002c0b521fa089c84b8489006647d4034827d24b2120c89c8227212e00b405a90fd298a4a540029271021622fc97e8575105a531c945865d0d46135c3b386ca84fb00fc2698092844f02d487e803323ea531494a800524e2042c45f92fd00d2120c89c8039012605ac26b84d3251622bc92c416b816a09f49404005806647d403480b521fa001484b80390126133407d9280800b00cc8fa880f069e01a42419139016a43f404e802d0d32133497580930132164c01f803d033605fc92c91c722f6113c1138059021200140b54699816a43f4244c0f5250100ce2448483227202d487e803325161a6403394ff24b200d42ba885909ae133c9409271234a22fc97e94c708c2197433884f3238e425c01e8c2f8566091242cc69900ce02d442c90fc8d3300cc945917b0d32120c89c819f0212122405a90fd0d362f2e2cd81fd259500ce85180329023042404e802d10212da603381c5011d20462288811297100ce85980b521fa120c89c8489006642848e340338d1e016c019866516d230bc4769233052e2f2c478873104a20b0416182ed252a1d4c94d4bcb8d821cdc50682f296d31a3c42a88570e6223cc12886c105821cdc3e682f124662836225929a91ef00f412044898936122494584ab096e49c492c806b2921122624d80b521fa122492c849f24e201ac42cc093007203cc84b4817806a113c08492ef28ad122642c92810ece126c05a90fd00b608a42419139007e19dca7f812b10be1b2c0358067212e4a54344927122f6027401684510a5e04242cd8817118e122242cc49b097a1294945889924e1120e01d848322f6206603381c1011d120e0ad803b016a43f40fe84832502206493885b30b36216494584d70ece53cc04c91f5038e48cc1c4835116aa52bc2ae4859903249c42cd815b0b66120c94080b521fa07f40d284ab0d1a52e496588bf00024bf442c84d324b2198c9cd84ef11b2156ca57936b141923663b4929a90b32da410284391a5a037463c481989064a0401d806b27b5205603584cf01251a66938863b80d62362241c0b504fb03ec87e40b580ca02d492c94ff2516120ca329096816b019434c849b103248cc31d91f5016a023c0e381c5227245ec42c88bf102a22dc988827d212e120c94584cf24e21a6ca5c4815903248cc03280b5011e071c89c8575006a1a6424d88af298e4a2c3388815238d216640c923300ca02d404781c522f6071c89c869909364bf49a3951b04fa425a05ac63b23ea1a6424d80b500ca0024011803d0076471c89c867104d24a2c26784d724e24a042ba94c711624e6474e852b01d20b6c94a463b903248cc34c849b00ca0d5c04f82d325161abc12d866324e20d3c1b8917b11ee018422781c72272166c31d4819816a01947ac8f571032471c01e8815251609b48fa809f05a618fc12d8245048e0be415882a707ea10dc0754815807a1a6426b867925020914159934488cf119c45b4699816a01940498023007a00ec01c91c72272425c3388699102a48cc40cc27304ca4a2c1ab91f4902b02cc8bd857504fa4c4ca63469980ca12dc94584b1093e4a0499e9270816b019485d913910324a2c1ab91f529fe496401a85751796002401e8039238e425c33886990132066c05a9233062208ec42c8467a622079409640b58ce215d401a844f045202cc8bd810900be09f441a88152622202c42d88b7272a02d4233469980ca126c26794c70d3249c25e5c0650126126c5e554ff807e1354049481980ca120c84b87cd2466206492c9465807e024c26981012501206685d91390906425c01694ff096e15d433188af1796516c45d803d0e6e206494d91c7272a4d26225829705e542ee032803b0126023c24d81c7179648cc92c84d50f9a) (q (ReplayFast.packedGroup 6 0x43f416f91f500aa025c938881f28be0cf43e3928a867b011c0f480052042131c512925924660ab601581bf040351c42da4125812e49c405a86a7024a4964100928b25361d2c33c86c88403001481080b521fa0b7c8fa805503d2009e01394bb275620b2092c81f012e49c405a945f00961a14263824725161f1c94b83372165025e05a809729b1041e2bc9466812f025c89c82271a7d025e04b8a0d016a43f416f91f50d360014810805503d2009c0448829104e0e2c39888f504a20b040838337252e19849a54107800a408401392fd268a207c87e88bd048d025e50680b521fa0b7c8fa869b103e0014810805503d23d647ab9233012e144c89c802701124b14414882705824bf49a3873127324d148878487069e164c3e49297274e198c92c804b048e0914183832b067a041c00c917b04020662083c0052042009c87e8f591eae03bc9a88201020e0fd409282ad03ca425a9d3c1e9016a43f416f91f50d3648cc0029021141a01542899139004e02241c588f5258a0b049a5c6c10e6e03b28bdc00901524d2c1234513844e144a506c005204252940029021141a0cd40d69138941b066c50683c8903f001481090fd00da45ec0d093a68baf207c2eb53a7816a43f416f91f500e249c434d8005204201540f4806d22f6537c94584af2a5e219412882c101d607ec9d380010b364b2a9d3c005204212bc34d805503d24e9aa97c8c52971025e05a90fd05be47d48bd80052042025c9195295a52a4e7216fc06f05bd5366a6c928aaa5b0c1c11d552b8e9e03b2a94c6510f41549e940929b0ea203b2a3bc64b28ed1d363a686caaa47009c25c8482aa3f010c122551d8d0a012c122551b88860fd29b5c4cb125d43f69b590fc82cf1a140b354df816a536633c9502a93f011c51254918c464adaa41c3f528ff1dd418253458cba1a14341934524b14f6e0228476a62f1a14025847ca52b1d2c94d492780560222417c6510c821e823dcc2d305d902d60029021016a22ea113c0470682428a0f6c337048d059e025847a816b02d494580052042130c002902102ce014487e805523ea013ca6f4167aa5202d49458167238e199449392950d1607a40029021011220a41c5885711ea23b436082970e6e4a6ca7e90b282cf07a4002902103da44e40b390fd00a252ec0b3822721f9059e0f69139008608ac49387b924e2115405a928b03d2001481080a300e2008408393cf03f6536498b8089104e1cc4231882f0b26060c0b3917aa62f0014810805300aa45ec8fa8183262d07b63dc927126d607b487e482f80e2001481080e926320b04357882e83db010c22a822b00e2028c010810f1eb23d5c9e780e9087207b43b6536b800a03dc8104227800a40840288043016a4a2c94a88270e62089c8fa93498586342a493c005204200a401591c724b21a14159951e8f734a5405a928b0d1607a43dc8023008a010c0209259238e44e4493857528b5249e0f480052042015c493838b28fd249e05a928b25361cdc33181e910b64bbc4769349246520be68591f48f73001481087b927b5089e05a928b1eb23d5c1598245044e1a0c28992328f734a5405a928b0d16001481080a326d64a0441787b9005200ac01391c724b244e428793d5124e01b4a5c917a8f7320bc05180052042015c94a80b525161a2c0f481bb297202248bd882700da03a43dc82d323e920be9b59281000a408402b81e9118e20bc47780b52516001481080290056009c8e3925922721a14287847d0b0a34fa9b5c0052042015c94a80b5251607a441b865d0cca30bc8e348378d161cf42958836a68319c49cd939509de0a5c9fb53318092527a095c045025546e627e88cb0bad289633c8a1f866a091a337c3130cdd24be03a933a925b19c49cd466f8cde08ea477c1bb011122ee07e9096816b02d4a8d909686cb1d9c36742b789ce1b720b5c2f9070d02d60029021016a008c014936b238d02d6a9195290ece22ec0f49295000a408405a91f50d2a0adc4138089093605ac93886a1069a1b2c87e86790586471ca938250856f4a5434a83652466548c3b388bb03d21cc485d825122f60b0416182ed21fa0acc15b806d27cd02d6a9195290ece22ec0f49295000a40841ab90fd11de02244139399021602d2477c49b0d9d22ee002902100aa01448fa835721f90d96a91952903d20014810949106ca008c0228043008249648e391390ce2120c45d882f125a022450e8057099649c21b2d5230ece5244a9481e9252a001481088ef2272009c4978a25143a1344265925924e215d402b8693143e022410988270cea1cc49cc86c9277a1a8c3918364925f23bc496c005204244e401395230ece54a40f4929503964d9c367859524e2126c8fa80572372022487e8827014601b43dc48ef941a23bca9195290ece07a4002902126820bcc05f9331125e24b450d80f7042e089487e8a071446038c16b8621004204341045331800a408415991c70052070ca41917a91df548ca9481e9000a408447781c322f64cc415991c70052520e002902100a6548ca94876703d24a549b386cf24e2126c34993a781124e9ca5c53318ece54741769423019a034c21f83bb0022029428786cf26620b82477c00520423d647ab89f911de03dc10e90fd143607b4a11843f290554a600281bb2041549e0029021005221941c580890936) (ReplayFast.packedGroup 6 0x571e37986ff0cb5571633e867b0b0d570e30880ab014617d41ef81f6ab8328ac02092f88313060c0c48020aaf7158c2c44795868255ea3c7c78f0f2a196aadfc4370c46062c10455bd8c9618fc3d055bb89c6136c3509318ab7310dc0bb8204ab6f188c0bc8206ab6b188c0bc8208854b1a04998847b018e07e2150c2a5079a0a82ad9c21f043229d2ad8d24b201a128c93055af896a12cc80f524fa49e400c2609256904b1f4441255ad8f0e4a62ad3c41f0fe155be30b956ea5f3185c97c55a5a89a0d0aab9c3fb2ae556767e891bd04de462a984d3090641563e48f958991125642abdc683049150be30b942ea32b04fc8ca52f5882e563a445c88b25ea3412412c8250fc1550609f8588aa7b05f40e8547ba8f642c2a90c60b258d50be09e92f9883e4a8a859c41f145614543f94d498f0e102437287dd123e248444488752af534ee05884fc9a4b20043184cb18dd2246a56ac7870f1234ea445c88b08222b5263dc2f72aa1221644688849117222c56a4c398c12562256ad2f915ad222ea908b6d2a8254f456a81f50c162894951813b027a090444583bb089618d408d80b1187256746a44c398aa23492445c60b254604f409d82410236289405881f518f630e45f190b31a7232c42008789046a56448ce888b0f3e21d4ad3958898f71ff463d8d378aa218d263dc60b254604f408d8a2501621ff445e8c7b2b121b7c61d8cb517ce22446724d258ec2566463dccb517ce34ac6728d4d18761ba44484ad598762b5420881f50432350c5f08d3705ce31ecad282851a4a4a8c08d813d2b5a32ba692c6170c2a351469284090f0a1ba4a179570ab5b100411a87892b22559eab3829cab571ab412e51b7850a46daad1c56b023154f65b695a32a7956a621882ecab4f1b7c15255a5816202ec9748d24ab475484aa08c3b25f22b5c20881f50c162894951813d196a34f408d95a319ca0bdc2008737072e1e2418e8889123e4d14ace8d4cab471004acf8d4d0f164d1448f88892b222f9aad0c03b0125567e20987fb117956763fd95992b16566e28a8634ab33104c9855597881a0ef4226559580de096a878d17303fa43c2ac9c88906355646200823507560c82ac7c13d03e1563633f82449107037c425c2c9110614ca05ec407017a1e2c42589252ae1562e3fd87f1261654a633d95290e2956263fd930aab0f17fc3f055858ef202d2aa0ca53042a2db244dc07304b5224620082f7072608d418c95670549220633f824290ff093421581d907aa226c448887f2a81214e4298880ab0709341625581a6120c6aabfc605251555f62e887e0aaf708d414f83d3063555e6208844caaef1a0c33f87f4aaeb0a94ab38320aae70a1415155718dd217fc3f1556f883e4c2a27fc5ff09fd55b637e9371275555ae20f81f4aabf0fecaaf88a9087a0f441e7956985460c74ab3c88910e5557e43888872abd559621e83cf0639558e27284fcaac3187c319555f85460f4c18e54b58cf652d2380c25728291bd638086f50cb55486a908b6ca9bf1074a6f555d85f20d1aaadc5e50a49556608d8320913f19f423d4825913e248a3efc8250fbd555e3c59542aa43085ca9055558c1621249518041017e04bc010555385ee550e2029542aaa310ac30d81630f5607fc1af885191222142a6fc60929bd553e3408478aa9b182c951554ba71e22faaa4c82529b1551e29c92a0aa8b159c08c5521aa423412a6fc7f729bd55061ad81fd05895486207953d2a421fec97c953b15ad5486a90953d2a82103c97c8ad703ea182c951811b027a103c45e8ce5196a0bdc69e8d4d0f1610142fd83972a870c74444891f0fbd550620787fd1a964be46a68ad703ea32cc69e8d2b0f0a17ec2a286e30fb624844838be72a7f1aec3a2553d8432351a56ac21915a954ee515861705724c2aa9cc5630b5d0d76126835caa6f13942995535a9aa1492a99c145068d54c632190fcaa5f156431a4d499962352469c878b17c61b3c3cf90b3252248f48e58275038e409aa93c3ab0f121aec91455258a8a4a92a90c21514a5537e382930aa9b317ec40654c386721e7aa52c0752651524e3108b5aa8cf1aac24853aba71a1e829d3d30906394d2e36d84eca68b17ec3c287dea5b31e1441e52b982964a8a580c6e916014a6e3059374a52f178c2c3529585ee20aa945c61f0c6102f620085f9017a4a0609181ea91ab1814318488391062352938c6ab092949664528922a4671a0c12151f589da17d28e3c58b0b0e45ee02493dca27319ec3ce90fd8ca21c42859cbe3075632c284bc0470481408683487cb21293d6637490989a7f19e41214a258c164aa2506c60b03ed236603a8492917b10bc1dd844c917710d474f82e0907f0704a09482d8cf2207e01e82448a27133ca49433d8bb615fc96c41ef8082055c0ed81ef0be90b7e03692b883d31a6c12841258f421e6c17c94c2816b043c182409780da20fc0cc4005816a43f416d90fd012e01c4002902101d2028c45d4097800a4084a90833d000a408404b91c7005207a416f8855272a0a5c05a90fd11b2049216fd271016a43f416f91f50d360014810805503d21cc412882c12a4a549a19ec097238e199494580b50cba4a52092c2db05d9025e05a80052042207c04b849b28be49c425784a925164a0434e86790e99025e0929139044e4a5c0029021016a))) (q (ReplayFast.packedGroup 6 0x39fe0ed85e90bc207744c58631089627da72fc44b0c6138de3ad86730e293826477807c9ba7077c0f095ec9b47077c0f086530caa00824c5c1db03ba18da4bfc97f11de03ec4c3ce3304d238724bfc07d129703ec70d48ef9d9209a479648118eb61b3a399cf1904d23a62186ce9704d23c0a0f6ce5b04d2392a013c2b52b190096399897f1e62009c6e984cd1e3a135c79f868d0936077c0ee802511624e64a5c87c11cfe3d5c3e680671dde0dd40e2818e804b1ccc4bf8f31004e374c26b8f3f004a3c1c0f68ea90ce200dc24d81df03b6531c24185711cbe00ec0a881c70619009e0138f1d00ae01ec0128f0703da3aa401b8733093617a42f784df102239fc2d781a911de02241338ed106ae03dc71b48ef8e6601ec013802509be3c74783849b1052209c97e9399293a42dc7a994f11ead204607b8e370b0b01b443d4027804a3c1c0f68ea9006e1ccc24d897f1e62132c79f82750b0a23bc0138e5f03da3aa44bf8f310e66132c79f8275004a3c1c338803709360fcc2f981df0bd217bc41492fd10ae531c9cd823b11da15c418381ef01763822013c1ed1d5225fc798873309963cfc13a80251e0e126c0138585809e0144b0a41ed83da00f46e9804301fa38220f6c585044e07b479f897f1e62161401285ef0bc2162433c83dd048e0cdc77787c51eae1a7c3b886c90f361d8c985458592fe3cc439981ed1e7e135c6e984cb1e3a0094783867909363d4ca4e88b1273242dc7ab869f0ece1b220f6c98703da374c9bb830c83db009478386630d6608ac399849b03be076c0f0802b03da3c7422a95fd004258040278075004e39fc72f81a9011220a497e94c7293a15c4aec8f5283db009403d86b30e6611fc26f41d58d0607b2012c97f1e62262c4bf8f310e66131478e84d31ba6015c2688f3f0d1a126c0ef85e90bc217bc0f081d51d524d4402586850b0a397c012960104ee01bc0398eef1c6e39fc2d781ed0b3620447a9858b0aee2762012c97f1e621ccc2698dd30b0a397c0da81d51d521a1402581e103be4d4401284c51e3a015c2688f3f0d1a126c0ee8089104e1cc49cc95db29721f1c2c98e7f1ea601cc768910f069e07b40e981928b0b0754754804b12fe3cc439984d11e7e077c0ed87c71ea61614aec41d592fe3cc439984d31ba600940ea8e5f009225fc798873309a6374c01284d11e7e252c4c3c7c71ea5252e0ea8e5f12fe3cc439984d11e7e077c0ed858502ae0ce4186c7cd1ddd07564bf8f310e66134c6e984d11e7e09d433284c51e3a015c346849b1b460754a5d88270f8e1f343e093991ea63bbc7ab95db2972164c18694eb1da11cce39995cd129638dc0388065130d252e4a58f0712fe3cc4b0680f31c11262eb068e08930f3c742568dd292970774445894b0972374a4a5c73300d6127c78e49458ece1562399d33d1e7e1ccc78384b72b991cce3998e09267a3cfc1f781df07ba076c0f0845326a20afcb09802110f62514a2f8f1d0956252c05b898a928b38dc1168ed107de076c1f28f4f05c20b0c4a280b7130d585643d8e36ac2700fc6e987331c1221ec0788e368e674cf479f897f1e620774b068f070e6600e46e984bb11151cce99e8f3f12fe3cc4b098f1d28be3d3c34584552c1a3c1c33181df03b60784a7080cd2bfa00841a682971da208ac71b8ea900b60b0c01b82690e65584e99e8f3f03ba584c445560d808a5832b09c97f1e6212bc2508dd31e0e00e4b06c50f27a54cf64bf8f312c1a374c99e8f1d03ba12b4445561185c20bb2b06c5f30bc253b43b394ff0a4e15624bfc97f01f638daafec1df03c208b403b8020a6bf00e4067497fac1a3aa4afe8e090a6e17cc2f081e103ba583c14b935f00e225fc0728f070a3e0b0416d82d3006e19c49e98f4f1da200e434a8dd304ce0154399c73327294d7eb068ea910f601946e9806f1da2099c0ee935f29630b6c075535f9e3a1a6c031887b00ca374c25481dd1e9e14ac9af80ea92ff57f4704804508a614dcb07960d1d52077c0f081dd00e2039401094e105b60b4c1728f4f1da252c479f82690e7a25fab07c5f303b617840f080d3019a011428f560dabfa382402181db03c20acc066560b8d421b22afed5fd01fe374a077c2d301dd57f607a95fd1c6d57a60ef81e12bd15826039837104b5581e0f682472c0b0cd42c5560380e2039ab00ced104de3cfaaffc65f04de1b02077c1e103ba01bc07755fd80ca21eaafdc60308161f82afcd5d500d657baa32c07728c957de03b86af29564c6423285b09c0357dc70080f101ea372a700cda501f23802afbcda91bce03fc71755f5abbe373a365c6730d9557ce2978c84abe32d5406c8c6a9bdb057405b8decabdf57c425b95eeabe33bf42558f02abdf127c78c55ed8c8a191c01055d58cfa00fc26995d4abd7077c0f08453007e0082af4c22b007a0082af3c1b3062228daaf2c6cd0b61578e0bf81ceabc31a8c364531fa63e1c4a399c73304a11e560238794abbf371c2508dc2abbb0124a1b55db80ae121aaecc34102ad53de0ef81db0bc217bc0a894f7029d575e1b987b2a81f077c0f08657281d57562868478aba3015c13895d0aba709acae8c1bf011153860ef81e129c1573e1a98bb2ab9b07744454eb18f7e3ac2ae5d5cb009600fc6da55cb9b8600f474b48e58c1e106447255b3844a56caae4c3370485) (q (ReplayFast.packedGroup 6 0x198c9cd4371898a0af628683548213010c15e40598ce652a2011c02503da008c3ad8059061a0424635837114021f941f2c44b10010dc6a678059061a04241b882671db21efc76e43719d623ad2084d4cf02121c7418682b5004e001c3ad83ef07ca21ecb0841098e8e0c3402c86731daa368c7b0826b056a3bccae487bf1eb901663ad86732bc207b402c8db11b761d6c33985e907ca0fac2f78c7d0b620e346ef83590b3a33e202cc1ed00b2042463581b7808e009a084c75b0ce6077c2f485ef03ba31f40e1810929ee001c0c8960b0b5904260f68673021101660f6875b0ce60164084cc7d1bbe4f240f6867318fa377c2f485ef289e1b3c3a38dc70b5a13446eb85991b9614ac6ba409d8096009a02cc75b0bc217bc2c4805903da19cc364864b0f361f946f1405983da1d6c3398c7d2792377a011c02503da06dc477867f004e0ad402380432b92008c0258243060e016404e8dcf0f8e376a04ec09d1cb638147a28f03036a15d433684672a45027613784c31bea393c76c8ec1293a06d46fc4059804a23bc33f82b504860c1c0db95c9004e012c0238213000e010c11981ed0bd217bc1b880ef08ca16c402c880b013a38cc70b8e411c4a130c084949c901739ec3e08e86813b02742ce8f491e22399c331952302134c4ca2b409d93ce0424733809d1c21042608487c11cb5042604e87c11c090276028809d102e3c0c3e38f0c80b317a42f785b10046572c6d68da51b6236a46ef844f28ae15d4084809d00b2167441a89d9101523be0db81ed12fe23bc6e781ed12ce03bc6d4496783da259c23287c11bbd259e003896712d303cc6d248ef83da25fc4778969000e01bc4c380f112ce38124b4c1ed12fe23bc0ed8969130e03c407c8e051e5a252615c851501a50dc60ef85e90bde0774039883906e252ac2d6819891df09d40f6897f036e23bc4a48007008a37bc07889691c35252613a81ed12fe06dc4778453045a077c0f0802100de261c07889671bdd23be261897f0bd217bcafb81dd09be222a0dbc1ed036e25244778bca929336fc4a48dce836f07b44a582330cfe009c15a80470086008c12183071bce1d843dc8db52b9636fc6d68da51b9e06dc4578df98aea119a6dacdb51bf203c47024df984ee03c46fc4de7929603bc700494b9296373c6dd826d1b7d36d671982771c4131ae6358db51b7609946df4dd38ebe53f24b3c1db03c2259a6d1ced504ce3ab2500ceb904ce3b824bfca0112fe373a4c3ce3304ea386a4a5c94b130d31ae635827104d63a32635cebd04ce3a4a5e5ceeb04ea3a4a477c27711dd2e0e07b80fd1bcd28065008ecd04ce3a92500c26f04ea3a324c3ceeb04de3af24bfcdbb04d236d24a8cf1909463c0a4a5c27704d63b324a4c27304ee36d2477cdcf04e23a920f6c1dd11de222c0f686cb045a01a4af5932d2bdd20460bf81cc8d971d6c35186ca83db23bc4bf8e9703da2524408895091df25fc74b81ed0bd21784477894912a2135c317898704ca01f44c5808b10f6252a4c3c5e10bd218bc764898b011621ec07d8e1c91df17a42f088ef08aa1334afe862f011a262a477c8ef130d25a60f081dd05a60392477c3e507ba07b4226875f00d2076c2f485e103ba23bc01c808d140218dc31784d710f61aec4b448ef87ca0f740f6844d0ebe3a5c4bf8069045a57ac2f981df03b617a42f085ef03c2374ca0794e11b46008404f825f05c6033438a939709ae4b342d688ef12d209cca3e85991d69261e034822d03be076c0f081dd13ee2504046802092ff07b40f081dd12fe4ab4710497f83da076c0f080f31bf200e44b3c2b9019925863a382e0857b19fc15e82449283076c0ee89408e5f1a7c39749519d4a09947664949929209cc1368e8c92933a4c1348ebc83db17a42f781dd1cfe071463581ed045a1194af585b1061a252497595ef1115252611681df03b607840ee808d29c20084a6583bb128325244b0821d128125261078217129123be0ed81dd12ce083c4a7430d8d46536a0f6ce7f038a17a42f781ed061a19cc26795e50a250c3663581ed08aa57a473f81dd11de0c344a884cd29da21ec44584b712d338140798e3292a357a40ef85e90bc207840ee862f12fe222c046802112a2189c704495183b607744a8820f12d125fe25884b71e5923be635803f0e671324049430d861a3b020f6cc6b10f631ac73f81ed0ce6204404694e1299907b66358e7f038a071c0cd88ef093602344bf95d5004e17cc2f485e10bde07b47358e1b1d4a51f47258e8d021207f42cd868f259507b62f785e10b1217a42d7898703da3b347378ec51c9e1a340848bca83db077439981ed04d20c3473d857503fa166c5c1497f83be078426c935112fd23be73f81c50bd217bc2d78c6b03be07840ee8e19111657bcaea935102ca1ccc25288ee98d739fc0ee808b111639fc0e2808b00ca01a40358c6b000e071c2f085ef2bf257bc4bf889f26ee162a70cc1dd1d9a3b14255888a98d717a42f785af07de0f941f581dd0ce61d1c36682e1071a38646358edd1c3a3b1476a852f2a1d31ae7228e2b1e4e3c8416183590b3a31aa722c5e90be617842f781dd1c8a3d8471d83590b3e07f45aa4e4583ba31a4722859b06b233e2634c2c30a5e31a459a4e198bd20fbc1f282e10bde16bc70c8e6f1cea3a047438599058657ca74bc03d004d) (ReplayFast.packedGroup 6 0xa8ab33c00702a1588620c96210fe9323e6a88c8f1ac95996008800701a1598e3da923eacc310643cb965f8c1e1fd2b2ec03929e5596e239814d2639595621c9654acb3183429385eb0b1d34be2a38d2eacaf00fc291551f882e547ab2ad55501c6019c1025653ac8a00f41a1492d893624b2a8fc13d2a3e4bd2b28c64b0d91593e0358092ac9b19343528f070041592e3748d64ac93122c27047dd851e0304a47429985321f72b23c4692639061e0c38700a85b34348288d06922b1ab43db485188121b9448a942d0fb90d6e428835aac8b0d0cb138244ac8701949e7490b8cfe1c4a43cc87912150b7616e9414ac83158c30684690b0d58fe33986c92c7b1924389563b830e0604010534d8c1a4d32b1cc00701d158de67e8c0f049a3252a03d407155202e462156358012023aaecd5d91c2158ce0048ed0ac63244c01c80110199501e05b9406ac5f1e04474562d8ee229443cd562b8ad617d2b14c24b0705206e39180dd1035547eb13951f0685589e1a18683068d589620482a32c4750b43f14ea585f23a92b0bd6171b3d58861a2867f1e21587e2049344ac3b02c4974561b81761ba41505619850a3882b0bce211ad1585601d8150ac27184c38187f4ac2301b40c7560f850a0a72b05c04528455806311820cabff1fe422655fd88664adaafcc60d0a3d38862048e21285a39faaf9c62303160832af6c6ab0f6557962148cfca9fb53f41c355df885a2e527f0caff016e31727e2cfd91f8a09cc7f055db8bda177c2c455d986724be2ae9c41525f20ce4ae85455922600e4a2a55d18c2e28ac15c87f4ab9b02bc2ee87f49e8b05ec3804a4b9e8a2f541d98a4aab9710cc22655c9817241c2ae1c3e10899533e34f94cf0f6556ae2f280bf015d569e2ef8728ab1b1284802558785f20e0a27ec54509f955c6104806d256d558e20a8147018a07c2aaac08f122600ec0f8553ba7f60812a91c79b0689503e01c80909fd3503c7f4550f9df63d341398ebaaa173bec7a682771bc953f6356806f04bd1c7e3c2871ea9f31a7c3d954f780ca024c00480e4a9e301949fd54eba896019c04754db8ade17d2a67c6430d9153363918d7aa9770ca41fa54ab85f60fd2a54d1df1fd209c48c7439f849a0e7c7ec549d80ce0652a40c0692a2151f617487fea8c301a4a6554558022033aa27c43925553ad63088eb484c756ac131825b00e616caa07cfd704d2407a9e4c2fb021a0d0a9e1c17903994eee1dc8810991f14ec6bb471f991e09346794287850e1c7c164539787c60afa9cac7030fe54e0e2ed85aea6a3019403681caa6930a3c1fa412d82fa04a624685b2800304b40008128a67b176c2f58526a65b08c4689532389ee4802989c5d92ab50a363eb828d07e9049e0ba8126a5df0194049453d895e4862298c53d090214c2975c1d328c20732965c56328794ae60ef82fb25553c760718f1ca0a313fc92c8eb0912b0d7444a89249f9b4adc0518ed09ec31e6c1a348d391a61bb27aec135028e00827abc0b911963ab27a9c3af073a2f327a7c75f0a493d2623485229e8b0ebc1d88a229d6317fc3748eb09e7f00740734f318af2516a793c4e91da10fbe1f483db07de0a42790c3e907b60d1278ec0e1004128461048a1103293c461a28347008e0912786c6e5188538762a0953e9a270bec01048e19d32344a242c615082e387447192a311c2121409a80209e0f0a3c1704efd8bc217ccb0785249dc34a8c77081f685234bb414883f49de7010c42c4eef80e2137a770c04101a13b760fb92a300824fda76cc8170cb600740744e879d0e0d2a76ac3f525da0a3432d4ed184124adc03680e89d9b011423e4ec980320652762c7770cb53b06034825a9d7b11a428f429581520a5275cc32307e93ad60a581f89bc718446f14eb181763ab629d95629cff1ba473f42b7851a0ada754c5410e813a9621b83f4985f010c6174e99882e3872749c6e30a8a4b3c746c6e32b0d3a1e1f482be9d030afc14482f09cff02ec1514e7b89fa229645288769ceb04f420b81f88e53105c95147278e4e1ca432d433d8bd60cf21b1c4a106c520de25388369cdf1a3caff4e6b83b6570a733c0552ba5396e25695d085a312cc168448580121212152c6810549393e2b195409a930eac6a449e793ce577a725c41d2a7514a626185289c8b01549a44483806a120a720c11329f124b601b892c83d3018c0f44e2b8d065722712c4b92939041e01a8106907f019c41f4e21881255c270ec6112571386e219938892370ffc48d4e198f824eea471c1db11c523860ee88e09c2f10440fa4d0b865a342a500c681140130e62098c389c23185cad34e0989aa4e0a700c07725d537e602590509beb10ccada4def8c4218c26f3c1f72b8203426f1d2a303ee028c9914ddf8c0e376e2a8862c854b11d430a82a49baf106caaa4dbb8c421ff43194db582ee10dc1c14db1a56e222a6d6c3ff268936960248583113d368e38787f28a2f141c28b85f486c700ac331868d06c60224414882725fa4e64a6385b92bb50d8e346802b0cc617242e19481298d0d861b183cf06c1342e087947e979701546854a018092542a44cc4d51131279e25784bb1df92766183879e906f018c41b49879f9a09424b3c0370ce24e52477c07110f5205e00b93c28367205c0d98835a8aa216a40bc67125dd202e003887a88cf))))) (q (q (q (ReplayFast.packedGroup 6 0x10643c787f4828f105c0a3804503e15b8e0a89644adc30bec1f682fd29b55b7e30a851eadbb16242c5879908f129c605c8a7098f30bec63c4ea18f223a82b6dc145029a023a76ac4151da95b663c8858aa6474c8c90d56d794020d12b6ac67d08e93b3633e8eccab4b1054ad256d380d65b4601e8092a30302ec05b8a789d7300f4977432f865e3ae250dc1cb066a074250cca19073a286a7e7c1c104113f167e791d5230209a413a8fc4a3ab3f3c13b826d1f8946067e3826f23013f3e7e791d504ca09c47e251d5a3aa099c7f84fcfa32e46241358fce9d0f105402280491d0d5b3e1f483db06955b362d58208ad970bec0988118ad7305e42d756af80da01bcac356a3882e076c689d2ed1a260fd2b44c64b0c7e1e6aa91c22b046219643239522acd7089410c8b0eacab0d1c3b88f61ac4e3d82764c0111d9158e6009800702ad58d630d816303fd22162138b94863b221418e5625a0ce079488e54b59c2252d4ab7561daa3a2204a1c8522ac2f183c9c287f0aaeb085c5a6552597aa085c58b53ada872425c0f852d3846a4672958c379267143e60fa87a09fc32f2c9d685289e771a0c3ce4ec59d8a5a8c6684ec58f0e5ae2727c6111c9d06ce01581b2991f18440fb4721a1f21f3486c40e58e42039432d490f818a04ec0f8460186f61802482c78b02463eaa44ac0652c6a039a449c03927a9223e004963890db071410448438012001c0734825807a023a3f9d2d31d8a17d2072c817003a039238fc6bb232d1806089830a86bb2bf410e8d1a86171de418242cb872e48f213fc55b210509ee13f827b1c9609fc13d92f92b82384420f81db0fa627ac4f68c5d059629a4097830b1a3a085c5ca96af05dd0c2e62e827f04f60b2c534942f19a628ac05892f9023655bc36f841f117a33f44488c0e859728ac05892f9023655bc36f8e110efe107c11082151a3a2e54ae5838f2bb2303caba8cd284f709fc6ce8aff041e086c10e8b9514d234742198df50826565c45e844d19a633f41c7840305ee59ac60786bb0596368c1718d69192a5a2405c8601049a0d744478893111a210c436890f03d609ec18b87ce85972bfc10e8d1d043629a41078b95086609fc2098c0f1bea22f467e966b0f6a565c6698d9d18ba3f843f7823520ae35ec64785410fe6252403e427f9b3a367c13f8d1d043a088410b83ff15fe29a45ca82cb19664c946b48d8b0a8a17fc3719525299a325421c95b51af6156c6ca84e50c323cec2b0882485970bcc13fcd9f1b3a0b2c1858cb31ad215142ff86e304fe225460785158fb64ac4a9f427f9b3a367c165830b196635a437185ff0a8a0b8c2088a69042a2e54ae5838f181e020435d953f1d26240c4828405255e21ac66987db04fe3a641db871e86170b2c6cf8d9d18ba1b941858e171b1617ec44a8515050a32542189597181e352466948959c2e1e146c545159b3e585cb0e96248617367c6ce8c5d0dca0b2c2088a69042a2e541768d7b2caa303c2a0808106164ba4811851520290b2e6cf8aff041e086c5ca8a69086637d4acb8cd32d96103c17188bd089a32546078cfd2d120e3c17b82cb2cd62252b65caff043629a41078b950866565c6698d9f1b3a31746a48c0ead5f5b2421c96af1a1608141fa828f024d4a062019280ad934be409796af2b715b1e11a8bd4a50317f4940540784b63b0403981c8a113075c0ec8a7e991f501c0698c8f0ab64222abac235080255d2b62c67b0f45550e3c5811b2a855ace30a813b2d652b46568821d042e29fa568cad1041e2d8ab61c17d00ca0742b60c03903910c2e38b8f0d191e156c807430983ae0c2418581eaad7f1aec74956bd84d24032b5dcc0b046a3162b2cd233110250e46fc90972cb15ae63c28cc4ab5356a422647efa46622043f74db59b6a0b4cadc56b787f20c72b5ac6e512355ace06381f2ad630fe41fd8c20ad5f570478e56ad8ad217d29d0c6ab27413c9e2f28f26ad570a1420088128fc710143f1564b801200640aa4d9ba5f257040aa47e18baa1f826b3cf0d1ace316c3738d9a9e1b592c3718f0cac97592c62c4da3883a368ab14c41d07e9210633f87108e43006c00a80e48d6b1c8435a874285eb21041fa42c587a60bd4b1482c4ad53006400980e891fb219c47e4eada4b23ab2b53d31d283e162ab52c6410f395a8e3c48d88a52b10a494a56a18eea1e72b4fc041029d5a763bd856b060957ceb4e95f3194d5a761d3839719b50c6e17b831a8adb15b43be569bab6a1ed2b4cc64f0caa1caab4bc0190016033a0b6c019019d05a63c585fb0242550a001c16d000605a2b4ac4051d1914ce272853b0a655a3eb478c94ad270bfc1c355938d1e094a1ead59307a95a46350865aad1f53346ce55f3873a3272a8ac4372be50c2e188830b2a2a0a72184c40106115a363b895bd0f655a2e44483d4ad13579464a48418ace159418243099082211c415887507a60c2414e531f8cf64c7aa7ed5b902ee53f46da4f579eae2482b43c679048d0b2e96d8cd2858f0b2c1e882c6ad0b19d4364864b0f393d262a78f48aaaf180c0919556ad0700ec0a756818c7e1e72b3fc16f060959f608983048067012c019567b8cea1e72b3cc06501d159de0058013011d59d602190a2ace713342d75671808601041a1566f88325764226566d99fa59ae3d58d94acd306640e542a387f6) (ReplayFast.packedGroup 6 0xf40279687006614bcbb28f1a8a5f0dc40278033007a5a1c120977500ca0acc29784a11c6a03cc703452faeca3c12027c3e72eea01942f38067041a01a41b8849b07e20fb42f6804f0a5e2b444c286790d9a217c1c685b705c22f2424e8e311d9639e46348f3497930fc41f382e10bce08347618e291ce631a47854ad191be0d524c2d767130914be02783710a5e19e434297671e3514be1b88e97009e00f424d85f10bbe0914159852506aa5d9c78d93cd1e55013e24d809906e2013c29797a51e3514bebba806706e239dc0348ec700ca38b42f383e707da14bc106838f04da0d441c18b0d01b62f22027c4ab009d14be1b8849b0bbe17b4bb2976b02ce4ddcb02404faeea0f9c03285e700ce0834034804f06e20fc42ef87d32f4a38d47678e7d0a5e0b0417087552be23bb419a83bd0e5220043188ad0abe31a6c0cd835104aa218ca2281fd2ce914be73e8ecf1c6a0f9c2f3820d0fae0fb42f6852f0eaa1cb417886a5077a0e347a585b71dda167c1a995f08a5f39f47678e3507ce179c1068f430a5e0b0c0fe8b34af4b126c1b25775807a126c04949859e0a127479743b5897a129478d437189360ed4b698370876b5e94b48849b09863c141aa83b511bf17c42ef809d2e8614921dac4c32d225e9478285e708aa08ac2ef87d70be20fcc34293a11e965c447678033076a1efc7a343b5860e089c19b8e5d1dda06d413583b48f7b1da43ff46ed8f861ef477297891e1d1ade36987390dd90dc6b488dd10d6e0dc4b488dd10d7e26121b8c22b2f4a371434297111b7a08a4bb086a71bb2179c22a85df0fae17c41f993a11bc21a2424d804b2d22374425e8dcd06e25dd46ea88f90da6237c3b78ddd03aa1f0c6e05775aec21a9c6ec835509de547414b96911ba20dc46ea977500fd5e9625b97a4af4f1f2477457a5ad2212e46e8849b2da55a4611586792d215e8e3eb86a70eaa1caabd0c7511e555e7e3e6979d8f8e3bda798ceed1dca3bdc729873f1e615e6e0159390ae231f5c3ea84552e211eee3ea86ad07021eeabccc7d529195e5e22a87d70be20fcc2f385df04561f0476f93a10d061f1c76d55ed8faa57b2bcac4a1020d5e4ebc48ddcaf2312f46e6578f8f8e3c3abc6c7c71e495e263ea87d32f11521e4139399290e4ed2bc5c7d50fa63ca43de8f252f130cdc79d57878faa1ec43d98593069e509abc2c7c51e95509ea1393b4af071d8c6f256918fae1f5422a9690af0313bcbbfc04305664fda485c76112155df63eb85f107e6179c2ef8f131dfe11549d05471a8e252b2bbdc7d50fa61e6a44bc4f727350ed69e28863112e0d4c3e983b508763d34bbcc7691001242e3eb87d312155dde3eb93b6aeeb1f5c3e987370e723754485c2b51215249e25d8926aee712e47825771895e12ec77f44a39e2a128c6f2576faede37142568efeaedf127c25c8dc8a9f31f54a7c576d8b5e1ed2bb5c4ab1dcd56ce79c87c31dd12b46ad98ad0aed33bec3e18f6eaecf5d9c25384b31dfd5d9e78b84a11e015d9625584b71dfd4fd631793f4aec718fc3d857618fae1f5411584530d0a196a22fc6670ae613c422f575f8f923d52baec68d0d1e3b1abadc7cd0f823be2baccf1b1e0a128c6e857578cc61984787575582ce153498b572988265ca2b95c6052e555b4603496d0aea70544acb8156aea310440f8574f866a50e24c3c68f130d5d36104888aae9318842198208aceb166c001566b805619a4a635525acd65492924c3372ce91646033803b0b21402eba49249201552a6a54826b04ca3f5aba5c311062644ea2bbc5771775492625c9248ae93127c2569002ae8f139c2925745869e1cc4887574385665472779c2b31de54ed634d93b4ae8301f490f911b862e446a11ec037047946468ce857323215aeeb5d8cce9fd73fac2b98ff6ae7f09947ef573d89ee0a6c60e573b843e2a02b9cc61f2a715cde2f1862ca4b7496c94c5735ae2653b27e8d7351fa23fcc1328fe2ae6b5cd4138826b23155cd68cc826723ad5cce3068586ae6301a412f572fa46a472413291f6accf004cb33525b8ae6496ab96c40d2e0211325d4c6e717515cae2c385e30c615ca63fd87f0ab8b181495a5489ab8a1c443eb9488aa670be41dc9532ae4f104c3fc9394ae4b0e4421e57238d421242121c2410486001c31f94caaba31074ae855418c2255021b1c05706c5396e0148e5aac6b10acb1a57218822572a2b6c6051bdd0c0e181856c99631024658558b8c12562a9a0c0372681569e0ed83352b4e0cba996c4171eba4cb41a5571f868a4cc41a1571d8f620e2263cc13118f15c6e340847cae33040c07d8f9cae2f404c07b90eeae2b01cca09449780ea125ab89c011000e0332b88c6af0cb55c3e30b92f906825c12766c51b1d995c3641c85acae1709d413391e685270a4c36e57099fd612847f65707a406128c9074e879d0e11dab82c4190fe95c0e1f092b6ae030f841eb8344adff006400580d0adfb185c3fa56fb81520fd2b38d67128455be689681e521013ad600582fb02725912750c4171d690bf617e8ea09d4b077475245cb8b962f9ab7bc67f0e3131e62b58c78adeb05fcac356f386aa11d447f868106915bc630b8a2b0146379aa36c67b28da1c62b77cf110c961e6ab76c6750cf20d12b75c3392c255ba656980b91a113a1e0258e86adcf16f42e28d84adcb)) (q (ReplayFast.packedGroup 6 0x1c423a4c1b506c63c0463487d707be177c3e9811b106e3c24084867f0e2237f40fc87491e1614ac0f28a928e931d2478a4837809e2f9c1b1897d1e0a1a3402781b51e0211fc26e88370c7e1a0c5fd8f131b065e1c7614d839e1e3c1408d93790f923cc25fdc36312fa59d241bc97d06c63c1441b8bdd8dda3c4a41bc36312fa3c1432f81b51e021f5c3ea822b17ba196c35686a51d8620dc7854bdd836a0d8c7808c6912f625e253bcf010fae1f544bb865b0d3a3c2c2958bdc92fb06d41b186791e0231a45fa897b89ea30bc6fe469b9e021f5c3ea86c31e2a196c3a58f0b0a5625ea1b1c1b518d22fec34d8a770cf22fec1b1811b036a31a4027822b12fa576cbbd497d82361f5c3ea85df0fa617b42c78f372ee215e4a5c8c0112fa1b8c32d86c317fd29de5fd8363006a046c0da8c69009e177c3e985ed1b061a0c2c78e850d1a29dc79b857918022fac371945a94ef4e4453b976e9d0b3cbc7a384f10af22faa6c1cbfb036a31a46c1869b1e5d360e6c18bfb036a31a474284f10e7e2fc2742cbfb036a31a46178e0309ee2fd26c1cbfb0cd20d8c01a81b5009e1f543e987371b061a34360945b11e615c42bc92fd27223a126c1c73717f619a41b18035036a31a423f804f1e5e3d342788bdb2736137445a803d11f2091414b807f0ea63d0a5fdc363036a31a402787d70faa1f4c5fd8f330cfe1c4439b8d831e5e1a34a2d85710af23a163cd8f3697f70dc41b1811b2bb606d423f804f17f61acc26c857517bd2fee1b1811b2bb606d4634847f009e2fecbab857917be25f426c8e850fae1f543e9822b021219fc703865b0d861c425fdc4f317d615e47aa8bfb0e8e3d1abb7c68d0e7e5122babcf550212383a34dc4f117e90d8e1b182270bda177c2c3869a9bd70acc0cb469b86c6089c0da8c6908fe013c3e9869b1e6e37acbba8e032eae1374bb75757844e3cdc3e997a52eae3ccabd2c6792f071f5c3e98d830e215dd60da8109173e3ccabb8c7d32edf2f7c3c28be4973f06d4634847f009e1f4c61782b30cf213745f28bdb0dd22e7a6f5c69b06c6011c0da8c691bd6380c15997658482065cbafc13d01a537ae34d81b518d20d8c6f58f33044e3cdc3e9975789ee52e65f9878517d5225e01888969bd7089c79b87d70fa619fc388885f1dd2360c3e48f2e9b071d5c79e469b86c61a6c27884f31bd6360a988c7571c293a1633c8e65985e382a6f5c0470cf230bc0138e0a9b0713cc27882271b0637ac11381091de25d7c7a04deb9bf6383c3e48e069b07089c0da847f009e1f4c42f83350cfe3d54bb3976509b92fee7af8ad58a562fa234dc1b50d350d8e0da8e5906c61a6e6348bf486c713c42798e61021237aa0dac37115aa5e3c2f685df0b0e2b5434d81b508fe013c1b18bfb1b062f7c26f803d2eca1f1c3468e65115e22c49cc94b916d23a126c1c5730aea3774bb28e6497f75e7c56ac69b036a11fc02785e70bbe17b478283710b0e3d1c2b98bdf09be360c56a93110b5e39f42cd8bfa95ab3bb47a383df07da39741a3831517751a6e0da976f1e0a11fcbab84df009e177c3e985ed06e2161c7a38ad50f9615cc3df8cad1dda3d2c19a869b1cb95dbebab847f0faa179c2f687c70f820dc46ee8f6b04de4b3476d575786e206d42ef85ed0b0e5d5c7828f471b06515e3e58eeca623019c0e088249b0715cc336847f009e179c3e985ed2eca397424188b726225dbc2d78e7d0b36515c3c38d82aedf00f45b457578bda177c2c3803d009e1a34bab87c71e1e5dbca5c8e8516d25e7abb7c04f117e4bf4241976b9cca5d943e68ef68f7b1f4c3de47258eaa4efa34dcf050cda575c76780630d3608a422885df0fa617b408d8579020e163c458873127325dac9da8e9d0d4a164c7a187b5069e0954392962f1b21575e3ea86ad2bad287e45f92fd143d5dae3ea87b10f66164c1b993b51d9d4f169e286c0aecf2f945ef878b17695d9601e8335038e59dc0aa43718d060dc2b3ac6ed1e0958163e987feabe33b3c3d383e707da3bb41c2826b06a62f3a9dfc7d7277d552e4858dd4a78b37941378ee2943f3db478a97951cd1217e0238a1e8b6b1b443ff41b590be19e422885df0fa617b44858767273a1b24af086890d3e16d41b8858714ba1b4c0da954b278a3c4c7b58edf0ae638941148d8d2c5e22c2aa5c6690cce3c3a9e2c5e708fe17b434f85ad0b32365a52ecf550f7e00120dac5ed0bbe19e41b8858710be242c3b3939d0d921a7c2da86892bc239cc22886d3036a3c3c7618f130cce08a485b876f2a9506d633c87670d921a7caf08a5d1ed63b6c0da90b7293e231c77b88671cc709ac9e24a5d8fa615cc6b086e31b2106d62f3847f0bda16b403d87d31ed63db47328599100215d40da8a5d0896074a2dac04f1e163d447b1802b0cd242dc45f92fd0b6a120c7af82271cc5217e42f8e7989ae0d9242fc6792f06217c6ee86c90d3e1efc6f0485f8cf20dc63ea87d3044e576c3cd404f89360dc4027885f06aa5dba73bc7d70fa61d64388485f90be126c73b951d0d9e0acc5e44e779ce6217a3a6c69d0e9939ce63485f10bbe242c779852698d317c42ef85210212147a5e4c5f10bbe2f24a8e85210eb2149a5e4c5f10bbe1c1c3b3852490bf217c0278371130b37442568f1a90bf0dc402784c309563722297d7711b9212846e2404f86e2) (q (ReplayFast.packedGroup 6 0x14b438e92fd12fa1a2c369865f009e287c114826f00aa094c1a78782943f3b0c70f889700e24fec6fb497d8cbe013c1f883e705820b845e58ec3112e00ac6fb978108cd1e0e97e852d0cbe013c3e097892bda3c4c7b5844f2cd61e0c9c7497baf1214b402787c10f8e37747b58e6f2bae3b6a485c7a90a5a1ce432f8031009e3bfc6e4890b12f64bf44798e6f1d8e575cbc5497b809e225c6ff82b3249250e47928335020e395a485c02b0d161ce432f804f1dce09dca2488f311ea4bf41c5889708ce37fc277977f1c5a01440dc89268f5300c423287a9106f1f3477347a980624ddcbc646ed807a1c7402783f10bce0f9cb6892ef01263b1c71682e100ce0b0c63b820d01b62cc2370c5e70bda57da31ed7111ca114b6018852d12163c7a2c7d3c71e4514b6b48852d12163d02296c90b0f8e0dc47aa4465899a5b4a1b1c6ed2ef9042e0188f172d223cbc08580311e2e5a4479784550fae17c41f985e70bbe08ac34193a12f1256ca0dac7d70fa65bda085c7c71e6d00c60da8c6906c61194018852d1e5e1ea479b867f106e163c70180432872091431e83351cb25e544589399009e5dfc718810b1e6a4c043a98f3c8c7b010c122943907be0fb4774962704ee3734baf8dea8b1f06d4634836308ca00c42968f2f0f523cdc33f88371e661a34228804f0b1e425c19a97a68b1f198c44b934309ee3cdc2ef87d30bda39642c78579187e27246af86e10f0218f241bc29708ca06d4018852d1e5e198c0278f33106e3cd436987390566380c27b88d391a6225a41bc031036a20dc1598e02906f00c40da852d1e5e0d8c23f87d70d523b2c1378dcd106e03cc71847a98cc6013c3eb86830cfe30bc7998e0309ee225c45a88f912f60a5c35b8f350d523b2c137826d0f5125ee34182451c5600f477482771b991ea66e693771dd114b60da803118d219e4bc18679006211940da804f0fae1f541158f330a5a3cd434986d312f6196c34f86a31e723b2c3d48ef31c051ea6114866908a2225c458939911d21ea49da497b806206d479984650cf231a46178e0309ee2742296c031036a14b43a58f3c8a5b1f5c9e340318fae00c4296869d0e9e1caa296c03108ca14b427884f312f60d8c0da8c69009e1f5c33f87530d523d047058ed3056630bcbbf826d28721a0c71c8ef1066a287c34d497b836a31a42308e0b260230ba296c03108ca06d4634852d12f611847a093b3277e3b3c334804f1c6a4c048d28c2f117e381c97e889692f714b40da8c6908fe013c4bd80310a5a4efc0da8c6908c20d8c3e9873f1da63d6c13683e51de114b601887530a5a00c41b181b518d211fc3eb86a91e9a03ec4be977f1bee09bc41b8da692fb0fc41f38e1f1bd209b41598e232872569c069452d8e6e00c43a98f4d0fae00c4354846501ea4f7c97e88f30a591aa616a86a90e6914b623286630d1a06d423f804f1c9220dc9e2409f98d219fa018c1b518d200c404f867f1ea1027e4be8031036a1194634804f09e2027c29687651ec914b623f84dd1a55027e23284f112fa00c40da8c690be2179c2ef85ed0a5a027c07d8e3a813f027c7a1452d8e6e013c3eb87d5045619e441687190a5a38fc1728ed90d863ae24bec031036a1194634897d1e8619e42308f510cd2013c6178e0d112e22c49cc8679185e38342f885e70bbe17b453b80f51c7529de33c804f06ae3b5c031948b18fa3d8a4bec465006206d463484611ea213c423f804f0d661cfc4bdc4d91a4d027e35981b508fe20da018c1b508ca31a42958031013e25f42308f410e7a354c0da8c6908ca11fc018852b013e013c4be84611e821cf469884dd0bbe13cc705804310830acc6f58241258e034a230c7d70fa6210204fc1b518d219fc39b81b518d2119423f80310a56013c3e9876b013e18fc61784611e82382c27993df1a4622d426e88d7007a152c122862505d2200a230c52b08ca06d46348460813f14ac23281b518d2027c230c4f11aad027e2958465036a31a423f804f1e82118470584f327be348c45884dd27321a6c74e8e39013e3b4a230c1b518d2010c15993f701f638e2018c52b0fae1f5411586790062275c32d40318cf214ac02787d70faa1f4c351897b0e2225f47698e9d117e4bf46178e0b006213cc230939b0ae219b43cd8f5492fb13c439d8d5292f719e402787d70faa08ac39b871909e213cc7328109262111960da8c690fae1f4c2328f050cf225ec78487110eae3c524bdc4651e0a06d478087d712f61cdc39d93c71e1525ee0da8f0112fa3c2c295897a92fb11947828679036a3c0463487d70faa08ac34e865b12fa37f427a874f139925f62328ef31e0925ee2328f050cf206d47808c69009e1f5c3ea822b12f61c666a98d23138e1b0c32d4465836a3c041b184651c521bb478980f51bfa30bc3418f0f0f923b944be95d71b8a09bc761467f8fae1f4c33f82b50e3125f69bb978e88cb0d8c2f384651dca09dc1368dc51d86019416988251d822d6c07544658d660d8c0da847f106e37141378ec300de11945ee4837807a019426c80928e931cd4785469b80ba14b4a28436386c61a6c6fe81091e121d2472a8047036a31a41599765173d1a6e1b1869b1e0a1d2472a8047036a3c0463480271e1213d439f8bf11e2a1d4c56a8f0a8d370d8c0da8c69009e1f5c3e9822b0cf225f453b8f090d36) (ReplayFast.packedGroup 6 0x4c5c0da974315a2041cbb0868508a6179c2ef822b05a25a4434e862f00fd0b4603d87d70be20fcc2f385df09c25c449d095f11e95041e29b85e70bbe18bc01897430062177c2f8807b0a6e1acc39f86df0fa6149498b81b50ffe542c08341b580621a1402585df0bda581a085c73f1e99041e5f884f51c29027e39f873b1e8501fe3e987ff1c2a01fc27a8d5280ff3d942958f2a80a314dc568803180a214dc083807b00625a4403f84e328d501fe03f80312d22041c028853718d203e407f8e352efe381a03fc07f020e014429b8c69009e1f5c39f865f013e3b0c1378e6f0dc223c41608731021613d46fe8c2f2efe18fc7148e450e91042e0189691020e01ec028853718d2013c2718bda813f014403f873f0062041c027979b25fa23cc737979680ff027c028807f1e1213cc70581070a6e31a407c977f1c7101fe083807b00625a44028853709c600c4b48810700a214dc634804f17b619fc7a0826f28d63b4a018c0510a6e31a4018807f0cfe3c7a03fc0311dfe01fc78d866300a214dc083807b09ba113c634804f0fae1f4c278979b1a5226e45ed88b104ee09bc7738ec72f121aa47928f230da61a2cb17407f820e00c477f802b00a214dc634804f045619e40858f1f0cd213c49cd88b511f20b4414b807f1e4606d439b939c80ff1cec03f42d180623bfc028810b1e3e13c4083802b009e19a49cd88b10e6219e422787d70faa08ac69f8859001e196c34f86a30e4a3ca47638f251cc60cdc77341b58fae1f5434e865b139a1d2c795410b80625a44028853718d211843ab8f2a820f041c01896911b9220b414b8eff0cf2014429b8c69009e1f5c115867f185e3c7c6ff866909e2225c45a88f902161cdc39d858e82171f5c3ea807f1e461a743a789cd0cb5041e0288031020e372408581011bfd042e01e80510a6e31a42ef8840813f014429b809e820f041c085845500a214dc63487d504560dc43e387c11eaa3dac23081b50d561bd2085c10700a214dc634867f1e81041e22a80510a6e31a43eb87d50bbe17b4115810702160b447828f4309e21a9c32d86831e8e161c2b985370bce177c31786271ab50b461688f0b04561f543eb84550d4e196c341978e85a30b44028853718d203ec0808e3f2efe3832168c05109e21cfc11587d50fae1154353865b0d06014429b8c690bbe17b42c382d10f8e15d47b687531ab90b463e3976a8217041c22a87d70faa08ac6e88dd90d4e042c32d410780a21b4c39d81071ba2371432f868b09e20d8c6d382d127be22c445a88f90dd603d46d584651b7a0b4ca3244659b8a113c114826d11d237043c0979286c730bc085c6830f8e3772083c10702161a0cbc780510a6e042c34181070e3a1b7c2f385df0fa60d8c3b5979f089618bc401436382161a0c02884f1020e1cec028853718d217b42ef85871aba15cc2ba976a8217041c01e8245056600c41158363007a091414b85e708aa08ac2ef87d70be20fcc9d0865f00a213c435b88fb26864f7c3e08e12820f00f4028873b0da6013c782866909e2041c1228c2f052e234c70341078d063d1c0288f0509e219a422786d30a6e31a402785df0bda161c2b9845f139222c408388e90d2a1a443e58ecf1e964de477641078ae61f4c3c08d5e80a300c4085846700a2041c78d84651ba1041e33c96911b92135c3a686ed1e450146233810b0a5a00c402780511dfe3c6c22786690cf218f4a4f97891cae3c9408388b10e4a3cac3b186c88e4b1a2434e869f0d463c8c7948ec70da61dbc11488e88c7b00c4773863d0d3e1f14794463d80623b9c33c852d0fae1f54115865b0c7a19e40188eff1ce630bc4bc84f71bfd18f633c803104d63b1c1ab8c2f1c5a03c46ff405188ce5a44028863d1dda09ac767969128ca0b4c07b8e348c7b042cb4884671e9a0ab63e9876907c9014623396911e0a042c296804f00a25e247a38f050bbe1f4c2f685870ae62f7c6008f4d0ed2112c5ff88050dc615345f54051805619a4b48804f1dda014476780551cce0ab44148f4725fa1a0c1138897090630bc8204051ad223bb4027822b28ca5c4416986831c6a3d1c02882ac88cf042c01884670c7a3bfc78597770ea23c5231ec467021618f4018872b106e1f5c392472b8fae1e0c392c4651bb21a9c39587511bc918f623386b3021600c4027807b0c7a3c8c39287a92f123c942ef85ed09be161c2b997a11a711ea60188f2300f61acc0278ee704ee137cbd08be28e4b00ac018804f0fae1cdc3928ec72eba1e0c77387c31e521a9439682c1037e4b123c1c0312f125e3231ec467021618f4bc497a30f8e3d7a370c26f00aa261a31ec46702165e8c3e68ef488cf042c370890b0f521a2c29687390f0625ec97e87c90a5a197c018804f045625f413b86c111e223d4398838b08ce3c3c34197112efa398c76144678cbe013c44b804f0056119c2778277037e22bc733892700a218f4707977f1c8518f61158683044e18f24becee51dee22bc1138e528f93042c296890b0dc21ea43c1897b25fa1f247128ee492f71a2c39c865f009e08ac47986c11cde09dc75f97110d065e723c1c7cd1b811b8648587a90a5a1ce432f804f12f623cc47892fd0e625e2437087831b8a377444b81071b4e25f46d74783af124bf4296865f009e1e0c7228ec31db6225c0838df71ca225f6159974e8f07)))) (q (q (ReplayFast.packedGroup 6 0x87449b896b12a6524caa095210c16106c4d489dd13462604951839905ee550a00fc6090fa6003c00ec9b708ae11644a082170bea18844b840178a52271422a84530aa61362007c5290c9a191400b800f0d5200743fe82e905ce18d4122825f0aa625dc0498fc4803b1aa4322801f001e195c2c086350b6a007470d862108665c849ea8631089a18243028511081e1034ba987a30ca627bc4e78955132202e437390208ca7191400782490f02114c92d91c9246a5d2c4d0401d803a160400b86a90b6a039c32986450d6e30e438a82e30e4225c406c89988d6f16d400e8581002e1aa407386530c8a1c4435b87210e961d3c4b580db13a51d2e4e380db12c91ade91a87cd251916d62c086350c0e1534318874d0c4216d22c0c52908aa114c2c086070da24f5c26c888a8b031fec35485290ca6191422a865708a61c442c084d91382270c4dd86e311164f5c302879b137a1e1491887cd251116063fd86530c8a1c4435b858103ba076c012875112d6083c4a946b788861fec32986450e221aa422a8017001e195c229801d0ede386cba4874b09be03a4171808f0382118435b879b14ba27d43c0c781139a1ba44c747818dc61b944c6474b8ca6191438885291382270c4dd86e30e951dbe32986450e22005c00e80e70e961d444b589d301b6388c3e68e348ea327443a7c6e313e91d2e0da8f408d531aa4395c44b0c691aa63228455001e195c229801d089611143a784df0aa615343a58b69077a0eec0e397490e561ed435b87a1009e1d4495186a88ea31cac00e860b0d534d7c4ac86a90172083c4b246a98ca61914388845521321aa483f8599213d1d3e294800f0e9e27043a685b50c4218c4304860b0c0e14444e193d5129a26ec37180b921311d36294874c8e9f005c00e82e701d21d3670d888a8e97115400b800f08a6023c26f474985ee555a395c45508b21c9630f85ae8e3314a44e246ed88665242333c7d31001144632986450a22199a375c6210da7182c31846b788a61164a4c4691887256d233fc5d9254514a600780170936024c22984550cfe1a2424d864d0c8a1b1c22984550cfe14a4344876320151a2625684c30972490a33fc5290cfe1a243b1845508a61a4434ec49f09563ffa33fc6450c9a126c22a869d093e19fa354c9cb13c61b8c4f2469d8c8a193424d845308aa3fec25586c71ffd1a467fd868b896e401a344c45508a6402a33fc4b70d8e401a333c6090e2118f621c92b68b6b005c79f458188ae1164314862b0be914a6294845508a616022c7c4bb2b1916062c08ffb094a3ff22c0c4b1093e4012294c4b90a5115ee1dc96f48aab10e4104452d8b7a276a294c45508a612fc2569240800307940d7800086d70dac74f41218c7e192438a411d8242047454a411f97762a2c08f8a1688cf199436044658f2e54ca230d4932d35114633d87e528410d8e35f86b91631041e2c4954f0b15027e286867b08ea16042bd875d0fca5224314855480a3014460586b917c1014635d86bf1a85013e30497288063014402780312ec200cc0838ee9066e3cdc3e387bf013d041e3e287cd013f3ce434f8f2e809f00c40198685020e0cdc1b1804f06aa04ac3de82d117921b3a027c031020e00cc19b82272ec2013c26984d1098a027c01884d106c61ef411443718b363a221b1c04f006200cc0838227066e0d8c1aa84c509a2134cbb083df0bbe027c3e287cd1e9639746e892a30372074c35697431d9e381c13594fa813f394c7768dc11dce5d6c3568ebf0a5209bc04f43638bce177c368863085a33bec114c7cd1e99041e01881070d0a217c2ef85ed0b165d540b384d309a24c5c287854f04521f4c3e387ff1ed908a66e880fd1c0d041e018810702ce134403fd79f00fd041e018810709a208a4bce8eec845300c408384d12f3e08a215ecde10b323722114c7cb1e8d041e018803307be0fb41a38145009e0d54083807f04525d6c04c804f05a237943b482bc85a309dc0df8a1c857b00c4bb086ad0d4a013c6de954b1bb209b439c8be284531f4c77d87690b69041e018803307be0fb41a38145057a0264bb08689009e5a4434e869f0d46041c6e08ee71de23bd477c8ebf08a21b4c85b8229117e3bdc333876f271d041e1f683e70d3e1a8c1c282d1020e2f9a168c5e70bda16b46de8de11b920d4c2cc8ce0820f1a8c34f826b0f8a3b7a03fd4571e8d0146018810700a201fc04e81b58f9a3bc2085c4c929350146085807f0062014426a809d1e81042e03f80312e8602746ea80ff1c15041e018853711be06d498b409f904e5d14a43407f813e14dc01897610d0a013c3eb87d504562b44ba188df00fe1354b48869d1b92369c6ec84f50e7614ac38c407f8a6e179c2ef862f006214dc46f93172e86041c0da82d12ec21f4c3ff810b00fe1a941b141078062547417485370dbe1f5c2f385df06e21aa408343718a6e00c4a8e82e90dbe5d841b886a50ed6113e2f385df27e90dc6018853711be4c5c0da82d12ec21ac43a98363aed23d32168c0310a6e237c98b8ad1013e1a1422987d70be20fcc2f385df04564e8426481b52eb6374204fc6df0a6e00c4bb0951d0bce177c03d809f15a20ba436184e10d4e041e9fa876a813f01ec29b80312ec22b4446f9317036a041c39d82d109c21a9c04f42d18d3a1a7c7b187c51de9041e018853711be) (q (ReplayFast.packedGroup 6 0x128e03580311d4e3bb418895a11cb908a61ef85df0bda128c0e08e5d254608a478285890aea331a251d5a10399120e78d80311d4e3bb41ef85df07da17b424181c106863974951831104523c142c4849f0aea32b2114ce5d00623a9c1f883df007e57541148f410a1e381c15f81e505362a82241cf1b00623a9c77683df0bce0f9c1f685ed1cfa16bc0e6974d0b3600ec24f94f31e0a0e0c767933106a20d147a383131935113e07b80fd1c6a381c1a6863f02550e0602982ad07010e2e018826f04ea3a42161c2c300b6261a1c0c0530896113a1bac4c32f210d66225866685a3305c06d8b1e8453177c2f694bc816708ec2b889d880c335d464987231b2d014e0188ebb00a63cac0598f4d06ea23e473480611e2a19c424f848311624e641148ee300c64ed4a45859306e23dba114c22900a63cac0598f4d06ea23e473480311d76018478a8671093e120c458939906b237942ba85ed0bbe16242ca82d126f23a2446f8d3486b300c475d8267216e3b8caeb8f6e80c3003c0298f2b01663d341ba82290cee1b347b7869711f239a40188ebb0fae1f542f385ed0b5a16641c08061137e230c32d94450d463b8c13380631bca00fc04a8e8906b2518a1c0c0b31e9a014c79584ad094a379473c8f3c86eb2f9c0598f4d00a63cac2f385ed06ea12b42528de51e7a382439786cf0b9615442d685bf1b290dd624f8f1486e31f5434f87b085a3179c2f682d080c34ed42438ee300c2165474442d18b2a575c2db40b3871608a40188ebb016609a413a8ee326f23792059c0531e5612ac11495d71dc65e1c31f80b30f6a0d3c1ba8371284d02ce0298f2b07023d9425580311d761a3411485e70bda164c2d793b501660b440148de48703014c79587d50bce17b41c08ee3259a0e2a1c0c38b00623aec13484ab0d490b460188ebb0fae1f4c45f88c510ae23d44768467052e1cdc39c87131eb5014e0298f6f0bce0f9c1f685ed05a23c541c08e890b6216747008ee3071a0d6467084b709723d342898de48703014c7b787c1125e3d32168c05305a21a841c0438b8f823dba1c0c3811edd0b460298f6f05a20e063e08f4c85a31f5c3ea8677102e4cd2029c5e707ce165cba680531e9a1aaca3a87d70faa01ac40b8de50cee12e478a40538d56014c24a8de480a7165c744822900623aec014827500a606a42618089104e1cc4aeb95ed1dc60d3cac9422984523bec16894f90f8a3dba114c2d1071608b41c08f2b2e223bec0188ebb0452379413880290cea19dc7b68f150cde216c9a18e248703003c1c5822d0fae1f541c08f4d0d46128c32d438188fe0e2c3ea85e707ce0fb42f68381259a0e1a1c0c38b07025da21c5c34f1df600c475d82291bca09c41f383ed1dc60e141c185971e56443c1c5886489473bec0188ebb0452379413883df07da19d433b96ed1eda128c1898bb487170e2c72d42298d963b8c1148efb0bce0f9c1f6852d00ca019c7248e89070608341a881fd161914b61148efb00623aec1ef85df07da53b429680928d9708a477d80311d760f7c2ef83ed2cba53cc296ce15007639a41a181f906220794545422984523bec0188ebb07e217c41ef85df07da23e4a8782651cd20d0c77183112cba01a43658e1504fa3d6c15f85272e7a3c52114cefb0a5a08a2352c6a52f0d14b600788151df600c475d87d70faa0f7c2ef87d307da17b42968ee304ca25d43d38f6f0d3e196c33a96ed0cee3db42c397668f4f0f9c1f687a7070a2f12296d65d0d9614b240acf3d102a12c478a48159e7a23ec01f84a5102a3caa47dc4bd1e9923e60188ebb11f23bec13882651bca3b8c01d94f291f3003c0188ebb0fae1f5447c8de504ea099c7a68ee3045a1654351865b0cee0d9478a85e707ce3cf425a974c91f3071c04c452d9eb63cf40188ebb07e217c41ef85df0a4a385415f84f5053630d2253c5630b0d047e7f68ff1094e3fba08ec11d023d003e007852d13d923a63c292988a5b089429648df8b3e3dba296c52d136d234e2ef85e70c6505ae217816a91970edc9ab416b876e05aa44bcfe904ce09d48f8452d912e232c6fa800f13da14b470b821f0b7a253a296c9ed0b8a14b2465c00f13da08644b848b5838a16ca44bc00f13da088c49e4841894e13047fd48378fee4e5477047df89e6422a3e4d2910f824a723dec9e70f791f0ead7924e8f7b2544afa452f8a5e5d623d4c2f92c891e0e2578ffc8f031c0cab7476f8f0e48f23a8c3b708991d3e3ce95ac8e9b38443af87f48e97185c20f956f272a1c146f346578cae5c1c7f847198ff21c14acc46b7ad160c62354c41f03f11166206845889f73a343718921119613ea32bd709095e12ec8ff46538f0a1602326c80704f519161d0824d23b916d61d592d28b030ffc3ef4529880a5522288c6232d71116617c83b7068d007617c83b7085e0e0a007c719001e154c31a87fd003a182c4db821d12b1007600787190aa618d431785e70ffa007222bc5e90c61115622a8f8501ee40da22ac0fd01e63e62229c0f301ee3e0a1cccf9701fa40d200fc87b170625a46d4400f801e191432686c8802f187c2d6400f8a52271400b800f08aa114c26c854d003e0e644db854d0a6e27d44e889d707fe17fc37184e51d1a414410e8921132a25644658d3b10910e664d989d3139a27bc2ff845308b241444c78221042e) (ReplayFast.packedGroup 6 0x20de00d86091366107c4bc94df106d26ee21c941692f326ec49d822112f126ee4bc843b1366107c4ac89bb137a10e4ae882ee937b25e410b896e92f325e43fd89b492f326d44d9841f12b228942188e4b12f20bb24ddc6470cb2548487c49b9886a0e324d9c9b312de26de1078956936726a44bec1dd0fa625f24d4c9a1136925e63fb8978934b3f741349006934707142d84231877a08c24cdc415068526461d3839d1335115e2f084568e6b1cd43b54231846208ac4c84995845a08c4115838f07620e9c1c2893b132a269a4d0c21d12ad267e2a993d6933309a46de499587ae26461a181452a45263e3d28605252d05a617b81688d53185c354498d8f0e25724c3c54f1d792616269821292a7254c4a7c787129d25f6219841325d925c60d881bb037a3e8a1e8c1b1037606947d042a39242249443a882305460f4421e493587be4a8a499c9ad044224d2494c971125224ca4b8c2210436251a494c21d1251257e4b8897d12bd2606303953492fb087449f44538dca256a1ccc453073125ee213896e92d7076430e896a92f3003400d94df272a03424bbc54d0c5925d63048ddf0aa21c0caad4971842e083c4a3496b89ca46e24b4c54d0c692596b4c82e092b3076c3e9841f25d925562a691429273003400d80cd29c60342498c9310f0e24e24a9c9a50f12277a4a8c3d70705253e3c2899e928725cc05b8942929b14e4a9b49418f2e34b249ec0bb01722aba49bc7c50f7e48c2493c69d1ff5242e0088007019d23ee0b183970f5610ac96048f985f21c0247ac439271123ce21c800e91db19d498748df84ea472a461c4110c16283441492a289474adcab884a2917f15ac0c185b090535d243dd8e1a902f162caee8586801f18849c4800f04112056046808b00411eee0518041001d1e9e95b83d703ed1e3e3048621083e4a8c50695c127120824051800e8ec701c4249472f8daa1a9c0da4727ae325c5a37ac5231bf201f236bc61f03cd1b363b186ce8d970114766847d0d021fd216fc6d7014e13b2007c00f05bd1a96007932c8d47003c76a469b801e5b9234bc00f1a25199e00796a28cb7003cb0b4627801e3d722e5c00f2c75049e00781268b2b003cb644485801e1212297c00f1e390a46007829087df003c1f744a3801e378a233c00f1bad0ed600786f4870f003c3934381801e57a20c4c00f03110dd60079320862f003cae342c3801e1e3a14dc00f279508a6007938482b3003c0ac41b5801e196a010c00f004106ce3ad94e682571ffc13d40ff807e11da02dd511070e096a029c0310b2616642cd8eb70f7639b2014c05300520e0402d809f8faa179c2f692cd2eb5016ea35805380520e04029803107e20fcc1ef83ed062e0ed402d8375036606d407f84c31b6e377425b8dc50d024cc404f812b068636bc6ea8da7057e0c4414d8b9c836b130c6e041b3898636f207fc03107da0f7c3bf8345062e0f9c2618db7062612ac1148dc90b2e0e0c6d983511765016e014838100620ed418b805303660b0c39b875f0ed21d4c0da87cd1d2a370475f8ee92f3e016c73780ff2662388c4798dfb1dca4bf442b804126810b0e02987d30ffe00a41c0831717c61f4c5f280530fae179c2ef862f0da22f6c37181b50e2219ecbcf41b380520e0401883170365016e347846711e24e64398866500b60b0c1298ef51e6a0d4c1a8869b1ec63a0c2cb8f22862f00c425183171d29128e018827304da3a420d9c3df07da0d0c5da84a3036514b693885ae889f179c2f695ed2ed90ed6014838100620f7c2ef87d307da17b41da844f0b220d0c241975a89471f542ef87d30bda1e743cf86810b11120e3cf941f0b11113e1f680310faa0f7c3e987cd089e0d0ca0e803107da0f7c1a185df0fa617b42c4879e889f179c1f393311dca12dcba643b587025e7c014431784e609a475f4315862a0c5c60e86e318450c5e37486e519750c5665e8c250dce3352114cde1006236dc6e083e707da36f41c282652b9d00a601493cd00a506ce01881b31d2a3acc18a8e4c83672e1c18983171ca502ce33987570e2500a60188ea707023bb41f383ed0452374413880291d9e02cc4c281b31e960e141a98bd283671f541f383ed0b2e1aac1c187b281670e04776822900623a9c6e8827117cd00a62f383e700525d346e889852ee6113c25f8f2e80533bb401485972f0900a6039822d00623a9c6e880291dda09c43e98f1b00ae26140d9819b011220a497e88570cde3d1c1da8f050ce202cca5643b580621f541ef87d307da4cc434083430f3906ce77689851ba206cc0188ea71dda0f7c1f683b526620d147a38313037e28da1dac0311d4e3bb41ef83ed0686579c72e41b3801e374478d805700623a9c13885e707ce3c1429781b31cba043407e8e07008200840518db0845302641c082291e5e00c47538eed07be179c1f385df07da120c0e083431cba4a8c31783110c4e32bc55e83b503ca165c7038f4b2cba3b3c1c283531939120e029838104523cbc0188ea71dda17c41ef85df07da120c3af8f4109464bbc01d803f00720d0c72e92a31e0a147c703831103ca13c455d44a39e5e03ec71a448387ce179cba6838104523cbc0188ea71dda0f7c2ef83ed09063c1431781cd0c4e4cc41a28f470626151c667448389623cba114c03107be0fb4241806b094608a41a181410125))) (q (ReplayFast.packedGroup 6 0x3645be49439912036c59d493f8ce212e44f7420d8a5e083249dcbed17461b9c603493988d2183409f95410cce53942b38565062e030440a86c309c51bde37b81b482db01040b68150926718842e582089263107cb7848a5850a3ac445289c89257409491c826b23f102564f6809492530a3c0574909809211ea479c021029e055405f8c8e91d3011cb4348c3883607da44bc28905c11eee1f092f0801b00343dd4815801a2052397c00d0e5d20de00688f2801f00340074829801a20a2251c00d094520d600688c28d4b0034352469b801a1a6a3f9c00d0fe5196e006865a8c4f003431345cb801a172a093c00d024d165600685948f8700344e84485801a1212297c00d0a5d0ed600683b4870f00341c347a3801a57aa0c4c00d03110dd60068374862f003418b42c3801a0b0a233c00d08cd1d3e0068908845300341144159801a05620dac00d0369008600680208e27534c3f8471197022bb41088d108ccf261c2f596468cb3154c31a46558c165102327d7011f9e0d22323d59d0c8e47a413390168c8f09d41348fe289f71d943ad956e846310643d0422ba49e1f0c93e84bb2029039ea5491df2342099c7fc40e584ca47c202ad22d23be09a48d0401b912e3fa48c7826f2389005637292b2801b20dc32386590036015411882e9002a112c3b2844908861d7c00681db25da177c2f880291dc2261ca9187a312a65e7c7a34015846200342088055002a1964323865505ce193c072898305d208ac4cb899312de086410a80d913d624ec3059521117a114c4d387b3135627a411a87ab217d003641b80550462005432c864713060ba4006822b003603344db896d12b624fc10d80b71256039c4ae898d046a1e7482a40e7846220dc073401584620154173843303ba005400d80e91da24e242f392ed082225e44f54231925208c44f544af875e194a118c83713e608c449d8221136908c61189521135108c602a88370c8e19643ce89b5134208c44a7857109f508c602a8837136a268430584530462191c32c879d095e13ee305866709f618c2333c60b0ed218bc27dc9e10bc650f2229c61f08a65102257c5fb0c9e19643d8897b0b0226544c844538ed218c2118c9b504622682117c605045d08c602a822d8c1618841168dee845f18842b6822d8ed218ba073c40d046101564f88055106e27ca02ac83701ce200407389a9106e039c22982970caa191c117822b083632cc38882bf1286191c32a8711095e0ffc058822d002a08ac33383072a42244c49986e30a8a3a4c27d91c923ee408c1348037047a088402a84bb1069199e257860b0cce1b8c10b8def12c5199e32386590f3a4a64110895303ea24c2257c6470cb226b437184af1d321d3a257c6470cb226c43cd88e888a7039c41b82ef08a612bc4a3895713121b9432386550e2619647ad86670e9f1d3c4ce4667801a08bc00a801b127226ec333495792ae1b9410b86eb12b5255e32386550e2619647ad82170442255c3ce929912a615b44c64957801a08bc00a801b1272199c21c892a928f12bc073894384f624a611289b49013247c492888910465592368c3a707fe246c9c983cf274d12be07389bc88a7039c17788370c8e1954389864f001a005400d80cd08a620244d08989128e1b9405b88cd1242257c4948833120e10e49c495b5135e035c98c854120a2041483d90830e8a26b425786d088a7268432386550e2626244a386e5016e4262073c0e7081e10442248445106e19543238713001a006c066822d0456114c598972e88a725cc4a186e52131039e58f895725da179c22980e700363b444b7495781ce07744b7445381ce20dc32a864705c61c4c4ab81dd08a600924abc8370c8e19541718713163e08b4976895713062cc44ef8ed304ca3bc24abc8370c8e19541718713089627547ad86e512e5039e4ab8b1f03f6005400d80e7045a08bc4b2495783f62c7c32a864f0c8e196407289970caa193c39680d9041e25f497681db12ad25f64be8e3e96631b944c94b1f8cb2191c32a84330c9e10c4072842f088608b44d5896f132e260c06c824d219527563278647045a3b8c4ea82690d923d3249cc417027a24e497a4ad5874e1602568c439137d2a86a8e8047042529de407970c86fb184c3fa437786fa0ddc1fa4a5d80ea4c6233fc67f041128de3288714943f1a1442f4a1d898a0d3250bc54d2bf1284620f96fc93eb0eec3da49ef805651c2100c02b097208024f6c00b000e06524c3c60d130d25d63fb89748d3b0774a27458f895a1a72259c4b30b1d117e258845e867b178c19e49598c0a558240cc03b103122fe31188be8f1f25643c748cb885e232a253c605094d119620c846493cf19cc73b423d8ce208f24f2c67528410fbe1f183ee85bf142c16f42b78df60ada4f1c0311d21277e0188eaa93bb00c474d49db806236da4ecc0311d4d275e0188eb693ab00c475d4309880e0c224e9d57114210b161e782c493a31ab4b264485aa3212124e7c4132b152736b6a8e8693970facb7045318c3214c24e4c4091cfd0cf62f7833c865f00c419749c7871e47521f7c3f107dd2716180877c9387159c2c449c185fe05c4a0a49bf8fa658a24dec837100125f639189d4906f20dc4be89b4906f20dc11289ea93670e4417b96b692fb20dc4be89eb043225ba4bcc21f12ad1d3620f86170e99) (q (ReplayFast.packedGroup 6 0x49c08792e508965744a42806f2b7a51fc3ba971c8a93247441a8548821f0084086810f2a760a244df4bb585ea185c48e92a926ea10cc0ed84130fa65c9c3fc87190e9624c4b32844d014a4b941fa836726a514fe29f8bb51b25247648e8c9b1a31247648e8c8e97ff1fdc3a5491d85ea321448e895317fe0bba48ecc8f05ea32146598a2b017e346411095d11c964be431081dd0c121f4c3f28a63123a04bc276938d0bea55ac2b74579a10a41d42bc903e937309644dc4bff8fee1baa5fbd0b30c69261e2a6846909b5254e21c878e8ccf3d244c386672e26254a5efc0c500412ed62a08d7096df1c8ca14494d8eee04542b7493b8e161be40da49158e4625323a4c219171d19fea68877912290d1e21c82890836243c17d89a70a5e049cad592b685f705bc097867e85eb36640f1cbb505ea0b9c0f18bb505ea24ec3a4843117be0d1c17d959716dd0bee224844b16de051417d4347868e2dbe5b7820f164a2c546a48b4a96df083c5c64aa78c8646aa1a3cbdf081a0ef41a349238c0e18a42a68982868f0d1c3bf883d12462084553811b05f7074cb2982f905f50d1e5b7892310422a9c08d955d068e0bee17d81cd03a62f76033819896df2f7496c8d80954f102c30181eb041e2fda3a4cbb505c60bd20f1cbb518461d244f981e28e93365c6118bb512760bd45b7862112ae0b8c3a442f59276308c5da8aa705ea27cc5ff42f592760bd45ffc20f171d2fde05b8b2496f3083c5bc42f598462a9c49d862105ea365c4ab874897bb4b644668c4c8e93315c6a088cd0d721b942a392ce85eb2f7c6118bb5154e18844ab80292926386c219893b081e2fdc17a8ccd19f22f743a48d8485eb524c31081dd0c0e3b4405580a905ea17d25fbc62112ae181c70d8433077a2fdc60d963325dd2fde207843303ba3b4405580a913960fd2553c93b176a2dbc0f182e9041e2ffa0f1cc23176a1ff449d81e317be10cc174856d2b2e034c5538c770f3e42725b7cb6f1b2d2f8e22591dc96df24ec2058d632d7e302249dcc2317be2ed4620893b15f2385ca90929b05ce32cc63b811b16de332c6c08c55180e1014ac7934496df333462b8d49181124ee57c8c23176a31045ef8be30c16548420882e712760b8c76e493b9c2e1e7c63b82e316de24ec06d8cc1189235cc6a48bf692771c5c88290fb08960c5449d83ab21a931066118bb517c62be46118bdf176a385ca90879f2a42385c63b80eb166e44143fe80ed00c243fa5f1c83515f12ed668c821d1a322f7c6118bb517c6326c3108439256e082407081272d662be25f1cc4117c62be4a908ccf264a324c6344c41988220dc57c4ccf842e2dbe5bc8b6f20a22c9265ec40b0c061b8c7ab8e8c976b346410e8d1918462f7c57c8bb51937085c5c74c69842e31a25dad521176a1884a498cbb193617ec6c24c9b98ee160456a839d193532ee0fa9195195b0f5c7e64c938bf617fc6ac4c8f9a32087457c4c89873a2442611cc23190b36541128d1898ef33343c58d84921f106c4874c6995aa2d2a620cd7518ae41446b14c239b2a087c6118af8986b26f49744c2397be385cb734bdd99f20e5c6664b3797ba2cdc06e8b78982f0a9c15883f495bb1e2cb0c4aa795ba02ec05c8aa695bb310405b8adc97ff2cdc5b791b716492fee09e81cc97e304ec062975097bf2f7c5314bed8aa61e925f2c7d526b92f8e2138b8e906f182c41b4bdf84422f221e5c0dd0e460f2a5e4ca6317922f7a27ec6e309f92f7e10d8af887971b8c2a292a50e820f341e592bc93930a144e44bc997922f7a5f0c4d10b0d2f7e10a8b8e97bb036406d8c8497b74f6c47f937297932f242a44bcb882e24ca5e4c8351a312f1617f852e976b109464947dd8a5e1f725d1c21f15f115266ca822314c514fe29f85491ae52e7e17c8db495ab1e1c56a4b9d85f253f25c3d59504b601cc9724b69874e14a259dc16b2e2a232a598c62112ed2c7e21c88f5041205bc29749338c1628349518041086e24cc051938895434be40068a2a941f185c38c49f38c0e15446dd49f1a5f204bc51595c1134e030409349ef848248cc55049eb87fe4a924f4c46d2b75278634084748cb7104c32d49ab8866188c4d586ec93bf167492349b3a5aa26ca4eac69f136326ec36449af8a1e2682152c41f13620a944d786a893a305f451589bd8182031c01049bb8cea19cc50849b783ea0f5cada4137826e4be24a7c045141d24e62a789388293028c0e593510072008209bc6230ac604dc0a489b71cd60624010848d129d26de31185630c22076c10392b70f4e06241f394a2936b184495a49b180924cc444f8a10935f3b3450849ad8c461bb42198a2b25f226ae0068208935315ac0c181352861269e21c852f04092016402827a8947104421984a29343107c30b86cb0d520124500847d0cfa28424cec7fb1b45265e30f87fd1bb5265630385510c5d264e27381b4932318243fd8630931b187ca34498986ea00842398588930700a42fa497d8922124c31f800708f125ee2d789798d560d3241bc41b109202fc95180c5106d25de30487f70c6125ce32084ec812300fc035809092df5104a0d863492db1884305863292cb1fec3048dee92c7154ca20495f8182031c035802092bb182c317495b8c0e25da4abc607264d254e2748374929f188ca9c4947881a4ec24a1c94301ba) (ReplayFast.packedGroup 6 0x12e48064e35946e28d2493c689124d38b627186a109b538ae8288a5a9c5320d450a4e238c1e1e5cb104c29816e30a270fc62703f138561db95129c270a3c709431987a60c62707c7ab17a53836ae093ff25f12c963d58b58949b05840af8b588597383c59282231c1a0b2c0c18a4d043e414450295c114d929361118a5a85970b2c5184a47948e41445264b9796521ba45cb4e13886a4ec2551c0bb154538367068e0f8446295a706ce0d044628d267cccf9004138369f292d704462c944d68a6d05963832441c285085a13943918882964b088c5924e0da36e28c2580c6e71601381e11a8a269c071ba46d04a71817629c236dc6db09d92cae37186e716553806529845d14bd2a7e05c80bb153d1b6e36d83f49b6301246d844fd8bfe13f204ac1c501290e8e1d983a28f070cec3c14bfb877a2fea4e8c17313a1251e2178946942f11a450b4d29884e34a20f1c7d903c5024626480909bff0194489433d8bda0cf2151c3fb054504760cd811c890b076c2424dfd884a109c59f4dfb8312081a354cc610dc6318a149c4eb05250926124804700861aa23a8c42f0ea137de01f847c98a7314c00d4deb9b5236ac04749a9861626a26f4c9bb0d8d379e30684710b11379623684dc9bc7507cabd4db79b6e16ca6f0cdc50d9137762178be49bb707140e1804d16a90c4e189911a9b7709646dd4b898f122e226ecc0dd1625375e1ba81d29b9b0cac3d04dc9ab7a1b226e2c48b0d3e16ca6dec5d928f12ece2ed85d90b5d294627084db0cee4e721d6c64314a10e8e1d183ad176536ee3d783889b6f15a43d94db58d5628826d9c28b015d36c69ee93310fe936ae01f803b0b1136a6033806b2a7136962b48da49b4f51ac93883889b4b1eb44e24da38906162a6ccc5b30ad24bfa645c0d9191532366cc80d9191936665c080dd167d3576344858f1f2116c61fa8d5d061616c26cac1d31402137a6c1c07d1b063fbc13391d29b0709c4b9f4d819b02360c6ca82651fb615cc7f24d959fa615cc7e44d8384e209ac8c68573230536068c88d8104ce3faa6c0d1db0ae6473a072c03f2e35015602a80e504da09cc8c74d7580fa35d4139826523cd35d690c826923a5039607291c49ae724bc2d64d718c7e54226b1c5ef1ab9322e06d8c8a90bb077c42e4a0b946a036406e8a0a9abf019caaa4d5d8bda5a741fa4c8d81b632322dbc28b0b6d3566018840f054e546a3f1d5810fc5354e26184b71ff9350eb998341263934ee2e28d169283183c4a04d3989b200fc2704d35882a4b42698c69f1441273623a8681139934b62b185ad00ea51a2694c42316b1349e19b8e809a471a842d9469b8c261a6a68ac787198d25ee0bc862312f650fa568c28915a1344e01f93dc99f3077cb154cf7807e01240e54ce182ce227c15f4cd580da4ca2641c0d901b6320a649c17d02e6324a37cc6f9105e2842667c0ab09d9332e0c681850041332624684de9983322c06d8b3c99373454654878519492f0e1d18bc299272f7c5154c8f860a192ca654c7798ee393a642c5db214126d6abd941f136931deaa792ca98d318fc34f847d09bd1c3617c838c8df71c3437d81b498ab5a1c629c03309bd31362908da50a49312668880dd18e91e0e01894ba874b56c4259878324810e6e05f8c4887230e6c52183911479083621c820c87370e6c1d28c9e989303140c4477d8ad21df2620c0bf16ab05f45aa4bdf817e2f7a611c17d0b5e01ac0e54c0589da194432487b28e0b38445088705100d18961f195710535060e3118439256e08240c1852e8597087c31282cb04322a125aac17300412d2e0b9812f03992c9610c8a148c4b086411182cb0c4a28524d4c29b07e9189631282cb1c2e08642e28b8a8e93008440a953c8c4b0b2c10c8549844a2d9a165c1dd0c4656fc2a4841b19660b2c21c8289256e08240708aa103120314ab181f11186011c2ef82bf07ea0b94a9880b4859715241658623135a10cc10481830dda37d43128b2513521d22592c4332ae2106c0748fcd001223ccba84a378e46296a4d4c623086608240c1957103ba558c14d8fcd25525d442ef83308e9351f4b9045b7817e02bc2ee88c282d30e540b442cb844a0b2c9f142df80e20082165d5b702f2152411287490b6e56dcadf9595136e188c31282df0596200c515876505664fec0328fc517b116deada83e1121e56dc0bc89b7083656fc31185b685bf201c165c2df0f3e32ac66f8d15059516de1e089a9285e4b1c09e92f50bb602fc01080710b6e58b4159834a8e9326a409e814925e90b7e0ee8617145655bc70882df0e164eaa2a4c5490e33089410f8ad28a9337d496b453f85ea24743fd8c22821f0bd448e84130c2e043c29f92c725524be4058811b0e92566445e86df0a921c6451b8b158ec218d251bca37043233246298cf71122301251bcb1516aa2c944488b4a8a930bd43a48e11123a185cacc853f1c2e4b1c0878549146e2ed65fb9528946f0bd43a48e4a93e33b8405283f50eeb342c05a8a110c8628da3a4c2f5123a1fec08785498e92365229fc10f171e0854531410f85ea185c48e8413106a10cc9ba92a92b822ed429f854903ea0bec08789f1068e16544d396650ab626843da81c3038256ec367927a821f043c5da82ec821f247417a87d30c2e10cc9ba95c10826152417d81f5258e4aa40ed80bf1c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x492c27b908090ff0bdc1c9887e826705c40994ba383c22e8a755c15703be509269dc1772cfd2e8e30685f509d22622114c5630c4605e42d794690d5607743e9934d09ce08a4b20973312f6145cb0083d706f91c662de8d3b0e32385c5d147198b7a247438c8d3a974737d45d14719936e1c62753d0511a211f768b7859b24c91dd63b692b68b2b5c9c17642fb823210e40ee87d325f2185c2ca841f025e3b8414783f528fe1dd208cd6b3023205bc3ee8126823310e44d38209025e0bec2f181188eeb3844508875f0ee934ee11296e71bea34ea74fc7ab15953a7644796a902ae07321f7c3ef0db93a6e0a0808d03a53a1601c8fc49d0708247418e84802b102400a46a98d52311a74ac7610ed255ba538ca7123022c8a748c0452a9d1a2e407868b29953a3617c8f451c2604c2743d30f1e21384e0f08e128b1b5b7c6de858c9ccf4bd4a8c96ff2cca0662614c0e101c6399a050c33f0141073e04681ce924f02e461446ad8856290a34dc80f28c21a2e35685b28d1318fc320869a8b1f249c344858f0d153a16102820928464c4a741d313008a36f273fcdff2cad39eeb768f109cef0be42069339003936de6db85ae9ce7158cb2d4751881a1d42737cb810e462e62736c21f150939ae1118a149cd30a14ac14c17a58e177c09e81db077a103421782f9182e544a733c13103a539961dc817f0f5e0e2435785b280b7016c00e4e57ad52395a731c64b2d010c163bd83049cb702e405b8c1c9cb353c49724e578152008272ac10301f640a4a2991069ca71c8c68842cb859626ae30a9375135607da728c7ab1a01315e62b87ab185939366bf87231b413926145948e9c8b00e4a114887911e4fda18dc8032cc5031609e92f50e52031405f85d9024e081cb3c81c885330bdc20088a90532221c18d46b785ee10a435b49898c1a262214cc7d1114e22a441592af05310a7eb11829e9c8753643c58123261138e61d590b08deb01f444086f49c5709bc857435b82c60d6cb1a4e2982e25a4a4c9c52326b611c44c94d539aa63f4c8e0826f231938061ec93d082330f6408c4dfb8016001c0cc4d5d9fe606b488f4d539aa609a413a8fe49aa747b4133901a97db2fb46a9827304ca47a26a9d1bd04da462a5f6d225233209a48eb4b3196622fb413682771fc52fb68f4826b202d2f265e48d531c712f2625884bd097e3ffa598d2251fe609bc8eb4a59a01a12ac80248c991922c9a52bc0750321295659388c91699291e762923c948b04349d74a3780b60e0a517c007029d28a60e88339039501ce03981d09427189c97c495187b22542099c2ff02665512503c6231bf5280e09094b693f30edc17c96ed0d92578434f88ca93d73f14607494fa99a3252468c013000e5b8a464c235162d214e291852508e613a401040df81be1c8cb1a885328510b261d382c88d371c2434d4249883e185cabb8248909725ecadb4823a5aa56423edc23517991d6621b94fc8dfb1bf43d0474587721d123a7d2e10e9e480a3a2c2f92a3d1c5642796348dab17e473d461d874e2442098c1310282008227cc617258e55acab795291c210b261d78bbc84c329a41648a5709f2098417485331462296c53688a505ce28d227cca5704c213e441a861d140a1b54535461d8a6629b227cd37f04c213e43fe861f0da517463b08c388a67187c4c844f9a6fe295c51280b104c213e4abf8e990ff629ac51e8a6d14b61b8cb4a85ff1d5913f62048e9289f3098430f8a6b14be296c27286d30bf2289405887fb14da1b8c3c287db09f9098652b826109f210ec2998bc90ba2188470d82e917da035c52d8a3114a6139429888d11d61174630e937e8a6714cc4b28a6c8a67187429985d08c3b09841738835191a296c51a87150c3a29b238ac7fd05ce20d40758411144a537c61c804f2cca253c31a85530eb2503c44584931ab913e652b826109f20b9c52d8a350c3b22941748a3089f313e4536853392ca4dfa27cc533021d098652b8a6b09f2098430e8a6d140a1b5665e8a5a8c3b3a645368a3d0dc617fc2a2880d1242241ca9f8a268ba3284c1078a0289f3098429982f484c3295c4b2826126fd0f364fc820f140d09863fd8e4b144a013c61c867b0ff6182420987d31dc2048438a80a50daa09845358e291462187451a42c9949e0b245348a5727d613e42e893ed1d3217fc1ff8a3d074e2034492882312220f347158a308ba313e49f685ff14be14cc3c2891d2b7e290c211839d0b0114ce2dc8a5e89f34fb45988a6c8593295c5278a690e8a29ac72182c9079b4fac41b8a348593390c16080ed0a8a28dc4f584250582296c9f58a6d09ca0374424841b016202fc4998a43073a28a448e839b295e03a403280710a6624441e683f90592212c51e887d2576174474c88c9120213e44d095471c021acc26f453381ba139445388a91156233c46489070a66551c2e886b30d7213e4529845b09bd28a62c987ab0f6a48e4ae983c28fb749643ed474594d2390c722874514aa28bc8288a588e8b39143a28a29148e29123a2ca571c8a28c41ff8e8d1242241c43a86e30a8a1d1405d961b054609cc5134e4594da293c177895327d5291e3ec8a469c872854441c217149d187652d85398a7218744414e3f8c0a162a71dc3db051e3b82130c1db08621134b328edd04c20b82385c41d0e1619d43fa4e39a496) (ReplayFast.packedGroup 6 0x864aba42238b721c9c11183f9044a524c30c811b027e17e2393c223044a20d42dc8619027e345a35ac3d71db91866305862126e632b495145f9880a1e1c4d98cf48ac301944de44e5843233f2129c21919d646dc615422584320fe43ec8223060e164c112843b1006094c3da82872be60f0491f42538876094c99282ea84a708645ad85d908761f641838ec505d60864183841b25460b2408d880919664c94129422584320fe43ec8223060e164c2de8e170f3e3b1411287b5050e2e1cb1b91fa844b05dc1dd8b5b0bb2089495443f989ca325c1118561106a524c27292f92ad6046c63a83f9192231b43c489b28ac3086464a84e584461ad431087db132a088c35a879d0e4e203421283f92926164c3da862118c634046b687ab050a0bdc6bf861909ca32ec183879f1b2215843c485f91ece3da4450480da64a3ada3edc6b50e4e088c41a88010dd51c9e1118835060e1f6c393479d8d6a088c41a83070f3a34843edc60b0c42076cab58a2b2b821fdca6f896d1c2255b4ab7479d84461ad4a4988351d1a164c3da83070e821c9e393874399660bba3a0c8010ada1e7c64d929c8e4f088c41a82ef25f204bc515956b0c161f4c2c98621060e076c37c80bf09da17d42b787732ba11ad610c8d9f2ad6193610c85b91b15174e10c864c8113126c04445319456107c30b81db13e1089672c81d084471ad41118dfd044a10141d38727264a2b5448d843d165a174c2ff86e5114e2ddc5cc88cf127232345c0853116d91c9e6fe83a70a522e2a35ac21704471ad470b822306b716e45c5422386b61ad41118e17060e08943ec879f01d616e464187870ffa441238ac60b027e154449c89950bc6379ca1e84830dde1e74746864b21de1c9c24a888b094a43a2377d19503ea04fc09989bd02f6072c0348e008d6b1ad4175435b844616f410c8e1706b616d62dc8b8486b7089417485b506b5165610c85948dab086406d80d9190d16d610c8e17060e1f643cf8ec50822101421783bb275a1b5448c94d9189e16d45fe46d58432186c0ec87d1109a4aec2eb95df01b207fc0ad82c510560a1462e4287843259b2111c2230daa385c2dc8c9084470a1c36a8e170dde08941118a250162385c2dc8c51050a1e1c42842239c2e088c377c5b91b1d088e65985b91c2e088c6b046d585de1ad6992861d8b72345a143c219044a1f64095425384322034a6c85ff1ab5089612982870449175e10c8c9484a7089412985c5842e2e6a129c5c504a608942a487f729be55ac515956f01621b7c10b8b7717022cb45c584e50a761b54ab945c5844a167e10c8535842e2e52129c2531736085c1124253844a094c143c217167d094e112821725f2046cab5842507f22e2c5cc861d0f12229c45589b32576233c4838b810c321c8c06e854116de24543a082c725c61d0c14385350d6a197c377806311fa094a22ec0db08b916563ed8c2a8a931fdc3c04225844a152470b8eb7196616522a4cd210432089420f8d1d141a32cc0608bff05dd11762b0853b0bf225ac2cf8e270aa611721e5c2191af5089610c82250c3203ac2a484111c2e17141e58d9f173635b46c88c8d0ffa076427285f90ac2391c45e889d0e2a34021e5ce1701d618645cd8c971ada36846c88c8d01da076472683ca8b8b104407583070b2628ac97c95c1025e175c3fc8a0f117a0904b328199191a43048568d0d02c61712686cc2d046a2f4a2ebce1701d6175c3fd8c39009e392ca9445d7843203b42ad8d9d281232522a4cd2101d628acab580b10a9216f43fb956f0dbe2d9c68b8d09191a15842fc853b1c8e25aa2dec2191a391526075861916ce31d468b8d091a3e323407681d91ca60f2e2b085f909ca245471e85d686b708645ca8c952c6e303c67e80d906b5089668885b91c2e35ba10fcd0d0433089410f8218870302340e842cb85f2103c45e83bb2a2607340e98d5902f60e02111c3cb1add086611182190a92281210cc2191da616f408782cb0a9239aa769c2230a92293a765c2e314612f1621c85cb04b24bcc5e2838c859737d41654b7f98261c8c5fc4b3d967a037406c8b7e9d8f19fc3dd4ec3862e153c2924ebf8b3a3ebc8a2826f22792be674f8af883f350e484b81f89b7336e447b8e8a8b3f43bc853859f21c13aee877859921c13a3e0338190924f249c55141f3a872425c0f943d585ee0a1411a824d07263a3c1ea487f880221fa2e2c5c516593a363d58cde9cdb124c46c8071040939a6093820688bb11744454e43a7c2298a64fc39d193d2e8e0bc81ca86b70bdc1c9835a93132e8c4c44b9f87722e7a429c3b91d190d6e215835a8c1b183442944038806390a4fcc40d13f119febcc867e957310dc55c46d18f0e1b42724cebb273d2b462148e6885971044165461d87f218724d5c41113550c160ee8ad0822f045c1824c69818639224dac611136919fe1f4867e973b1aac6344ab987722e72389c7d50e2520261fc88088e332ae43918aec8a9308642a445c5846a2c722a4c5490b8a1c6470b8e6c9d7b205496180209cdf24dc00245c58432171438c8b8a958739bc59f4aa395462b0a75dc2192e753ae684b88f703a53ade2dc8d909d670eac11a86bb233a34fc9144eb1a4ba37e48e54d0f81b6343a43fc28510fd0c6618c829c936726cc21197249d5b1b946b6454984321c642a444f7a4ea)) (q (ReplayFast.packedGroup 6 0x10c087817d00260044096848d01161d2407580788293051c2cf8219029213f40a38bf10086043c70b8a0f19264be451586f913aa014409780bf0042157cb4695d08abf08646fa83bb0f5e5b0c39685b6829313f40a38bf11966010c0878e1702920eb423e855f0b3f0ba4095c2190255157e50792f91456275409780bf17be2054664414997e2106c1dd88bd05d22d2c3a481490ffd13f60a38bf10086043c6fa84fd025e16d410c81470abe385c3cf8ec50086043c09682e917e232cc021810f1bea385c2cf455f8432051c6598043021e283c64992f9145604bc5ef812d0abe16cc02886cf00d65a3c0769019020649da2dbd68f0a6245d40fe90f28b6b008407585b68b3f086423b855f00a21b3c93c92531116127425a926b2c9e406a27ec90f08364a8c0f88c41190901e638d807888bb18c44b1880084471d3c24f920e828f051c3058043021e114c0a382230c16010c087861f1a49088e021810f028e119c20d860b121e32cc0fa88492882187ca6f86cb0df21f4c0088043021e076c2ac84ed025a12340458b9d09be26ec3f94149817e28aa0a3c219083607d40a3879f1d8a010c08785bd1006085c29895bf2be60f0491e41478086043c2de859f0e0a4be40978a2b17be106c0fa8c932b7e56dcb4680710b65010e0a480c500860b9c2189597285e54843ff40438292548406282c10b26088c22e84fd2a324bd421c92c70e8a176495b93f728a6051c02185d30e6e0a1c3da88031caa4a1c92f9029239a155c338849b0ece0b4c94986e123f913f60a495211d3213f410b85b90e4d13f610c85b488bb088c0a49521018a0b9410c8804844750bc0a4c1490c32088a18eccbf19ae309c35d84fc8447088c062811902922d4410b86fc8447052411186ef063a1c4c10b8cd9197e2d4461382a32926327a18ec6ef029217e40a486ef1832328405d80c504461c542c989532ad64be451587f7134224c45a18ca5025e599418e956f0cb2328c24987b503321b7c22e47158292088c37e871310021bac3ce47138292088c06289530f391bf60a48caa8ddf052411180c5106e1e7465545ff969e2c845a39051168917e66548ca11946414460c45c58c422c7a1adc1db1c76599476e834787ea02d464793030f750c7621a860b03b6107cab58e112ade19ec3d08be505122fdc71d41498292385c062822306b64a6c08d8835068e3adc20287870b7233d45c582f7072e0c7447d435b9c2e0b9c3fd8c39009e0b8c5da43479c2e0b9cacf82e307761e7c75b87870b72363c6018eb318a105262ff8149018a088c2e285f90dde1e1c1d38347264a08bc6948b5905322cb21a3c3a706b60d1c08c86fd084616e46288cb11ac11bf661682a319d91bbe11180c50dde55ac1168b9a8ddf3adc4a9835a8bf3085c2e2c0c5029217142fc8b67068e04646198ea71a1117e666f82f7072e554406d8d108b8b088c2ff8d210fee2c54ab741498292031411185ff086a1bf4a4985c50bf24c94377821716ee2cb48288b808ddf04fc30586ee8bf3088c10b85f88b8b031411184350dfa524c2e241498446524c5b385ff018a088c21a86fd0e26524c30e813f02664c948ca8c331a22414406d8d090e2a26f403681488ddf265437785e32d4d1c4e06282230bfe10d469086fd8c16076c20f956b29be15243fb8e3b0e26384437e956e8bff088c3a087d910021bac42885ff101a1eac5ac8cff084e1f8cb5a8cf5264a30b2428c5ff1d1a203611185930bfe1ed43a087d91002182c3c3929d0f3e04fc99291950ada50ac31885e30b7e1624445850f09a65bfcb3296688e831d04111880d1002085c3758b9a901b03144a9956b042e0d6a3a0c5ff1d1a164c3da822310a21d0466e880d16c92146ab5861c901b0e5c17b8d0f2aa11f8e2138b688bff088c2ff949306b6085c30e85ffa64a0bca2fcd49306b5088e11188088bab08646cf45818432303a111c2231c2e1932298c219172913feb0287ff0a624be21e7c7870533101421e85810baa0a62111c2230f0e03142fc84ff0b7a088c1d3811905ca08642028217119216fc5b58939170a14a4a6c83cf2b0113fe1118787043216f411185ff0fb60e9c6b482a38dd202ec15184fe8fb7086462e45ff843203142de8223068e22141d385810bfe35a22fcc22304321f6440243d39f964bbc85a42fb880a17fc3748e2107a61f8a111c219018a14d41a382fb1b3d031606285f90446548430cce170fb517e60629521044617e43ed813f0c311f6e2dc8cc68bf3031411185f9018a088ca90879d842e2d422fcd52119550fe610c8b93042e0fe2062c219044617e43ce87db0fb2203421988092a324bd49639597077a17643ff80c52bfa1d94aca94532efe27aa406c593044617e43ce87b5050e1f6c3ec880310120bac10c92c70bb24bd448780bf1cd25654b1b91fc8fb708641118809285e367a3cec21916b617649638cd28bf30864111879d0bf2385c40687db0fb2164c09582e91cce2fea406c2190b7233122fcc5b90bf11f6e2dc87da8f3b0864111879d0fb214d420888bd0ffe0ba43a28cd28a6b086429a85bc8f3b1e744048c170e89202610c8cd28bf308642fc47db84321e7470b8cc5285e36223cec3f9044a086410b942f172517e62fc84170e4e085c0fa8b848e4f086447045f98432089465343f98432346ca178ca6844b) (q (ReplayFast.packedGroup 6 0x362a507c21915e9283610c8d9293e3086453f49eb84322dc24f2c21916ad275610c8b4c93a308645c849bb8432341a4dbc219184126d610c8cb89367086451d49af843233424b6c219148125ae10c8a6892c70864532495f8432299a48dc2191855245610c8c5a921f086459348fd8432312a47dc2191885238610c8c3091bf086462c48cf8432313a464c2191445229e10c8bbc914308645d2489d84322c5a44cc2191799221610c8c0c90a30864554482384322b7a406c2191579201610c8bfc8fe7086454b47e384322fba3ebc2191815152e10c854a8f3b08646bc4781843235da3bec21915d11d3e10c8ab68e9b08646b2474584322bea3a0c2191b0d1cb610c8cfa8e5308645bd472784322e4a38dc2191b391c5610c8d688d6b05143cb858a8caf195c35a826922a6166c907471384e609b48c64705a3da470413292288dfb06c472e46ef9cfa166c78d46b5a3a2166c8a44657aa2e464a30cc0651ddd184607085ca8bf31e7c3be45b7950a08745b345b584424fc22cfc60b258e04b22c6c61f12ad155e3ea87d7036914a62948a8701762a42294c0b701722e8225dc0ab0b050d7610c835c88cf08642a08d2e88bb086457f821d1a39109e10c8b95041e2bfa164c60b0e510aee10c8afe854b010c08795b70d6a56d214ccbc9111507d664d8217028f051c5a48785169d051e3c38b88825b010c087812d03ea051c30f860b0c62265440041f5825a010c087860b08a604b414c8043021e182c0fa4299828e04b4021810f0c3e182c22e422b844a386491487c5251d08963bf87bf1c321f2c91541f58ab251020a3c12d0086043c30f807912ee0bca096c0790086043c0a3812d044a07d414c8219045656fcaf983c10bf10a669658e4f13ca135444c88b508cd08ae10c882d0f3e3b1411542258086043c97c8a2b137655ac0e082251c221bf42da8de0844b26ec1128757142216d42db42259376378430c412d8086043c096813f0b1a074a096c043021e04b4adf817907820742096c219025a3b143cf81f5028e01e41648d3f2a4a472c2af859f084e14a411a8224825b051cab5812d05323844ade84fb1bd10a660a3829914221d5c4034299828e04b4ab595bd0eca37a2096d2f9025e55ac0a380791456107c30b8043021e07d4708956f2b7a20bc0ac812d137a38da0fac1470eca201a0a3c043021e051c15d8557053207140e382a50c224b2c2b181f5232a393c6d583d90d02507c23c95a312be16ca152c21905760a640e38557028e1e7c76282a52522351c25e84b7250a4974365803f297d0a662ab8043021e0a6409f92cb232a393c32b8e9085330864152855705760e3c0a380790086043c3cf8ec5204e4a4437795bf2b6a108407e8103213a4a14365925d09760a6468146efa522409c44584bb2a4a09d47584657ad66072ca7480c116a9155e15d81470086043c2ab813f1c9e26d42c684c9116916360e5817f0781155e10c82a50576051c03c8043021e1e7c7628557078223dcadf822b8456472a2abc219028e3b143cf82a50086043c15d80792522409c2ab95b702f21a440e582ef027603f4081909d250a153c9fb455784323b143cf83c1204e05fc0e5909711be549227cc219186250b468d44678c2204fc2b191951b5631dc5a581cd02fa26f215dc2a5028e010c08782c9057626dc2fc42bb80f23ae416482a504564682152c147100508ae2af82170b3d051e03c8043021e185c20f92f9145655ac15d8147038608ac70895bd105e1bbc13d422b900e4be40a381c72ad60aec15281490ed22f220a3c2bb2ad64be4021810f08ce3844ab7867b028e07042db414780f2119c708956f0dbe55acade877f05760a9451580b125f2046c13d87812cca155c99a84f90456051a27cc2190cae340c61b955f195d09ee10c827a88cf55ac15d82a525f204bc03c8a2b083e010c08784672b7e56dc0bc880712621c0cb0989bd2d1a01c43b4858c88cf086415d8a2b25f2046cae080790492107c27c81c1100e0b2404992ef0e26599444284672c2513e6ab582bb054a010c08781d113a2222c2ab8bc8857728ac97c812f2ad601e420f86170086043c3828e112ade56f44178ecd02b204b44de84f90576071c3b084e285771c1430b956b1c2255bc33d87a1083e28ac97c812f0086043cade882f02b204b403c89bd126215a4a1f824905760704164915921b246840fe855e8e0b010c08792f9025e55ac51588070e2a071c382848d137a26843b484e28e2b08644038a2b25f204bc08d95c100f20924021810f0e92028cadb82bb03820b2438988850e9a119e10c846705921dfca928225042e10f44118b268e2708645b1859f28f50aee51595c125f204bc3a480a72ad6185c3e981db03a20aec382c4e1135e137a37ed56f1c22107c30b80790086043c31c8e4f2b7a20bc6f486ef82b21e042d99665266914a610c8c2118b614a462746cb8a1e4f6a14cc219186e32bc6a2829919c518666f493051a4517e610c879f148d16deade87a10ee212542d945b58d86133c26a85b31c9e28843d687a08b3f086461896c7194d157e10c8a5488cf0864b5842c984320b2465383ab17a9052610c8d46828f086468183a7195d01e60a382e3028e2fc46598043021e37d40a4861f0c16510423386310ffa01e42ac44fd89fa30043c38bba89fb1e143c48bbe80f3) (ReplayFast.packedGroup 6 0x95e173827b0d9e10c40db84490fa6072412b8ebd051e1f4c21881e107ea29843dd852f084d095e169830d2bc20b3412b86752b9a00820e4c1df13824ac471440ef85ce09ec01281b70fa61124119856105c61cb4a5082e704f61b3c17180d30c261f4c22481b7086203bc0e480cd03c20a3c27487411cf2135428f830d12c11d060e8837714c20b820e4c0410072074a077c025036e1f4c173827b089208cc1718431059e03bc05194231bba0fd440a8041039234ec213472d8e3e56e41698e8528451c7e35d87d7232d15860db802505ce0b8c0b492f9008604bc087817f1b7626c438f855f0d76454c2b081fd21a1158651582d3126215847e2464d8fa6258c1198adf0c9a05a497c8e17008604ec515812f13a21d0450685c702fe222c89f874903fa028c858464d91be1d1472480b72b7205dc826942300825b0227fc2e70e3625ac35d802505c60b9c0db827b0e5a13fc348853f0f6a0a1c8cf922b0796150491087db1cf208d40e98809028a193227fc2e305ce06dc39686bb09fe109a3f1c90f041e21423ebc55f041e214411a880c89ff09ec21892f9285e13fc021813b145604bc060810f0e92222c36785470eeb157490c472d87421392344c21b0806189e0b482ba88070854298427f8fe605a444e42439c26544c17c81db0c4e39dc99c80671f8908ce4299512836f0b9c57f402585ce2bfc17382e3036e2204a1c8d3f212e23dc919827b08924eb401282430466237c3a28cd7016e1a2409187412cb2597c55b4233910248cc12188f7212e34fc119827f0dca2af442889b72cb2233c201878b120a048c13b913484ff220491982431a7e09fc48a89b70fea183ca9388ce84ff2204919824311ee425c69f94390dce09fc4d78ab7150a596405b8a3b02461a26820903b04ee3dca13fc37d0fea26d43078a470f123aca121c7d711421b9c37287e306fa2212012c2e705c606dc47b8d3f2872220412187d705ce09ec17181b728722204224909711ee292c0128d3f048648cc396888506fa09fc3f142438d122cc2012c881004a23dc84b8d3f006222845168b310392090c16683768e5b1f649d688f71a7e2204119872d166221143f9472d910223dca1c868985a60e620dbc2e7036e04aa2adc1dd059e52ac29741b7836e1034171951d05ce10c4b8787750fae237c3a28e49043602dc34489630ab6034c3a68b9f20ca0e843964775ae1e1dd427780d30fb609fe2a284ef0dce02ec13f4775aa3a21e438a868983ba00c4344861306fa30bc293832b0bca1dd243cd70f084d07c64f5820f104506de0db8109046607c2423c6bb10b1211605b82a110e221d44818921119a221470e879c83e31b7c173871b081a07c4171858105761f6c1e580b70a820a8443c953e8633211c422887511120c62477c8bd07760f643ac4859a59e57ea41ac7171cdd202e54f80b715691ef650b85e528751e8e31f963c8de3181c31746ed927a02dc57246a98d521bb43738eac8ddb380c6b54585954a1b9457143dd96562c8c3728b74879b2e5c5b9436395562c0457040ef85ce216443d80ef05a60b8c1b18431079a0f7403688f90f690f769ab83dd1016243441a43dd83ba077cb08858507ba076c1f596708b0b076c0ee8b1d144e2eac54e8ded17a50f362c285e90bde07840ee96030b5d0f1618f965286c70b4c07783eb03c207742188363078a4b741c143c58896115c4c543a3842a2c721b1c0ef078a03bc16982e306c607740ef961103c24ab40ed81dd079a1bb41d18dbe8ddb06e40d08e7086c707840ee92ad078a1bb2077c1dd0de203bc1de836305a60b9c36789ad10f6222c038806512fe00cc3de436381de17a42f08e5e81df1bc40ee8a2311de0b9c17180ef0d9e222caf7951d2c1a0d8c63580650f450d8e0ed8a9d03ba083c5838363016e3812511c87b00ca01bc00385e90bc20b8c41a862f135b076c0ee89ab8fe6083c44e46f183be0784173880b004201b437888598896115c13d483598d621644a546f183be078440a81d08ddb31ac69f894a89470fb4018834285334be4b9384110c2e1fe43f88a0109464c2c0b48a2b032e13ec3b084e30531128e20886170ff24c2c37887f10fa6076c1dd8a2b25f2342ca82839f887e0fd20b4c835164e10442198a970c4608241cd81f70bbe07c46fa89ab04c2128cab886ed135a56fc27285d5144605a44048b1f2aaa160404082e3170e0e7c2eb4b4385d209ea59cc7150fb646dc2ea4a4b8896292a593ca97106a26ac4d68b218e2a1f6c1e590510ba92c7e0ed862701520cc258bc03b00725d4258acf830202403a0f9c33503e52bfe225827a952f20d408780430b8625aa525cd5d037206bc7d4478185c603b410c921c8e9b35443c0853b0e990e9e2de8a97149616f457f83a710112bfe2de838f043a0aec57ec043027a20440874afb85f22e7c3ac494589ae251257ac4d5007e11ea508c4b7115e34cc2e742af9422107c1578a2a84330864b47494f8432253a574c2192c6d098610c826080a308640284adf84325aea56ac2191d892b2610c9088957b08647864ab78432359a525c21914952aa610c95e4952f08647a94a2d843228b2543c21916712a1610c8afc8b9f08642e74a7f84322b22534c2191939299e10c8cea94cb08646714a558432336a523c2191ab5290610c8cf2947708646c44a238432)))) (q (q (ReplayFast.packedGroup 6 0x1b7c75483ca840756e444796a91d7a00440bb81d10bc60e2427293e708a2080a272ca0d048d080e04685d9040607340ab858708d24d3c704874d1ae9119e17184e5129e2e1c23383930bae2d0c126844b05d208643f7427784ee119e495880884ef253c5a189a707760b8cadc82e901da086444792ef0e36157423393cd0f02404413b9276934f253c5a18df50a7e269c1c98025058209345c387b5050e2f8a4d3c5bf14c9253e47c84269257160449582e90e3524ae47c83bd05c6269c4d68737129e03b42138df5170e05d43da828725ca019449549bb81ba0f2a4d3c9a7135b23e41718ab9084d016e17c842f00b5269e171825b11f20b8c1de842709ca2ba42c08df507421ed414391dc92c313942eb86458c8a160247ccbf100f2010c97a810f017e2d545fd48e1882657fa43fc40d1c291fbe07691d88e9f10e410489a70bc65b2a3a5c7fd0cb117e64e38cd6860305fc3d6830128d217e227dca7f049a1d3a20fc22112d50e564ff8260817702ec4b585d50e3623e415282e90e36175447c82a50e9601e422e42a58b021d2c1ca8617083e04b476e84fb054a1fe417382990daa1c821cac74b01a60e543f789b48f2b1e5447047ef8ff2104c17380250fde21fcae58df5170e27d4143905f20ae09342cac59514d121fe3f18ac90fae37c44b089f114fe21fc4064961850a083c20389e513aa23ee14e929510dd1d2ea17874b0ff2565c219842691f31c6c2ea882390465c9c4da4823ae4e1d2a3cac21d155d1b5636a8a8701ba1ca23bfc9bb043a208a3a5d42f08b918f6542820f0e4d02ee05d89fe8c4f02b41fa4395927a26b447d431f8c4618f205dc71b1556175410a871b063e066c174841305ce5c9c10d839502d223e4406874f155e034c41180bb04fe2e1c4b04395921e27c44ea89e513d62a1c14280bb080255bc70892f905ee0e5436f877f023655a218fc19b05d2086c173862713e238443a592f92bb200443ca831f04b609fc27d8fc495571fe42ea4aa598462f7a16ec3e905b92a7e21b8ea5041206043124a979fba1d8c7c64a81911e4bba52cc3b915f9292e52693e0948f2c2c0918a6e82bf057c0b08b5294772a0457b8c7b19fd288e5928b8e94231e245784a0f91aa054a506c6432ec527467319496938f1e1c3c48d8c8523155c14846e98dd2271c5d48bf2938f1b943718ba08dd335ac5d386e9182126d6096845c8633100418c81ea936726ec10b89ea93634bd409649ad817602dc41146ed852e1bb20d0c1ad034244220cecfad033a3f0a4c5c4a7009257120cfcfbb033e3e9a4b6d2fb0c6106a64b6914f03523fb24b6c1ab037e3eda041c0850105258e05280208107020c46449618fde093411a904a920b2a1410d895e91f329fc10d896c8e1315d450846f78e121bda46fc7370ba51cfe3648e2d0d9d1cf6a05873d245e1cfc913473da816237c39e922491bf1ceca0548d1a2a206a47f748cd919a3e548638267217123364668f8d04d23e2a466c2751c5509be13791e504ce46b2137c27504de461244fc07d2e165af47ef487990f212fc25e84a5200d2206911922d09823fe243cca59098612b493044b5896a35aa428d22704d247623a2c7451a3d12be0de81a522a912262ed848887630ec45e1434b86960be41e34425884a12ba29ec4a90a79211688a81e520b921062cc859b22ed1fd619988008e17476c134870489670f5c9cb449d8c121c2a1d2c49d074a12cc42047759c1e3022279d205243613cc834476f837a3eca391d4c900ea56ea257c5fb095d12d664087231aad12761d2876f096a1274803476f9ffe12a492147459ca631d23a0c3b92bc50df644f8477115a0df2396c5dd29a91c7e64294408d1318fcb7746758ac615ac0aa464d899a1252309c287247d15863be8481141d13fe3918cf089333a3468c43f78c6a506c31743c588963fc21adc5a5180a17d212bd1230f9a44da121c49907e9088e25484b5242e532490540ef85c6318c17182e704ae03bc224843104861aec1118a252536182c70b8043025e1e7c1e282f524523bdc30f94410d9e255c73c94d706b5090e17182e718c1088e12b84310446318c3c38c2684471aec1fb86bb09fe48a47768eeb263e1e7c731922504861ef444580850b7e3fc417a84950c3e1b5c9a684e7044513fe3678a612d0a48dc27f963f246113fe121873b0a9a487a1fbd5b52926118462b923b2d0a48aa12bc3ab184d03be17182e7086255e422683f701de1aec12b8c25155a0eac91686cf12d2034cae48c4484af03bc35d8e9304ae1e7c1e29291247a1b3c1d5896918390f163c38785183d095e07786bb2afe095c61383ab0edd095e731949726c248b43e2929281df317c66b8787075648f43cf856d01dd01cea3080732995090e1ee820f155a1b8c55240ef9556083c594405193ca083c53f40258bae0094173812a804b175c344858109fe014407782e7004a06dc13d84490fa60eac119880881df014427f82e704f61f4c22481b7004a0b8c1d589b313f20be4077898b1c464ce446883c5138d014627f82e704f611240db802505c61934028896a81df0b9c4fc824280a30b9c13d87d3089206dc01282e3086208cc2b080ef0392095c38f95b905a614bc7e2808d00a2119c3ba4257804a06dc3e982e704f6112411982e30d9e095c04681d102ee1f5c7e380fd2099) (q (ReplayFast.packedGroup 6 0x1a4444341f183e21e540c381f106ba1dfc27c9051043a1df20f8c1870fb6094c0f88025236e18f2129c3bd030e37d401282c10baa2ae45c382530f6a0a1c322451daa020092285d1b7004913d69bd944089c7168c2d4851680ef1abc03b861f263112663768c468903396c2ad445190a2466a1d8c7b504550646033949d271606421c6d30b0c62575499f435583a625c4130431f817a16b4982858e8637072c22843038bde17ac9aa85a30719097e0dd81a51f7d088e35c80bc837f1cfc10f41ab837e06aa10fcbc909c602f2106c0bd0d9e2f220f1c4f5264506ae0d58fb8835b18240c3411f8bd615ac6d98020823300c41aa81670a024d32071c4810179031e89081ad1fed02563c28d1481071e7c08e84fd22410036173800d010602f42a7873701761f643da8803050e427c0809286801b020c05e854f018e1c0c38382e701c600343108803050e1ed494393fd0232040c07d90291c8a441a006c0c70a3a020c05e854f27ae031c071850b0a3a1c1c21c800d01c60b9c063851b010602f42a787370872047cadd886d043d003695b820913a60254006893481c7031c285851d010602f40ee862301c61b0c24581e281c71bfc0718316818f0b9c063820d0446188412f843904120b9404a425f8446020c05e854f2285088e063820d0e6e0f1c10f40c78446083404180bd018e123445f89bd04be27cc9c0425f8c4626544fd4223818e188c21c96cc841b1a440638083017a153c39b82c129ba1ed410686211b7a02ec14384c9098e1f6400282e7100640a48fe92930cbe1b82106c0c729ba046404180bd0a9e047ca7a82e5041a00e44f4420d88720334a118f06823f004c00381750419031e08f8083017a153c21c80c704460c6c12f831f0c42181c9c487bd286a1ed410480e10a5e37fc006830305ca0332181c4390412045404180bd0a9e077424292a30f3e0f7c18189d30a32139c1d286c30d8a06d212fc43902d20b8c12f431f8e6e087e05d87d9043d0c6e111811f010602f42a78439078e05a4172825f812a3a0a111c0c7023e020c05e854f023217143da82871046088c173880307824a1c172874f020603eca1181c51f39031e04180bd0a9e11b40638dbd12ae0b9c22e422385ce087e1d3831a823f020c05e854f023e060c23684da83c7020c05e811f0a9e37940c1411f8072060a071c5572d59025676489ed0199020e24d82e703c602641d783c70106047c24d8095043e038c99d82e703c60f1c1d780990e6e220411188030fb202ea111c6230de1047e17381e3078e0ebc24d8099023e020e2a8876901063fe210fc2e703c60f1c1d787b5043e15443b48612843f0b9c0f1849b013202540718493075e0f1c08fc11f0eca3fe4111922283c7078c303855127ad081657c821d0931047e10f811e83c7046404a82e701c610e4ada88230e6e02ec24d8493040a078a10fc53d04be4832102c2870f6a200c93984810ac2087410f409589361cdc21c831f271202ec3ec82e7074e0a1c3da88030636441c07b8205012a40a218dc28706350ebe1d883b3075e0e8451f43b187622862043c08701791386270887901791376279906109e241921d2c4dd074a02f216ec58f0179061e3ec82dd030e02ec39b85cd0ba605a49c045cd85ba0abe298821512d5061e16e87d305f2061c5048637085e1d440ed8a2b004a1fe4a429500830f0be416e84190fa60abc1608e130b9a061c509802513f517360ee87d3055e4b2420c8ea505ba0edc4fd861725f2174cb758e3a855f10dc0ee82f905ba1f4c2e683b713f64be419c82ae8b9b0b742e695c1270117363e984191d4a10dc16e85cd256e08142ec85cb014a07dc9c045cdad5e395a16ec4190fa61c842e683b9086e3a94adc817701525abc16e80e88b9b186c01287d90b99186e3ec80bb11be0b0430d87d901761cdca17892b050e1ed43ed82bb016e26ec3a680ed0432223ca11909a8e9b03b410c91008e4350bc213461ba85e109c3ec8df52b7e173646f80ba85bf02ac16f44c1a55204b2216c4171c3d0a6614c88e0858b080c47b802505820bb43f98aaf101a08d41628769089601f41d581012162391482642c58fe6080c557880d046a1004012828505820bb439b88f70f922a143e884a9085e22f41dd83d90eb22b244f8842d098201f4080960f10de213495d882b058a056c0bf81ff0c360bd2260c02504062abc25483bb05820bb43b380eb0e4112a63f9880d046a23dc1608ec109f6463a12fc4c10952483a0a4c5cd017b052468280bd14a61d3412f47efad2e5a7a3e4c7d9082622f405d40bd911637d405e474d8e9a05a4445474d9a0a052664c843b0292167c3a647818f921f1c3df9292817b02f4529878104bf086c56b40bd8fde222c0a4816912ca10cc56b8d4d04be0ba43fe89f3187615b4acb8d2b1a7a02f465a425f8292524c6728d4b17ce1ed4367825f07421aec915844b25251fbe3c092f715ad1e066a0804314a6222c11081691a091d361108a528baf176cb9b455b927a2aea272cfe70b3a3ec2233c93d15b602dc61f445187a209821e5c5e50c610b1e2ad82cf1d4a27b213bc1672e3d097e6a087ab19c9092e44283ab135d080e2c088f912562d0c207894f1bea09dc23383bb05c62d6cadc802505d2035cb54888f0e36086475e80110406092c12f82c70c7e4aec123890127ce) (ReplayFast.packedGroup 6 0xc548454699820e06dc1de81c5001a1a6426683a70b66333234cc6350e3e16e429f43cd8e6e0f3439545fb820e022c0db800d038a071c2fd89f50d7e1b041d394ff079a1a62360c60505ea14fc1c6c413071a18d235fc4cd09921a62241c20f1691041e00681b7020e14cc1de81c7038a120c94d86bf0b8e2bca35fc00d036e041c29983bd038e071424197490b8e1af61078b8a89071814ae2856309062632083c1070d7e06dc00686bd13ea041c0e381c50d9e526c1d3860705ea14fc2098635071a171c6c246bf844612642df8c068d7b06dc225800d020e54ba2e8c7fb2a5d041e0db83bd038e00340e287fd0c6a154433f86bd0c6227d42f18107293217443fe86350aa21e7c35f46bd836e00343fe86350aa20ef430486050f3e1af435fc9450ffa1e0235ec1c5036e00343fe867f13e91ae6642928a8d6b07840ef88148d5b283463e46a38fea0bca33fd28b0ccf176c64292710e49194e30f86350c6213349c1452d8a5a29ba2fdc6052af6177630f827d099217722fbc53b16bd177624485ae85f7083c17d43f9843a0fe22cad12503ca41da2bcc3f9042e29e22afcacf042e29ea254c4a90932083c296c217151d12a624c8b0f043a29ba23bc59d2085084611182111531041e01f810708ed108621084a5093e4932210d2450962498a083c605020d0f5e8d6849f234d0f2e929849f24d508461e5821106150f2e24c822317ad0e7e30f84890a5a1c7a162c5dd079506de16281b7066f085c1078ad2861712641118b1885f708745b041b7836e16dc162c59f001906de006859f001a0714a5786210412108421c81b725de0b141c7862105e208bc4bb899f0bee0874582865315e50b160db81c5001a52bc0e3862125de255c9ea9493041210e476083e307ae0bc4175822f0cb2154c1e093a9066e4c5c17d82c517b10bee5598c7118de31cc05c853b0af10b1666f96e91a123444126853b20b506de0e2800d0c42082421c888f295d003600683bb077226d2006c00d0bf616f2006c3bd040623dc17d830b15fe00342c081c7036e0094760824d22160e7c82580f303ca0b121cfc03928465cd406990af0a9e53ba185c3bd0406071c0ed84112ea22c5c9ba80431492176c2ec85df021e5bfc06889a3061602941cf42fb877a080c0068581038e112c0db802504f63b0412687370f920becba881691c2e29242af879f15aa514c06c90c885f7080c3ed844b004a06dc1de8203038a12a405b83dd1bea39644fa8287213d00362fd8a5504060ef42ca88f715fe0ef45348203123607140e3838f0e6e02ec3c382fb14ce292453f8051016e37d40068e5913ea0a1c82b45fb838e197c21dc43b136217ec02192c72a3224742ed85d903e231e4552465f88761172322d207093e485224dc49b0d81173e24d85ce8c6f126ca63462389364e6a243c49b090d152e24d93bc8973126c2a540bd897202f230dc6bd017912de25b80bc810b021405e45438a8602f22e3c5c70179151e2a380bc897f12fc05e45c18b8202f22dfc5bf017912b625680bc895712ac05e44a5894a02f2250c4a10179127e24f80bc8987130c05e44bd897a02f224cc6bf01790fae1f58ec6874f21041d341a1927a126202dc3b700b506760d0819c84670ee41194613851238ea260ce750981183e30786b48bf710ec09645d587d619fa062c2c1018917362d2894c89470f7c25145a98cee2bd20d6c1ad2e09163e49c86668813001c4f4429f88120a7a2b0c5570d45156ea4d9723043d14f624496468a73004c517452f99162cf2258c4b1017906ae0d588d08a2b51a42b18d7286874f241a195132e060662118d30b04621fb2285c53f123a566417a44f98ac634b4a34817313110fe65ae820f15990f763eb89aa879b135c36743a7a2ca1674936435d8db617d216bc4df09c21534500424984923764584424981b2036c5d742438c3e25b20a5c7170dd20e6206fc0df0a6e052c53581638ffa18d20a5c0df0a82296a06fc249069e05a450a86ad04c232cc518860b08224a6c0ed814b0fa630e43fd804f0a9242ccab08d0b14d6296c087819301b6058c06f90a7146a0b5c121414b94da289c1308cb31462289412480b12536046c208814b147a4eb444882350dca01f4168c55114d5052e94d814b14be17ec1308cb31462182c3c282d114d6265c2dc810e85a31b9428a424984c232cc94d82d114b628c42a0824914da1b94513953f1a92240c51e92af0296587c52f4249948610bc1688a5b04c215046598a310ff659bc12490b3147a381c03e42d194d6290c1308cb308221ff43a893ad02d20b9c50580eb0aa2182c4cb8a31144e28f411a807d02ca040c7c542a387ba0f32129c1f12a42034c1de87fd081a0b9c45e95cb04a60a8c1ae83f9074e1d841688c391eb233021fcc3f909f22c241d08b2e89f32ec41d0820f15610fe6075902e86bb2ccc1078ab48547202c49e8c1484a707c43fe825318721d841d3425383e210341de87fd089a0f84ae588bd05ce5484151835d191a094a1d3c63503e10d763fe840d077a572c17380ea84a7034c81c89270a52093412942a384ba501c0a2868884a7034c81690c3074214a20f8c7db0e2a094c15181f1030e29642858025017614e43ce425383e2094c29842a383e2094c0c383070b7a085c1fc89b3121e0e9c1514253830e010c17a92f52b6e))) (q (ReplayFast.packedGroup 6 0x4a54b55886910de21f413c960f01e22b420f5c02515520ba400681230176101401287d1046a02dc14e886f252a21dc41092811482180c0f5887310d603640b1830910560c3c14f86df0b1e021424c828081b308d40b180bb024610143e88025001a0ba4450828501b207ec117827f1132075c05b88fa81b302ec0b182e9113a009406c823502460c1c006972705ce1e1c4d586150822385c0fc879f01d642f211ac2350b0108be219816905d20b9c117423585d2048c11a87da82c700349c0861526ea0ba49c08123001a02ec08d8163119228b411a8025080a4ba4058960f10e61e1cac44163a70205a4201412382464e040918169055d048e00681232a322022091c80905ce109c1de8df515f60a1c3da8b8712c102ee00697270246058c4d795190175058e174800d2e4e048c48a8885004a0c1c11a840102c6583c43988890176385c524824b15aa556205dc2e705d20034b9381230e6e02ec217863d045f2d6cadc88ef1e4e223c2ec94230ed23d3a0b1c0b1016e4ba4542412392be24140b482150e4d00360068123004a0ba459c400d8246003439b87f90f924fcc13041238ffa18d409182e9001a034c49e825302c65d243108e1b0866077417387671da2223c054822f05323e0412e8f75063209a4b048f7684bb547412083a5065e3de2117c25305ce048c174800d12ca097410d822f04c109765578a931512229454d422f92ca1ff42199597045e1e7c70d82e7111e5aa411787fd0866565c0ab8df50aa61d9c97589f50f01058e70d82e702c6154c540425385d2048c00680d305ce097436187fd07ba101c32c8253127a09242fe902b1d2e20b43b542538d86101c32c83dd04ba0ba4091800d127a034c173855304920264815825311ed101e1ee86c305d2048c006893d01a60b9c0758249080e3dc21eec6c30ffa0ba4091800d127a034c14c86c51f110e967bd83a50ece154c7c0826d09420f747bb43a59ef63dfc2788f830eb63e041d2826d28ca3dda362c2e90d8a1b0c47b86db04a70ba412946db85d21ff440f86410c7e20b474b82e70132154c39a46598ffa0b9c32c94f68d8b09741748123001a24f406986c30ffa4162361c00d084d17f6124893d0eaa40c429d8a93041e2c4a12ec25d05d2048c006893d05ce03ac12489ab05d2034c3fe9038880f0924075893d01a6101c81887670aa6130c81944078a762fe21eed4651ef9097612e87fd07ba1d9c31a43dd824609743fe8659001a0ba449e80d30932424a18ccf7904e63e02152c21b26f90a663fe86590109097600688e704c20ba40f883dd001b05a4173800d04ba00943fe80c51466085459a425d8822048c174873704ba0c641308e1703e20a644508805114e2b7405d88850ff222f214cc41105d2097418c826103e24eb470b800d02460b9c152842f07760a6456a879f11fa46dc4d7824b25a50a9617481f102461cdc05d82a515aa586447e431984ba00340b482150e510976006840704c208540b48b80801b05a4006825d06320e8c1304319880e160212ec16905ce009458487fd042a0314130400d801a00943fe80c504c208541738169167d031630586c2801b05a417380eb0822048c174831904c2031470b810f080e07c49d6800d085e0a64590400d81ba14ec39b80bb114a246c46789b7049a0e4c3c5800d00f6098c8628767119900360068ec104ba56f47cd400d9f1a003486144078ffa17f218cc16903360854040853101ba05a417380eb024614ec1748a250162065c0828f9310623a544388b2d13922e6a091c12304c20c640b4821516ed0c66091826104362b92091c71506320ba43fe85fd080e2a442948123041e2c42091cbe915220ba4069874b0ffa0b9c1178e1b2e9225946fa816f086639b45f5888f05ea565cba980e3176e048c81e440786321ff42fe874b05d20b9c04286c5292608bc70d974912ca37d40b784331cda2e1c06b888f05ea565cba992ef04821b6c0718ad9187a339c6a78d55196e075c20384290f160f5236dc0d31f4a3df454b81e5049a2a8a362cb7706321ff42fe820f15c917f630580c50bf90c6617380250ffa0c6455a81690c162ccc10a80df0d87010c2fed28b021d0c6618c821b04c10c6617382e9182a02dc01287fd175a083c5999493045e10cc6338c7f2b2e17f4632823502460e4c18c4699881a0ef4ad442958ca20a522fdc84504ca5892128c0ed0582018c346825110ca2314243859327810f362a69386838b103c45e41b7801a06dc08381c50d320f32241c5b3099a1c7a1e6c00d036e071c0838483079a27d42fd844b0d8318d446a84d30bc652621c6c6050ff60e322fdc74b077a071c94d81c52e920eec1c785fb0ff6013c61c89692a520b8c4a18a3b15de083c2dc8b8c8bf71e7c225863509ae1e02241c00d036e041c3a584830d7617ec1de81c52e921b044fa872b0a9a133426b83a705ea013c61c89cf2b7a4cbc17180eb00c22cdc87946c1801a06dc08381c50d33112c3294483838e00340db929b153a071400681b72e92083c58e43cd801a06dc083874b077a335c1e686bb17810f360db800d077a041c3a58cd7038e4a6c5608107036e0ef40e2800d2e921cdc2fd8483079a1a6439589f5099a15341dd81c5089e1ad4045808d077a071c94d861f0a66194c3928db70882111c2b58d631ae220544d480a50902) (q (ReplayFast.packedGroup 6 0x8b60ed840d085e0be44a39485014a3b820f8cc8d07a904f609e81f102d208b417941f18b0a04f40b481f1083d04f60b48cb30b0204f41ca458582d216f209ec16900f204f42de458182d220dc11682f08abf187c2b1949909a61e922a9d2510fbe49d22a7c5470a8635aa2a4c223041e0a8a09fc2a3041e0854111813f04c113ce790894689bb0524505448599062e2a21ec43d1ffa12b4920443d817a127c8024425a6aa519a17dc2fb0abd108e3158982881743b40fe916c86970d2c1e443ff884a29ca1fed66700ea0f421fdc6350eca50aa1e7d1451f76099c8a543c383fa459a1cec8d905b90e4e3f291c681e30e4c05e80f121b90e462e38b8a86c7284455f431f8c3e203c53b8724841b087c3b2820c85a3189c2fa423186aa23fc10f41218c9618fc090823085430eb42d285ab063d0a3621085970455093663f8ce9049a2faa129c2531b2d078e27981e309b909d6320847109d9088e1b18aaf0dce16120c4c97b2a2906060c08607041218140c495bf13ee10bc20683b72de60264226862b043e082e00686ce841306040bf83b90cce07420ffc3b905f2103400e965503a20504a79418183120aec1078180823717642ed811a831318543058a5904c208540c0d5bf0a61046e9ec85ac81bb1f4406e88a3109e2494abe81fe81bb1f4495787e1102502de32880b5051902c62808582802b06245188015149e037453680b1142a02dc21b896b0c42098410e82092b7e55c4502818114c62f2c4de8a3d29d2046c36885b90dbe1b9452f82d10c19062600a8a4f0312098206ec015149e02c450a80b7086e25ac3c793ea816f02dc13a8a04816f25ac13080b714d6082c00a8a4f1486108c0588a150c421524659848514da28c451e8391079d02de0588a1501ba082c21c8015149e290c211896b0c42098410e8209140a2a84659848514da02dc518420b948600545278a3504160a845358547073a28141fe83c31156241c52d822325410f0e00a8c89149d0e7600a874304c10a860588a1504c225ac2a882752286281213ac015043a293a105c015149e108c4b5826104160e7413a854927d509d64b582610a9a02c450a8621002a293c53683ff087a22a49578dad0f4a297a105c261002a082c52740dd84ea03744b580b1142a188400a8a4f04c2181c47a86330aa2082e10e82ef1966281206ec015149e098406e8a31031332cc9f540dd92d60a843fb8a6d002a293c1fd896b0162285431082610c0e23d4a5792b7041628d421b8911115208749578a051b5a1e9c47180c114be296c0c48e9901ba390c3da83c321ad0a8600a8297016228544b588f505dd09d64b580b1142a188400a8a4f256e10dc1ce8a42816f5ad451e40b19106005600a8a1512d6037c058401592d6037c502896514da09844f98a6b1c36005452d854108162164afd892110ea20cc06b82e3146202dc08282a104ea289a205c96b12ca29b413089f314d61b94765401592d609844f98a6b01be28144b28a6d0816180c21986212ae2386c0ee8607146a00547938a5b1c6a3f34074854110364acc0548a310dbe103c9f385270062251c0194015802a25ac21986212ae25d2451c8e1a802b25ac31081dd04c210cc4f98a6b1e4e181c2c6896514da00a42fa934d0a8e037c502840b0c0655c470d8e351f9a03a444780a9002a4acc51886df081e338499e44fb84c2126665989f6887700342a9854f093216f41108261025a04f609e843a8933154c2de85530cbd109e3028de32b89020e0a98082880f1f742ce859922c50f561ea859d0b324292200c311225d0f7641c868a87ab43a42cd90aa875712f47c043a59efe130c8404393817a130c83b436da03e12dc801432f865e43ac25290e2865f12f425590e086430c8486d84b721c50c8624f84ab21b90c660db803925d50c3e3cf822a861343dcb16940c85d30ba43e287bf21a90ba688187cb21ad0b9e1a98aca855f0abc83c82df893e41da157c4ab096e41ca14fc0eb28190a761d6822a8533439c87a84a121bd0a1eb44822a8087010c087428586161264111820f153108d605382348503011428793d483e304b4a8c81f084ff0a3c14480cc84f312ac24f925484bb41b43e6908e84b718142b1953905be17d2129c7ab19fd092e804849f200108d628284ec845f25642eb861f0a2e5b520fcc50d28e5028e05193cf030603a20f5c61f2699075e07580e900da5d220b1c36d0661048e6b58d6d1a922fd206cca0d1d0d021e1d986cf0932021c7f840bb837606947e040b1841e2812042d51d28de0424986400d801a01443fe8d3680df085406f405185d2009402882850fb5014617382e9001a048c18380d902c60144117806f077608d407586d51c71014606c823502c602ec0918307001a5c9c17482e703ae02c4028806fac3a23dc12087690a9e223c04286d51f3d0146174800d2e4e009405d812302c608d40f580d905ce0c1c0288ec104b601bcb89936d0dea1da42a780851fad01463f18787080a014421483d4816300940f584050fa2185470b937525d2046c05881f907561adc1909567123507e61838ad483d70c1c56486150822385c0fc879f15aa3aba0ebc0d9046a048c18382e905ce05a45c381eb03ae13ec6dc8e8b01fa50e46f941eb85d21f6c0b480d9046a02ec09184050fa2009417381eb09f629fc21482f70726) (ReplayFast.packedGroup 6 0x153439681be83e71c5c0f941bf88d2285c10f8673037d09462dd8b8a83e70a8c2ff83a91fe5065e0c3860b001a076c0b4841100f2289494d80ef025e0bb4020844b03e62c744b486d30e2e4fdc0cb86130546179c45d836b26024e7432340d996760be406c422d81da03ac56184af021a06440c7c1bd1fe904be00682ed0862061c94d8a250082182c20881db025e55e44b486d327ee5bfcb3286130bce0cc41a3412f81a203bc0b4819300f20bd40c380df2536289402080c10822112c3da812f032e5554486854d00d60f5407d8406825f02ec525876e81a3061c07780df25362894020860b001a0304208816903b6510430f858d26e218c49fb80d12cca110c22580a5025e08b42fa83f5265215a468582ed0d160b8498092ff273a08aa097c197024706f46e040ef830e4a6c51280410c16003403c841102d2076c15d80c52a42385c0219441025e110c225861f26e204ac2c6874927ee029417f818f02fe120c26b84d3099a59cc2f6817f0f3e369400687170896110c17694391b761a1c14892b10f7603bc0c086e923e64a24128926e81df00341768717089613f42fc80ef17da0c54373812285ff010c02082c31ac608460e0967282571e7c30f844b0886003421180250d96358c0528b5500420744b61806b1cf20842060c079018204aa13dc071266d030613d80df018a112c06042c38f3e4dc40ed8ee10e2e156405282c2818309ec06f807b0086182ca2080c5031e18a43fe8a252536010415d8e172a4201e420881db03a22d5406080a50e2e1e7c020937100f6156422182c39ac617d41f68031058616b4265848b098a1a1c2ab42c3875a2e742ab87b30eee0d7213dc08102d20e8a116c61f144a4a6c020860b03b617d41168674831f010c1dd94d6830f01e4095c00d025501e603c800d04f655bc515959b00f2003451581870c2e1f4c20881db12623b84a5a80a5031e10bcabc88bb05d9063e03c800d04f6031497c8a2b030e5bfc30b84111dc20294a5a966501be1fc43e9816903b6342c0c783f5086210fc25782151585061e72580798ff605a420187fb030e0b0c03c896a85871fec2cb40c1a5d2292447180c1021a4ffc010817d00850a6633e8df684eb15ac3924219804a05fc21d871e839f05fc012843b0fee0e043a594930e5a03ac17581cf0566163421d86550e960bec10c827507f20a6410e8b0e853335d410e85f684eb14b454183ff14e908663a5843b0caa0cda0e7c02502fe0744045881107121ebc3d683b51b663af409882ff039e12cc1c141cf8312200c30f8301004a05fc79d8219008e073a10cc0250876524cb4380eb281a03ec11c4209a80a419a0c4c18904120864400802502fe10bc0e888110a3a022c046805b146e0bfc176807902ad08661dd880084131ffc0c4c02502fe09ec17883bb0ca607420c0c5810e261c12099c3f90af100960c4802526d204ca012c189005204cc012817f2926187c3158209036e369c40895390e4a00ec0c085eb0ad63aac22e812d0982003436585590d9e26f4b61821184220c2c10c84fd0c3617e210cc29909560f0a108c2110f960f2a108c64522a643440fe8146841306240998209026615440c4817f03a20eec01286a284131da42ac41898412158c0c4957f02ee14d2104c13302fe084410c80c525161ae40e581d1023608243d79639266908662c7855c842305fc33f81770b09080e26180bd24ad04ce09986350b0a04cc31a800d04f505de1018596826705fc099817703a20eec08d94410b09083625f84a509623fea0bbc17f073e05da0ffd20f0b5247fa0bbc1770a6a06dc00680250e361b3c2a38238826705fc09981b71b4d04ce0bf946b02660e241dd8e01190a1c7c0e5820d004a200c40396131b6104ce014817f0f5e169c2d093350022001c9e6821f026607440e583bb03fe145c28c89810b0907fe47f847904ea160a099c1331e5a130c6e54133897e12f46e74025804a04ccacf851d042104ce012861f03fe04cc10897790f490846012802902fe08643cf4133804a167c30f81ff02fe18243fb87e50fce18bc2ac813304220df4161840b2b7a1254392437d807e0df2205c56b05864cf401c8157063108460ff817f039628a436693312c7256f499a82dc826700940ff87f70c3e182431785590b3e524c014817f0266158c4c685fd2a721e343c989890f5e25e4938946b036a1b1c00384e7048e4d344bf82111b9e03dc71942c3804a00a40bf821994520b0c9dd402582ee05fc29a8051004a14c438d855d0582151c075821901da102a0ffc1ff0b1e09ea0ffd57f03fe0ee42de879e83ff535c0bf867e83030604945817f0772369c0c094410b661eb473285d70ab2114c0ff880088a71bdc0d642c382fe187c1dc8da70b5e17ac2d981810cfe399419f94c110a6114c1dc80ed2902561c00e83e310021b7416145fd8c3e0ee40bf81452a72369c3a045d78302114a2dec60925151476a21861f02fe0eecb9c946903a21aac326445d8ff6167a15dd52100f105de0bb81690576086c00a820308ba14722cbc00d0a391176006817793fe05dc00a845d1d3204b20bbc5850b1e05a415d821b002a080c0bb8b9f05d905de0b482bb04360054adc83bb02ee00941608e9c8b1f01442c2c45d027a14d22c0c70b2339107e17c83b7081a5b5c43f43958b220b721aec2d106b9))))) (q (q (q (ReplayFast.packedGroup 6 0x129a351c025078106b635184a503591a8e900849f241919fe456822a850f1aac143412ba4a212c493a40518256014213ac27500a1086610c8050839f073c028449d893a014222ec45d00a10aee15d80508847108c028455f8abe01421fdc3fb00a10c7e18f8050845f08bc02846538ca601422eec5dd00a1199e35f80508cbf1b04028438d871a014232cc66700a1031606280508cab19fc028464dae720142241c48300a1191e35c8050810b021402846458e4a01421e6c3cd00a118f6a4c805083d707ac028425b84b601422e8c5d100a1075e0eb80508c6b26740284427884e014203bc07700a114f629e805085af0b5c028458d8b1a014206fc0df00a106460c88050873f0e7c0284633a61a0142318d46f00a118be71f8050858b0b14028445788ae0142316c95b00a1090e12180508c57262c02846298caa0142313ca0f00a118864b280508c3f1c7c02845338a66014230bc95d00a113d627a80508913122402846158e5a0142309c8d500a10fde1fb80508c1b4a2c02842c9859201422e2c5c500a1167e2cf80508c172f6c028460992a60142303c92300a118164ca80508bff24cc02845fd92ee01422fcc99100a117de4b780508be3263402845d792ae01422e9ca1700a116f64c080508b4f263c02845979bde01422c8c6d700a1163e4ba8050801f003c0284585905201422c0c96900a115e647a80508adb2554028456b8dd601422aec8d300a1129e253805088c311840284551ab8a01422a6d29b00a1151eba48050809f013c0284535aeaa0142298d72b00a114b670d80508a3b377c02844af8ada0142229d52100a110a6a2080508837567c028440b98720142201ca2500a10ffeabf805087f354bc02843f3a85601421f8d49300a10fb6a57805087cf4dcc02843e5a88601421e5d43b00a10f169bd8050878750cc02843b5a7ae01421d4c7a500a10e9e98a80508747187c02843838c0a01421c0c7f700a10df6310805086e31ff4028436b8ff601421b3c55100a10d662a68050868f18d4028430b8c620142180c62f00a10b763168050857b18ac02842ad8c520142154c60b00a109c6304805084d7181c02841ad896247fa00bc01700a1058e31f847a8247014420a81ad29be349a04fc10d02c601044b1405380a2179c2ef86310be20fcc2f6842300a6034402887d30bce177c31883f30be217b4211843b1001014e02885e707e617c42f685df0c62108c21d892300620fc43ea87d30246066c400807f09ae13444f384cb055a07440e9810d04d627e40bf967b04a214fc1b88e6f02ae0af404f804100a60afc374426b8bce17b4a6785ad0a7e0af404f80530eea275c7948f130b72015c49f405384e209ac4ee805313c5027e77385991df101fe02887d30bce177c31883f30be217b4211843b1002248c154809f00f6112c6ca807e813f014415487d30bce177c31883f30be217b4211843b1002248c22582dd09a6027c77687d50bce0f9c3e983ed0bda1f2c3e28f471e964b34180409f87ce1f4c1f6979f2eb6027c180c301070605fc0e084a313a10c063e9962d075a576c0a2942085bb3654bcf8dd0855301442f383f30be217b42ef8631084610ec266835903a24dbcbad97851dd90946b3d8be0845b15cc17d41b199ae2a2c5df8bb7197a2ee2091c0510bce0fcc2f885ed0bbe18c421181b10246133426b822d00a2128c01d85e70bbe18c41f385ed103251642d795870a7e1ed4bad86ee845b01442f383f30be217b42ef822d0c61048e02885f107e617b42f385df0c62248c130842308761f4c12883e50245094602885f107e617b42f385df0c62248c0dd8260845b108c21d8358836301442f883f30bda179c2ef863112460984211843b00620fc43e982a9036209443f7815329120afc10d81bb04590aa602885f107e617b42f385df0c62248c130842308761f543e984d709a60aa437e95db05ba0c04b62979f00a2179c2ef932b0c610c0602885e707e617c42f685df0c62248c01883f128aa0afa16ec7d30e2e0b7417fc21b04450b760d88e608553014413085e70bbe00c41f883f307ce1f4c2f687ef02a65a0c01d948900320afc007821514e20a8c7054251837636ba116c7d304461c5c6ea418f97be063a0f9c06b29e906fe028841b2a99068e26f82dc832f4a9c31b418f909201420c3c65704e609948a5417793b626646e84155930e014206ccd71296d01462c2805101b200540bb85d2825f10a47f040d9842a14c42e9816927e50306068818701de01bc06f80790b820bd2037c0d1030e03bc06f800d018205a406c80990d9e01bc1858fbb203e068c1e240d981a2061c94d859101de037c30580c102d2085400686cf0c3e0c2c318844b037a3fc2068c18701de037c305800d018210440b480d105c60364097861f0c6203b4561844b095e357c0c7412f80f20bd406c8187144a034415482e301de037c94d8041001a0304208816903b608b4225843f0da6179c198948510ba23cc0aa812f06ce064a097c6d30bce18d40b48ac301d603b494d841103b6097c03584d709a65cac6859419163a0f541d386bb128503660c380ef00dd03460c380ef01be08540c3812f00f2034417a80ef01be4a6c5128041001a0304208816905da065c0f981bf1d3203620dfc1bf163907cea2c9555121a20641c4870127820faa0dfc25103e6) (ReplayFast.packedGroup 6 0x6dc1d1830104e2177c314817f102208641889481069e08e2095c347036e003426c848b011a0e8c18082710bbe18540e386310c5207fc09581c109060b9c3d6831129020c4c343834f86fe08cc3cf4313836a0e1c1f7431192a2073c11989c102ad0b9e0db800d07460c04138862903fe58b40c186be825706dc9e18420824b13c4363913281270844000861501ca071c31884890c5207fc0db80250dba024cad0884b063e4d7c01e81250c7604ac173854f09e2003409942e780fa48648f3912d2df213d20d6c3130801049624483a30b5a06b4a2e8124842303940ff81b700ce5b0c035808b00d256dc01282110daa0c848b281fd072108463598321041612dc8ad831123c1082e25b91fe800303940ff81b703360004046803900764f0c0e682e70416446488b863b096e4472105c59304161acc10885ab0e121f04904420b87ce0d3c2d591ff0416483a1a7c34f23fe18ec901434f869e18ec3668242869f0f9c2ba962515e50b9e0db8001007607349e1803907ce0234012803d01ca07fc1a7880f0b5618ec1e9835305ce116c9ac84f584ca15d454a445b8aea1af2173c7cd07ce49542ca82e723c50d4e24d8273096e449c889835308b5126e89b911506a6099422dcb0d041e2a321e9c3e708b60f4c88684b722210f4e9ac81e507a5116e82984b7209d0f4e22d91a707a646a222dc4b70aea470c1a98ac487a709b41a98a8c841715d410582fa869f39e401d803907ce023401280e503fe1f340924299801a0a12092d243225241e42ba81e5152a0e84562400181ca06dc2c9819b0126133426b8125038208441a79243225215d401a85cf11b64bf49a386370ce20a6433491ad2146499c1838109000241e21a7c19b0b2606dc07281c10f9a08468ff920f0e124462092c09309ae13340db81cd024a089c10886cb241d0a6614c92430cda49aa14cc6630cc24912108c7cd08b5049604984d7099a06dca5380e5012604941e9863f0ca613342d9843b03fe06dc10887cd23a209a43e392152982484451091d10d1e453c32e834f288e4c04398921311e20a621e9c4cd04ea205432285ed0ca616cc0db81cd08760e8c2eb84d70d6a07fc34d9481051e53441bf86870fd21c5c171880086ff0cfca8642998e72126a108c63f0cba0e8c04984cd04ea06dc0e6843b0bae039426b81ff0b26066c921920f22ca084414c91e500be0d441bf90bb049e1a54160941124d10dfe01b886110c6215ca228967047619bc0018297060e49ac0fe81570f3e24c48714299899a06dc26b920f0ca609d440a86450bda16cc0e680e50d6a07fc34d948106fe0a3ca6887cb24d60284a864211899a06dc26b920f04ea205432285690bda17ac32985b30d6a039413291e50d3652041bf837905a64ac4224859f0dc904962668275102a19142b485ed0b6610ec07284d70d6a07fc0db82110532490c90791650ce200dc1e991e50d3652041bf828f024a116e3e5926a87a7099402f835107a642ec1278695058203b493443d390c2215c11d866f060e1e8493542998ca613342d9843b01ca07fc0db83d308b61f348e882690f8e4854a60930f2802484422e840b24261ce414c445b899a19142b480e503fe06dc1a787cd0cca47fc8a791d1006e09a4a2387c710c2485442b952d0f410f4e2668275102a19142b485ed0b66039435a81ff036e1a6ca40837f051e04943e686ca8423133426b81b7294d07fe1d1838307ca158c6d48dab0c7a084404940e5874603941f28da904f9039601f80e50d0a14d427a40e58b520e8c375803f036e01ec0ff91ad2326039401286dd25de024c1e98b551cd201a48a09185062307f4136857681cb0e8c37585a903fe46b42eb80e50f8e46ba0ffc3a30dd6116c0db831103fe17742eb80e50d971f1c90a45dd88b61bac0db81ff007e4bbc25e90cf241a1b2c0799062862316a41d186eb007e1f3418880250dba4bbc0498b551cd2438c034916503fa4794132857786a22c32188c7cd0b520e8c37581b70116134c2eb85dd091203940e0817f14ee0d24935912923ca0c4413285768dd700fc03587328dcb24a4a4280d305e60d6418b86308dc3033406980a70c611b562d9869f0da70e8c6db44b1896212f436944b18daa129425892428dab1b5492546dd8012004404946db895647fa36bd0710f9a424a36ac49f24c11b4e25584b724811b461d186c507ed1b1e2ba82fa8d8b1d941a346c38cee13d235cc26b03c24b9a240c1810a520972233c5630c790a3623387890901071e1a3842904e209ac362842907ca0a3435c83470c52087c0e381c10c3e530436186bf1d2e060a361c48907460a340e085af0c3e1aac214826b04e2003438b82e303120eb487e87b28d7f10a413586290c9f08e4210c1330a761c420c1c1c1038e0e8c01d8183040e193cb54815685332f5c10e8a98851b0a6433d828d0d7e06dc214826b04e20f9421095a528d9108674b86be85331afc0db81cd085209ac1f2829904e20d1c36286c109b21082146c6bf036e0734214826b07ca0a641a382710f3e1b14146800d1ae21b0c24a8421835a1f2c21046c58eae0362146c42904e20f943cf86bf036e4f0c0e6826b05320a34361c4d90d8316ac115428d84e21e7c0fa828c8d7f074c1a3875f068e112c2fb46b9809222e235bc3470c1a132c5d945c78b8e0bea2f8c5f11b6a)) (q (ReplayFast.packedGroup 6 0x1a6cb1683ad0f86207c07780a30f8e12020e7c1b70d6a0234000847f02fe204407782750c8a055c2f68e7682e70034028808d000211fc1d184890b5e05fc083407f801a000423f84d303fe05cc0bf807f006a090a0b9c4d303fe06dc35a808d0116000423f83a30ca609d432281cd057a20542f585ed051e05cc345894701de3aaa0b9c1b7039a134c0ff808d02e603bc1884173800211fc13a8815051e120c26981ff036e0b8c218800d00a237d41d185f90bae023404581cf2c5a0eb4170881f014603bc10480378e2e29c4294803717d901fe26981ff001a07040bf8839006a0e8c2eb81b705c6153406984d303fe00342fc843100a2565c3cf88f70dae0a3424040358382000c0468b55000211fc028810709a637d41d185f9036e066c03f85ad0ad200d4980879b045500d623f83a30b5a15a4475854d0bf2175c2c9817305820b8c14780d3015e034c115879b0f72197434182e703ea1a4c0f48035240507a69ac8063090e231c43381e9074209520fad227211a46fc8f582650a5105ce64680eb21ed01fe000847f000602340288107057a2d546fa83a30bf206dc35a808b0b4a58b41ee807f053e0a3c983812b88620af417093370892014c2fa407f8b4a02345aa8051036e1ad41d1807f01e617d410484eb0469041e1d18301091213641e283ad0b590146000847f0746135c24485af0b5a05fca674003800204ac0838df5000607040b9847f0d9e4b7c18c832100be03cc16f40038006041c01283a30bf2000423f8645073e15646db86cf1bea04ac02887a32e6a4cf2028c2e301d6323419040038006041c1d185f9000211fc32285ef0bd60e7c13a86591bea114c2608411162e01420f1c1e3093e480a0f1c47f09421b6a0b9c17300ce070431483e7137a1562001c003068d073e6cc8644820f041c2cf86dd0b8e1a44adb96c301d1060e1d18b550b4a1ae2095c03f08f622b42d48025000211fc1d688b5045504961f283ff0ac61564280860681cb0cdc2db40938416483a01bc20f0445000e306826b0ab1000607282110002000c04984b702561acc26c808d0cc60e8c18082710bc2177c0e3834703fe06dc93d82390b561e7c98781cd060e04c4341837f00fa073c01b8d750476216c9a18623024a029405084430bee0864b16412b87460c041388615038e18c4244862903fe06dc0958183001a023435983a3020210845ad943f2b6e58b405187c704b9060e31483d31ad614ec575820f16f904ae39b86bb0a8a0d3a049c003042200040728093036e04ac04681b701f604043e6906101464332095c7cd240104963e681e28127000c1088001091218a4425805f853212a2001c2110002185407281c70c62122431481ff01260494921924b0006212c2a7802f801a171a001c1c724a204ac8d3866b036e480c1d1830104e2177c1a3862903fe164c0cd808d030616ac0e6915d0f96494c3cf837f060e073c8f1826506a2000c42a8237005e0a5c37090768007017c3988463049e000c16081fb03fa03ac86e41cf836e073434d88532901060e0db8183240504ae0db9203025616ac0c1c7c524a904ae0db9203039a089c3e59252824b084400084890746049431d812b0b59049631d83a3042200041808271091203940ff81b70b5a16bc8ff91a3107223b40e091e1248a0d2413284fc81270e8c1088001060209c407284890c5207fc0db8093024a133c2d685110b5e23b40e0817f02560d24a67800d05f607d42ba912a825719e4368800d18f904960468615038e18c41a381ff036e1364245812b030600341949731039e04949e195b7044e028c11684f709e2154a116c24d0202479c1169278849b4174847822d8ae60932092c615038e18c43148133074606dc0ff8629060209c411681c706760492116c22d0d064c3c93d433b836e0cea194c08d0b8a06dc00684d906520cee11386be865306dc0e685ab04561a0c172881e830704ac26c808d07460c0413885e10bbe0d1c0ff81b703064f0c0e68b550b560ca4115868321464ccc40f92bf25550ca630a80eb05da0acc6d941838256060c26c848b07460c042f083470382120c19482f10f660eb43bc8d59103d0ca60958227011a18540e386310c5207fc2e2832911ee0b8c210822d845a49e2194c3a3060209c42f085df068e04c419d8329051e52ca0c1c08d07460c0413885df036e20440c483f705c6090419d885282571364245808d07460c0413885e10bbe071c31481ff036e04ac0c1817f1022062424184350f5a0fdc188837906a613cc19f885286a70d1c3cf868708920a42188c435138215ec0ab4183838e060c09584d9011a0e8c18082710c2a18c424481b70b26066c18f83110b560e441e983530ae6173c46d92fd0c6e117c01b91bc87a70e8c6fa83f6872349d490c8d7523ce45ac1a88bcf178e1b8c5e8435387a60d4c1c88bed2312451427883511ad6150467343d3a44a48a427894010e7a35aa1c8c35304ca2fb438284f1280235ac39d91ea86a70d3c278855322e6028c8788b0d06a247a21a7cd6b0a822fa2188c489063e071c0c183a3060218a40db859303363214a1f81c105ce00d62ba803485cf447424d9110806b00d431b88b711ba173a0c1c6710cd246f2095c4d9011a18540e3863103fe06dc006812b043249ec1d1830104e218a42d5962d039a060c3274219868e) (q (ReplayFast.packedGroup 6 0x1ea475a8bdc83c700fc03383bd1836022c0a284890c7a53fc1c1858b0f320ca421483b50cce1ad432f8105044a00bc17182cb01da501c3da8bdd0d62110c089856080cf00bc179803f028a04141c1822503c6019c3da82fd08a600bc07284af076a2004b3087971276084c23784c509a21714076889b0d61089618d81b70399078e1c1802f0c1a25044004067807e051401784650772200432f8c1a807f00fc033814503c606dc099403f80ce00fcb30860f0a1a12220f1c14503a60ef40f1802f100108460c184f883c70e0c30688e5008904be01786ce80cf051431e8489025e39e40a28467025e526c31e85e3036e0734033835108a600bc97594ed0dba00f40f1840d10fe0d0c3da81d704f20b4c12987750c3608420f1c14504261e5c01783830c7a178c400830a825f0e0c0a2863d0bc60c2c244846703961b341ce403f805e1564017838307f2078cb30814507e612241de96dd0c7a00fc60d410586b214f206fc0df15da04141078b80820b16e46b780df15da086c52d838307e218842a3852d086611841da8cf11afe056c06b85370f5604bc6618145077a074c03d8e79044a20f44908833020a079412b412f8c064b6c1cb82f70f0e246448f89212aa6223440e883303ca0d841af87cf025e041206fc5b91ade385c0b4835301bd057e0af8cee86a708545c04351923a17e417a434f837a455a1a6cc8d1d750ba664682e88693156419bc43b005e0d9c0a4826080a70f7c0294071901e01c43dd4333893a37241994331a33e16648c942db81da0b6c2bc43138f8e44ea14ec33102a50a36146859908ed0a36823859b20f908f618b8312832f19c40cb823c805f00bc146829d001a10ec1be83a90b3e0cdc19dc5b915e50cde10e861c86230c449dc8f8686530e0c0a296d8805f00bc0218336851b00bc146427984f2491c25b926c853b00bc2df828d801a2472137cc8d21ed088e14684c3079d082e137829c82c312fc11184bd0b3a3eea07ac89f01ea2332099c1d3007e4baa083c5bf0a1503fe6de830081f31b1427040458b7e0bd2017c3a30c0a00bc08380f903b60aa414f84c10576182c022937102c103e6083802f01f211d44f088b3004a0eb43c0822b06e203fc4e683c081ff041c012802f01f211d41d6802f020e03e44f088b30f020dc49ed88ff01fe072c0bc820b0266150c49e83a484171da43c040f987fe1da41f2402f8652082c083802f0ed2080a017c20b0ed2041c07c80c50caa05e401743298ece082e0838329041607fc4978107004a517430f420b820e0ca431d820a8653087c19d84b081f30e0c2b18587020e00941d180f91a62145207cc10707460ca42fe80f88653119c1ca864c81f3119c0a283830ac6161c7318107004a0e8c24a93350272087c008817d1a5a0d9c227942112e64d5207ac0f501f20eaa083c43b07ca1634194810703a6074419f85ab0692087c024971b04550d2621d86c4867f138426d80490d85041e21d8489068e0234000847f0c8a05fc3b28106867711fc00043298b1a10ec1f281b70676187c19f83f106520eb410f8cf708f90cfe21d8629066d0cee21d862902f20cde00680e4865310ec00686d08623040407e901281c7038c38842fb8eca0b72173c27108510b7e1b5834685830b0429d85451af90b066b585411aad0a7e3148042853b26947e54299821a011c01041ad835a5d02022c04500920f9a146cfb5096e3eea09cc139098602f478141399b9e12dc6e1411b870604e44e140d1849e0b8ca9583471cf20034367840f09a20a349b3811b01a20bd42e18261038a07a4a6785310b72121488087bf21fd07a6b429361077a07a2068c00d0d9e034412e411b8746090c18594cf085e046c226428d801a0d1c73c82e32a56093c725840b129209d622a825d9586083c12ac7191605093e17180ea849b24b4953823c84770bcc44b82f0846f0b4c2bc41af818e06bc7d5422d84d61404212416382c60d320dfc03927aa06fca294227844e4024255901c844f12b4261926c844712f425f901c82bb27f40ae8ac684330f2438683c6833f12f425f819e812b02541b1415984e205620b0c3a30706158c0b0420384060db20b0c423061505760b0815d14f907f62cf80e483c71d7c36781fd03c6086404c821e84331d7c2ac41fd8ebe078c2ac84b1038e156a0f1cd1303c607f422585591a2607f4b6a838307e612241c941fd8eba1d5c0fe41e3a2f6344c1aa409383c6024a108c3d7042209e493642119d3e17ec3ba420d841a16642cd915e841b277c8ad41fd89c2087c0fe96d4841712c40ff83a307521b14001420984d6148c29087570bca0b720ffc20d087907f61f2897d0ab507ee11093e883eb010c07241e998365a220e7c21d15e505ce36787650ece0d1a03fc00108fe0e8c13585d70006158c6d5864d0b2200a40c1403782e6134c0ff81cf014601fc1d185d7036e0b8c05181c10a9a034c218800d00a237d42fc800108fe090cacb86d7107223dc01b407f82e601fc0068051011a2d5414781b705c607042a683a30abe10c41608df50bf2175c35a808b0002164c224805307ea07a41ee80732d1238620f4c1e9103e4ccc14e41e98d1a034c0fa962d03d200dc3e0906e83eb08ac1a48600814705cc26981ff039e01fc0db82e30862003402883a30bf2175c046808b000211fc24182751b6e) (ReplayFast.packedGroup 6 0xc021841b07e210bc01781c5117a16041ec80d30e2e0e141ab8096809b011c0018043025e01342eb835902aa16041be84db0812112c224867703a60744a4a810d0332055c0e8806d05be019c0178a5103d20ba417187bb1cf50136033802f025e000c0218059068e1344039804d01a21a64501840b03d214c404b8843274a01840ab9350812f15241cc40618006010c42193a502ae59a2026c003008601cc017837d0c42151c2968433095e05d41a881e901b20d5cacb809705c6171469f804d0386018400280e70dd1025e176888f081e5a1c9f3407381a6242c17180d127f614b202cc0030086112c02c81d303a21614b4b890b0331016622581d303a200bc1b580d903d2000c22484430086019c359807305c6016402982bd055a01440e981dd0a5a03842fa835d185213b432880b480e700bc530800300860bb403781dd06fa14b40ba8ed101524f9c3c188e880df025c13a4067800600bc356404781de1a84001804714ba0742030c2530eea39447e88d810dc6358202cc53f0622094c72886a915f221640818b1480a300bc2a48e6e808f04bc26580030e4604bc263802f09960b7c0f485a70c2a0d1c35080590c620ef40018225006f58e498c4003805e000c36780030a6600dc1c1802d07ca158c26584d104a2005c3b884a6806f000c017858d00ce37d401b83bd008e5a1c2258445087e115c35b806101a20144300934905d9011e0018037077a00240238d3f089601462c680c5068e1adc06984d11bb5011e00180370b1a37d422580d0806f000c01b869f005e14cc2c680d900a207a46fa80471cde01bc2a44047800600dc34f802f0a6601440f48df505c6093c1744037805e14cc001805103d207440bf8df50d92190c01b82e3049e1ecc1744037808e000c017805103a205fc299858d006e0e8c03982a908a6100c20880c508860b0a039c003005e1b24321805103a205fc299858d01b207a46fa85490f6639ba023c003005e1b2433c805103a205fc03985330b1a03640f481d31bea3a6c09d80411086011c2a48fd109fa14a484a404785c603b413a4037805e000c02881d102fe16340e982c109120cfc35080370b56071c2998df514c207a473786e905c6093c124818321d900de364831f0cf2360a01ac0d30e2e1ba4294908b0f9a41a2001c533008e00dc0178003008e00d4062841105760aa4017807f1dc2100c052854d038206dc5a5845303b6019c1d180a3088616c2051c533005e028a01ac0470a6600bc01a8025014706240bf80a2806b011c2998035006f000423f83a3070600b42b181e70c9a07046d14035808e06dc000847f005e01fc2998df5006e224c06982b305c6098c184852f12861214124878500aa1aec0c080352c5a16ca01bc047016e023404581b7000211fc2998df5006e0b8c075811f002e58b40a0d40d01e6500a01bc047005e00dc17640b7808e00bc0014047808e0ef42998df5089601bc1ff80b7028e083c04a40b78a66011c1de844b07fe1e7c1a3806f016e050480d80fd01ee423c14090f4828337d4023806f077a02dc01983bb089618342ed831f0a660ffc3cf8d5308ae0d1c21f84450282019c0178285098a1914121815b038618041fa8283062603745238b8a81bb07641078a9115262a2c5468a991536036c20282f708561b8c06e40b782fa05140e580470a66068c1dd8141077a17c4a61880f00ce37d401780c10896111421f84570c8e561435583f526c6052c17182ab054e521405b86871aa60e640da947708aa060e25a8c1316fe1b8c64b414b81a6425c6a9814a82fb011c0d183bb077a05142f885331bea051c10780c10129051602381a3077a14cc0e185ab08ce1e7c22587808283011c135811b88961832082c3a308ce11cc108405f8b66068c1d68908808f019c1d181d303a205f4023802d081a04c402f826b0b1a1ae430685a3020a068c1f0827680bf017c0178047005a05040e982d703464c5cb8081052e59017e017804703a216ac2d1845302fe074c2998df5074608ac1a08a771f8a017c078ca6f16362c4c58c8cbd1621017e1078a9c808f011c0e881d3021a019c29983a30f3e017c201829f057604ec9b881ef0b9a08aa02fc79f021a055c02486c10345011e08d81d102fa074c08680670a6637d41d18c350b1a011c0a18210808f1e7c0ab80490082011c42181a328d63f1427e805f01e2406a0a0c559046104160e981d102fa04c40a0840d02fe019c0a281050b1a060c33f414583c20e8c0d1821f0b4616ac15e822b1a160b4208dc1d102fe074c08281a30b5608ac68585a302fa019c1d1838307fe375c0f0811b08860ffa082c1d102fe074c5008049045616940828383028a0ffc300844303a22d540f080670746046e22482d0820b01241d6847c80cf177c029842880c30d1c121936b0c8d00fe03087ab04a613fc636402d88a60c1c0178571028a00fc082822500ce10341de8c1b09463a6c160865f01161ad4333838d03c609f44c284d7055a046c23387910f320d4440a8257052e0b8c165829b01da501c3da8bdd0d6214b421981b527aa0fd4149832b0dbe00b470782531d3e211c728402d832e1f34891906f241200b41984197a26e424492a91c3005b00b40cb4257877a103401787a917ba171417641e3807e019c1de8e9b183610340a28105044a0e0c1da842903c6)))) (q (q (ReplayFast.packedGroup 6 0x1c5c2a4927e80c318541a383cd074e16f48d885a90471014601b82e3006a18541a3800f036e00bc160810100a2019496f93cf29620f341d385bd20d646c42d4940480a300d4017800f058209ac18085e90bce00dc171810100060d1c29f84490886010c0db805126024f04a8190f680a340dc01c827f019a01bc1fa80190baa53741ea837717b900de0018035008600bc07680eb04ba0bb464690ed006e0b04022c26b060100de2f485e70bb200bc01a8003001e010c12e80eb01da0d1c29f84430c2a43b4160810118d240dc15c94850a3e042c030809b094a044c40a40358006003c02181b7005e00d41b5841b0816104c31082c5006e3a5c4a4844d07c610c407680eb015e56a476086350ba22514045804500a2097405180db00ce1f3486940a38c420dac209844d08620974ad4863501d603b40518b4108a1028e1248a6f162202e481b405181be2de457340458262266a01ac003001e010c0db804506b2135c01a8051081e068406986d680a300d4007804509ae014204dc0ed00c2166c8544051801e06dcae5802f2b520b8c45e800301d61ed4137403787b2570a01ac04506b2003c35a8053036e110c22482ad057a00dc028835d07d200d440a885d0226073201ac2ad00a6003c02286b5088611241ac82bd006e01441ae85f5006a135c0468003008606dc00c80a70136055c196814081370ab4029800f008a1ad4221844906b20af401b805106ba0fa401a852d09ae000c0db81cd17ba251c1bd830e80a3003c35a81b7000600bc02888150ade025c9d14051822204540e640378892110c00780450d6a014c01780510ace00dc40a83f5012f0a2c14782ec80a300b401a82bd055a003c02284cd09a61ad4045800305ea014c2fa863d0b0e07041ba89d1014e014201bc3e9005a00d42968449001e011426b84cd06b21ad400182f500a6010c0db85eb0ace045c40a80af01a60b8c15980970afe00dca68822a812f14b400781b7039a0dec1374037838215fc01b81810f96195a01ac2bd055a1124221800f008a135c1ac808d0d6a022c0298003008606dc017805907ea025c07594b1274a0b8c169812b0e2e1dec2b7802d13de15245f68034812f000c1f8854702de049c05585f5022e1dec016856e80df10c413f82e080cf03b412e90f280c303b412e90e4808b000c0224051851a03cc1ea404d864203cc15740378492503200fd27b13a208e2007c01f001e00dc2258203000600dc017800f08960d1c2ac89f507760ef400f850d0066102c02693311cc6072c24b883b044e006c3ba404d806e112c00189f5003e1e0201bc00f003e000c0e888d9034600bc270855904d61434083400f8006010c00f803709c2068c0298359009a112c2218449055a0af46ca81d303a20124086805102ae003c62a8060801f01240ee852d0976003a030c01f006e068c026844b03a6000c02181d1021a0124270835908920ab415e8d9500a2055c2be844306d6014c01783b11d7a07842c1835d2912029c05686011cde0afc2a44051800600b498b847d068a107c32089cb199e13b429680110331013600f803709c20d640d1804d005a0ef4acb93171b2a5c02026c01f000601341f88621095e1e7c3da8780809b0b1400f803709c20d640d18003008601341dd81c5117a36540e981d101a637e41ed804902e23af405780eb05a63f142949402809b000c3da8457003e00dc270835900a6068c0018043005e01340e981cb088a10fc6fd87812e360144205878d2cfa0fd436c87ea80a3068c27087810d02056c21f844508ae014c73196a110760fd414184e106b2314c06e80f0809b007c16b8780806f000c021801f005e01341a38581098a01441de83bb00ce151c112806f00c202d4685864b0a6200da037c00313e9018621f844508ae0d1c02983f500b2018498c890b2c7214c4037913900e64edc1cc827505c604fa039c6512d4901be20586d90cb5018621f834700a6115c32480610a62398c3f5840a80cf10fc22283bb077a0d1c02984570006007c0e1807526de4c64325967d07ea01642968199022a18f4030d5bd0f01016605482cf03ad0146026800329ba007c0e981d1021a01d49b7931900a2066431084af050d0146217838507b222f2026c00329ba010c00f844b03a60744086807526de01341358359076a087c204819908d2232c0ab404d8006112c0e8807526321924325936f03a60434224844306d6537400f804d043e014c15682bd00a206640ee852d199e17d42b7802d06ea02d4b7d4051803e232c731822a809b00bc22581d105824dbc00f84c524f5007e00f85db0bc60c2c22581d10006074c19e810d0892010c2fc802f0d9e011c2eb80670ade036401688e9009a0fc40bd805105c64f9c174404d803e176c2f1830b0896074c00181d1021a00bc023856f005a050c2fc86cf0bae03645308067067a112422180430bde17b405a83f5009a0b8c2e28050809b0bb4312948500dd011e3219650803f011c033804d0776074c097802f13f2000c021842f1c52007c1ac81550812055a00fc04d0776011c033802f08360744001804302f6074c097805903d2007c04d89c513f223a422482f5085e38a41f880d9058239bc2a482e3049e0afc0208157070609441a6401f88924d94a4a82cd05c619dc26d805306b20ddc069801e80b3019c02683bb025e) (q (ReplayFast.packedGroup 6 0x1aac2478051003215bc28b837d14ae08644dc83e301d602ba028c02f1f8a0f24024897f00421a94028851706fa27da028c3c7022a0444700834a8097001c01383a706b21852013c06b005e0184003806b005e0144025802700360d64175821f08d211ac284851b070e08f477e876b0d561abc24783811f8a01243cd83c7079210d410c809f06965b3c20b960b05c101ae028802705e50146001805100c301ac48940518096006c00385810bae01dc2258fc48097001c26386a106b209ac02581b5253e1bcc364404b898e0d64339804a804f009c00383590572012e6de85d6809305dc1c589d904ce3b3a013c6eb0a36001c263826b06b20324061846b0a12009c28580cb0092012c00185c30029012e1be80e48093175c003402787465924246855719f1009613581b50df65d1a011c00307e5006e003801b06b209ac35084c70cf206d4273929f021218ca00dc00708fe006c03584c9007a209400093190c7e004c122401b800e0d6410f846b08da30bc01385bc80270ad415983c2800f0124b6980070026000c00a800d010d001e0248013004601d400196d3000e124400a863f10be0f42003c01300925b4c011800700ea112c00183ff004a090419a801a804b32cc00a96670339008e135811b0925006e0ce80148027006c0118049004a004c1d196d304d6087c025833705e60ad415982b10a4e4cf4274820303ee01442d5807505324cd42c4897103a618fc27d880104563734182405183a215544fb4013a8d65b4c018826b0926519c8c3849111b2004c003863f0712012c0138c2f048a091c038933d1a861a740e891bb01c9009602496d30046006c01284930922001c31f855b048e091419b82b50566048c4008202804b0124b698051004a167c1e083351746018450d405180920f2419183c72da600c4011801b0272087c0258337086a4fe2024c01b004601241d1946b08fe09ac04a8fc5014a014204ac0010131014600d802300920e8ca35826b12fe3f1410f80290096025402880750b461ae42fa85051bb60f1c1e4818b085a27da04ac21f066e00a413586ab26aa139c28181b50d0e2884012836f06d24fe41e44051874651a402883c1078e114c2aa85c680a3009421a82188097087c19b82f0809351aca4d946711b2012c024891c8097000c0a480148093088c028859d096e130c800402386ca5c8c1d1826b05f61b3a00dd4c90dd651ac01186a7230e517c04a80070092012c4bf809708f64c04a3587530035025e1d184711326158c2ab851880971a140b38c2f13250126a2f8007230e0e8c375946b009214d408c894b03aa287c2a840498a1e5e8c19b945f00ea461c1d186eb28d609ac4bf8fc5045a02a40528e81082a38041e040238dd651ac13580230a1a012c024946711b2142c02884c309ca09a475f8fd4809351ac375897f1f8a143c2868501066e09ac1d180a90966029411d8e8107b2287431f83df03d617d423d83031f8a012404b884317460efa054c2f3014b112c18540979a6a10541448e81111e000c29684dd1199012e0118501006214d4342804b0066091415b81b50d56025c1d181eb1a5a538204bc50d04d6142c04b80030b82005204bc7630a1e3a8419b946b05e208ec21c802d13ed008e01180970d0a028e61785bc812f008c375946b113e09ac04b809b84d610a2011c6eb28d6027444f8fc50dbe008c31c809b0ec603d204dc4bf0dd612f46e880a30c72141c1359355045e374c387809a8147138c46c409b897e12f46e8826b02c20bd41d181c7189a067c00a4097a8ce23640b0850a812b19f4397408b84360252042c4db03fd01f633a864480df09ac2ab9319036a004c27394da80cf135c2ac40658382007a030c003005216fc2e3891d020a050c1d1821080a30f3c2ce901d23de099c8e1401f8006007c0fe40378006039201ac70f1001007e1be8555000600bc178400f804213a42ac40038006003c01a83470a7e110c02181b7005e007c1be83f10a8e14b416d83b508c20ea40e0826b037e0b0401b92832262421c0f2825505c6068201bcaf9006e1f148324037817216e46b0401f800600d416f8043005e00dc171805101ae03ec079806500c20b8c01a834708920b7c00781b7000600bc93d8239003e4f041f59497005a1a22030c02f0d9e298403040658e2e034c2a4908280c3003c04684d5006a185400180430bae18cc6de830d00dd014601b82e3006a0d1c224844305be185400781b7005e0144160826b0602179c2f4806100ca1b3c26a963f1b79019687b822b00ca016496f93cf07ea0e9c9c3846b2899018601a802f001e0144160826b0602179c30a803705c60214080834708920b7c00181b70f6a28341198c7d28425034b21940280a3014438e803705c600d41a3844908860b7c001800f036e00bc030806500b221ec96f93cf00ce01f43da8a0d17ca207c63e87b109b21e8c2de841f003d01f60178003001e06dc01a82df006e0b8c1a384430892014438e806100ca4f3c03393a510864b7c29f8615080e070412b88f700fa49ecb4284d5035a18cc18a883480cf144c98d927a80c301840358513263643da030ce2f1c6214fc0178ebb07d61ed450683f5039231f404b8815065d014601b8003001e00d41a3853f05be010c0db802f00a2018487681f327823aea030c2e300ca4b7c9e794b100c2) (ReplayFast.packedGroup 6 0x6c88480331f8600ac8bc803522e200e426991610f9a45640db8261115e22c49cc84cd22d21a342e187c1090e45fc03193792299006e01c803522e200cc7e184cd005645e401d806504c2023c2e187cd0036456419c807c806701ec18d802b22f200d48b8807b0066068c500803d8f8e45f201cc035069245c2015c03522e20cdc0338fc3006a45c419b8559037600d48b884d122c2132c19b8261000600ac01c869f25c245f47128573116e1f2c46e80470d9245642e786790b26451c3db826706e6453201cc03922d100ae01a917109a2458401584cb22d2015c19b8201011245f441392e1273242dc8bf4039a2fe16cc2cc891c806b14dc1a340339f86130c7e18359063600cc07e9048806701041a38fc309863a241ac803522fe1f1c8be803304c203143e6890b019e5a5c8ac931b014e0ce41d183ff0b4207ba01ac4cb0f8245e2019c1bb1f85009e1d1862c8047009c2558022804f373c2568f188047130c6e3401b821e14fc17a853911ca599a00cc5670c79004e0cd8098800f001c00c801b0066001e0098007066e03e200cc26b00460d641da801906e2160200cc019006a008c009800706b20214236802702aa160400a8a510072021433b86c90c92578463e806f0176097c1b58389035206ac0dd8253007e1cec29582e302be02cc7de4039802a064c4fc93ff00de25c201ac58d0047009c01183a30d9e0dc428e40238032005401985c1004500ce367802780320054009800709c20d640a4401b8032006c1e383c906b209ac013801903ba076c4fb402785e20bcc144843505f24fe44df85e710020b7200dc013000e05541ac801b05e20bcc013803508d600e44a5803280730bc421a82f30d921a7c9ab833307f500ce7e28049259200ca01ac013000e0d64042402786b2004c00382d504b20adc0da846b0109006e00d800700260d64528401b80320ebc00980070036009c7f6401b80320ebc009801b004f020400a401b85e60bc41ac84ef1fde3fd429586930036152c46088d709721cec7f980351ff1006e031805d1fb20b4c7c7401384d6006401b801b2cee004c8da842903220fb200dc0190036004c006849905d5008e48e972705e9006e00c801b000e008c04c803709b211a41a3853f002a16ec10a8b8a8047006401380370046001c00c8013003600dc6ff8347007231f4b3b853f1d1e07c201cc019004e00dc135867301fd006e1d18019006e0112009c019006e09ac2148013003200dc13583b48027006444a8019013200dc00d8027002600e410485230c660bcc38785e500c100e613581b301fd004e00c80270026026401b800d05c610c430a83a70c6200e4b18867303da1d1ca2c84112af21eec148836b0f45006e00c96771d1e004c04c8037000e136469c9459007a0b8ca8e801b0a7e015201ec00700260064b3b8e8f006e026426c8d3928b211ac48e801b1d2e028a009c0192cee026401b800700de00f400982f30eca0e043a984d91a720f1c1e4846908d65474a2c890d086a1e6c17096cf2c2a15b49f74013803200dc13583b50032225400980370135004e00c96771d1e00dc037800700260b64a6291b30431004e01b806f123a0b9414b809909de0adc021802700260f1c1e48165086a0c1c126823b26f20832021c03700de026426c8d3908d651640da823b0d6210d43da403d80320d1c01bc3590131009e26a80988033001c00c802706b200dc26c8085002620b201bc02706b2006401b809d0b7900deba18018804f00640138033005a059a013c007003200bc36781a3007a06dc03292ea804718543194019803209ac1da829f006d00660118018804b02f41254023805e0d643674019800e006401184e10a1e068a011c019000600bc135807f00ca010c18c83590049006e32b804b004500660178007003201fc02180270035012e139826d2a0e4612013c00306b209ac012c3b501c9008e011818704ca166c8f24023a35a166c8a2401b800e006403281b70266013404992df0036008c139826d230a12848c1402387ae09948f2849f23c5006600c800303f9006600c801b800600bc11b82f0803313841ac81a30a1a000c0178fc504160bcc15d8e81082a107400d801907e20f0200dc00309c20d647e286a305e9006600180e2800f09ac00383590036009c00c805100060ed401286a70d5e0bcc0118525096609ec11d4023800e0d64028801900060bcc3878022804b01440018007009611ac013801906b200941794051800e012c23584690dd6009c00c835900a2009417984030bae0e8c98c83fd00290146003804b0dd6009c00c805100360d643578fc500d601be225834680d7001c025802700320144375801b0d5e123c23686ab0d4e01ac037870f05e501be1ac826b26263a8c30b802100de0bca035c007004e00641ac806b26260182037cfc5009212cc17889f7178a4ae41df406b804e006413587a31186006400389f706fa0186400862c80a31a8426394b707850066013800706b2006426382088033009c003804b08d6014424586af0031014613581b509ce3b0a00cc02f000e003402586eb00363f141e483c712fe11a423580270b1e1e6c236835904d600649898ea300de1aac24786a513ee10dc2e582188033001c006802f00961bac00d8fc5078e0f2417c804912fe11a423580270b1e1e6c2368507062e))) (q (ReplayFast.packedGroup 6 0xbe42518947008e00c414a8f6080030004004c00d0549000600d800106d6001c0cd81dd02d214b42a3806d029200440a99437010201d40048053008a03a4315806b05c6004c225801880274dbc02140118036151c086852d00da05a40cd8011032a004c020888f01a9004e00d854703360434296806d0022065417c83b7081a00041b5861105c6011c11b814d0d121f543d888ca8023006c20681490a8e14b40368585086605a40ee800106d6001c0cd95bf001e163406a8a45001203a4171801100c6004c19f80530896016405080198136006c0b480bd1cdd004e00d836b0136001c9b386a10622015422580bd126d00462c684df043e16ac2d182bd00a602ec192832d04550006000819b016e0036060801a8003006c0608083001a004400d83b70336599c9a98547000100460a485810336006c20695cb001a020cb33941300220b8c02d800080230034041819b02da006c20695cb2cce504c008804f00de0004a4b80668023000c0038a710166026c8228f83034e41a2006c1490106006c206819b2cce003400895cb0ea24ca2008c19b2cce006c1db932903ba14b4219804d00b20a72006c0270021001e00d800d000e066cb3b8019004200d400e8013007603040a74013802600640068985010100760008033003a01a4b6d403388b2000200cc003000e005e2e48b8a801b006c0cd801700320034b3b80210066206401d815128b201e400e962c8067066c00c8021002e003400d8033261e1a0c43f962c801b006400b801b033600840064019802e00644e88033814e006a00cc01b002e1ed43b880070336523401a801c801b56f40064017800e066c00b80350032006c0038017000205ac053879e8033006c003801700020e0c00c816b0066076c03c854d080601cc04080530afe08d404b4033800e0a9200cc013000e066c747883f00c2006200bc013002e16442668080802f005c0098483000e066ca7540178026006c03d80170f3e05ac0c2801b076e10340cd80c1104a015ca8940178026006c03c840b05ce19ec26685b3002e06143b980570f423a5c43f400d8f3e20bc209836b02b1000600080031445001e0cd801b0a8e206400383070c4205a401c804b0b860bd2003c01b0a8e14b4310819b001a0264486858d006e245c8da808505c602a40038bc0801b00cc03f800c80830104029808080ff006c21980a30a8e066c0108819104a21fc48b400d803614b43108169033633648da800d05c602aa019c21b003605a4019406189a60202025c467084e02442c8402380e6333a00dc1490b6a006c0fd856b00ee04dc2e1891c8037000c00d802303f500c620a8031047e02d2011c07f03f6008c4d085b5009610642ff8a2b2b8201841648135031e02fc2e18149021e281c1cd848d0c323714369406183f616d4304808e8097066c02589f70046076c3e98271033628ac97c80612c965bfc08886f909da025a025c1fb0c12012c03096a907d9008e0fd822100461824659808e80472d9c001c20f042e0854011801500062b4a011c049004500960129247095a092a01fc7d300ed0086010803e807b008401e40a580420292006c00d036102f600682fe80df003403740bb80420d7205bc0210c4d02d60108a9e8167003415140b1801a0952057c00d00420fda056c00d0e8902ae006831c8153003455340a7804217e2051c0212ae1027e01089d2813b003468f409b801a1c5a04bc0210be9025600682ec81270034581408f801a0bba046c00d01d90226010830a810f02342e2805080fb008403e4085804214b420680591d4a175c01440838042184a040c021075101fe00688010ad501f63b188d9040d007e0bc801e80f706340944077801a200203ac021079501c60cd808280df09c4090406b8706205a033c003167500de01b8e7e80cb003416d4063801a533a025c04b1c1901860258d9a80bb000c68b405780ca585202ac00d26c100be017807e80a30034178404d80a61572025c45d0189012622980030259011e21c82c6808b00841c180730afe47d201cc21b006717245794021804203041be803900430df41d181f50042008e10a801480430df40198b66803708845b34011834a006a007c383005a0e8c2b183e500a601140238049004617d4007858d004200441ad8d2c804304349948021015614b2007c56307060e8c2fa810d066e012c696800e80970cdc1d183ad054202c423c40238092011402383e5066e00b40ee8cd5294a012c367802280970e0c1d1802d0b1a09849e980a5170606f46df4049808a011c1f2833707460ffc2b1838308ce15443cc804903c2077c2f980211a5a01d451086490d3e07e401185d3014a0d52024c053081a0e0c2fa850106aa1104193835c808f0f9419b802d289605340ee846708de0492022c3e500a6158c1d1840d07060edc21782f9008a332c739814d06a901160f082d0808715942be87b10d3e068a020c40d0a5a01647524001800200ac0018a4d021e086c0ae40018006064c3da80010056112c1a74035acee3a3a006c00d006a0df409e802f0c0a07ec130403f8706158c6f5403d911e5aa412d8162806b003401a4039854a00aa01ac02f27dd00ce11080148057000c00a4001800245e401a917100360d641b24001806a45c400d8359096e12ac261916122d23f0c08580010121006e0159179007a) (q (ReplayFast.packedGroup 4 0x12bc2dc81cf00b9004e00483f10005003602480088003000c0088013001a0d64014800100120fc400a80172b6e05e41148691174605cc01e805e802f000c006800900020d6403e8003000e0fc43da8049040a04bc1134015800e000c00483f1009200040068359002a08143da807d00490056001801f001100060038001001a0d642df891d005e0052009c003000e09ac03b859680230774001c003000e002402485b6801f001c01f804c801b001c057400980020052003c02b0003000c000800d0706005a000c00104d60032000c0010036153401c801b0a5a0774053800700020f444b88383010202240298447001e00243178023012d00261c1801b086600240cd85eb0ac6027a007c0530706006c21980a303ba0024003819b001e27b404f8ec926961a5a004c009070600360008007003602944b84009801a006c004842f014656fc2a3852d0c4207740cd8011081e004c2258e41009a01641fa401380320e3c1d980128023006c0048621001a1e7c00080070022006400e81b9035d007600d80010a9a022a00cc79f003600042a680070116031a009c79f003600042a68007023a01c427e81b91f55004600d842f014656fc2a3852d03ba066c22584451c8201343b68094801b006c00495bf0a8e14b431081dd0002066c20683b710fe) (ReplayFast.packedGroup 3 0xe014400080090d22000a000c001000e001410e809c800b00340494001800e00240018013001a081400a80770f6a24742df8087000a0194000800b06750006000800d0162409407b80fd00310016003891d000a16fa005c0030012004c0078011005a10e42e285790016050c23782cf04261f9ca4140058026001c000800d043a342405c8205002a1ed400b8d17000a023462480ad0033440484d888f27a9001600480130006001c01680770b8a002c0a1846f04261f94a3f8005060a1b9c6194017800e16e448e4015800e24740048003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38486 : (runProg 6 (evenMask 217) (s38486,get4 s38486 0) p38486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38486 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3312 u124 124) u127 127),Z6846,(R u1 Z5 1)⟩,⟨Z767,Z4917,Z7689,Z767⟩,⟨(R u29 Z1505 29),(R Z5401 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6070,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3542,Z7010,(R u8 Z158 8)⟩,⟨(R Z1015 u24 24),Z5069,Z7810,(R Z1015 u24 24)⟩,⟨Z1770,(R (R Z5558 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3826,Z7168,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1293 93),Z5188,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,(R (R Z5707 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2773,Z6540,Z2773,Z2773⟩⟩,⟨⟨Z550,(R Z4300 u84 84),Z7490,Z550⟩,⟨Z1406,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1406,Z1406⟩,⟨Z2179,Z5839,Z2179,Z2179⟩,⟨(R u60 Z2947 60),Z6725,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z6876,(R u65 Z34 65)⟩,⟨(R u16 (R u8 Z794 8) 16),(R Z4946 u84 84),Z7710,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6126,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,Z7039,(R u1 Z207 1)⟩,⟨(R Z1118 u24 24),Z5089,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1821,Z5599,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6371,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z3877,Z7245,Z475⟩,⟨Z1333,Z5209,Z1333,Z1333⟩,⟨Z1972,(R (R Z5752 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2794,Z6586,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z570 16),Z4444,(R Z7521 u64 64),(R u16 Z570 16)⟩,⟨(R u60 Z1422 60),(R Z5318 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2229,(R (R Z5871 u63 63) u127 127),Z2229,Z2229⟩,⟨(R Z2996 u124 124),Z6748,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,Z6911,(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z4997,Z7733,(R Z930 u84 84)⟩,⟨Z1639,Z5475,Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z6158,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3645,(R Z7094 u64 64),Z282⟩,⟨Z1148,(R (R Z5126 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1837,(R Z5626 u103 103),Z1837,Z1837⟩,⟨Z2651,Z6410,Z2651,Z2651⟩⟩,⟨⟨Z499,Z4124,Z7311,Z499⟩,⟨Z1353,Z5235,Z1353,Z1353⟩,⟨(R u8 Z2040 8),(R (R Z5778 u63 63) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6656,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z593,Z4576,Z7554,Z593⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5351 u63 63) u84 84) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u44 Z2251 44),Z5988,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6777,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,Z6982,(R u1 Z103 1)⟩,⟨(R Z986 u84 84),Z5042,Z7770,(R Z986 u84 84)⟩,⟨Z1734,(R (R Z5505 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6216,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3738,Z7137,Z340⟩,⟨Z1200,Z5161,Z1200,Z1200⟩,⟨(R Z1869 u108 108),Z5666,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,(R Z6446 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z522,Z4212,(R Z7361 u64 64),Z522⟩,⟨Z1384,Z5261,Z1384,Z1384⟩,⟨(R u45 Z2084 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2882 88),Z6694,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4670 u63 63) u127 127),Z7588,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5377 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),Z6812,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3316 u124 124),Z6854,(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4926,Z7695,(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6082,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z165,Z3566,(R Z7015 u64 64),Z165⟩,⟨(R u93 Z1070 93),(R Z5074 u84 84),Z7834,(R u93 Z1070 93)⟩,⟨Z1791,(R Z5562 u103 103),Z1791,Z1791⟩,⟨Z2575,(R Z6292 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R Z7187 u64 64),(R u1 Z408 1)⟩,⟨Z1309,(R Z5194 u84 84),Z1309,Z1309⟩,⟨Z1957,(R (R Z5724 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2777,Z6552,Z2777,Z2777⟩⟩,⟨⟨Z556,Z4326,Z7495,Z556⟩,⟨Z1410,Z5296,Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z5845,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2962 60),(R Z6730 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z6883 u64 64),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4955,Z7720,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5445,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z6132,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z232 65),Z3615,Z7064,(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),Z5097,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6382,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z482,Z4050,Z7259,Z482⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨Z1976,Z5759,Z1976,Z1976⟩,⟨Z2820,Z6596,Z2820,Z2820⟩⟩,⟨⟨(R u44 Z574 44),Z4500,Z7529,(R u44 Z574 44)⟩,⟨Z1427,(R Z5325 u84 84),Z1427,Z1427⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u60 Z3002 60),Z6759,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R Z6931 u64 64),(R u65 Z70 65)⟩,⟨Z934,Z5006,(R Z7740 u64 64),Z934⟩,⟨(R u88 Z1647 88),(R Z5482 u103 103),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2511 113),(R Z6168 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3672,Z7104,Z292⟩,⟨(R Z1172 u24 24),Z5133,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1848,Z5638,Z1848,Z1848⟩,⟨(R (R Z2676 u84 84) u124 124),Z6418,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z503,Z4148,Z7321,Z503⟩,⟨Z1357,Z5240,Z1357,Z1357⟩,⟨(R u8 Z2050 8),Z5784,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2868,Z6666,Z2868,Z2868⟩⟩,⟨⟨(R Z612 u80 80),Z4593,(R Z7560 u64 64),(R Z612 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5355 u84 84) u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5996,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u60 Z3067 60),Z6796,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3508,Z6987,(R u65 Z117 65)⟩,⟨Z993,(R (R Z5050 u63 63) u127 127),Z7783,Z993⟩,⟨Z1749,(R Z5524 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,Z7143,(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1242 88),(R Z5167 u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z1906 109),Z5673,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6504,Z2754,Z2754⟩⟩,⟨⟨Z535,Z4234,(R Z7369 u64 64),Z535⟩,⟨Z1390,Z5271,Z1390,Z1390⟩,⟨(R u109 Z2121 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2886 88),Z6703,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4690 u63 63) u127 127),Z7618,(R u16 Z684 16)⟩,⟨(R u93 Z1493 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6032,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R Z6817 u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,Z6859,(R u65 Z24 65)⟩,⟨(R u16 Z780 16),Z4933,Z7700,(R u16 Z780 16)⟩,⟨(R u93 Z1529 93),(R Z5413 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6094,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3575,Z7025,(R Z189 u72 72)⟩,⟨(R u93 Z1083 93),(R Z5079 u84 84),(R Z7841 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),(R (R Z5571 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z6352,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,Z7209,(R u65 Z441 65)⟩,⟨Z1321,(R Z5199 u84 84),Z1321,Z1321⟩,⟨Z1964,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1964,Z1964⟩,⟨Z2781,Z6562,Z2781,Z2781⟩⟩,⟨⟨Z560,Z4364,Z7512,Z560⟩,⟨Z1414,Z5303,Z1414,Z1414⟩,⟨(R Z2188 u108 108),(R (R Z5852 u63 63) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2982,Z6739,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,Z6893,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4965 u63 63) u127 127),Z7724,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5459,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6140,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3632,Z7084,Z247⟩,⟨(R u88 Z1132 88),Z5103,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1829 44),Z5613,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2626,Z6390,Z2626,Z2626⟩⟩,⟨⟨Z488,Z4070,Z7270,Z488⟩,⟨Z1345,Z5225,Z1345,Z1345⟩,⟨Z1999,(R Z5764 u103 103),Z1999,Z1999⟩,⟨(R (R Z2837 u103 103) u127 127),Z6610,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4526,Z7540,(R u44 (R u16 Z578 16) 44)⟩,⟨(R u60 Z1432 60),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2238 u108 108),Z5966,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6766,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z6951,(R u1 Z89 1)⟩,⟨Z959,Z5019,Z7754,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5493 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6184,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3682,Z7122,(R Z296 u72 72)⟩,⟨(R u88 Z1179 88),Z5143,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1856,Z5645,Z1856,Z1856⟩,⟨(R (R Z2680 u84 84) u124 124),Z6430,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z507,Z4170,Z7345,Z507⟩,⟨Z1368,(R (R Z5246 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2070,(R Z5791 u103 103),Z2070,Z2070⟩,⟨Z2874,Z6676,Z2874,Z2874⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4620 u63 63) u127 127),Z7579,(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R Z5361 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6801,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R Z6991 u64 64),(R u65 Z127 65)⟩,⟨Z1003,Z5058,Z7789,Z1003⟩,⟨Z1755,(R Z5534 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6250,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3793,Z7158,(R u8 Z354 8)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5176,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1936,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1936,Z1936⟩,⟨Z2762,Z6516,Z2762,Z2762⟩⟩,⟨⟨Z541,(R (R Z4252 u63 63) u127 127),(R Z7376 u64 64),Z541⟩,⟨Z1394,Z5280,Z1394,Z1394⟩,⟨Z2136,(R Z5823 u103 103),Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6713,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4718 u63 63) u127 127),(R Z7622 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5386 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6047,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,Z6833,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,Z6870,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z786 8) 16),(R Z4940 u84 84),Z7706,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1533 93),Z5432,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6106,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3589,(R Z7030 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨Z1102,(R Z5084 u84 84),(R Z7847 u64 64),Z1102⟩,⟨(R Z1817 u103 103),Z5588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3873,Z7239,Z455⟩,⟨Z1328,(R Z5204 u84 84),Z1328,Z1328⟩,⟨Z1968,(R (R Z5742 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2785,Z6578,Z2785,Z2785⟩⟩,⟨⟨Z564,(R (R Z4420 u63 63) u127 127),Z7517,Z564⟩,⟨Z1418,(R (R Z5309 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u44 Z2197 44),(R (R Z5862 u63 63) u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2992,Z6744,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R Z6900 u64 64),(R u65 Z62 65)⟩,⟨Z906,Z4985,Z7728,Z906⟩,⟨(R u93 Z1593 93),Z5469,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6152,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3639,Z7089,(R u8 Z262 8)⟩,⟨(R u88 Z1137 88),(R (R Z5114 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z1833 44),Z5620,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u60 Z2645 60),(R Z6398 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z495,Z4114,Z7285,Z495⟩,⟨Z1349,Z5230,Z1349,Z1349⟩,⟨Z2033,Z5770,Z2033,Z2033⟩,⟨Z2841,Z6624,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z582 16),Z4553,Z7544,(R u16 Z582 16)⟩,⟨Z1442,(R (R Z5344 u84 84) u103 103),Z1442,Z1442⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5977,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6771,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R Z6958 u64 64),(R u1 Z99 1)⟩,⟨Z980,(R Z5032 u103 103),Z7761,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6204,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3725,(R Z7127 u64 64),(R u8 Z308 8)⟩,⟨(R u88 Z1183 88),(R Z5157 u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1865 u108 108),(R (R Z5652 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),Z6438,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,(R (R Z4188 u63 63) u127 127),(R Z7352 u64 64),Z511⟩,⟨Z1380,(R (R Z5257 u63 63) u127 127),Z1380,Z1380⟩,⟨(R (R Z2079 u72 72) u103 103),Z5796,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2878,Z6684,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4649,Z7584,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z6016,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z6807,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3534,Z7003,Z139⟩,⟨(R Z1010 u24 24),Z5064,Z7805,(R Z1010 u24 24)⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6264,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3813,(R Z7162 u64 64),(R u8 Z360 8)⟩,⟨(R u93 Z1281 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,(R (R Z5697 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2769,Z6528,Z2769,Z2769⟩⟩,⟨⟨Z545,(R Z4280 u84 84),(R Z7387 u64 64),Z545⟩,⟨Z1401,(R Z5286 u103 103),Z1401,Z1401⟩,⟨Z2156,(R Z5830 u103 103),Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6720,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z722,(R Z4905 u84 84),Z7628,Z722⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6058,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3305,(R Z6838 u64 64),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3313 u124 124) u127 127),(R Z6847 u64 64),(R u1 Z9 1)⟩,⟨Z768,Z4919,Z7691,Z768⟩,⟨(R u29 Z1506 29),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6072,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3543,Z7011,(R u8 Z159 8)⟩,⟨Z1042,Z5071,Z7813,Z1042⟩,⟨Z1786,(R Z5559 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3827,Z7170,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1299 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1953,Z5712,Z1953,Z1953⟩,⟨Z2774,Z6546,Z2774,Z2774⟩⟩,⟨⟨Z551,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7491,Z551⟩,⟨Z1407,Z5292,Z1407,Z1407⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨(R u60 Z2949 60),Z6726,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R Z6877 u64 64),Z35⟩,⟨(R u16 (R u8 Z795 8) 16),(R Z4947 u84 84),(R Z7711 u64 64),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1554 29),Z5439,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6128,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,Z7054,(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z5090,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1822,(R Z5600 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6372,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3878,Z7246,Z478⟩,⟨Z1335,Z5213,Z1335,Z1335⟩,⟨Z1973,(R Z5753 u103 103),Z1973,Z1973⟩,⟨Z2797,Z6588,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z571 16),Z4456,Z7522,(R u16 Z571 16)⟩,⟨(R u60 Z1423 60),(R Z5321 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2230,Z5935,Z2230,Z2230⟩,⟨Z2997,Z6753,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z6923,(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R (R Z5001 u63 63) u127 127),Z7735,(R Z931 u84 84)⟩,⟨(R u88 Z1641 88),Z5476,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),Z6160,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3647,Z7096,Z283⟩,⟨Z1167,Z5129,Z1167,Z1167⟩,⟨(R u44 Z1838 44),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2660,Z6412,Z2660,Z2660⟩⟩,⟨⟨Z500,(R Z4126 u84 84),Z7312,Z500⟩,⟨Z1354,Z5236,Z1354,Z1354⟩,⟨(R u8 Z2043 8),Z5779,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6660,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z594,Z4584,Z7555,Z594⟩,⟨(R Z1462 u124 124),(R Z5352 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5990,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u60 Z3061 60),(R Z6778 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,Z6983,(R u1 Z104 1)⟩,⟨Z988,(R (R Z5046 u63 63) u127 127),Z7773,Z988⟩,⟨Z1735,(R (R Z5508 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6220,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3739,Z7139,Z343⟩,⟨(R u88 Z1229 88),Z5163,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1870 u108 108),Z5667,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2748,(R Z6448 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z531,Z4218,Z7362,Z531⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨(R u109 Z2110 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2883,Z6696,Z2883,Z2883⟩⟩,⟨⟨Z671,Z4680,Z7591,Z671⟩,⟨(R u93 Z1490 93),(R Z5378 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,Z6813,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z6855 u64 64),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),(R Z4929 u103 103),(R Z7696 u64 64),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5408 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6084,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3568,Z7022,Z176⟩,⟨(R u93 Z1076 93),(R Z5075 u84 84),Z7835,(R u93 Z1076 93)⟩,⟨Z1799,(R Z5564 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6349,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3832,Z7202,(R u1 Z420 1)⟩,⟨Z1310,(R Z5195 u84 84),Z1310,Z1310⟩,⟨Z1960,(R Z5726 u103 103),Z1960,Z1960⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨Z557,Z4330,Z7496,Z557⟩,⟨Z1411,(R (R Z5297 u63 63) u127 127),Z1411,Z1411⟩,⟨(R Z2185 u108 108),(R (R Z5846 u63 63) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,Z6734,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,Z6887,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4956,Z7721,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,Z6134,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z233 65),Z3617,Z7066,(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),Z5098,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u44 Z1826 44),(R (R Z5607 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2615 113),Z6384,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,Z4054,Z7262,Z483⟩,⟨Z1342,Z5220,Z1342,Z1342⟩,⟨Z1983,(R (R Z5760 u63 63) u127 127),Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6600 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4510 u63 63) u127 127),Z7531,(R u44 Z575 44)⟩,⟨(R u60 Z1428 60),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨(R u60 Z3009 60),Z6761,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,Z6946,(R u65 Z71 65)⟩,⟨Z936,Z5007,Z7742,Z936⟩,⟨(R u88 Z1650 88),(R Z5483 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2512 113),Z6178,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3675,(R Z7106 u64 64),Z293⟩,⟨(R Z1173 u24 24),(R (R Z5137 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1850,Z5639,Z1850,Z1850⟩,⟨(R Z2677 u84 84),Z6420,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z504,Z4150,Z7326,Z504⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨Z2051,(R (R Z5785 u63 63) u127 127),Z2051,Z2051⟩,⟨Z2871,Z6668,Z2871,Z2871⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4600,(R Z7565 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R Z5357 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5998,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6797,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,Z6988,(R u65 Z118 65)⟩,⟨Z997,(R (R Z5053 u63 63) u127 127),Z7784,Z997⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z6238,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3767,Z7146,(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5168 u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u109 Z1917 109),Z5675,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2755,Z6510,Z2755,Z2755⟩⟩,⟨⟨Z536,Z4240,Z7371,Z536⟩,⟨Z1391,Z5272,Z1391,Z1391⟩,⟨(R u109 Z2122 109),(R (R Z5813 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2887,Z6704,Z2887,Z2887⟩⟩,⟨⟨Z696,(R (R Z4706 u63 63) u127 127),Z7619,Z696⟩,⟨(R u93 Z1494 93),(R Z5383 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3202,Z6829,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,Z6861,(R u65 Z25 65)⟩,⟨(R u16 Z781 16),Z4935,Z7701,(R u16 Z781 16)⟩,⟨(R u93 Z1530 93),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3577,(R Z7026 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1088 93),(R (R Z5080 u84 84) u103 103),(R Z7842 u64 64),(R u93 Z1088 93)⟩,⟨(R Z1813 u103 103),(R (R Z5576 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z6358,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7217,(R u65 Z446 65)⟩,⟨Z1322,(R (R Z5200 u84 84) u103 103),Z1322,Z1322⟩,⟨Z1965,Z5733,Z1965,Z1965⟩,⟨Z2782,Z6564,Z2782,Z2782⟩⟩,⟨⟨Z561,(R (R Z4366 u63 63) u127 127),Z7513,Z561⟩,⟨Z1415,Z5305,Z1415,Z1415⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨Z2989,Z6740,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,Z6895,(R u1 Z43 1)⟩,⟨Z883,(R Z4971 u103 103),Z7725,Z883⟩,⟨(R u93 Z1582 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6146,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z256,Z3633,Z7085,Z256⟩,⟨(R u88 Z1133 88),Z5104,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1830,Z5615,Z1830,Z1830⟩,⟨Z2628,Z6392,Z2628,Z2628⟩⟩,⟨⟨Z489,Z4078,Z7278,Z489⟩,⟨Z1346,Z5226,Z1346,Z1346⟩,⟨Z2001,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2001,Z2001⟩,⟨(R (R Z2838 u103 103) u127 127),Z6612,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z579,Z4540,Z7541,Z579⟩,⟨(R u60 Z1433 60),(R Z5340 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2239 u108 108),Z5968,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6768,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,Z6953,(R u1 Z90 1)⟩,⟨Z960,(R (R Z5020 u63 63) u127 127),Z7756,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6192,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3684,Z7124,(R Z297 u72 72)⟩,⟨(R u88 Z1180 88),(R (R Z5147 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1857,(R (R Z5646 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,Z4176,Z7347,Z508⟩,⟨Z1369,(R Z5250 u103 103),Z1369,Z1369⟩,⟨Z2073,(R Z5792 u103 103),Z2073,Z2073⟩,⟨(R u88 Z2875 88),Z6678,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4636 u103 103),Z7580,(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3530,Z6992,(R u65 Z128 65)⟩,⟨Z1004,Z5059,(R Z7796 u64 64),Z1004⟩,⟨Z1756,Z5535,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6256,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3794,Z7159,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5177 u63 63) u127 127),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1937,Z5688,Z1937,Z1937⟩,⟨Z2763,Z6518,Z2763,Z2763⟩⟩,⟨⟨Z542,(R Z4254 u84 84),Z7383,Z542⟩,⟨Z1395,Z5281,Z1395,Z1395⟩,⟨(R u44 Z2150 44),(R Z5824 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2927 113),Z6714,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4730 u63 63) u127 127),Z7624,(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5388 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6049,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,Z6834,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3331,Z6871,(R u65 Z29 65)⟩,⟨(R u16 (R u8 Z788 8) 16),(R Z4941 u84 84),Z7707,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1534 93),Z5433,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z194,Z3591,Z7032,Z194⟩,⟨Z1114,(R Z5086 u84 84),(R Z7848 u64 64),Z1114⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3874,Z7240,Z459⟩,⟨Z1329,(R Z5206 u84 84),Z1329,Z1329⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨Z2786,Z6580,Z2786,Z2786⟩⟩,⟨⟨Z565,Z4422,Z7518,Z565⟩,⟨Z1419,(R (R Z5312 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u44 Z2198 44),Z5864,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2993 u124 124),Z6745,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,Z6906,(R u65 Z63 65)⟩,⟨Z907,Z4986,Z7730,Z907⟩,⟨Z1606,(R (R Z5472 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6154,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3641,Z7091,(R u8 Z263 8)⟩,⟨Z1138,Z5118,Z1138,Z1138⟩,⟨Z1834,Z5621,Z1834,Z1834⟩,⟨(R u60 Z2646 60),(R Z6400 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z496,(R (R Z4118 u63 63) u127 127),(R Z7291 u64 64),Z496⟩,⟨Z1350,Z5231,Z1350,Z1350⟩,⟨(R u8 Z2034 8),Z5772,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2843,(R Z6625 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4556,(R Z7545 u64 64),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1445,(R Z5345 u84 84),Z1445,Z1445⟩,⟨(R u44 Z2246 44),Z5978,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3051 u127 127),Z6773,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z6963,(R u1 Z100 1)⟩,⟨(R Z983 u84 84),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z7762 u64 64),(R Z983 u84 84)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6210,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3726,Z7128,(R u8 Z309 8)⟩,⟨(R u88 Z1184 88),Z5158,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1866 u108 108),Z5658,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2726 113),Z6440,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z4194,Z7353,Z512⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R (R Z2080 u72 72) u103 103),Z5797,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2879 88),(R Z6688 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4652,Z7585,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5373 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6018,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),Z6808,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z7004,Z141⟩,⟨(R Z1011 u24 24),Z5066,Z7806,(R Z1011 u24 24)⟩,⟨Z1762,Z5546,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3816,Z7164,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1286 93),Z5183,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5698,Z1947,Z1947⟩,⟨Z2770,(R Z6532 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z546,(R (R Z4284 u84 84) u103 103),Z7390,Z546⟩,⟨Z1402,(R Z5287 u103 103),Z1402,Z1402⟩,⟨Z2170,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z6721,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,Z4910,Z7630,Z724⟩,⟨(R u29 Z1502 29),(R Z5397 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6060,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,Z6839,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u127 127),Z6848,(R u1 Z18 1)⟩,⟨(R Z771 u80 80),(R (R Z4920 u63 63) u127 127),Z7692,(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5403 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6078,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3563,Z7013,(R u8 Z160 8)⟩,⟨(R u29 Z1044 29),(R (R Z5072 u63 63) u127 127),(R Z7816 u64 64),(R u29 Z1044 29)⟩,⟨Z1788,(R Z5560 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3828,(R Z7171 u64 64),(R (R u8 Z376 8) u24 24)⟩,⟨Z1304,(R (R Z5192 u63 63) u127 127),Z1304,Z1304⟩,⟨Z1954,(R (R Z5716 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2775,Z6548,Z2775,Z2775⟩⟩,⟨⟨Z554,(R (R (R Z4311 u63 63) u84 84) u127 127),Z7492,Z554⟩,⟨Z1408,Z5293,Z1408,Z1408⟩,⟨Z2182,(R (R Z5842 u63 63) u127 127),Z2182,Z2182⟩,⟨(R u60 Z2958 60),Z6727,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z6879,(R u1 Z36 1)⟩,⟨(R u16 (R u8 Z797 8) 16),(R Z4948 u84 84),Z7718,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1555 29),Z5441,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6130,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7059,(R u65 Z226 65)⟩,⟨(R Z1121 u24 24),Z5093,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1823 44),Z5601,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2612 113),Z6378,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z480,Z3879,Z7251,Z480⟩,⟨Z1336,Z5216,Z1336,Z1336⟩,⟨Z1974,Z5756,Z1974,Z1974⟩,⟨Z2803,Z6592,Z2803,Z2803⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4462,Z7523,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1425,(R Z5322 u84 84),Z1425,Z1425⟩,⟨Z2231,Z5954,Z2231,Z2231⟩,⟨(R Z2998 u124 124),Z6755,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,Z6927,(R u65 Z68 65)⟩,⟨(R Z932 u84 84),Z5003,Z7738,(R Z932 u84 84)⟩,⟨(R u88 Z1643 88),Z5479,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2509 113),Z6162,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3649,Z7099,Z290⟩,⟨(R Z1169 u24 24),Z5131,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1845,Z5633,Z1845,Z1845⟩,⟨Z2666,Z6414,Z2666,Z2666⟩⟩,⟨⟨Z501,Z4134,Z7314,Z501⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨(R u8 Z2046 8),Z5781,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6662,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4588 u63 63) u127 127),(R Z7556 u64 64),Z599⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5353 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5992,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6793,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,Z6984,(R u65 Z115 65)⟩,⟨Z991,Z5047,Z7774,Z991⟩,⟨Z1736,Z5512,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3756,Z7141,(R Z347 u72 72)⟩,⟨(R u88 Z1231 88),(R (R Z5164 u63 63) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z1873 45),(R (R Z5671 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2749,Z6496,Z2749,Z2749⟩⟩,⟨⟨Z533,Z4220,Z7364,Z533⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u109 Z2115 109),Z5807,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2884 88),(R Z6700 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z682 16),Z4688,Z7599,(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),(R Z5380 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R Z6028 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,Z6815,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,Z6857,(R u65 Z22 65)⟩,⟨Z776,Z4931,Z7697,Z776⟩,⟨(R u93 Z1527 93),(R Z5410 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6088,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z182,Z3572,Z7023,Z182⟩,⟨(R u93 Z1077 93),(R Z5076 u84 84),(R Z7836 u64 64),(R u93 Z1077 93)⟩,⟨Z1800,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7205,(R u65 Z434 65)⟩,⟨Z1315,(R Z5196 u84 84),Z1315,Z1315⟩,⟨Z1962,(R Z5727 u103 103),Z1962,Z1962⟩,⟨Z2779,Z6558,Z2779,Z2779⟩⟩,⟨⟨Z558,Z4336,Z7498,Z558⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R Z2186 u108 108),Z5848,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2978,Z6735,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z6888,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4961,(R Z7722 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u108 108),Z6136,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R Z7067 u64 64),(R u65 Z239 65)⟩,⟨Z1127,Z5100,Z1127,Z1127⟩,⟨(R u44 Z1827 44),Z5610,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2616 113),Z6386,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z485,(R Z4058 u84 84),Z7266,Z485⟩,⟨Z1343,(R (R Z5221 u63 63) u127 127),Z1343,Z1343⟩,⟨Z1984,(R Z5762 u103 103),Z1984,Z1984⟩,⟨(R Z2835 u127 127),Z6606,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4518,Z7533,(R u16 Z576 16)⟩,⟨(R u60 Z1429 60),(R Z5331 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2236 u108 108),Z5962,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,(R Z6763 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z87,Z3460,Z6948,Z87⟩,⟨Z941,Z5010,Z7745,Z941⟩,⟨(R Z1655 u80 80),Z5488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6180,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,Z7118,(R Z294 u72 72)⟩,⟨(R u88 Z1175 88),Z5139,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1851,(R (R Z5642 u63 63) u127 127),Z1851,Z1851⟩,⟨(R (R Z2678 u84 84) u124 124),Z6426,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z505,Z4152,(R Z7331 u64 64),Z505⟩,⟨Z1359,Z5242,Z1359,Z1359⟩,⟨Z2067,(R (R Z5788 u63 63) u127 127),Z2067,Z2067⟩,⟨Z2872,(R Z6672 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4608,(R Z7566 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R Z5358 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6000,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6798,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,Z6989,(R u65 Z125 65)⟩,⟨Z998,(R (R Z5056 u63 63) u127 127),Z7785,Z998⟩,⟨Z1751,(R (R Z5531 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6240,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3769,Z7148,(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R Z1920 u103 103),(R (R Z5679 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z6512,Z2757,Z2757⟩⟩,⟨⟨Z537,Z4246,Z7373,Z537⟩,⟨Z1392,(R (R Z5276 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u109 Z2128 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z6708 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z714,(R (R Z4708 u63 63) u127 127),Z7620,Z714⟩,⟨(R u93 Z1495 93),(R Z5384 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6038,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,Z6830,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z6862 u64 64),(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z782 8) 16),(R (R Z4936 u63 63) u127 127),Z7702,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z6100 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3579,Z7028,(R Z191 u84 84)⟩,⟨Z1091,(R Z5081 u84 84),Z7844,Z1091⟩,⟨(R Z1814 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6360,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7221,(R u65 Z447 65)⟩,⟨Z1323,(R Z5202 u84 84),Z1323,Z1323⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨Z2783,(R Z6568 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z562,(R (R Z4368 u63 63) u127 127),Z7514,Z562⟩,⟨Z1416,(R (R Z5306 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u44 Z2193 44),(R (R Z5856 u63 63) u127 127),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2990,Z6742,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,Z6896,(R u1 Z44 1)⟩,⟨Z894,(R (R Z4978 u63 63) u127 127),(R Z7726 u64 64),Z894⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6148,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z257,Z3635,Z7086,Z257⟩,⟨(R u88 Z1134 88),Z5106,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1831,(R (R Z5616 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u60 Z2633 60),Z6394,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z491,Z4086,Z7280,Z491⟩,⟨Z1347,(R Z5227 u103 103),Z1347,Z1347⟩,⟨Z2002,Z5768,Z2002,Z2002⟩,⟨(R (R Z2839 u103 103) u127 127),Z6616,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4550 u63 63) u127 127),Z7542,(R u44 Z580 44)⟩,⟨Z1434,(R Z5342 u84 84),Z1434,Z1434⟩,⟨(R Z2240 u108 108),Z5974,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6769,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z6956,(R u1 Z91 1)⟩,⟨Z962,Z5025,Z7757,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6196,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3688,Z7125,(R Z299 u72 72)⟩,⟨(R u88 Z1181 88),Z5152,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1860,Z5648,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4184,Z7349,Z509⟩,⟨Z1374,Z5252,Z1374,Z1374⟩,⟨(R Z2077 u103 103),(R Z5794 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u88 Z2876 88),Z6680,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z618,(R (R (R Z4646 u63 63) u103 103) u127 127),Z7582,Z618⟩,⟨(R u29 Z1483 29),(R Z5368 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z6012,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6804,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z6993,(R u65 Z129 65)⟩,⟨Z1005,Z5062,Z7803,Z1005⟩,⟨Z1759,(R (R Z5541 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3799,Z7160,(R u8 Z357 8)⟩,⟨Z1254,Z5178,Z1254,Z1254⟩,⟨Z1940,(R (R Z5692 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2764,Z6520,Z2764,Z2764⟩⟩,⟨⟨Z543,(R Z4274 u84 84),Z7384,Z543⟩,⟨Z1396,Z5283,Z1396,Z1396⟩,⟨(R u44 Z2151 44),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2928 113),Z6717,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4732 u63 63) u127 127),Z7625,(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z6050,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z6835,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3333,Z6872,(R u65 Z30 65)⟩,⟨(R u16 (R u8 Z791 8) 16),(R Z4942 u84 84),Z7708,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z6118,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3593,(R Z7035 u64 64),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z7852 u64 64),(R Z1116 u24 24)⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6369,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3875,Z7242,Z471⟩,⟨Z1330,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1330,Z1330⟩,⟨Z1970,(R (R Z5746 u63 63) u127 127),Z1970,Z1970⟩,⟨Z2787,Z6582,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z566 16),Z4426,Z7519,(R u16 Z566 16)⟩,⟨(R u60 Z1420 60),(R Z5314 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2199 44),(R (R Z5865 u63 63) u127 127),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2994 u124 124),Z6746,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,Z6908,(R u65 Z64 65)⟩,⟨Z908,(R (R Z4990 u63 63) u127 127),(R Z7731 u64 64),Z908⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5473 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6155,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3642,Z7092,Z267⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R u44 Z1835 44),Z5623,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2647,Z6406,Z2647,Z2647⟩⟩,⟨⟨Z497,(R (R Z4120 u63 63) u127 127),Z7307,Z497⟩,⟨Z1351,Z5233,Z1351,Z1351⟩,⟨(R u8 Z2037 8),(R (R Z5773 u63 63) u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2846,(R Z6628 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4564,Z7552,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1451,(R Z5347 u84 84),Z1451,Z1451⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5980,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u60 Z3054 60),Z6774,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,Z6965,(R u1 Z101 1)⟩,⟨(R Z984 u84 84),Z5036,(R Z7767 u64 64),(R Z984 u84 84)⟩,⟨Z1723,(R (R Z5502 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2522,Z6212,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z310 8),Z3729,Z7131,(R u8 Z310 8)⟩,⟨Z1186,Z5159,Z1186,Z1186⟩,⟨Z1867,Z5661,Z1867,Z1867⟩,⟨Z2731,Z6442,Z2731,Z2731⟩⟩,⟨⟨Z518,Z4202,Z7356,Z518⟩,⟨Z1382,Z5259,Z1382,Z1382⟩,⟨(R (R Z2081 u72 72) u103 103),Z5798,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2880,Z6690,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4660,Z7586,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6020,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),Z6809,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3538,Z7007,(R u8 Z147 8)⟩,⟨Z1013,Z5067,(R Z7807 u64 64),Z1013⟩,⟨Z1763,(R (R Z5550 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3817,Z7165,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1287 93),Z5185,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,(R (R Z5701 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2771,Z6534,Z2771,Z2771⟩⟩,⟨⟨Z547,(R Z4288 u84 84),(R Z7396 u64 64),Z547⟩,⟨Z1403,(R Z5288 u103 103),Z1403,Z1403⟩,⟨Z2171,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2171,Z2171⟩,⟨Z2942,Z6722,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z729 16),Z4915,(R Z7632 u64 64),(R u16 Z729 16)⟩,⟨(R u29 Z1503 29),(R Z5398 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6064,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3310,Z6840,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3315 u124 124) u127 127),Z6850,(R u65 Z19 65)⟩,⟨(R Z772 u80 80),(R Z4921 u84 84),Z7694,(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5404 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6080,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z161,Z3564,Z7014,Z161⟩,⟨(R u29 Z1057 29),(R Z5073 u84 84),(R Z7817 u64 64),(R u29 Z1057 29)⟩,⟨Z1789,(R Z5561 u103 103),Z1789,Z1789⟩,⟨Z2574,Z6286,Z2574,Z2574⟩⟩,⟨⟨Z406,Z3829,(R Z7172 u64 64),Z406⟩,⟨Z1307,(R Z5193 u84 84),Z1307,Z1307⟩,⟨Z1956,Z5720,Z1956,Z1956⟩,⟨Z2776,Z6550,Z2776,Z2776⟩⟩,⟨⟨Z555,Z4314,Z7493,Z555⟩,⟨Z1409,Z5294,Z1409,Z1409⟩,⟨(R Z2183 u108 108),Z5843,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2959 60),Z6729,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R Z6882 u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4951 u63 63) u84 84) u127 127),Z7719,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6131,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,Z7060,(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),Z5096,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1824,Z5603,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6380,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z481,Z3881,Z7255,Z481⟩,⟨Z1337,Z5217,Z1337,Z1337⟩,⟨Z1975,Z5757,Z1975,Z1975⟩,⟨Z2817,Z6594,Z2817,Z2817⟩⟩,⟨⟨Z573,(R (R Z4466 u63 63) u127 127),Z7525,Z573⟩,⟨(R u60 Z1426 60),(R Z5323 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,Z5956,Z2232,Z2232⟩,⟨Z2999,Z6758,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,Z6930,(R u65 Z69 65)⟩,⟨(R Z933 u84 84),(R Z5004 u103 103),Z7739,(R Z933 u84 84)⟩,⟨Z1645,(R (R Z5480 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R Z6167 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3651,Z7101,Z291⟩,⟨(R Z1171 u24 24),Z5132,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1847,(R (R Z5637 u63 63) u127 127),Z1847,Z1847⟩,⟨(R Z2675 u124 124),Z6416,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z502,Z4146,(R Z7319 u64 64),Z502⟩,⟨Z1356,(R Z5239 u103 103),Z1356,Z1356⟩,⟨(R u8 Z2049 8),(R (R Z5782 u63 63) u127 127),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2867,Z6664,Z2867,Z2867⟩⟩,⟨⟨Z605,(R Z4592 u103 103),Z7559,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5354 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5994,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6795,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,Z6986,(R u65 Z116 65)⟩,⟨Z992,Z5049,Z7782,Z992⟩,⟨Z1737,Z5523,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6226,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3763,Z7142,(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1236 88),(R Z5166 u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z1905 109),(R Z5672 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z6500,Z2750,Z2750⟩⟩,⟨⟨Z534,Z4232,Z7367,Z534⟩,⟨Z1389,(R (R Z5267 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2116 109),Z5809,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2885 88),Z6701,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4689 u63 63) u127 127),Z7606,(R u16 Z683 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z6030,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3197,Z6816,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z6858,(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4932,Z7699,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3574,Z7024,(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1082 93),(R Z5077 u84 84),Z7840,(R u93 Z1082 93)⟩,⟨Z1801,Z5567,Z1801,Z1801⟩,⟨(R u49 Z2579 49),Z6351,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,Z7207,(R u65 Z440 65)⟩,⟨Z1317,(R Z5197 u84 84),Z1317,Z1317⟩,⟨Z1963,(R Z5730 u103 103),Z1963,Z1963⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨Z559,Z4356,(R Z7500 u64 64),Z559⟩,⟨Z1413,(R (R Z5302 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2187,(R (R Z5849 u63 63) u127 127),Z2187,Z2187⟩,⟨Z2979,Z6737,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z6890,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4962,Z7723,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6138,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z244,Z3620,Z7082,Z244⟩,⟨Z1131,(R (R Z5101 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6389,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,(R Z4060 u84 84),Z7269,Z486⟩,⟨Z1344,Z5223,Z1344,Z1344⟩,⟨Z1996,(R Z5763 u103 103),Z1996,Z1996⟩,⟨(R Z2836 u103 103),Z6608,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4522 u103 103),Z7536,(R u16 Z577 16)⟩,⟨(R u60 Z1431 60),(R (R Z5332 u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u108 108),Z5964,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,Z6765,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z6949,Z88⟩,⟨Z957,(R (R Z5011 u63 63) u127 127),(R Z7747 u64 64),Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3680,Z7119,(R Z295 u72 72)⟩,⟨(R u88 Z1177 88),Z5141,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1854,Z5643,Z1854,Z1854⟩,⟨(R (R Z2679 u84 84) u124 124),Z6428,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z506,Z4168,Z7344,Z506⟩,⟨Z1360,Z5245,Z1360,Z1360⟩,⟨Z2068,(R Z5789 u103 103),Z2068,Z2068⟩,⟨(R u88 Z2873 88),Z6674,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z615 u108 108),Z4616,Z7578,(R Z615 u108 108)⟩,⟨(R u29 Z1473 29),(R Z5359 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2264 44),Z6006,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6800,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,Z6990,(R u65 Z126 65)⟩,⟨Z999,(R Z5057 u84 84),Z7788,Z999⟩,⟨Z1753,Z5533,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6242,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3773,Z7150,(R Z352 u103 103)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5174,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1924,(R Z5681 u103 103),Z1924,Z1924⟩,⟨Z2759,Z6514,Z2759,Z2759⟩⟩,⟨⟨Z539,(R (R Z4250 u63 63) u127 127),Z7375,Z539⟩,⟨Z1393,Z5279,Z1393,Z1393⟩,⟨Z2133,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R Z6712 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,Z4716,Z7621,Z715⟩,⟨(R u93 Z1496 93),(R Z5385 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,Z6831,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,Z6869,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z785 8) 16),(R Z4939 u84 84),(R Z7704 u64 64),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1532 93),(R Z5423 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6102,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3585,Z7029,(R (R Z192 u72 72) u84 84)⟩,⟨Z1095,(R Z5083 u84 84),Z7846,Z1095⟩,⟨Z1815,(R (R Z5586 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6362,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,Z7238,(R u65 Z452 65)⟩,⟨Z1327,(R Z5203 u84 84),Z1327,Z1327⟩,⟨Z1967,(R (R Z5737 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2784,Z6572,Z2784,Z2784⟩⟩,⟨⟨Z563,(R (R Z4418 u63 63) u127 127),Z7516,Z563⟩,⟨(R u60 Z1417 60),Z5308,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2196 44),(R (R Z5859 u63 63) u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2991,Z6743,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,Z6897,(R u1 Z45 1)⟩,⟨Z905,Z4981,Z7727,Z905⟩,⟨(R u93 Z1591 93),Z5468,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6150,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z261 8),Z3637,Z7087,(R u8 Z261 8)⟩,⟨(R u88 Z1135 88),Z5110,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z1832 44),(R Z5617 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u60 Z2642 60),Z6396,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z492,Z4108,Z7281,Z492⟩,⟨Z1348,Z5229,Z1348,Z1348⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨Z2840,Z6620,Z2840,Z2840⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4552 u63 63) u127 127),Z7543,(R u44 Z581 44)⟩,⟨Z1440,(R Z5343 u84 84),Z1440,Z1440⟩,⟨Z2241,Z5976,Z2241,Z2241⟩,⟨(R Z3049 u124 124),Z6770,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z6957,(R u1 Z92 1)⟩,⟨Z979,(R (R Z5028 u63 63) u127 127),(R Z7758 u64 64),Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5498 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3691,Z7126,Z300⟩,⟨(R u88 Z1182 88),(R (R Z5156 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1863,(R (R Z5649 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,(R (R Z4186 u63 63) u127 127),Z7351,Z510⟩,⟨Z1377,Z5253,Z1377,Z1377⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2877,Z6682,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7583,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5369 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6014,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,Z6995,(R u65 Z130 65)⟩,⟨Z1009,Z5063,Z7804,Z1009⟩,⟨Z1760,(R Z5543 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3800,Z7161,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u29 Z1255 29),Z5179,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨Z2768,Z6524,Z2768,Z2768⟩⟩,⟨⟨Z544,(R Z4276 u84 84),Z7386,Z544⟩,⟨Z1400,(R (R Z5284 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u44 Z2152 44),(R Z5828 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2933 113),Z6718,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4904,(R Z7626 u64 64),(R Z721 u80 80)⟩,⟨Z1500,(R (R Z5391 u84 84) u103 103),Z1500,Z1500⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨Z3304,Z6836,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,(R Z6873 u64 64),(R u65 Z32 65)⟩,⟨(R u16 (R u8 Z792 8) 16),(R Z4945 u84 84),Z7709,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1536 93),Z5436,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6120,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,(R Z7036 u64 64),(R u1 Z206 1)⟩,⟨(R Z1117 u24 24),Z5088,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1820 44),(R (R Z5597 u63 63) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2603 113),Z6370,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3876,Z7243,Z472⟩,⟨Z1331,Z5208,Z1331,Z1331⟩,⟨Z1971,(R (R Z5749 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2791,Z6584,Z2791,Z2791⟩⟩,⟨⟨(R u44 Z569 44),Z4442,Z7520,(R u44 Z569 44)⟩,⟨Z1421,(R Z5317 u84 84),Z1421,Z1421⟩,⟨Z2209,(R (R Z5868 u63 63) u127 127),Z2209,Z2209⟩,⟨(R Z2995 u124 124),(R Z6747 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,Z6909,(R u65 Z65 65)⟩,⟨Z926,Z4991,(R Z7732 u64 64),Z926⟩,⟨(R u88 Z1637 88),Z5474,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2506 113),Z6156,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3644,Z7093,Z281⟩,⟨Z1146,Z5125,Z1146,Z1146⟩,⟨(R u44 Z1836 44),(R (R Z5624 u63 63) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2648 60),Z6408,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z498,Z4122,Z7309,Z498⟩,⟨Z1352,(R (R Z5234 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u8 Z2039 8),Z5774,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2852,Z6654,Z2852,Z2852⟩⟩,⟨⟨(R u44 Z585 44),Z4566,Z7553,(R u44 Z585 44)⟩,⟨(R Z1460 u84 84),(R Z5350 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5986,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6775,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,Z6969,(R u1 Z102 1)⟩,⟨(R Z985 u84 84),(R (R Z5041 u63 63) u127 127),(R Z7768 u64 64),(R Z985 u84 84)⟩,⟨Z1733,Z5504,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6214,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z320,Z3735,Z7134,Z320⟩,⟨Z1193,Z5160,Z1193,Z1193⟩,⟨(R Z1868 u108 108),(R (R Z5662 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,Z6444,Z2734,Z2734⟩⟩,⟨⟨Z519,Z4210,Z7360,Z519⟩,⟨Z1383,(R Z5260 u103 103),Z1383,Z1383⟩,⟨(R Z2082 u72 72),Z5800,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2881 88),Z6692,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4666,(R Z7587 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5375 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z6022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),Z6810,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3540,(R Z7008 u64 64),(R u8 Z153 8)⟩,⟨(R Z1014 u24 24),Z5068,Z7808,(R Z1014 u24 24)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6274,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3823,Z7167,(R u8 Z366 8)⟩,⟨(R u93 Z1292 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,(R (R Z5704 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2772,Z6536,Z2772,Z2772⟩⟩,⟨⟨Z548,(R Z4298 u84 84),(R Z7397 u64 64),Z548⟩,⟨Z1404,(R Z5290 u103 103),Z1404,Z1404⟩,⟨Z2172,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2172,Z2172⟩,⟨Z2946,Z6723,Z2946,Z2946⟩⟩,⟨⟨Z750,Z4916,Z7688,Z750⟩,⟨(R u29 Z1504 29),(R Z5399 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6068,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6842,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38486 ok38486)
