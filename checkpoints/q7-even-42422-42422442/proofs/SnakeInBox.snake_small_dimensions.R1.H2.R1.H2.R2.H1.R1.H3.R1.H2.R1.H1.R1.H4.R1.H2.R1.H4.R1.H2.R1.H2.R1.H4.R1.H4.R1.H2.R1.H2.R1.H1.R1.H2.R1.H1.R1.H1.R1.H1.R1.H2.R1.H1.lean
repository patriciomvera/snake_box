import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28153 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651824268) (lf 6420223628153316507676) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058205) (lf 7516815432) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 7969741127546529169444) (lf 15101321375) (lf 15101321375))) (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999397) (lf 7822203200455068467230) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 7674593206973476683784) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 135255500439656) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 13086851144) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 963862685005971496) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 107761669537806) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 9076770976141740277840) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 1008885487811280912) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 11677581358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1343524) (lf 53332287348821) (lf 53332287348821)) (lf 3375377))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 810733699665920028) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 117655261069388) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 134151559610406) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 819744752580083736) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468488) (lf 8265006123018195828766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7181279307) (lf 7674728314962298044424) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542568) (lf 8781587028970692018232) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114358941237384) (lf 639043) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568007182266614972436) (lf 7084333445201925619756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530437) (lf 82473304375316) (lf 119311307530437) (lf 119311307530437)) (lf 2023543)) (node (node (lf 118209782210711) (lf 6715371531134182948888) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 98963563282484) (lf 3825639465) (lf 3825639465)) (node (lf 53332287234073) (lf 1605700) (lf 53332287234073) (lf 53332287234073)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 10469572636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 14362214486) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 127555697705016) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856059428) (lf 963857189192777758) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644900102929465358) (lf 8781623031379431981064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662957) (lf 8560226106682844512324) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801187861) (lf 684626313432203280) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 864785691555921964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 7305793440084505690132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986683961)) (node (node (lf 48932092846101) (lf 819738699897421848) (lf 48932092846101) (lf 48932092846101)) (node (lf 7084382990303170461848) (lf 105565330604086) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778323) (lf 108864805060676) (lf 778323) (lf 778323)) (lf 3375405))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 1008892085954936860) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 90169080578056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 129755660517446) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 107214061568046) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049810471) (lf 7084360464600666636328) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 7969885229540465754124) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040902830) (lf 8781587036667273412678) (lf 16040902830) (lf 16040902830))) (node (node (lf 117110136348821) (lf 7084360451406527102992) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 7822230230848925761582) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 127553416003606) (lf 122610110881991) (lf 122610110881991)) (lf 1835200)) (node (node (lf 828746454143238280) (lf 83570400542744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 12885491776) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 129756331606096) (lf 6241820701) (lf 6241820701)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470870) (lf 756690506821730332) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548445) (lf 639048) (lf 1548445) (lf 1548445)) (node (lf 53332555800657) (lf 127554355527716) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 95668115193886) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 114358336749576) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 7305793459875714990136) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 1597512) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 11274911784) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 134149948997646) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 9003074071839315427408) (lf 7852679253) (lf 7852679253))) (node (node (lf 118207768879251) (lf 1008885488885170192) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 123156980039726) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 127554355527716) (lf 6510288983) (lf 6510288983)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 98966515908636) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 917580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 7674737338654227218470) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 13087473688) (lf 42332338626571) (lf 42332338626571)) (node (lf 7181033515) (lf 86866653675550) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 9002893888271801679880) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 9002983986652628320312) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 783720900679024684) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 107762072190996) (lf 117112149942421) (lf 117112149942421)) (lf 135805995245751)) (node (node (lf 7896026205551489900690) (lf 92369177608216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 12080218164) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 1900648) (lf 123709622509781) (lf 123709622509781)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 85769423781916) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 6124958618387998687240) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 135252279214136) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 878297596123529256) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 10604118046) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 9076870015751124008968) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 9076734940747651481668) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 6641530507245635469328) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 11543314476) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 7674737328758622568468) (lf 1761367) (lf 1761367)) (lf 7047159865)) (node (node (lf 10330573028832560988168) (lf 864774696573861912) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495894168) (lf 12214435894) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 129755526299716) (lf 1827037) (lf 1827037)) (lf 3506477))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 6420223629252828135454) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 126457193447558) (lf 107761266884616) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986815079) (lf 118761215164496) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365067) (lf 13087653934) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567594852366) (lf 98967321215016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 7969669057857863204878) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 8707836089169320017990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 100065222246416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 91269531746326) (lf 135804250415255) (lf 135804250415255)) (lf 3219847)) (node (node (lf 972878684850651272) (lf 963853890657894424) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 105560633081920) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 127557845188696) (lf 15101304989) (lf 15101304989)) (lf 3473723)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 104464276177038) (lf 94568469331996) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592287) (lf 15033172040) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 8560181053094384680996) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 756688309476966532) (lf 79170072240144) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168319113) (lf 810734801861902366) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 130851011411976) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161895) (lf 9076680890955053170744) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250851336) (lf 13087146060) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8929043885775664726162) (lf 11274928168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 7674737325460087685134) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 9003056061838852423768) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 6420169582758764707864) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 819754093462863924) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 101166210285606) (lf 5973401625) (lf 5973401625)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 864776895462899740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 123152819290190) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 8707800042780114944038) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 107212853313564) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 10603823134) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 8707754990291166740488) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 9076897063737167347768) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 15033172035) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 7822230229749414133804) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 127553281785876) (lf 134704738771141) (lf 134704738771141)) (lf 135805928128694)) (node (node (lf 1253401) (lf 7895990173451506008088) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 116560312827956) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687700) (lf 2015350) (lf 123159866687700) (lf 123159866687700)) (lf 3227941))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 1008892084881047580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 7231790284410349322248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907479523466) (lf 783720904101576748) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 846771849111306380) (lf 774711502401011752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434569) (lf 108861046964236) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929839) (lf 9002983993249698086980) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321931657349) (lf 8264852992934283558928) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 11543363628) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 8560262109091584475156) (lf 65426781003847) (lf 65426781003847)) (lf 1693418338057388088)) (node (node (lf 119307280507029) (lf 963853888912949272) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 12214452278) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 118760544075846) (lf 1827019) (lf 1827019)) (lf 3375413))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 756691606333358110) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 127552476479496) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 134154378182736) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 12080144436) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 8264961092519480180776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1835217) (lf 114358739402766) (lf 1835217) (lf 1835217)) (node (lf 1657386792662138960) (lf 8707908146763358076998) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 79169938063376) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 8265006131814288850990) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 118757322850326) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 1279072875734867988) (lf 10201464856) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 135254426697816) (lf 1826911) (lf 1826911)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 999903581552427150) (lf 7822203199355556839452) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575607) (lf 7516831820) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 108862791794726) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 10939924496) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 100066161770526) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877768) (lf 7305739390291907379208) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 9076689898154307928120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 10939662414) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 117659019165736) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8560226076996030562318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 9076870068527682142312) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532435) (lf 7822131139562495524888) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 864790089333997620) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 127554489745446) (lf 5973385289) (lf 5973385289)) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 864776897878818844) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 9076770953051996094502) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 10603839518) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 8781587002582412951560) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 8707755023276515573828) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 1597552) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 819749695416352812) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7305739396888977145876) (lf 121510330671253) (lf 121510330671253)) (lf 7986913369)) (node (node (lf 48929945346057) (lf 7084360455804573614104) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703145) (lf 12080513076) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866671256) (lf 118759604551736) (lf 123159866671256) (lf 123159866671256)) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3359083) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 954848890426392604) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 82472499068936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 135253084520516) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 11544059948) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709974640019669132) (lf 8264925063722461151272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434513) (lf 101164465455116) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503516619794991923246) (lf 9076843027138708570180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108257235077) (lf 92368640737296) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 963864885774172204) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 101165136543766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1941725)) (node (node (lf 101715094446217) (lf 83570400526360) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414164371881738282) (lf 123157516910646) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321749) (lf 134153707094086) (lf 6510321749) (lf 6510321749)) (lf 3522869))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 774706004842872862) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 7969732104954111623176) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 130856380121176) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 13087719478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071952929991475342) (lf 7822284270745919422504) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034097808) (lf 6125057700878335901710) (lf 15034097808) (lf 15034097808)) (node (lf 7986896947) (lf 9076870049835984470086) (lf 7986896947) (lf 7986896947))) (node (node (lf 47832447000599) (lf 1008885487811264528) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 11677532206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 7969822184643240591382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 103364630315148) (lf 7822131141761518780444) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 130857722298476) (lf 6376054863) (lf 6376054863)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 7084306414808068325404) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 622664) (lf 1548469) (lf 1548469)) (node (lf 14967038111) (lf 101166076067876) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 7895990176750040891422) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 7969741112153366380552) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 130857722298476) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 5235081283) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1008898681950765096) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 108861181181966) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 8781695128555888640080) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 9664315408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 101166076067876) (lf 5973401685) (lf 5973401685)) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 810733699934355484) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 14362001484) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 135251071254566) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624500363) (lf 963877532842246168) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962452104) (lf 864777997390446622) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128656485138570) (lf 7969876220142187741192) (lf 128656485138570) (lf 128656485138570)) (node (lf 128108541542568) (lf 9002947957855609290808) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114358941221000) (lf 1597518) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025198314593222676) (lf 783720898263105580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 91269397528596) (lf 134704738771155) (lf 134704738771155)) (lf 7986896951)) (node (node (lf 118209782145159) (lf 7084306412609045069848) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 12080185396) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 1622086) (lf 6510288921) (lf 6510288921)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 85767142080540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 15033303136) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 129754720993336) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720901) (lf 10603749406) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532857727317475340) (lf 117658348077086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644900102929432590) (lf 9076770936559321677832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 8707800059272789360708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 7822104113566684741648) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 7896071249239915102252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 7674728321559367811092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852597337)) (node (node (lf 48932092846089) (lf 819738700300075032) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992488) (lf 12214403126) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778315) (lf 114362363281476) (lf 778315) (lf 778315)) (lf 3391789))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 91268592222216) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 130855172161606) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 11677319203) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 810740296735686696) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 7969930265536739541004) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 9002947965552190685254) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 810727102596153360) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8264952088618760306734) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 130851950936086) (lf 122610110881943) (lf 122610110881943)) (lf 3162371)) (node (node (lf 972861642219094152) (lf 10201186328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 105558351380544) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 130855843250256) (lf 6241755165) (lf 6241755165)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 1288081174635470862) (lf 92369446043676) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564735) (lf 14227767368) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 134151425392676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 6198790635083801870468) (lf 878288798419763216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 810734799177547806) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 118756383326216) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 7674728341350577111096) (lf 15503777959) (lf 15503777959))) (node (node (lf 1224988445433233416) (lf 5235114051) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308936883) (lf 954855485617061928) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 7674674275065304383502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679221) (lf 9076870055333542608976) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301511) (lf 123154966773776) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 11677859886) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 130852890460196) (lf 53332287348761) (lf 53332287348761)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 116555749425230) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 8560181054193896308774) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 734173611149213724) (lf 24740957888523) (lf 24740957888523)) (node (lf 90068884478223274941366282) (lf 10603790366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 7674737322161552801800) (lf 59928551661581) (lf 59928551661581)) (node (lf 13355938164705535279146) (lf 9076770962947600744504) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 95669054717996) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319253) (lf 108861583835156) (lf 134704470319253) (lf 134704470319253)) (lf 135805189939383)) (node (node (lf 7896026202252887867526) (lf 7895981166252251250712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 963869282075787316) (lf 3825541145) (lf 3825541145)) (node (lf 119311441764505) (lf 1933420) (lf 119311441764505) (lf 119311441764505)) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 10469605404) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 78074452492296) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 108864805060676) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 819747502097350696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 6420241649148895789096) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434573) (lf 1146892) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307833233580) (lf 8560262135479863541828) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 7822122127965194256400) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 954857684640301100) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 7969885233938512265236) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862825560)) (node (node (lf 10330573028832560971784) (lf 105563317338136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845361676440) (lf 954863182198456374) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810643) (lf 130855037943876) (lf 1810643) (lf 1810643)) (lf 3522861))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 756691604051656734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 108860778528776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 127557308317776) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 819754099167117364) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328850567594819598) (lf 7084369471799921393704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843385361) (lf 1163278) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 8781623065464292442182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230218758660702340) (lf 864770298124697616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 8264961095818015064110) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 7305658333195195957270) (lf 135804116164807) (lf 135804116164807)) (lf 3293443)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 12885524544) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 129756868477016) (lf 1810645) (lf 1810645)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 122056462221454) (lf 6715398554930970476572) (lf 122056462221454) (lf 122056462221454)) (node (lf 4228309039) (lf 917576) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 8560262117887677497380) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 756688309946753158) (lf 107212048023568) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128105521160357) (lf 98966650126366) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 134149546344456) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161893) (lf 7674737348549831868472) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250834952) (lf 1335372) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 7969885230639977381902) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 9076843038133824847960) (lf 16443662549) (lf 16443662549))) (node (node (lf 118207768879239) (lf 702645109988229144) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772715033) (lf 7896026217641687826484) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287332425) (lf 108862791794726) (lf 53332287332425) (lf 53332287332425)) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3211609) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 864776895597117468) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223011896) (lf 15033172046) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 9002947947960004640806) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 89620667285532) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 954849988058923038) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 9002902895471056437256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 7674737355146901635140) (lf 16040943819) (lf 16040943819))) (node (node (lf 945853788350218387) (lf 15033983072) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973625493) (lf 7896017206044386557996) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 134150351650836) (lf 119311307415701) (lf 119311307415701)) (lf 1112522164304265398)) (node (node (lf 13745439023113) (lf 8264925054926368129048) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719529) (lf 8265105214304626065460) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905638552) (lf 107764488110136) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 85769423798300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125358554259650) (lf 7305577260705321746440) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 810742501865848876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674276) (lf 94569274638376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 114358605185036) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856897103) (lf 8707908145663846449220) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516339658901) (lf 86871082516496) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 7896161321232462676012) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 8781623037976501747732) (lf 65426781003799) (lf 65426781003799)) (lf 1693417238545760312)) (node (node (lf 101715094462601) (lf 10201137176) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 116560447045686) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 127556637229126) (lf 1728715) (lf 1728715)) (lf 3391797))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 92369580261406) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 130851011411976) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 135253889826896) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 13087703092) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 100066832859176) (lf 131404458745999) (lf 131404458745999)) (node (lf 15034097808) (lf 118756785979406) (lf 15034097808) (lf 15034097808)) (node (lf 1657386792527921232) (lf 8781695123058330501190) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 17044108140551) (lf 954842291477479440) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802505322647) (lf 864786793483468846) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 135249997512726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 1279072875734867980) (lf 6420178592157042720796) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094074909) (lf 954868681635692608) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 129757942218856) (lf 6510338135) (lf 6510338135)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7895990175650529263644) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 639052) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 114360350015526) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 864777994706092062) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485861384) (lf 7674674271766769500168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 7969930289725995352120) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697043081) (lf 7516831811) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 1008898683024703528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 8707800029585975410702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 9076897090125446414440) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145171) (lf 8264852997332330070040) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 864790089602433076) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 130853024677926) (lf 48933972287513) (lf 48933972287513)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 14227996756) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9076870032243798425638) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 13087506460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 7896161313535881281566) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 9002947931467330224136) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722712141) (lf 9002902928456405270596) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 29139004497941) (lf 5756068777307456864272) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7896026213243641315372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 7674674278363839266836) (lf 134704470204565) (lf 134704470204565)) (lf 7986913337)) (node (node (lf 48932092846103) (lf 7896017195049270280216) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 864791188845625398) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 127555697705016) (lf 778333) (lf 778333)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 6124994647185017716744) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 114362497499206) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 11543273516) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062952877763625100) (lf 783718701655769128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 108861046964236) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040935654) (lf 9076870048736472842308) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136316053) (lf 94567664025616) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 117659287601196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 108861718052886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1941693)) (node (node (lf 119307280490633) (lf 10201169944) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 12214730806) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 135253218738246) (lf 6510321741) (lf 6510321741)) (lf 3359031))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 94568603549726) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 8560027915313891016712) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 135254426697816) (lf 16577798375) (lf 16577798375))) (node (node (lf 783705509597364358) (lf 963875879145439267) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071961176664260750) (lf 7896071247040891846696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034097808) (lf 8560027918612425900046) (lf 15034097808) (lf 15034097808)) (node (lf 13651122103080490516530) (lf 8560262142076933308496) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 47830836371475) (lf 79172354015248) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 954858784151928878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 9076626829067826954262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 120956816359564) (lf 8264852999531353325596) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 134156391448686) (lf 6376054815) (lf 6376054815)) (lf 3547567))))) (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 1288063580368977934) (lf 7822176177757792567324) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12684992669) (lf 116553870327880) (lf 12684992669) (lf 12684992669)) (node (lf 123160269340830) (lf 108862657576996) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999369) (lf 8264925058224903012382) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 107761266884616) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 134156391448686) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 13087146056) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717969971) (lf 11274879016) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 118756785979406) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 9003056057440805912656) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301523) (lf 116557896908816) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 963865985285799982) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 108862657576996) (lf 48934106603545) (lf 48934106603545)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 7896017197248293535772) (lf 1368227) (lf 1368227)) (node (lf 864796144030826654) (lf 123152819290188) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 7674674288259443916838) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 909820592747806859) (lf 10200834072) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1400875) (lf 105563719991326) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 8560172030501967134728) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638249640) (lf 9076734934150581715000) (lf 15638249640) (lf 15638249640))) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 783720898397323308) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 1212436) (lf 119311307530389) (lf 119311307530389)) (lf 7986798679)) (node (node (lf 6715326495144419672198) (lf 7895963151853741735960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 954862082686812212) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 1704016) (lf 5973286937) (lf 5973286937)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 954848888547278876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 76974940848136) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 130854232637496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 13087522846) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 1008893185466564638) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712209) (lf 8707908112678497615880) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 8781587035567761784900) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657363) (lf 7895891089861657165840) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 864785693971841068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 7969876226739257507860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852597305)) (node (node (lf 10330428896601853558792) (lf 8264961083723387158552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495992472) (lf 100060793241654) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 118760409858116) (lf 680011) (lf 680011)) (lf 3440941))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 127005338427527) (lf 10469900316) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121538) (lf 1114120) (lf 126458200121538) (lf 126458200121538)) (node (lf 15369543845) (lf 134153707094086) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 11678277678) (lf 43432789794823) (lf 43432789794823)) (node (lf 11142328850567594852390) (lf 810740297138339880) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843418129) (lf 81373390077966) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 9076734941847163109446) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6641530511650192507012) (lf 7822230214356251344912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 98967723868206) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 134150485868566) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 972878684850667668) (lf 7896161310237346398232) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 954868679756578880) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 134154378182736) (lf 15101305045) (lf 15101305045)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777367054) (lf 6715389547731715719196) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 14362001480) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 7305793448880598712356) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 684626317392527492) (lf 878297594512916496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160359) (lf 810734799580200990) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 127552476479496) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7969876246530466807864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389073414974177288) (lf 13086867532) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 1008898681950814248) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 9076626824669780443150) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 8707908156658962727000) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985504407) (lf 9664593936) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558569) (lf 7084369478396991160372) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 134151425392676) (lf 5973401673) (lf 5973401673)) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 7896026204447548293148) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 14227767374) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9076689888258703278118) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 774708756574732316) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 1008893184392658974) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 7969885227341442498568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9003056044246666379320) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 810742495758942252) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007239381) (lf 114359142055956) (lf 134705007239381) (lf 134705007239381)) (lf 135805928259798)) (node (node (lf 7896026205551489900678) (lf 94568200896536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 1008905279020580916) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1949806) (lf 123709622509721) (lf 123709622509721)) (lf 3178789))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (node (lf 56628540203047) (lf 954848888547295260) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 8559928836122088685576) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605))) (node (node (lf 702640716170477700) (lf 11275624488) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130304812884133) (lf 7084324435803647606824) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 101164465455116) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 8707836088069808390212) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 85771570872336) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 11543347244) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 8560181044298291658772) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862825528)) (node (node (lf 84122774184073) (lf 83568118792216) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 963870381587415094) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 134153572876356) (lf 1810635) (lf 1810635)) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 7822176178857304195102) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 114358336749576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 129756331606096) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365063) (lf 12080021539) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 819747496393097256) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 101164599672846) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171752) (lf 9002983994349209714758) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7822230220957683957892) (lf 7822284257551779889168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 100067235512366) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 101165136543766) (lf 118211661586583) (lf 118211661586583)) (lf 3326211)) (node (node (lf 1279055281468375052) (lf 1008889886931681304) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575917) (lf 1008911876090347584) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 130856380121176) (lf 14832803997) (lf 14832803997)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 1204363) (lf 1204363)) (node (lf 122058542669974) (lf 7084333436405832597532) (lf 122058542669974) (lf 122058542669974)) (node (lf 4228309023) (lf 116553870327884) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401323098192) (lf 101166210285606) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 756688309946753156) (lf 79172353941520) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128104447385737) (lf 8264961087021922041886) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 135249057988616) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 7969885253729721565240) (lf 7584161865) (lf 7584161865))) (node (node (lf 79724190736521) (lf 622659) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 8265105207707556298792) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 8560181040999756775438) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 9076870059731589120088) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655849) (lf 8264961099116549947444) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 114360350015526) (lf 6510288981) (lf 6510288981)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552453) (lf 7896071240443822080028) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575609) (lf 917582) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 9076734924254977064998) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888517) (lf 89620667564060) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 1008893184392675358) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 7969930263337716285448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 7969885260326791331908) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 1335408) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 101165002326036) (lf 134704738771093) (lf 134704738771093)) (lf 135805122822326)) (node (node (lf 31337759301653) (lf 95667712540696) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 117659824472116) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311374647448) (lf 108863999754296) (lf 119311374647448) (lf 119311374647448)) (lf 3162407))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 10469621788) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561454579844) (lf 7674512142180183867400) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906709733) (lf 130855037943876) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907479523460) (lf 107213927022636) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062944631225090188) (lf 783718699374067752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 118756651761676) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897071) (lf 8781695121958818873412) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525703317) (lf 6420223621556246741008) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 116559775957036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 9076870022348193775636) (lf 65426780905495) (lf 65426780905495)) (lf 2007277)) (node (node (lf 119307280507017) (lf 83568118824984) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 8265105215404137693238) (lf 516139) (lf 516139)) (node (lf 122060556353738) (lf 129755660517446) (lf 122060556353738) (lf 122060556353738)) (lf 3424565))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 6420241643651337650206) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 134149546344456) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 127557845188696) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 864791188308672547) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780147877691534) (lf 864783492264230952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712272) (lf 127552879132686) (lf 1712272) (lf 1712272)) (node (lf 1990771) (lf 9003056051943247773766) (lf 1990771) (lf 1990771))) (node (node (lf 30238650343447) (lf 79172353982480) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 7305739397988488773654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 10478164998020038557708) (lf 6641539521041959993372) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 130857453863016) (lf 6510338127) (lf 6510338127)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3490127) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 783712104586002460) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 14227767372) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 118758396592166) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 1044928033423917192) (lf 864777994974527518) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 7969822176946659196936) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 8560226100085774745656) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79724123619464) (lf 13087146062) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 123156577386536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 8781587005880947834894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 134705544077493)) (node (node (lf 100615985488007) (lf 86871619387416) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 105565196386356) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 134151559610406) (lf 5973385241) (lf 5973385241)) (lf 3473693))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 85767007830044) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 1008923971792142422) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 114361557975096) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 878297595452440606) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 954849989938020382) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 8560262102494514708488) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712109) (lf 9076689904751377694788) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 46731190542357) (lf 6641512492847125954576) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 819749697698054188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 7969822183543728963604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986815065)) (node (node (lf 31337759285257) (lf 98966247473176) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 864791189114060854) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 134152767569976) (lf 761939) (lf 761939)) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 963856089681149980) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834058006599) (lf 7305586267904576503816) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 118760544075846) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 107214061289518) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 118756651761676) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344877742) (lf 7969930297422576746566) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 8264925050528321617936) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 114359276273686) (lf 119311441748167) (lf 119311441748167)) (lf 134156258083004)) (node (node (lf 119309428007061) (lf 963853888912998424) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 954868679756546112) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 118761215164496) (lf 6510321693) (lf 6510321693)) (lf 3408183))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 7084333437505344225310) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 91268592222216) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908618) (lf 12886237248) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176664227982) (lf 864783494948585512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8560036925811680657422) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 8781623070961850581072) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 9664299024) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076626847213796245654) (lf 11677564974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7969930271034297679894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 120958896808084) (lf 711654510547943452) (lf 120958896808084) (lf 120958896808084)) (node (lf 1581245) (lf 12885819456) (lf 1581245) (lf 1581245)) (node (lf 6375989279) (lf 135256305746036) (lf 6375989279) (lf 6375989279)) (lf 3195205))))) (node (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 1288081172555022350) (lf 8264898035527627112476) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1548461) (lf 7516831816) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 118758262374436) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920940896786378440712) (lf 783713204097630238) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120437257) (lf 108860778528776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 135255903092846) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 589891) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 1008898681950797864) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 127552879132686) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 9076843033735778336848) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 117657408552976) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 117659421818926) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 114360215797796) (lf 53332287348809) (lf 53332287348809)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 810733702350274588) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 15033172044) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 7674728331454972461094) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 86866519457822) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 8707745983091911983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638233256) (lf 8560262128882793775160) (lf 15638233256) (lf 15638233256))) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7895990184446622285868) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 101165002326036) (lf 134704470319301) (lf 134704470319301)) (lf 7986667575)) (node (node (lf 7895918115861830975622) (lf 8264898033328603856920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 98963563315252) (lf 4362543145) (lf 4362543145)) (node (lf 103971162662587912732344344) (lf 1769560) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3473695))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 963856087936237596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 6051171642093026263048) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 134152767569976) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 783718697226534947) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 123155906297886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535523156041) (lf 8781695088973470040072) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726061) (lf 9002947964452679057476) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 8560172037099036901396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852466233)) (node (node (lf 10330573028832560988180) (lf 100065759117336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 833265998702641304) (lf 963870381587398710) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1558297154291384394) (lf 127556503011396) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3457325))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 6346436652957855711262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 101164197019656) (lf 117661100425350) (lf 117661100425350)) (node (lf 1892455) (lf 135253218738246) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 11677491246) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328842320922066958) (lf 810740299420041256) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192777) (lf 7674521152677973508110) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8560262136579375169606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822122132367603810436) (lf 98965710602256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 819750794927980590) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 135249997512726) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 972878684850667656) (lf 116558433779736) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 104466222563498) (lf 1008911876090331200) (lf 104466222563498) (lf 104466222563498)) (node (lf 1843421) (lf 135253889826896) (lf 1843421) (lf 1843421)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 774704902915325980) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 123152819290184) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 8560172045895129923620) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 756683911430455428) (lf 79169938022416) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402121) (lf 8264952079822667284510) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 129751499767816) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 8560172056890246201400) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851340) (lf 7516815427) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16308953267) (lf 92366493564968) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7674728318260832927758) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 8781695132953935151192) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 5829873772398985314328) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 819754093060210740) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 1359910) (lf 48934106505241) (lf 48934106505241)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 100066027552796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 14362001486) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 7969930279830390702118) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 783715955829489692) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 86868935409694) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 8560181037701221892104) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 9076843020541638803512) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 15033720928) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 810742496027377708) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 118757188632596) (lf 121510599237781) (lf 121510599237781)) (lf 135805928259766)) (node (node (lf 7896026205551422750854) (lf 783709903281045528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 12080234548) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493337) (lf 1998964) (lf 123709622493337) (lf 123709622493337)) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 963856087936253980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 81372987424776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 118760409858116) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 13087604776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 7895981175048344272936) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 107761535320076) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 8781623064364780814404) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117110136283283) (lf 7822131135164449013776) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 94565516820524) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 8560226080294565445652) (lf 65426915254295) (lf 65426915254295)) (lf 1693418338862694456)) (node (node (lf 101715094462613) (lf 954846689523990552) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 1008906378532208694) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 114362497499206) (lf 1827027) (lf 1827027)) (lf 3506479))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8264898036627138740254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 118756383326216) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 130855843250256) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 12080930868) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 7896026211044618059816) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461298454544) (lf 107761669537806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662171728) (lf 9076770970644182138950) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7822230220957885309060) (lf 105562780467216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 864786791067549742) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 114359276273686) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 1279072873654419468) (lf 123155503644696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575901) (lf 105560633098304) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 134154915053656) (lf 1810589) (lf 1810589)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 122058542669966) (lf 783712102170083356) (lf 122058542669966) (lf 122058542669966)) (node (lf 4228243487) (lf 123151745400908) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 107763280150566) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1006739467) (lf 107212048302096) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 819742001116659742) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 7231952413996934955016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584161833) (lf 8560181064089500958776) (lf 7584161833) (lf 7584161833))) (node (node (lf 114908697059469) (lf 1597516) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 963862686750916648) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 7969930266636251168782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 9076897081329353392216) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985488019) (lf 6641539518842936737816) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 100067638165556) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 118758396592166) (lf 53332287332377) (lf 53332287332377)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 8265006121918684200988) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 117661971955796) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 8560262118987189125158) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932933) (lf 10940022812) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 86868935426078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 8560226073697495678984) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986469458493610) (lf 8560181070686570725444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 29139004465171) (lf 917571) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025301) (lf 7084369473998944649260) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 7231952420594004721684) (lf 134705007206597) (lf 134705007206597)) (lf 7986913385)) (node (node (lf 48929945346069) (lf 6715425574329711493144) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107875993) (lf 123157382692916) (lf 101717107875993) (lf 101717107875993)) (node (lf 123159866687640) (lf 114361557975096) (lf 123159866687640) (lf 123159866687640)) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 7896161312436369653788) (lf 96218610196615) (lf 96218610196615)) (node (lf 125357547602052) (lf 8559955857719852957704) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 11543085091) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674252) (lf 7895990182247599030312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 129751768203276) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856700463) (lf 9003056050843736145988) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190661) (lf 7822176171160722800656) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1228822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007229)) (node (node (lf 119309428007063) (lf 963853888912982040) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 117659958689846) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 130855172161606) (lf 1810525) (lf 1810525)) (lf 3506485))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 774706002561171486) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 90169080578056) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 129756868477016) (lf 6912794663) (lf 6912794663))) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176664260774) (lf 864783492532666408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097808) (lf 130851414065166) (lf 15034097808) (lf 15034097808)) (node (lf 7986913395) (lf 9076843028238220197958) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 9664266256) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 963865983540854830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 7674674279463350894614) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3383707)) (node (node (lf 103914386137229) (lf 711654508132024348) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 963875880890449984) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 134155988795496) (lf 6510338079) (lf 6510338079)) (lf 3506497)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 95667980976156) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 1008923970718318668) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 127554489745446) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 11476787339) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 7822284265248361283614) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 7305793433487435923464) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 8707800052675719594040) (lf 15638249700) (lf 15638249700))) (node (node (lf 114358941237388) (lf 1335374) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025198314593337364) (lf 11275206696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 8560262105793049591822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1103514964915290292)) (node (node (lf 118208171532423) (lf 6641584554839210524696) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 954862082686779444) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 1507384) (lf 6510288969) (lf 6510288969)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 85769423749148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 118759604551736) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 107212987547678) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 116558836432926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100948774286038799349235726) (lf 8707836055084459556872) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722662989) (lf 7969930296323065118788) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46732801155093) (lf 6715299469142098378768) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 100067101294636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 8560117993903508357140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986815033)) (node (node (lf 48929945329673) (lf 7084369463003828371480) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288604825) (lf 864791189248278582) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 135252279214136) (lf 761931) (lf 761931)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 117658213859356) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217785703672605851654) (lf 7969669054559328321544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 127556637229126) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 954858789453594670) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841409253391) (lf 6715425583125804515368) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 127552744914956) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040935598) (lf 8560226107782356140102) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108525670533) (lf 95667175669776) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 11543642156) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 118757322850326) (lf 119311441748119) (lf 119311441748119)) (lf 1843393)) (node (node (lf 119309428007049) (lf 1008889885857792024) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 963875879145504832) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 127557308317776) (lf 6241820749) (lf 6241820749)) (lf 3424567))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833158153) (lf 783713201681711134) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 7305658325498614562824) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 130857453863016) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908614) (lf 12885450816) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959233624260750) (lf 105564391079976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 101164599672846) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 9002983999846767853648) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 954842291477528592) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651826838) (lf 1008901980485697582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 9076870023447705403414) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 120958896808076) (lf 86871887822876) (lf 120958896808076) (lf 120958896808076)) (node (lf 12685058221) (lf 5235114056) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 91270471270436) (lf 15101321431) (lf 15101321431)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p28153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c23048858cfa1a7a428c88510a2189a136c22504d9417610e8049201f19d4807505b8d5a1b2a82cc439004a113a7e7c1cf1f9d415e33f869ea0ab1e643d14ff3856a0f9a3fecff30ff907de0fb816c9fb31bf43964fa1843a19dc12846738cfe3f62230c43b0ce6152c23048039f42200a327c003001e14d419b816a8ac7158c2af85d48af710e4327850f089d15e62bc85cf0af53eae0358faaa0a714042bb50518a22113a427c6610a623fea1bfc441109d0df61be83e106fd413e00380030349413600181a688cb110c232504b852e024a1a2c06508d10d061a283dd068141262f290478bfe18927cfc06b1f3d360e0c786030aed31860aa85ed0a81070e2b28464837b196434f41ad835a349c0df8db8835b06f40e18d2e835306b400781a884ff31846c18d8904fe36ea6c1c283050a360a630cc7118ce0a046305045844600e411f5043882217dc7f15041873e0e1c1cc89bea07f0eac1d389b8a07b40f46978db9036a357a81ed03d1a4e06ec690503d838206dc6ac503b824e05923e3c8690f8d1f2e3fd87caa0730a9c17450378cca091a81ac5290ba940ce1ed83678c02085a1b0c36706c20f9a137c421084609ba818c41f06ed40be09381a6a05b18a431586dca057136407086d71a3940a626c84ed09ca305a42bc7ed10ad409e8138f051df61d1c74e422f843600a415e822ea04f409c77f87451d35409e3a487431d454096093816aa047058419f5021813203da39ac099019d1cc639886350e6939b67368e6f0dc639aa7b1cf630ba9405e0a69016a03f089480ec68904dd406e20d8fa48fbf21f43ef50198e4e271a80bc5ed03f940563008624a02702640664ffd813203e27eecffd1cd53a067ee8e80a023089c157801ea01f0d2c128500d883610da805c0110c893c5e33b845f8876117a758ceb10e8a1d0c7554eb19d621d2478b48738d061b6a42fc85f10e5402618383e6a00f1cec39c8ea6a00b08943428644a00714847fd47af80f21ebc7f9c8850ef520867f98820900301e440088830ef14006007801501f13ffe15682f4904f21f44134ffd9ce21cdc7394ffb888200d422c4ff98cf21a827fbc40f08553fd6421860e90f70fbc216476f8ede21ea7f9c88310013fc66c08da904ee363a7f7c21b045d3fb602d808c9fd719e434f47b1844a1a14322801304d91dfe3bf87b081ab1bfc2ea409f855a027c07b40d181a2001406a4f4588423d127f1cfe30c1d3fa620a817504113f9e20b80e704153f963088fe3885e12d6424884b0fed12c625885bf09693f862ab816f905a1e920b4c169000e05ba04ac2230066198c19a82910489024e04a800301251da601f84548ecf00043b487669fbf1acc251479390fa1e4a740ce751c821d047404fdd9fba38fc39f8e7a9fbb1d2439e8e489fb719642294fd9844a0da4146826c9f83110c7e045378a4e14dc2ea430f861e0f9a235c4430cfa11aa7ebc30706f13f5601f816a9fa73f4c74d8e9d0e7a3a927e9cfd31df61d047834fd38e921cfc7804fd1802a069a7e7c1270355119e22184669f9b19742294fcb855a0b427e4c6650082115a3ffc83f0ffd3f1e44287ae9f8b0e144cf44678ace119a7e1c67d1f753f062b3846a9f7f04a41f34fbd8886119a7ddc44308d13ece341868b05ed3eae2218fb28eeb1eac308877510991e867d587a09f731dc43d34fb78cbe1b2a7dac6ad0db53ece34584689f6308941374faf824e0692794c5e91e513eb620284329f5722244204fa982be053400f4fa78292056400f4fa5855a0bea219c5ed086511b6221846c9f47110c345846c90eb0894345826e8eff21d43bf48179112205a3ecc7750fb13e8644287fc9f3f1a2c136482b911220aa40dc79910851dc63b8881a9f3b210c3e1c8870f8520be425882e905b1dbc4164f9b87f607fa7ccc3f91ee920ce3fe888510653e5e3ea887d0f353e562f7840903fd3e4e34b822d1c113e4615682f69f1f19ec34f4f8d8c521cba353c6a70e861d146dc46a79b761d1c6f446a58d4a18a43534f8b9b7a37bc3a48df69f1318d431d86da9f0f18a431586da9f0b1a043974f838cf21a927c0c07118c9219e3b888669eff0fe421b4f7d877e10da7bdc3bb1e5d3de61c083e505fd3dde113822907cd3dd615682d69ee70f7c17b4f718d2e1bc27b7c7390e6e37a27b6c059011e001407c4f6b881a3d2a7b4c7710f0a043a7b3c7f10f33221c3cc47878fee043c3b9c7730f0d3d9611983ff05a13d8e09782149ec31fc43e9c8870fa53d7e22284470ba93d761c58f5b86060c7a7acc58309fa146a7abc4fd0aad3d561928f509ea70c1c7a8c2ad07fe0f9a7a7c40102a607f23bbc7771056155a7a6c1ff03f610040b54f4b86060d5a7a4c3b703cd3d1e0ad81e89e8b063410a4f438cae1a7a427c66108b11ed63d686e191061ed207fc0e701fd1b7e36f86330dc103fe36b8cf681fb03f400680fe8ff31dd43fc47658eca213c31347cd91121f327a0c127003d3cfe28085409e7b104479dc42f1e73082c79bc7ef1e6b22243d047a990961ea2799c5bf09813cc61dc8f2f87ee10da796c3ff05a53cae1ea82c49e5310140ff4f27815e07cc0878799110e1e0a792c4d51e4717d4308443382aa07f2218c433079a10c2790c5dd07de07c278fc5f70822082230ac6d70de1184e30a85bb0c253c761c7840d0861) (ReplayFast.packedGroup 6 0x12ca1ebc2c507ae0c7a8b1c7d9110145861309030a13f106484f515f876610da8aec60b10ff207443f515b84660c2419d5155818a45528acc3990855455e119833aa2ab02fc00f515384660a628a8c307067d453e3ed914d8e4e1fea414c7d91051452e0b8837ca293127c25651478d2e1d428a2c5e91e5207f401b80c1028a007a8a1c7df0f4945063308456a27f17a40fe5133880a44ca89ec505026544ee13a8e1ea273098407782f4a26f1e7c41451358ff22202899c5e921d944c6168912f8cbe0912896c6970de544ae1df808103cd44a61199125224f1d54169512584660cf2891c5010ae944860638f94a23f127c260511d82b60cfa88dc063003d44667dc84c0a22f18047a250ff884643fa88ac5890c25444e3438464a22304ec0f846b58c661a7a051c2d701461ad4251510f82c207f2886c45d1df13bbe2c68eeea217106c17d45238a461752884c17906ad441e2e7853ca20b43e4257510387e2177c05c9101828207d287fc0f106cd43f607882faa1f719fc13450f990221e7287bc3a3177143d6044811ca1e71a1c23450f18cc60902877c4a30ba943b606381fe8f231e643c850eb98261a6c58f50e98a8214f4873c03f10f9437601e90dc9e5f10641d68f2ea1cb00f411f4d6b84aa0bd263fc65b04812b6e0738ada98bb17a40ff4c5b80d23ef202ac7850f4d011e0238c5d00ae015462d4c5d808e31fc0298c5c808f011c024804b1ad5438e0e6902ea1c300cc1214f4180c23d02127c677049d437e0948310a0f7018c83d50dd825605922bdc07b0af520d63b88834a1b70fec21b50c9807a432286cc603042d1c06380831083ef00dc0fb50d780ce0da413650d593c213244f650cf80761152332c665219d434e15b83e6a1a318ec315871ea19f010422c456f8ade01e22b0c5610aba1752866c5330ed1432e32c90608a7700fc29d50c98526196c863c3330489430e18b90c2a18b01a47e150c38ca208c2860c30706f542fe33e83449fdb07547f6402b80560c5411850bd80a60d2412850bb8cc6091285cc5c90aed42de3148242a16b056c79f50b3831204ca858c5cf0c4942be1f182d6a15b199412150ab80b6074c04550a9806608fa853cfc70461429602f808ea14700d404750a18fba0d5a83dc2f10d0a3ec2297c52f20f5427e1da8436a13b0b2c849c6b12125426e30787e710854266183833aa12f1a241355095856a1912849c09b056d42462d1858913d1423e33c90738caa1a8280ec7991e41401e1ef81fe9fbf0d7c0d549458b4616244a2414f829e04ca7ecc3db07013e2e1fd81fc9ef310741084f6b861204ca793c67b1fb121264248e029c1f1804109453b8a760dfa706c05f1f79222601a88878cb2115a441c41f1ef120864418e11090a3832335c09d1fbd117e335845e89df2084277488388f211bc707487d8cba115a437c0bd003d21a67c38fea90b33e24340485588420d9a429c5e9080207fa425c5e903f52126704827b1bfd20fe7af901c907b0fd479346a78d4e3e2a41dc05720e520e639b90068463086c1184451887211423fdc3851ed5094e10e8252849f0874127464b8912192a3f1c7fb0fc51eae3fd87aa8f3f1fec3cf47898ff61e223f4c84b0fd1207642588489027212c40e480b9096204a3f6c84b10151e56425879485571fb4155476d8fda1db23b5c83f0ed520464348810901321a440447bd90d21ef23c2c8690f091f5643e87d48df7221c37d47e7910e1f9a3b1c8870ec52036443880c8d57222435547eb91121faa3edc8890fb5000644180008df721bc37d46ab90b21aaa313c8550c4d20de42986268b8f20f42e348359072171a3f5c8350b8d1fa641d85c68fcf20dc2e343d98fd60f623dfc7e907b11d8e3f383d885571efc15540018ec600023b5c76b00011db63b68000a11b1a0c232464f83ba193a845c5e9202941262d490489f43015c7d0505f88fe417a1a2c443068909be112826ea06f088c81b422f8c9a08ba78bc0571e2d3f7e2228fde9fcf17f47f3476988821da27bfc41b1efd119e03484669f9b11047e64fdb88823f6a7e0c0691f810ade11382b684d708941354269844a09a2251c4450945091e1118246848b088c122424184460902121c2230485099e112826688ab110422a431184520c42285c4470a1508fe111823e88af110422b44538882114a339c0670ce521d603588749f9311047e4508987ca0f8c1bc50878a0215ca16dc185003d0b5616a83df05b5192e015864aa10b017c841c6831f75420632e90609ea7107c7a947bb8fda1eea83fc35d07cd1a06340872ca0fb022c00280fa83871a1c0e150519086209644388248c9710e43259050a06b3d9c214501d81aa1754097850a9f4701ac7d148578256175229cc53920691ff610e82e3049d113e21c844e84a30874128437580ce08941ba901c8efb02742ea469d80ca11b22b7c77d10ae1a7203dc7fd00f515ae2b7856aa0cb01a4832507b8a4a175283cc67d08d3110c02f84688fcb22243f283d8a0ef19f40de507587fe0d0a839c3491f4141c60ed906f80620232836c6fd0e5d3e7e1128f9e8a8f14d42dc45438a86172c2a3445988821162835c5ed03f541a633d86a0a0cf0f9417a506188824182198c331064e0f9a807c21d201d419633e8fc0a0c70d7c1f350618076115a2b5c56b0ba91a8e33f86a2a0bf)) (q (ReplayFast.packedGroup 6 0xcea978c3e506854bbe3f78430a5db1b7c6d652eb82b60d0216cc3ff05b20cea974c23305a94b9e35c82c4a5cb13649724c1f89ca307a972d27701be3da2971d211234d4aae955922ea5c3415491752df84720cea96ec22b06794b6e27b8db6a5b31a5c6d452d785521b4417452d589b2043a87dd0fb1c814b4e0688ccaa5a30fbc91752cf807614fa966cad901ba29ba965c41124ed4b2634a86f2a58f3eac2bc52c584560d02961c22925314b0640584b08ee71dcc08842db83160b6a95fc059011d3cee2fd8f3a9ed33da43d352bd830a44f295dc233053531862d5850118c14ae620b820aa56f0c247a840f381ea03ca95accff23163852932c0dd082e4992959c7c70f394ac640987f6a55f052c0ae801ea55b0ea41c889c4a5573d9c21752a99e6e10ba953c4110752484c91c50238802408a952d1e104294a8e0bc81c6a5430f941ef833c81e703cc00f529f867a0cfc01e8242a53b219c3fa529b838e1e563ca87f6a5330c2400f47a99fce105c3d45223a4460d0a3b9c7730fed4a5e17b929705f542567bb909507cd4a5e031826ca52b07fc0fe80370e694a4e7b38430a523092c6c7528f86160f9a946c62d0c521cca945c2d906854a261f38f7705621912939c3ff24e54a1e9438b7f01be2a12943c0dd01c22ad2942d2131fd14a0e15780faa50300ec22c527f802a06aa93ec0a7022549ee6328d8f24f301741334f55855a0ffc7aa82d0a4ef037c2fe820aa4eb08ec16a527385a649c619283e684030584100526f85c60a1a924c5ed249149b636686f0a4d713348b252698a0614f2933c0b3021d49962fd820aa4c703740ba8204a4c310841f346b785621ada887c401221d497e0c0925d8bf60822796c2ad1e59496e1d2843085b30f9416c5259880207f28fbc2ad05a547ce1fa91f2900311fc400516d8bb245b27abc66108a50bf62f98f568103020417e51998a0246628d7c0ef235d476e26491daa24b17ec8fb511187e644427efc3ff22490aae0968fde843f087c155525787ea47d290fc05f243d093e02b824ea1c7016c87150ed880a43b2887c5ed221d070e22181c29d6310741b34ea99d621cdc39f873d1d511c061fd843286b7197c1ad432d865a1c02856c041215940de0209036a4ab10748e552538bb6138430851f58bc647d2928c5e3085a3d9c8fa524f8bba0fcc2d1860f10364792926cfc921020b42925c1ff23c6033a924c1fd03fe02647d4415f82be0802923c40302b61c6c19f524584aa40c2921c3ed085149062f091b8a45f178c9175145880a451291fc5f30bba183a91ec3a908613f867f08208a477100421952398bf605dc1044f578b023d5a6b5c41f1ad548de24f85df0b8d48d60c6842106ed48ce11982d2a2370bdc17d8099223548c6272810ea45f02c40f9435b80720b3c123435986b60f4c1ac522d84de0852380c1290e01113e0168653089d48ae02d8127039a06aa2b2c5650e6148a60018fbaa01701840804949805a194c7f7493d8026402a015c653005524ee49d893d027a252249dc141027e24ea913c6851f69488e01c9222a44b06540f252238cbe0b3c12148d1915e02bc46852218f6a3fba90fc11b243b00bc047521b806e034a3d7c7af1fdd01e613a8078a433000c080521780c6040290acfe724273cdc21652118f8e1fd2907c65d006a115a906c62f0c7a1b2a8efc3bd05311dfe32a86b50d9502ee3bf80baa0bf00f48ef48018096200482f505b8cba416a905c6ad2009482611d82d0a40f195434f5205852e1a92901c62309e1480633c81bca3ff17dc1e851f98c6e47e28fec6390c7e1b6a8fdc411085947e631e86daa3ef05dc10351f5817207ca8f9c4c90bb602e40f990f923b547c6206835523df10b43ef87f2a3db1acc2ea51eb844e089417a51e98bda479e05085d4a3cb177488851e39f2a00dc8c951e18332067c00f51df867246928eec2b305f5476e2ed9164a3b31c5438c8644a3af01c408951d58842180c0d08214a3a717cc5fc51d18c6a18a438f51cf8842063410851cd8c06063c10951cb8c06063c10a51c98842067410851c78bba46e48e2c81b0c1d470e26b85f5238317748dc91bf903618428dec613021e1e263c4884c80eb01d408951bb8ba617442bb43d184160b1e3d0860e85870b1c1e882c2a33316ac8cc51b987ea02bc0f951b78bee2a928dacec1196e11d476f4c9988de121c64c51b384b60df28d8c6af094546be03f8120a35b13f42c2851aa35719ac2ea51a98fe210aa8c9c5ef2325459e1ce9166a34f0fb48b551a58cc6091a8d1c5ef1e9d0bf61db825b05310be617e83e305f146860aa906aa2ff10048bf519f89fa1faa8cec25506f9466e06a850a971f0e741c88b8ea333055429f519784aa422417b51958bd23d3a8c9c40903f9204640887a6a32317fc2d68624a31f1c3c8c0518d88363df28c5c06304cd462615386c301720b128c3c6970ea546168b18752a3070ed48064e479c861d54723518187e208b41d08322a2ff054c0fc517d88363dea8bdc25704c20f1a8bcc6c3180545de3f287c105811ea617487a90f9d45d625985c30c1545ce12a82f6a2e317642ca860a848309048b7c6630cbe1d723e8c31f0fca1f428b6c5950a3545ae15382c4a2d3102421951678e1e0fb41eb87f108560f541e982c5063e1f543e243d78f861f4c1eb5165893e) (ReplayFast.packedGroup 6 0x44260188164a177105492f504f8f3207c218dc79b0faa0c6a7cbc1810bf60d5c8a18208885310a47b0831c93373e5c18f432785ae0b4c085c0392175034600b80090199022e0458f2f0ec1022e3b080d1232617bc085899b0846100c0458103064e042c201899b084610da666cbd915e31c9c61f499b93361d82537c10918c9266e4cd808b1f2a44224cdc10b0836100c04581032682266c2f79193064f0c9c1f389ed8566492a4cdc08b26820ee40538a6f02062bc4632899b13d929be3b0808b0216100c8c683bb269e468c5ec8c43209e3334990839514dd4c866669321072a2c329a7c0a717b2310c6199321158d0b061f682c0a6131c9c73d49dfa68e4c2406749c587da0b124cdc9c513be4c844cd807114dd4d36001816685d3100c174875c8017100c00591d926970cfc01e833ca6930bec17b80631ff94d1e0068003019d4d16201871b0bd61d729a1d2dd00660cea7d7cfaf03f94d0608592ff87ee40324efd2ff13bd27b64f6807116354cfe15282fea67b1f8c440533b844e089417b4e039c86380c15e8cd8a5bb0cec96e8242a673096417c53378f9621b2990c0df09b23da4956530ba6420be2982c19d032e007a971c32500ce0bd2956c41524ed4a7e28081aa864b0bec17a868504d9042e0858325075a1d82068c08b01a24422943c005011949ee00180faa213413c66543258ec2042c1dd83b9064a01bc93d89b397b22c741258b88864b2c744d9832495e34a1c017800d019527164e2807115e10346045810301a1424e971907c8f531e648dc47158e4e44221a8c50103db42042a2410b821607b42f784010116464c7ca91e302960d44183842123aa3ddc1f3909301361d7415b87150c7a18cc00f872d033a0dea1a8d30b03da3e540539193026a443c8d1930508022e243d482a717f60fb483e92ad0fe21fcc3b187930ede4a7c38389ef17b230e42ce81c706a21d3a99ac5090ba94b7e200815d25bd4c16982810b82161d8283ec3ed085d042e5638b8903da464c09a910f0bde3d3c4f78c390b3a3cbc5ec810b072e05d43c781c6821741f479a810b158d408e38d9022a6671e94998c793038d4cbe383813523594c160f6840126094b7619d8663067d4b1603481aaa56b203441284af0b8a145a930c30724c14a7e3e192dd0ec51e76153879ca4cf133493352638f26071c8b0c13523251f062fd858525690ba619e865f253d042e9318bd880ab015408541ed94c6100c1748b8926160fd405782a703da458418083070f521f920f6c3f50f2e1f040f692c5057d45861fa833d067e08ac09a9160a5bb0c0496e82bea2c345840f652c5826a4b12996c60304314cae2e2855685d30ba43b053299ece48f2993c42f1ece1ec2992c41d042d20f61d581c88343180c0d0821885d30fdc98282e88f53104c5ec479d8dae1ea2174d30b17121c6c83e8ac714c6037415383f5015e310c61c85e1248220f43cb879d0f9a1f1c17486e505894c8e39384fd0b0606042ab53218d121cba985c08b16b9458695982bea27710747bd50ab84964c2a847c2811c3d36666cc837aa0fb105c563504f94c602bc5ae427b84f6319c6c8827d1b75043e26680e1021d3f8639384fd1f0317ec7f047918f22072a3d8c5e10f6137fe2f79193066e1d7263bcc771c1244ec6464c7798ee09f41418dfe9ea317841f787b1827a07c2195c05900ba0bd2134c4f71b4908ee0c89160813f0f9419582d281171d841ff808b077210dc1dc83ff07c20f8c894408b963a09a4045841b055a49cc36386c9075a3d4404f830b04763fe43d88ff0847709a4045841b055a3d541dd810305ee406c0319287211d022e58e8269075a0eec4d9826926420eb41dd83ff064a08ec0458755013e00c4978929093670924827927a847709a499083ad07760c94045823b005e0b52192cc651f0201c44d9408b84d20eec08190ab20fa022a04fc3ff064a027a63bcc7704ee31f2990c43504d33dfc134529187fe08ec986426987fe4c141345279801a099a134c2691e5e2f62134cb1d068e09a49484285872a367a134c24904d2462c93c867f05094c7e05881eea5eb174406080a4952b2a543d252cd826a0712948cb1d25222e2295ac4fd1fc1423e632904f80e227ba810c47319552b661838376952b1e4c0e4409f85920f9a045c08b075a0ee41dd809f211e4c8c02c8ceb259a03749488a94813f016c030932081170ffc1d683b90776040c827808b15b20b4416a809f2042423e5b589b325ea2a12810d31b19d6423c7f892cc95b3040c8109287263e2b645b589b3150a01c40ba8c5881170eec1dc83ad209e040c11d808b256a4c8e7c089a715e24bd4537504f8206413c0d2808b002a03dc990d2b5263f3e049668cea9f034a447c089c4a63b08540308216a5074a0c168531b9b1e33ac1718daca56b2b647c089b2a50f00bc0454285a50e312c95a82851a0d4c6602d81a4a62f0f941685315805e0232903c67b240d3666344806304d509ee6cc827b04f231c26cccd99050a318a6f5cdeb1bda1b8c6f453138dae30ca988c7db0f2d41f6108805920f94c3e02d81aaa61b00bc168530b872a4ad2984c00703554c1e13182f6a60b107421b530380ba09b2980c41b1e614bfe0388b0ca5fb0c041a152fb81920b4297cc171042908062f68200a5ef000c13352f582ea355a979c309024e))) (q (q (ReplayFast.packedGroup 6 0x133c60c4c0f981e377c23e8dce981f123c23b8dd2963717943124b0387fa10da140ce6b050238f222fc45f16361a54581445f8d2e1a6c607405180a212dc22f505d800e000c1b481aaa0b300f4863427984f2417237bcc090dae304a10ec21d0dee0d4c31382538f76094a5c7cb8f17760e2c5cc407b80f6416242fc67d05411ee642f87b88d0f1a1c1a249498c521cb23dac7b5129150be3308f3ea45b0da4916542d87f607e2a15c6790d0a0a721b7c3e506dd50a609e93310f611e76073879ca84f0e448a154258c02107410a410b866a042aa11c059011901e601180788cdf19bc3b25421862e3b1aa0fcc8508e2321aa0ec3fb273948762e985cd0a7925ee2ff912292eb48744ba84db12f5487627484e31801032e065921c92e3139c2768970a69b003c9a6541b8b46184a952c41d254950660ba84151c253cfe2f285a91e7d415682a8208a82f1a5c1ca8752a23b0c1c1d8911ca82b0fe484f541390ce211aa08c42d096a184aa07cddf1b9e503633e8464a69f0fac9a7511981ce4462a05c5f30b12183aa04c3f303e14fd69fa848d0902392a991c5fb26454c7e2f1931e841b10541065235876e48d295ec149257947961f991e4a677008c6c3511ba676446a1ebc3f107ad44a61ff9128a7ff0fbc9ff5407881e10345b65405a7a64a049dacca3090a32f270ecd05276a3872a01c3f503e55006006800301a54ffe81a81f28a5b051c2964c89991209d470d53fd8bee17cc56153b181ba4ec29fdc5f712a548e6208923890f7104443d52b981ba4ae29fcc42507cd032e0068003019533ae6758610a7ef168c2cf89d2a7eb394423a8e5e8083010422a53d5a7a6328c9ea8cbca7e732346428473190d4fc62e985cd0a814fbe1fa81f0a7db100c3ae53eb895636829f4c613096a10c2067c015000e033a9f3c4ab19a54f960958166a7c717bc3ae4201880208020a7c505029d4f8628281aea7bf123475f525187ea49429eec4470c8218dc3978572a7b74abc0fe53d9814e4f5e1f781f2a7a74f4c76584751dcd4f562398caca7a712042468eb4a7a3176c2ec8be4a79f176c2ec8b7a8a5b14242964a3d8b3e28f29e6cfc908a61da43308340a79717bc94a53c9880637fa9e3cf3720f94f162ee928b8bb61764522404180824a2a55dc5890b2a2aea9e1c76f0ea1027e1ff809ea7830c240d753bf8b12165461b51d9880647643ae50b382e2384a5efc59f17bd053e184814e8a5b0c2485942c78bee0b1c10345238a5a148a944c3ff25114ef63cc9256a5033b7477d8481196949c632e92809e7300c41a149e58b46279271bc05f0066023a675c7a1041129be6758a6f1b49384e2fb82c7041138062088f3893cb16242ca89e4865f0cbc9384c8393420e444d14c799c2631e413b8283190531e663c827d1c01384e7098cbd04ea38da945c3ff007600fc94553bb87ca0f7c1a152ef9e6a4bba9dcc6350a154a667bb929907cd4ede02f8120a5770ef495d49738b2a167c4b953b585c639e24ccc5a30b2a26628efc23323bd381e66e82bd1c0d4ece30887a104154ec620b91fea75f1f943f74bdd8b3e16545ee53ad8b9604ca1e8c5f708220f429d5c5a30ea11dce3b98430a4ff003493f52f384664bca9d4c00f000605b216fc41705bd08362fd818104194e9e26e92c8a74b495c7b3907ca3eb02e436191f4a7470b5c01e912e85cb0a9c17253778e1e4dda1aac59102ee4ccc91c42df9e6a1f6c3f2820505be0d529d0d04521ca07e21aec3e706ba0bd254ac17715294e7e219871ea33317b48cc539d8bda07fa07bc6d501ee19129cdc061034d4bee11a92fa8e0703240a881f886e30dc438147fb881a1fea809c02f202549ee002927a927b001400180f881ef24f400c80f685371a7c14d4703825a1c0a11cc3bd0472021c14c47038e060c427cbc4151f2d44061f99100a723464c0a29391239d44062f09100a46b061c91a52a58c064a92918c0dd272e48c293ed27d1f29057e2f684050192057a9ccc6791fe14e5e0538f94a72b08b46c0539387d60c7a9c8d1e301e51cd67ca91e324961cd48ee538f9916323423e8c86a71b10545ec538b854e0fc43b1538980de07229c3c005002a05aa9c2d19323c605aa9c1c39b252644429c0c50126cd4b869709276a6ff101c1f3537d873a10c23fdc3850ff54dee330871ea6ef0fcc9bb53799b5a1b8c6d453779336497a36ac017002203da348c6d50d221bc29bac7270b061d3a9b9c015001e03ea42dc7bb10b54dc61c48356a5471644951431b87e604ec18d9110a6df00dc0b2431d86060c729b6c255083e3e428f8c30323e14dae21186390c7e1b6c99d51f1870a47c29b4c015000e03328afc41922bd4aae1f792aaa6cf16ac2a0442986060e142145365902e4d7a9b1c39b206a44429b0c223044a0a6a9afc49f099a13029a9d3531711266e0a0899aa6bb00bc0664f7d883a3df29adc30d06f54d660bb81c68f0f1e1c218535781be4492386c6b90e0e1d72385c70b0e1a189a9aac1410e1e0c7a9a9d31318850bae38382ea834310840d051f5a2d64acc8fa53519ad60f949225331a6621e6a9a7c39d085948d618692449b33473c0c68d9924694d0616891ef8cbe47ba1b7c36f05e94c8618683e6a3df00cc12242eb84560c72173c2eb07aa0b9a3fdd1ef0ff5497e1f985e1028207c28a1c40d0859) (ReplayFast.packedGroup 6 0x4c7d34fa980263ea2808c01322a9401600990109fab004c80246458026191200fc013003d19be21d866e9ebf3eec277c6330945014623c84ef00a137666ec8dd29e4741643534de782324afa684c03328a5301ea0f848b08fe3702600c5331fa90dee02e81d501120dea4cfc11f011924e601a845486f7425c1bd826692671fe4494c3852285248e8798574922f19fc147930280f3012403c490d8c52115a484cc2f170e1b5c62049058dee2de247cc67b0e5923ce08d931491d300c402d81cd0119238626b8f2291ab0e6c79b48cf8a0216a429e48c987ca0f7c19d48219042361a161c22d058521be00980c310dd23166ac8c670366349a45fc8bf13460e744cf48bf87460ea457048bba4e24dec3ae48b1a7d6332a32fc0130cbe482a454c0072099228e86394311801227626d84c92862301a44bc1e906be078a449c3a70861222e1f59158901f0e7425a480587de509a31ec0f1239d18de413880e8baf13b49f444bb9bc612ec6e744479e6a48e2222d01d1085110e1f5839b0859110621190fc81ef180c9f3401d890e11bc63540139212004c22289328027181c3b084430882111c49991f9003a03dca3a861110823cd400990c11f2223142eb88e90c5f035c98d45d78416105c47440138882004c89088bb003a231407b8443088e24cc00e94750c22210c3cc88411e6a22a47f491e511f23cbc47944438026110422389330bae17742ed90ed116104462aa8da281ef111c4868932803b111c499890d003a11048908012803b107422083f9086e111c49988bb0bba03dc1df83b307720074a4140f7927218dc31786a125b2233a009c89d088e24cc07b90c1112e004c31e88bf09ee379a07bc0f7088e24cc009889709ee3d7c30188a30b6e377200cc0710221004e8fc84410032004c07c901b088e24cc44b844309ee33c46f188931b9d03de07b8923088e24cca3884471266521444b861110861e6440688a90b46520c494891729124d1435c91da8e7f106448246418b46515a07bc44123f203dc8608f9081ef222c31b80130e7e09ac07b863d8e42495446a880481ef18dc009873f04d647e431e862f0c8203dc98d86370c5e1a8447092d911911cfe445844107f20efc7be86370c7a190431780f728a218dc67f873b0e7e34247a18d069117222c860c44107f247e431b90c108360ab48c69487252d4306220863700265132445cdb1117e47e42208f91111623a245fc6370c824954396488ba3f211047c8863d0c6e18bc32080f7111624e48fc90c119ed222e44580dd117d430636b89229f23106c7c8508f87f24632720c0c705a123760ba8cea803b24cc2bf801d088615fc46e4df18f32210ca0d491187ea1ec2482c3ad2181240620d90da91bb4f74451401d926618dc320872f003a180c45188051be10076221801d002606942bc86048f531ea4421484990923904139908e91ab0ed40c6837c8883110422384f0897712ec67848bd87f6427a220c44712662434220920d1bc11106a1d86b923f239b4a1d88bd088e24cc2208910917b235448086c31209223623c8493193d222e445888d01be22f2445c0e701c2222a449c4bb117e237406e8892991332246c3548b88420852720ce1504ee3902a44c917117602c444e5487876a3dfa220c4430882136c4ba54858bea248aa2bd45723c9520e49188bb115223cc2fa9472a86f0fe47be53e781e250da253c4a7094a335a98fc41120f924b66e193e71bc1201647c87271259094e12988049253227448b88bb125222a409e931ea3eb0fd48fa54819ed2082a8f9c6c323e551fe20883ef085d3cde91c8f3723f525d66e18dcf08e6377a44bc89709aa13b4449497192ea13844b8547d89023282a3dc7b1027a1e42a3cc80d23b512d625a842ca77b4ef4421547789921842a3ac5f50bee22faa39c60d103647923d0c7a10c1951c62ee85db1161228e2d18589114551be2f0946d8e1e3d62a35d25f28d344dc28d516589964592a33c44b1b8551962878d2ea8c744d43a954618e4e35eaa2cc3f728b1517e201833ea8bb36d463384811b753e5e181838b0e4e3e5aa2dc5eb0a7d3d7e2f78f5ea8b30c1c1d6833ea8af206c309491d81ae081a44bc89709ae2472a2ac8430c1548de3cf9236a8a70a541225451918a03744744d719ae23972a27c5ff0ae9436620e90d89c0b398470282bd19b53ffe20d8ffea89b50547d8544b9cbe122472554498846472aa23c5c903f942f633890bca88b39746f484731b894f4e9e9847f092a122c75b544388e211f46525441891232baa1fcdc51ba211d46374ceb8bee105467554378846085a223c909088b11142239437287e186430f85d4a87f110ca1d8c0ea87b18842ea543b8c6e18bc34f5021891a4082a1cc48308e232aa978c3ff04664bc47b25157860e0ffc8ab510581624412a1bc61b0c423d7a9fac79b104e146283fc4a91b91243683f890d09c2247283fc4c909aa24426b8ce7b0aaa35c21b1c36320fd1ab635686b105f51ebe31486330d95012e02580230f5d4fce0e9930ea23b4fd49f94ddb8e3644726b3c03506fd303e6078de91bba11e46e84d338d361a5453845138a26356c2a78dda8a2715342a58d668a1f144c694850f1a65144e28985111b9950d66ee8de70e8236daa19c53f22821502a18c4e109aa2ffa6eccdb50e8a3762863c4db09ce)) (q (ReplayFast.packedGroup 6 0x8442e492ae804b009403d49358a6649c22bdc025091615ea497c007000606aa492cae914162c7458c89a923ca206c9f5491f883e47ac48f42818502361a48fc41f055a0bd41308407123e4c84808491f880e107c156830f27b924661f78fe292270e741a748fd87de1fbc3f88f350f323c7c0db81f088530fac21448f78b5642d2477c5eb2549239620a8fe091ab0fac46a48df913a228a46cc14128dd234623f9442919f1214810436f87c20dba460c5a9210d22ee4569298916f179446748b58806376a459c65b1a111fee13890aa86bb107c1ae4429881a10a238ad27f13bd1b76207909280833f3402046d588024782321c3eb0ff518fe1f591f08c730e5c38a4631872e4a8a005c009001512d634a8b1e87af141429f434f896a183a114d2211081089e113822900224dfa170c4051c8102ee31c86310d3d00a601480bb1fdd03fe6f18dcb094a37e2008c89908160f6c068863f0c7200446b984210dba0f5c45980ff07de10b43f888e51b5a08946c7842108160b8498d8763041e355c1a788f687af1b5447e80ff116e034436a863f0c62190c2f791210d96367c3ae8dff273e0f12008c0d10c7e18e431882250db6004417c8dad126a0f5c45b8f952242045c3658da50dca36aa1ebc8b31132004420f80ff1226102c1ed82270446228492880a705a2236207fc3d701fd004631f86390db60894008801702024c6c47248b38daa23f21ebc38307ad22862f193fe9133088c11282711c423fc236ac6390c62089411186d504e21a84a1f843510911b56a1f8435119a0f5e31c86310d3e4d8214dc4dd28cd034644c80d1053509a61c2830327250346068810307ae135c13443d781a2040c48c84ed04d10a6e49780d191a20344456829b0daa108c20f88a108160f5a36ac6390c7e1b7445988e487af040c45a84308537034408186390c620894111919307ae1b5414d86a11092233236ac1cf123d12de7438e451d0a1ce40ee8e7887af03448ca88ef01a2102446083d70c7e18e436e81030daa10cc112931b11be1c3c6d743d781a222b420f80d1232a102421988ef124a234406891950c86102446085e70eba1ae48c98f95014e10cc45d88ad08161c3c1f59195096e190c31c872f026a08941118dbd1b9a37f46c68d9d085a07640e786530cea1fc463a8d6506a60f5c02448cb866e0f12460c6310c8646549cf40ff8722232a07cc50b21dd03468fe8011002e040c06880f9044a089c07f82ff0816106c47e88c1116d03fe06880ff11a31d7c47e40ffa3fa004400b810301f2523446080fe81a3034408191fd044e0044111801726d603ec81982d1044a332c98d88d081a3040c06848c187de10bc45ac7ef1e6a2302459c2dd0206004400b80fb044a4c6a457d2b901ba3da2455c0e70dae132c68e40ff916a22bc45580ff1165525e0e981df0aed52561f785e303e1161e2c3923e91430ea41c888a091d7179422b88ce896f0e741c888ea80a312dc02850d5875e4352883c6010429335e58d85e5220d0af6a438cd7057a332aa49c5910e4e1d3a7f0c1811fc1388e1f78e22a91f16549445333826a3cfa70ac591266535ce11282270846523a1a5c5ef03f50d266b98349069635b21a4c353069238526b9ce49069235ca95cc5f7257152462898d709c4318e431886a09c17382c71082751925523e07882f4a87f0ff47bb4c07980e50fa48fc6010022005c7078215084603ea460c91f11814b5606f92d4a91b104446053338bf605dc9994c5398a652346a484871a81523623a847b1a85314e6298c5108de31529b1c59b28f5247e44c9277123d234e1f99362915b089c114840907cd227e469889f027622b2a44c5f70bfa30ca700ce010861521e6d582bd857a36029b8c30326e15216265911ea907021c11a8298a16b1c6c85a54758cfa1a7286ac2551fad2766303947521aa2762a3ac4d509c22752a1cc2fb212e0bd2a02d3d3280a50e4a39d443193d0336006800301993d2e0c0838b0e4e10547a54fe18b063f82909d213041116862fb85dd0b4251caa18c00d000650c2a38c30707620cfa777c45d1ddd36fe6df8db90e7a36eaa35c4af0b8a1462a34c40f2749514e20892a9257151460bb858b1c25513621180f104214dee211937aa877166422585df0a3d50c630082db01da084aa12c58b0c1d3ac61fd85e918ba3ac40fe541f8be64a2228dc70f0a354fae2c5923e9d63509496c8eb08c1b160427e860d20a2146a32fc2ad0cbd4f761568fa50cbf0bd47ba865f05a14f6e2ce83a928511e560e5879508594e4679a8f1ea6f718041b3801304294cce208933304114c16a3481f0a4433cd47f35119a2323f9a81ac3ef264d388e81a87b09ad317840a0946a8f8305dc3e04049804609d4024922104a10b3616482cd07cd0d261a683491c450d2e6b9834b1ad14b6604c803700254b0e10b92af87b607fa952c71b06a24d1294cc5e70c0210240fe8c5d23c60d9c10a809900254a5e0328fbca513176430750878bfe421a924c03b24e21164906c6610eb9482e3578f41813a128a009c0131e8147e600992a4a3c3004c9ed51d980264a228acc01323b1455600992c2a28b004c94c514380264aba88dc01326090b6e00982daa1fb004c9c840f3802603ca84ac0132129431e0099248a183004c88d50978026482a826c0132289407600991e09f4f) (ReplayFast.packedGroup 6 0x4bd410b4d73830a05146b9532987e607ca990c03503d14c4688b92a32556308a58dc5af163512be22584aea5b30e447fb4703880a1c0a960c3fb1e8a4b048e74b778b3e2dda87dc69707421d4a6c8d0fb1b214b062e492948eeb17dc3ba92b8a57b13b460f52b3a0521b7c4848de2a55f0e5c6bd52a587de4d8a951c40d17ad4a66099801ea50b10445615271a6524b42256c5e9095910be36f89091b590876217821c8e1710bc385476d885e1db2000c42f000120de217883690a310bc4284627885e189a3b2c42f0ec91dae217876a8ecf10bc3b35249880a450a831c6950ea124b620d83f9055a418c7bf44a7894e24b2911d0cf0ed2212a910c6231b8947f62009142a3f3103c5c34bd597aa1cc48f8caf11b6127762fa89dca3d70fec2f6901702be07f475880f322f63ffa610c4ed09c630828f2c5f5185d47861c79284a32f168c8ff518587ba3662133d18b04ce019c7bc51598d2e46041d09184a28717a462e81fd006e10847d4809906cd446e8c980091f29441620c83b321b53ee62fe86d701ce3f9c7dc9484938b4e9436180b924ae0f5495989c4a1fb0ab49b68d6b0d9a035ca425021875240820d5c12d035543c61d4834e9fcb103c7f241ab80ce06aa863c411278e3f9a6cec23f21e23672483d3a11b0118de9de92528c2b1a542688614885f18dc217859f120d42de3839006a1270ff484f4f6b875a4bfa737c8e7042d38ee1f781810bf6484a63ac13b07463d6a49bc0a7026a0d2a10cc60311320862498cf6104d124ae1f5942691ff1df435048b990de3e523bec6570caa277a219c43323420f741ed80c3017a23fa05dc0bb239a05440a288e6887b180c28085ed04264b0c3be88988177063c8e591cd01760f841ed80ed03fa4eb443741ed8a0217b438d934502c207b4100442f885e24c445c843c9243180c86c841d1f2a464c0048214887b10f42fa8920829714240cc814b1ed5249e26a860a922b2034a2a490b830e064443748ffa57a239c16d821080f701ec473c0ed11cd23c68e7843f11cf03a400f44bf902e035c25f48db884603cc10848c3887e10842f68211042e065c2e8886f1006229a21fc0ed239110f621f843d213522e62ed8914916313b4a0d48a7844e41aa44dc4090bde49241a5803f0a76116432e89de8037107400d8f8a8fdb092c1ac4637885e24c228ec13f0a39146625786370a3110be217875f11fd1fa644d86f28a3b1c3c28e442f885e24522bbc5ff0aed171e2328fbd0c52000c22b45178d0e15d2256c4051e5203040fe80c91c75125e0fe81ff0cd614ba21dc62b094510be21789368873017c046442f8b8e1fa448384ad085e104421c843b0d2a145c35c86c313be4d1446d871711e2057c1f5839d08ae10ac3fa8809092e16342d2892b2332229a28bc7e90b8e10e428b8865101a1fb228bd3a7120d12b621c843f087610f449386950bbe166424b8807101a2094256851711371ae438389de8fdb4e5c25845c7920e137445c842f0b8e15fc21c843b120e1a5424b87ed28fd223e34a8496885f10bc45c8f95014e230c45d8423113644cc44784f50dbe248447386d71cdd226e21c890711ce236c26e86c307da45ac96087c8885f1fa421788c28fdb1fb43fb442f9216226c21d90ff0dbe239c2178dd70dae2482217c3ef0bc610e421e840f085e1fc43cc880d27ae12b405388b120ee4de2481cc7508a91fa626e84cb1205171e48a88b92126178c1f78411087e10f43f487eb0b8e1fdc3cb817123f607c41c18135036a0794453482f905e1fda85ac38f1c45242e272890a9ad31c3c6b450ad8bc204f49fa8f5092370f3c31c490f8e62376a485c439087a4b442f191048b8f10fc21e85c70f56082244ac0df1c0122462f48624911f224444a890f09b2223a44ac4cd09962252448c90b1236139444850ab87de4b82849c5fd1241421e09a81e28a3f0fdc804451d8a3a16f428f507f81e60862826c7070ea540862d193e8a03b4d1438d9222a02317b41138544a00f0c1ca2f4fefa2224c449b84735881217bc39a4fe387220e5c1c589b89fc336cc6dd84731b6937362f3875c900721bc80380a4894f37342534461828a21ba227c05708e21184401844e9f53180446682149f4f107c1d991969eef17dc55f4f69831a473c0f080e901da19126bac4092795152e2a7854b1ae93c5e15980a49d63007c0b2816b01824e72742c0f105f1094e02b82531e2d35e66ba8d7b0a9635e2004c00925b1390600494309c7700249bd4e2180123ac2437c00910dd004e00480129bff00248fc46d580121b526fec00922b137e60049142919b002488d42db80120b6a456c00921f903ce00480f2913f0024863489980124072322c0091f4d089e0048fa8844b0024808422380124132068c0090c89007e004801e817707e40fd83db0037172410a400991320022008c11b0539002600480111159005e2f49190801302ec0048017044e034c11380090036088c0088f770806332c0b2875b290e227c69240bb919a03441128223011202ec14e4ddb8e4e36c2667c24b1c75129e2538cce8053025c0144dcd925a129c83f45778a0216a42bb4dcb88464dfa11bc23723ed36768568d8f807a150a6c6c223003e0acc80290b704d535cea2382149acb3eac150463b8c761b2a684c03f110d31d60018fbc93bf10249f1407b8426)))) (q (q (q (ReplayFast.packedGroup 6 0x210c3cc92c2a823168c1d49410a0fb103c83e52c3a4ae2caa8f4c6d70bdb1b0c37745cd9132085221ec3ed1fed052e3018501029647a40768117114d052e2f68603087a030c961407b8c06052c03d80c3017a239c0aec899042501ee301814b02ba01ec44c88e70b9907e611282d682bb10040ae81f8a96b2ecc90591eaa04340844ed54b3a04227522e6c21707c6173496154b1848e00f401c834aa95f257c4a980e7130552b633e85728433462c10c5279a4f2257a464c033119152ae7548f10919300c44649290a4f3260c7f389528433068493c8218a953259c92f894ca49b3f2492682d28efb1df434f54a78a0217ac2ea511f8bea447aa52d00505a1528e20c830ea1a7001c11a90d28eb31d6436390eea943106c156937ea93f0384535549d865e0b42a4dc50128b54bde20e925523aa0f1c21b4f8d8c5a3e3210cc1a125ee08625b3d01714490d361a68b66a61b08d4986549991923d92a46c50128f651bc0465487855e029229dc87d0a761d72a3ec755273d51ee01a80310a7d51be02d805f2245519e1198362a8bf3eac9d9545d9f5643cc1be53b390be0a8615093b30531515630384fb12e23692a21d45501ba510aa2acab901c22a226ffc41d0c0608546ff80a10ac544c615683f922623e620d6c1ad189e319c0e08c6ea03f21d480f8578a5eb033498a47a18bee1e8495c4fd588360fe480d8fff25ea3e247c38ff31fa94bd620d82ad064a406c00792f4a88f007c51280a4a887037c5c0543f892a122465047d98fb22132a1ac0e7268d08a61148f2491ef17ac47b543187de0ea4a3d54278a0215cc0349052a80b168c4ed53f5881a2a629f4c5c1291d0dce1b98424a7c7307409e89daa7bb16e46ee53cb8b2a0d3a554c59f1551360e5fa8b9d24be28ea28bc18f0c06145c6c153b38cb61a7a6e5c2ad1b954eb620b934692cb373c6ef84730902370c01a8c6c929700d401f81e29287517401a8fe0927724ec4a58943027625929a7c411269d4e861e28fe31b714e7e16b82d5007a40129cec40503f94d1e2fb93b2a5f7198c14e52c18326062489352bd9fc60f146db52b38d8e47ae86889dea36b1acc8d2c0a109453f8e8da8fe3234946d67f191b4a3af068c0cd801ea36b0ea41ce89b6a34b26fc1d18b8ca3334a841685141872e2baa893ca251f29434e188863504d942e62fa8982a0b341648cc507f8b9642e282cd14118c101067ab80409ff346d4467947d1d65322680280a497ab03045ea4c3d884641fa3c4c6130f12044a610cf5f0ba9307e4708bf097ff13a426b84e317fd2f5606488988b9b17340524b85855a2e125d9c0150a1243ba5c2c40525f52d5e2ca8c1c962f21343fc934e9363064c4d84a25818228924ddc5d91375203e1f5880f0c212c561f58912959f112c5f04ac1861a4dfa4f4c6070ec1275e3018423042e08540cc80f29377176c60e49b18312007a4d5c5f5099245c24d2c6d713c52456032801e920f24548ed4901a1e6414a458c42f0ebe261c62084f725791c261ca824b0d2e36421b1c8c9224e0d020e8c2331eca0b543aa92a080ab015421788bd085e01540e889870e0217bc7cd80a70ebe0d8c8c98bd5120207749df8da6865b0cb486f89df0c7718b431d44979f12437a1b1c497187d01561b1842f07fa261c3af90d300aa2c545ab808b05862eca02ac98718420152161c22d120d01564c381d106c6434c21793fd0bde3e6c053875f1162015420d83fd24961c2404d8843108e147c3e18785022626ac4d889e9137626944eb86c3058526c68eb8b1891632f549fe8ac3188213b456788b113d5015605389b1187e13b456089e9170a2c5c0388054892f2b0c5c38c4109da22ba1b1d0d3085e478c8c985ef1f3607441fe89870ebe307c4d8841b1efe0ab461e8f2f06ba0d8c1f382f702524e14758832b00ca13dc3028f870cd614e424b90591ff250146448b00936326c461f50d3885e07444c39105187b1d7c60f8c3d17a92bbe007800302d5015695c80dd00a92b3e42088471e6a1e1408989eb1fd201c457749b1814e2c649fe87091586211c457878523ae26c24d5c9ab00e22b3a61ed3fd0e12210479a8ac313d63fa45eb48db802a04a486947098e12184238ad1a506b6277a0e8c42f0e2a261c71085ef1f16307c46d8f9b1aea4d1c27b92c11ef21cc40e88fcf2869307e6108c1f18791c5646d85ef085e10747cd83fd1aea492c7bc809b0e2a0f9c1af843691b717bc217841d1f1638844c384f72566236c1568f7f273a0cc48f552b3a56631029cece210b664af461e8c212122377295ed2bd1b494c461ce924126ee1e641e991a8a52702bc972527187524a4c7a850ab8b321c3c3a9442f98822fe43b08987085e308c93890ab14be4c444f55271a4e2297a217cbf9130e1d84217937d250a30bc561939725c94df621188baa34f1b0c8d341ab83560bd2855ca5f250a2b0c8558c2e96a716545a94a258192007a386c3ef07d62892384c5db18451bee36184b28c4f1a5c896870d0e9913fe09c876d0c4e1c2427f87230df545b6387813f22d94dee05986c3058940e636b9038a6f317742ed8a46a6e321343fc937ca6d70c643a953638d921b1c06846bf8d261afc37953618dae5212499c84d07d624ca8b9c41f22e54bd67c483109ae70c0c1c5937691b7108c15684050e0635cc46d80f305b6) (ReplayFast.packedGroup 6 0x448419182ed13323e54053919323c6106c1fd816b02523fcc2f785db176617c44ea84e10c16210c4068ab923b61b0c53d42ed9f2a106c86d81ed078e1c541764323847a448420d90db0706441479791931f2a04d4053844d13324e8c9c282b50bde176c5d985f1064613843058843108a1f4c406876f0a8e476c35c86c313be299c38391868a8f2a345598a6b231e29da191ca91156e29e45388abd07e2132411691710e1e1f64191444d8a8e08f20b9c23d0016448420d90db02e63e54053844d07724f2435c85a30bee176ca0c860f17b6210c42384e1101a219c8ed912d15d911367ca80a70836436c1e3871505da168c2fb85db2832183c5ed884309c220344128b3f0d86476c2598b91179617148b642ed8836436c28f917b00fe03bc17c82f528560ad436d42e190ce44b20b9c23d0836002c86d8383220a3cbc17085472746168c7ca80a723c6464c81285f70bb608f43078843108e20344338173166a2ee427086c323b644b45724173a32604d42ed85f70c1e21143c981c702e61dbc4218825101a1f4c7ca80a702060bb43a7916d089a171427086fa8e9f176c2fb860f108e219c421880d1876138436191db225a2c2a176d193026a176c2fb860f108a1e4c0e5806f0ede0f943038b550e1e1d3c390838105da3636278812091df138439fc6c32259151e20d851f04c2068c07782f505f20f9415a83810e561b6a170cf2f220a0ab4170451f87f6507480b886e833721044218f350f323fa42a3400b847a002c0cd841b07f20ab42d18ac909c2504c2d0419b9592534c2708df0801708f42ed851f0e7e23bc2fb8a1114ca1b0c27092530b462104423881710ce44b4505825507663f5c1f282b3056a42246c690310e5628a40d1819b00153f5e12a841b1ad60bdc06b8a550d9a447a6c6c3a307ca422481885691c7d1cfe2fb85db047a1cfc477c5a30d691cfe15683f90836247c53280d701de494c52a884126fe0c3c40b830d223e034436693068a3f17dc11e85db11de147c2d194190c1e210c3cc85468a3f17dc2ed85a30c1e210c42287990ede495c9fb8b5f0a3e0eb418383fd05660ad439f924521aa068c0cd872b0017002c00f473f875a0c1c2d1841b15a60eac34b93ab0ea61c843838fd70e7e4a849a5826103363632477c5f7047a106c2ed83f9055a23bc2d1860f27ba504e97f8f55a56e49cc3648f55251e0894077943891df0ab41fc841b0bb63dac48f80d701de4dfc187830d01a2098c17b86cd28262ebc5dc88ef1e49504e2fb924ea7ef444492b8b34a7bb21044218f350f323fa48888b96a767029ca4e53ad823e048401780d2a2eb504c305480b87ea02e43e4c6c309c2202c3e4916a85cb104c12582e49017176c40e880b22e94e8e8c983fb0832147c7df9384a23313245f4c4e114a527564908ac88b7f3ee44f145b9810a0a72170c3fb018e0b849d1942c893b1774525423d847a2df411e89e9093a30a42dc90d901ae16ec2df8c1b09aa1b5c2608771108e501430945b98b7616fc60d84d50dae4464558449d847a276c2d1823d183653044f4823d13aa2fa460d85f50c1e210440b8607093a30a436f86d70b7237b224ed0d9083a180c10a80d70bea30a436b84c1093a1b7c6f685eb0ac52fa611e8ab093ab105c5f489d9286a27525f4c41717d2306a6ffc5f5155f206c30648ef9082205c88f45a18b42267235aca2f2832265224cd401023908f69fb849928a90346112936305ae0b541589005047a03422d0c9ff28ae2a4a2a3ca2f24ae2cfa24cc89d0c26210479a86df0c0e13c44f493dd0bd6140435a8aaf299e12648768f8b1bba378c2a3890513be1a543d7877d1bbd126644e8613108e210479a94cf1012176c6ff845b1f5623bc5bc8a89295e287c34a85a109322d940378077075a4ecc56e48ef91de035c9d64dff913a176c6ff80d7275a2de454494af143e1684a6acf2f16c94eb630988411e6a533c36f85db275a378a6ffc6df113a23bc25d8b8091df184c4208f350bb62594477811e92cb29547f389fe91df029c30988430f32210479a945703de04d44778baf1fce2a4a35ac6df083a180c2ea90d9042a37746ff8de30142159c48284a312ca18ac35a53dd913a181c9ee54d394f6495c4ff4aaf955e278c42094d18bea18329d6c6d7275a2ae2a67cb8b15923f9c61a54af96da50645444aaf9e6a26d44f18fe71339111655784e7154d06d60da8444a3d3132c8f45477a88652ba29dc03f0a75511e8029446a1a7000c8694e3b882a38ea80ec403203923f62ee88fc8c1b176ca3b421d8be61832029c0530439447e264911e96cf10145b34c7587e631d238ac0390e29456e1ff915aa83f1604a0f42538cee094a28fc4190a3d3ea62108fa8a7eb10449fa54cd855a35aa86ac41f21a952767bf82ad08360fe4a4e47fb85ba1fea306c5d90c19484e208921286f7077c1bd421d8cea0872a49c3972925532e2088e12a993103c2088a88a98f031409154c5881e257aa61c40d17b553062678c02a32f17dc8cb50f18b4643c2a5fc40f16f952f62ee919787de0d3a5f4c0e7232d19a63348be909922fba334c4d509c22f8a2b7c5dd0bb6285a28ec5f5157111361f883a30e1e04fc28e874f0ea60c8c0e59181005a113422586690add52ee15782b1094552e620b94349b1f031416a8fc91b1d52de92b8b46a587)) (q (ReplayFast.packedGroup 6 0x3e54406876f14cd165e06386070b2e03c49f3944d0b923e2c9158d8c8b2f31045ad86c3185e2e1c2cb91e9283a21940539478856f448421f82170a3e0ada2cbc5db188230bc4848b5b186e13842fa85ed0b2e45d21bac3fb0bb606849fe83750c5e138439f858b0c162104421882b101a228c890900d0706237454c8a7b02f21b0c7ca80a709661c9c99548dd8bb6162c30588450f26458449648a3a7fa176c1ba862f09c21cfc2c5860b10861f0c42087db295e18fc54c8413224229ec7ca86c3054e029c48d82c48e7f2b0c46e8bd68c5f2f6c6208ac90b1650621bad3fd07f6176c890910506ea1384317858b0c16211c42288670f26228c8068383232604d439f892d8b164d62451d3fd09c2176c317858b0c1621143c9884710ce464c09a88a30e7f29ec39f8a729147162c0bb863f038e0eac56e462f89c24ff45ad8b190d86494c170c2e1108d0dd69fe83fb18822b242c5837502ee4034307838324c62112063c41d018e43b4a1685c921b64c747e78214856f3e548c993a3017a0adc84e8df923d5085e078821686eb2b2431f8b8a8337066c451837513d112f693f84f127590dd60d084bd06ea15464878a2e86eb12f42ed85f30b16183c422879310861e640d0837501e251342d08171125e49fc9fb80d325fe04741c1938886eb176c2f9858b0c1e21043ed88430f32154436f892d06ea18ba496c90f16d90dd624f84e10bb617cc3078841102e0dd2317c90f17a1154620e8bdb14ca05e4888925717722d7c1fb8f310b4210dc58f8b8b0706266225ec5db0be6162c307884710ce210c3cc8841102e107453b84e1097a1544a26892d14221b0c1fe8437076644b4505455194aa107450f86df23d21b5c508948507f2035c21b931b06d23de225ec5db0be6162c30788430f32444425e82dd01e22a3225ec4e10bb617cc3078841102e535436f8a6b093e0dd636b9485097a426c06b85511ef236c41ba862e94d73cbc5d748a38336176c0d08c4117f2297c270841d185e17d430691f31086211c5ad879910ce0fe48888437176a0eb479885a1163224247b845a181e210741fc82ad1efe406c7ff89d51f123e1c84b828923ed066e2ed81a127fa29ac2c5860f033621044218aa511463cd43cc912528320c8c06b891f1781066e9fe85a103361ad64878a988337176c2c5860f10861e64a28863f0d6a066c9ee83cd295e4ecc0f945a1a7fa162c5488ac909c23cbc2d04a918bb6162c307884710ce210c3cc88411e6a181c31f912501ae29dc2708a8d143e0ff448f900d1e5e28441d9873f12492a362ed86372222535448f8f2f166929de53291111e5e2ee2535d3fd0bb631045fc8a5f1586494c42088431e6a1e647f4911117ae3cbc5da4a67814e28c68ed86b913be1c1ca494a0f842648ac08e42178842085c10885c91265275607892e32899266639387ec926710fc461819710de3d3408e803103f524768f190252325241e39888fd9bb62f0245fc17902ee2a62451caa516ea18fc5fc474f8be6479231fc41728a1068600581a113b511162068bc88377104455841a1834206ec0058971204108f61f683eb165d068611e80f7037606840059121169a0fb45588c291836104445f41bb888a002c5f541a1834251520dac3ef0bba17dc20881bb0c1e0d3c0da8e128b473efc0b241a1847a002c22288a301e218fc2d183a908621fdc40e81a10bba506c524866989aa290a0d0c23d0016111445180f10c7e168c1d4866908621fdc40e823d01e20684005874f1e4a237ca59474f9832530c2fa90f08cd30fb41f78a0e8b47108c99681710342180c5a08a31177a168c1fa85dd072e50a45f285010bd617543a78799108619a4309474f8bd62d041fa911103e22e6c09a871b268a1d3c2a2463f847a002c22288a3084603c4996819f033205c40d082ad044a0bd419282491eca2fac5e4863f175122fe26a9410914711140058beb14962ac4a028411075217748cb464189da4702222c00b13b608f422280f728a91116a2a800b11461114890800b156217dc32085a30c26210479a8fe9179119061fd91051e5e2ea424ecb4d05862c22222c6410b46002c222849d283222fc00584450bee08f447e84d5183523f6524924f1ed62e9a320c00b1562002c11e85f7093a18444208f351fd22f247b58a4b0c822ea245fcbdb09aa2f123ecc1350e3651623d4c7a90c25002e00594548fa317d45f8400b8016180c9f3823c8e9f197435786ca81a324cc306400b81a2002c4ce40d193d2002ca2a85f713e2494c4218799101a03444d692570d8626547ca80a723b6278a260d3352709034611e85f713e2494c42187991082205c27085db2242265406889c7082a4d1c06b901b1f123ffc80d8685055a0fe420d865f26c6029c99489bd24e64bfa068c2ad07f2106c48f80d701de278c24f84c107ce528c366830d01a23e4238ac2a50fa11bee12a829e838321143b7884710ce44b434b83ab0d7207022a3c255233a0de40b8891d06dd002e0059454889b107c80443c79f7e3ac21cfc0eb01de007a0e0d04d13bd034613180d083770fbc0e088fd23f61e5c0dd939083833c841f788fd038247ea005c00b13d10c8ea5b8a3a82e722fc1cf903e801708f420d800b21b644840b983231f2a029c1768999078e4f2435c85db13aa138455c85f5120d0f1e0b9823d0016) (ReplayFast.packedGroup 6 0x87c4e544a9870a38ea10fc21f13b64df44d6899d0d864c7c3fa8867274e274a10fc9db135a27144ca40a98dda12a47b8401193e2276c05489cb002244cc20389b5128e13942df899d2286271c7948391014e1e1c06b8e0f17aa243c02a40d9a72e1e1a054c9f113b61cb43d88011139612b42f382dd080e0ae4452899d128e26a42cb88930d2e104427287ef0fe21fd43f98f3510ce1dbc965912d0de21afc31386bb0cda1b6442e886110a21c8c37c89c71ea626f41f58763043e036405487868e5b27c439687b1095a0ab44e5899d128e278c20885fd01be4b9470080a7073a3d944de47b193e244cc396c01113b51c4e6d88f6f1bde1cf46fb450f8aea15e42838f85261508de203875d268a0c9a04fc09f064d069620386c90cae1d72008c0110dbe26d44d28dac808f3b0477d848b196d004600887b109ea3692008c5e7002218643118407055a49340d280bf13a613746e180470c66128c28782371b9e19fc33c847505f20454636450f8ac22372023c40704ca011c11b42659f760d149db423789ba25d20d2c2ad080e3dd4168811f02461b1c07580ef00661d6400f850502172ecc2da40478d4a1a7c3648236802343fc20382ad249a179c085863300221a9433f86790cfa4db417c80ef034a011c08a8c0713a506960d481a50bfe2eca008c10b0022101c156924d0bce09944e9850f223a1a0c46e872d208d143e08d81150c5e303a132c407055a49347ba82d10eaa1c4c1328f65046a1a0c0b4894127423f8c1e2850f1fc2273a4a0c91f0fb20e7a085c407055a49342f3810b0d921b1c3aa869f0db61c4c13282d113a61cb431291af181e24462ff846c8e5b045c08d82f91f564472389c6a70af70f2c22683c884cb08cc9b683c50d4d042e0088407055a179c3ae8f7505a63d0c05f8265064e042c226906d13a636c42bd8da70d321d046dd457b934626841c88dbe84cb198c119871f21a23e2437e84a326da03544e983c50c3613747e94011880e0ab492690ff0e2618a400886a50cfe19e47c7867d26da0be446081a901de011c1128117022a053c95e8c0709962732023c271055a101c7ba82d11eca1d5445982931fc64e840238dbd1b6615ec63340118e2618a487f82ad080e179c3968755116e150c29e85cf0a0a237431280111e460b44112811702360994036891f03510046156825912220b3c008491185a23d9486e48dda52e18ba396c2ad080e179c9a2875d1eea0c9c46e8625209246bc2e78fbd044a14fc60787d9024e27449d087310a251c4e20385e712221d747a184070bce24443ae8713268a0ab41938f7511ba41248d78fbd0e5a08946078db10fb2270439389d091bb179c46e49118eaa49a49b148dd855a101c9a2875d1eea0c9c08b8d6b11870f147f18d9e8fb30ab420f8ac08f63132c27289408eef4f549e994728c7f122c76a462f8d063eac17c45d78d2e518a2cbc3a71351162e4e183911391155e5128f28893b0ffc317444587120dd64619110859b2d0488842018b7a1dda0e0c6cd267d06ee1f692a6836b06d4511813f148906d609d813d1749031e06381a1184617cc2c581c117d606d45e4844502f20e3ca5e8a4b081217bc0fe8431026a4a6a0dac0c70342308c0e08beb0376292c0da8201137623720dac0c70376292c0d08c2303822fac61481b50b1617cc5d483eb0736175c4be8227133226eca5f834e8377031c0d08c2303822fac2ee93eb07de210c42687990ff207c4888925b026a4f8c5d48b0908061c6c55b41b5956206ec46a81b528a22ea45258201137507060d080c703822f244878c22838306840638c230b1630a4303837515620b3452582b712e213dc3098ddd038216cc584910f07662ea41d18db6859b031c0d0837515620ff420c8c230b16181c2ee93eb10861e64412911117520eb41839261059a30749f18911235a2d343838fdf0b662c241d58e3e86eb0ff461187b1149617bc1ba82011376165a1bacc230f62292c0bb84190b1617cc614863f0b7a12744be84ed0c2621040e08f3510562c24932855707660dd45be449d97520ff48909105093918fe61187b1149617bc1fe859795da18fc4228b7d0f2640347c583830b2d1ec62ee93eb28a2210c1e687990f6244440f88c1d0fb22ea2166d3450e361ac419e82cd1f6d105620a87271f012e9e26b8c1497230acc00f4b4182760e8c9984b0b88422f6a461c13b2661089e21f88c301d2227c453822707ba030c43788cd22792bce1c7835895db17cca124ad9875e2b6255bc3af22a10bae16982eb0eb92a462098356907b01c441e4201860e05841009023075e4072546c4c929710a26144912e94ef0acc2264a6b967e41f45b64a6787da0fac59a4a3186060fb449582a7275d1b567ca80bd0da92666078944d1186065c9c2492d860e0ebc119833b265e3f7a48dc60d185d23762f9858b0c1e21343fc923c818f031c451c42713d11cfe2648c2e8c5f08cc7e54597826a24b22a3cfbf02d5031e063945486eb1c842a3419b8e4e2bca063c1a10336031c8e98bf917fa162c5f885db09c2182c421880d22422d1c361939723b5031e0d08375056e031c2cb85f30b16176c31784e10c1621143b78843101a21044158f95014e1cfc36191db09662f442e2886582f21c9c2ab473f96a228c459f462f8b1617cc2ed8bdb186a13243058843108a))) (q (q (ReplayFast.packedGroup 6 0x7d40d882190ec20b7c797826726a61b7c318431b837e318a185c0c524e90c260cc8219080e1d842d182ad25fe106c7aa42dfa242101c11983b903a20d8c06282ed06120b7a176c3b922520f8c79842df82ce4d1438d81d11fbe0894185807f26c6097c8a94199976e0b7c10c912114c607d41d687610332106c10c82ad2242309c5ec8c3305da178c1818351187d0b7e5db81f504321d84890819908360ab448f80ef26fe0c0420387d9044a0b441158a63184e0e8c2f1831a83332edc0fa87dd075a266c10c8761224206c42038c431712298c6138bd90276178c16f841d0c061b7c22290d925ee085498e80e903322264112823505aa1d64280855f02d230e42ce8d5285bf0c0c53183f3158e44440ba82df0f2d266e0fa87dd0432448436f87310362310c5318bd9187e111409d8af102f235546bf892f20751f760fa85a323aa1b7c0d88c43187e11142c885b71cf1168e5b88ac686a307d4888879b0faa04ec1f981b10432101c18d9377063e08ac61c870705a20b4c2f580c50b460d42051c5d50eb2028a3cfd4bb0ba91e760f3833703c51c2603381e6846f17ac11b42eb811247ba0fac01103ea08644e18ac10ec249545ec8c4315e21e720facac1002208643b08c4303ea45f41dd8f7b1712128438441f584322b1c5ca80a72242298c613938d18862f642038bb707e60c0c1c5899b187217ac0fa875d186652243cf8b8901ce4d8417588188f3f0ab48c6832683eb08648908a63176e0e2c0538303133630e42f583f3184e178c62184070d720b2c6199165101a20543ee879f1e9607d461f81350b561404926853e972b08646218b95293a0eec5c481d10e112e5610c840716e20ab420d918d22620b449bf800721a60c447c48f9096e32e246138c431f7230ca5a0d16321552b0610c80111582101c84f8bfa961b473429688e68baf224c1d385d6960f4aa47f3487183c202249a147118eca21c43884aed8b56140428b4a07a802281a547c62f1f75281e0698645259d26ce07591dc92670c340a4913c85db05e4176485d881a42d20aec60302b9080609d81c704020dd210cc21918851ee63528f928e132c743848bd88f3b495436f844510b91c563dc87108ce73e0c3398e84875b0e24583436f81123d22161c3f5231108665ae8b7106de0b0c20e8f31075a2e9407b82190dbe1114318c9b31b3511169898b88875b0dbc7978b7086df0b0c1b78b7124aa0ff484f8ba486df0b0c5b8841d07fa0eb480680f727ce03c4a2685c9174a24cc1b7836922be3fcc7428a0704824e6436d43ad85862dc422283ad12422e92222c2c316e20adc1d642ed8276164431887270bf21114100c2010f1d0b0e5ae8ac705860bb45a0917d16e10cf62f0830721320cf409a870726090b0e56382ed05862dc41fe918d176e2c7434b939518fe36a2161c79d0e2a0ff416183ac8e2b1c54176879d077e2a3c576838b1b3d1c5617690930f390bb65ae8ac716e22d041768c27161a106c86d930127922c743d7869720e636a21d6cb8914c647d461342ed875a2dc45a08c27176e0fc44f78bd902ea4e347cb8c3f05da298c92b85e317290bb65db8bd9060627bc1c4841b07fa464c1768135065a30e41f3870f0e292e563cd8fef088a1f5439c8c74960f0e8c5ca43ad96e22c1c6138419075a436c586cdaf14c52c1e60c8db2940f2c1c5038597161936ce5318c271b5f165c6194c1996e20ff488282c2979f36bc3aa8daa85872edc1618b1c8f3b2b043ce4b7195822fea3cecb710f3a2fb25e5c40d23c12b062138760951f2b045474bc591b220a44e44bad8b1a418a5d2c73123e22f6227fc30509fd2d065a08b8896d74f1c1044b63875238525a0c79d18652bb65b5879d179d2b065b1879d17592ade34a84d10de50b06153907d24220b020e0c1c10ddd1be61f686f8948b419c1c04763881217bc8b794b0841b178c469416fa64605bc10645178a2e4732175c7d30ec60a941754a31826a1c1c2f5938094471f4c3f8843c93db02241db8f6893870ab44e149d582a207ea4e8c0bf044a26c403e81e6939f089408e49cd90c63dc24e4c3f326a9266e1f991010e1e266a4e1d44d0c7a108c07881850316275411290f4936f095491a94cd076e26da4e0c07d003d26de07780eb2906007a175c40705d516c62d881e4928305044a049a181ce4d824ccc39d2485264e1ce8ff69323051c0ab801e928f1b0c8b3429f86fa3c9c14f49418e1e09a20f9c5eb07e6101ca0481f3026a029c2a087551ee91b461db93508a9f1a5c2a786f10d9f1b4c367870a8d5708cc1de949889430f8c1f083bd225102a634b80a885b30d043aa82d88553128436886bb05521aaa46ec3911c751d3627e85831ad1153e3a9854f0e99218688289a883f3236489b9102833f0d9c8198e0f07c6067c0cc81f890bb1cc474348518e4e3a1a3d8c82511b11e1e2fc919e8df31be48b544c78896166491044af8bbe127c26384ae8e5b0e7421e46f9a42210f22e6c6030b990e3637c838d1f891be64d08399136d1bb62f285408dbb089416a46d987be27b2336c8dd08c9189e80d9349127a44c22dfc40f1461165e2f186c30172495c87c9164835706ac9bf4011802227ba10fc307068500463af801113e2272c4ed89ad043e165c4e2899120fa1fd443391e91325165e10f86c31f2a029c36e89b4843f) (ReplayFast.packedGroup 6 0x468c945831307ee009c2a48a570be60b9430788411e6a25920a1c31304760fdc2a482e502862aec91f88430f3205f4189823b05ca29ea0a1c31304760fdc2c4831310ea050c2ee823b07ee48fc421879927de04d43038549004e105c70981710b6221343fc907d0d8116c61dd85b082870c4c11d83f70a921dac01384170bba1b4c8ff4125862608ec1fb8027082e1774709818123fe039c59c404d9456105451a400184160824026812502861e2c00088f5030223ea11dc8750c0e286211cc3bd060e095491a823b0472007c07582b31ad528668be8760942f167c5a44a1597b625a43208a2e940307a40f0857f21651dae2c48b5289ff1e640bed257156104e62ca83ed208502ae4218799280602d49f78139015605f43b5884710ce13fa4f9caaf24ad279e30988430f3246e44ff49e5a8f6023a4e0c307047629dc4c842fba89a062c0c2863d01e2108c041808905f525fe0788d8c86470c8c5f549458e6236c43938a2f19f225a249fc18119d613844f848d1818e276a463ca2b0c122cda43ac9e91e5e031c0d08325864a27aa431d001273520fe03f825700d920de82788428eef4f543bb93d311a25102409c47b1dcd1fee6618c5f0aaa32b23e7c0331e711e36615813d14a50c962a48731203236c217dcb9106490ad615a82fa8c130fd42ee81f08b7b17bc41f89de8b670ab41ff9208894327a479780c707ee087417285490e6206a430384a10b7a443c2d989e51abe36c42aa8dd110ea17bc36a80650dbe38722dec99d132a17742c484171c2606044e344a1933a128479a8841283e279c2de910f132916f62f985490bba48fc308909109da251220ad0bb03023cd44209115281616f43048414894342ec95c893e87b30c041ec43f7843a0b940058ac31882308c7dc8c2e850b28bc5058a5501ce1fea0a9d1c524ad002e10e800b02a6176c546828509c230d2142c60709e23692005c9e902a60874172878d00160eec1fb87cf213e3dec2508a73050a2a623e7c9ff14f647d4564478d82a6468c0054353882e17dc5328a5b14aa1654073903909aa1b5c3e7415393d206843c6821d06a60eec0a988f7278a30a41148c1a82a714b40a9917f017a030c43789b100fa07821a9c78d03420b9410e91a311ee4f14409859518760d4c114897e9027105c4094805810627023d0cab90dae2b22004c00903cd1e361728ab08eeb13a43d047678b2a2d52369c0e716a11b068ff80e717e11af6091811f0d57016404846378bba17644fc456fa23229221e8c083003d0d4e2768774843b009c5b241838112454a013caf105ca009c5448183043a0fdc84f8c3c843b468c47b821d0bee183c422876f10823cd41dd83f7143e0f4484f8f7b07c2102c176820917162db456e8697072a36441a9875087a317dc30788430f3215ba0c1c3d111ee060a2b7cb2b24ae2df210ec5dd0bb22862013c027043a0f462c48b76843b0b94578802707a22e2c57891a3080617dc5ba84110ade183ca658843109a1e643fc86bd0c6e06048d1856f0c1e21343fc88430f32224c10e8f2127ae04d405386ab15b9087650b8a131402138418383b1116a087450c4637943618dc7908805077a08cc09a909916d11af62fb91a30ade1b04307463794362b5c1d394bc87a329f45438a830b12468c4f985dd247e210c42687990ff23c849eb8893026a029c53486ab14ea271453f402785ca2a2457888f7004e060e2ca8b82812f0ec40ca872b06fa1a2c2bc402797162bc48d185f711ee4f3c307884d0ff2210c3cc88411e6a15240d8863716ea0f4478f8893009a287c79093d7100a04d409280a7004e025c0c186ab0f1a231c3b346378bee4f3c307884d0ff21af45b78a150c6e2c82360c84d0ff21af698f8b2a89ff1a5455b86f10d7a1b0436984ff106d204ea3b91fe85cb228c172881316ca44ec5ba481395e20b9663f8d7f0dbe313c92a8baf17722ed436b82e5166a0fe484f8b970e622142172cbaf17721b5c26a85f524aa2ed41fe85891efa2ba47b8886310d61f3440982e501ae473c5cb4db3a30a427a6d7c727172d366e38283109aff31fc4518b9c9aab470c5d74c4f98fe313a3e7c8130f9d354e1ca914697bf16245ef4c7f98fe44ec4f44d218e4e25a267cc5f30b12471c60c4813903a204c799860a996f1b5c5f84c7f9146031c4e5841d1e62181c4d48f2f138e099c12581a113d61cc42c487270b6e38e263ac4e92381313e06389bc933717d41f785dd133530f63988db116da1c9c5c34c39871e2db2334d1190cd1295e2c4859514ad30665ad8727167d2e56611872717912dc6264860a961b17d452a49dd8be627720abcb0d02ae2c340c7808303c52bc606389b4958335d48e6499b89aa3f9248cc3ed14210cee2cf85951815087611983ff06763f7c09a8707043922662ee89188fbb00dc018811c8f2f0c0c209938b21411a167a5933d26e9197e04181d9253109f613e8cf88c63061c9ad45a38492452a184c3b90611157e1ee8fd88883001c00181ae87730ee4a1f80468773120c247849119490eb60308fd120150d8e6978d210372313a1a8ccb7250211f46554309a76a32d216fc03f08ad08666f08df3090a37220fac0052431066610c840703320c240fa82ad088203c42118dcb251e197c17a92b7018a0894342825700ce4d8c61e809f0b924fb20fac3090332)) (q (ReplayFast.packedGroup 6 0x4cf41e8460d8bba176c4fb45f581a229ea26ac41701ce133c9a340ab89aa17dc055860e8bdb17dc48945d188222c5a11dc0d1047516fe2fa89268b63495c5d445878bea2dc2055c0ab19d5135e20885f716290d3e06889fe8477000454940f790ae05b2068c0d101ee27a492a88b082fb000459a40d182fa45a4068417d93d2107411d834f0be603dc0be43d187161c9c5d6434f8a9203dc1a3894485f70e2c3938796857f453c3f740f781a22bb407b82bf05f62f5c1e88bf885f703442198aed057e4de407b80010e1a0bec8e7863d087e06343a780e923f224cc322801f01063da40f183830afe0d3a17dc001178e2e4c59d8a2d25460b861ce9250857f03dc068860705c20bec15f83d117922cfc5b6858910162f6a1e8d1cf087e06341da80e912660f447b442bf85c2181c06880f709ae0bec17283f30bba17cc5e08b4717d62dd44f6858901720a9c5f88aff099208b43058f9d057d135e17085f301ee034426b91cf0c7a10fc0c680e91266191400f80831ed2078c1c1857f297a48fc20792c3297d135e2ee8bc9167e4ef4a0542e18be603dc06884330002292c5148a2f0b0e176c31e8589084e0b8207bc4d701a22bb430385b101ee2d6c61182fb1212310439f832d0bda4cdc16140f789ae034400080f712561fdc40e8aed0e9e246c61145b188662bb452f42fb85f625fa2c3c0d10866292c51d85db0b1219a226bc3470a92243a07bc2e501ee2ed2209c39d29790cb65ba9255170d0ace2f982e5143e2e045ba8b6d171617741fe84d50b121c9c1c58f7d0c162b744228697278503460688f95014e464c09a82b305ca0cb42c38b8309ae01543b591d50825135e2d8832d01a230b41598b8301c2135c7ca80a70b1246f22d8c32d0b0e26122c0c4e3174d0ace2c382b301a10cb62c380d1158203442c38055232604d415982e50b0217cc2ec89710b62182a159c0010846464c2f788ad0812492c159832d07cd161e2df88a301a202ec4dd85868b7f228c068839905ca02ec8c991e31f2a04d40a280bd11ce0b6c7bc85d917f22fac2df8bf088272d542098bd28b7f26ac2d8d05128d9104e15383eb070a288c21e82690fe21c1c3e192e713bd0e669f3944d01e217242e8818b030a21bc40189d5003d050e92f8799108616549f48d68824b1c3c0a140d1873204940688b55238630b2068c12501a226121ccca5b024b0344092841300020e643cc8843283e17644589255183e25ba209c12501a20fbc2ec80010732104c3cc88430b6223849888b508b6342e44b99288882700044b38d5516690e6692f896724822cd2092c1251476495484980d1128a297a092c1250b62103c50f42c1876e4672092c5d92892295c0008125145228ec2ec94490e9e295c30788450ede0ff48c68a650e1e43ec5054125800228a4a24874f26e2183a068c2c105ca0e642ee83f308263d140c684210be203441da81250afe183c421879903e204d40f080891b65049621081248b0f1cb461b40d188263d142f891d507320b040688b8317ea103c306441387320b0406885bf05ca0fcc5c18b5517a60a9c181841324aa30dc60585870fca21022dfcbf505ca2e0c5aa85bf17a518369df88988733034452d42c181a20004a2482fb01e21d3c52d85dd1762048408e84c5014e184440d932881a3176406882e50582497c1f987990fe2210c1cc86c124aa1d3ca474399a83e0b942ec86d323f218342168f45031a0e642f8860f0afe164c35a46d3a3aa0b944958a6a8d6b0dbc580460d92562da483e8b3a8583176416092550d690b061608a5f1476472c20580d10b630b941f58b0d0bb20bf61ce93ca85830344000941f108621343cc87f91422360c83e8a1e81a31764a2482fb01e21d3c06882c105fa1b4c090925f098a46fa160c0d128921d3c31e80f105f6176436085b105821ec492f87990fe2210c495860d17991ec60008b3313e62eaa2d8cc2305831764a0f88430f324f6408e40d18bb216c4a24874f0c7a03c417d800114520b0451a8a2d148e0344527478b800228a23b5cbf524aa30da396c5f30a9230745fa8b55277e0ff47be8c3b004e2c4a369d25500022ed217ec2fd0b0249543a787b11fe90bf62c092550e9e0b9417d944d01e218f40b88121098a182c420882b05fa00046d746c180022fac5a38b9d22061f445f887990992210c5ee860a8d6b297c2c08669961a292c50883fd1efa29940138a0a8b632c3492a82fb289a03c431e81710242131452f85810c16210441582fd0adf1c9c51742e19496284451d8a55143e1324305884d0ff21cb2160cb0d278a1604090811d098a029c3058843101a292c52a84af148108ee1da8b0282870e2c9ba4125831a0dbc0f38d9901060c3447840e386060e2c5e240b58cd215ba026d323145d009e36184e105c2182a000c31304760b940008875028622d41fb85490d690006189823b07ee009c2c48000804f0c4c43a8143247616c49a286b9116a1c6c201823b004e105c0ad83f70a92177402680b5054e41f41f682c10fde1f9411592fc816b10545064001862621d40a1923b0b6222d411d8027082e14341fb85f30a9206c48ff860f1c26038c4208843109a060479a87990ff2049483e8a2b118e500c05a8000824b21d40a1923b116a049450645b190ea050c1dd924707c22c0a0beca15167d050e11d814310ea) (ReplayFast.packedGroup 6 0xa9c1819176818702040be807500020ff42f586a504820b0c1fa80c304fe2c1415dc5dd0bee167c06d860f108a1dbc25a8d89062a4daa13fc22d1f26362434d8c1281870b0c35283fd17462ba41fa85dd0bee167c34d860f1b1237a4421881d0b561e640619403076a106415d900d04fe212410e837b082e0f62161c70114521a943808a0b1f26299212fc59f09ce17cc8ae83d082fb03440be8ac88477022415182990cfe3ec4031849882fb097c03a808107fa08ec1f8870101a227fc54482a702fa0efc8af8b031532102c18187bf0f8e0b0c558417d81a2020403a85eb07fa08ec000817c84bf01d42f5808107fa08ec0688001231a05f61208ac90f7229ca03ac07516aa05f47ca80a7232604d403a8b4d0a322d220bec07502fa050c03a8a10847b0f7c88540ab8622360203ac33b00ea1604040807501560cec00087631f2a08f412f80a7115e0fec5c1918d272a2c4a12fc07504bd08f603a80d1157d02ae03a80ab01a208f419d85f714b616048e0433b815601d44c2423d847a253a188cbb1045a2c4a11ec9f923862aca03ac0d100ea0cec040831100021d8c7ca80a7232604d41fd85d90b2a2aac2fb93b1291e210c3e9823d0e1e46049d883fb160a46345bc423d97420874276918d0f121a94571806f04fe1a5c0ee8de880eb0cec040831100020d4c27485d90b2617dc30588470f0a1dd48c981351f2a029c03a85930bb213a42fb860b108e1e143ba80a707f608f48c68b8b25aa2e0211ec5930bee029c11e407589d201d41fd821d231a2b9c96a8ae486a70c4419d808101a217642c9800115262b241a99193026a135c423886709d20fec5648a730d2a463437884b18f422a2219dc0ab12ee0c440559193026a3e54053851912f90c462ca80ab0676000406883110286290219dc33b0bb202ac04080d1000212c42fb877509b613a42ec860b108a1dbc42388670f52299450f870f0d2a1d4c378874b07420e2c366872114163e9c50a44db89d21ea451444b18bb213a44f3433b8156034400085d927f6183c421879929510c465108ba112c62a2c2fb864085fb381c73b42e186224252004c00903d1097e0008bb081570cec05541398bba17dc50081e7026a05c482a860881b717dc41b860e81570bf42fb8081000202ac3b191931f2a04d405380db027208f64dd823d113a097c61d85191825097e3058843101a1b0c01384b11626112c582423d983a300c26b8b0882733e548c9846100fa0efc14c82a304be1df206dcbb1175214645d140ab8156036c53281431875036e05582fd0bee020406d85db02a61b0c01383fd14b6282c38783bf22be28bc1c58e4681b702ac17082fd015602041fe80db027228ba06dca5b0e1e08f4505918d01b508f611e9163282d02ae17e808100022ee45d883fd145202ac84f8b96815717644768ba301562eba17ec08107fa034400084db23263e545498135014e2ac42d88abd1eee0bf226dc0d101020ff40008a9309b6457c4ff8abf14e62aac0a084d689b70004068863715262afc54c838b060627fc56489c90fae20741a9c5bf15710bf61f885db0d86138401387c90c16210c40688250966171428d82fc82a717dc2ed815285fb2a048c68a6c85c3050c60e4139876a403406dc353143d030e5da8415172d020609c8081168d00962718613108e219c421880d01661b0c47784b1237a1e2435f93a700490206170916902722f74061800101a20b8409c808127a246dc307884301b62fd427180b3173a1c3c56792b481b720944b0896d12d61c3c26d844b287624dc95a402581b60092061c13917d5020609c82e101020bf40aa906b018641645ef42fd810204e45ee408185c245a42e8813927a20b8406880010ec6464c7ca8135014e118417e85f70c1e210c3e98bf50a322e641f8870f23022bd40408bbb171e3d6a2e8c2e1027203440008a9d17362f942fb83f10e1e523c421876323263e543e9813508c2460457b80811eba2ef226bc70f07421a6c5a09180863b1c3c1c5868485fb2a7c28c8a9a847b0fc4116831c82730b8426b84110bee04e48b4823d0bb60bf41f5876712250bf609c84d705c245a411e91931f2a029c09a85d0847b000411e8b2f1696176417e45d180022cc428c8b2c89af04e42fa44c9832a3d2209cc2e109ae176c1f6800122d2174409c85ed0c1a136c2648c048c1b10442fb880e8bdb176c17e41398bb60fb409c8b9f0b3e410a09cc5db0271174617091931f2a029c09a916909ae034455f85b1955614662ed84db0896164c2d888430c16170c2e085188b632034412946a85fb104417e451d9836037c4be44d785c245a428e800107da2ea45ab89bb09ad14760688ab089ff24c449444138be6104a26bc4110bd9133e7958998882716244894387876e1bea191c48719650c761c3831c85f7105c5ba418183020bea0c3c18712650bf62fb82fc85c30b841918beb1bfe2fc21a7c5db15190b861a784cf09ae0b8450b841285c3104427f859f05c2300a27fc3ef0bba410a26bc001166a135c2cf8ba289af17742fb860f10861e642d844cf869e133c2ed8a4a899f1e2c2fb84d7147a174430894d117d10d3e068860d069e147427f86110c1e2aa426484cf154d13fe42184ff14f5104e20885f708250b1e34b83a10ea21d4c39286cf0e161aec37540e581ca05fc163463d9e96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25da11dc5f90dae038426c903926c21bbc1738f710de24b5c26186910c921b1402b885b04a108a673d81dd1c91087686f93f882df03740b74211800230ca0f9c1f3042203f43af80010dbe13dc621898b20562e22108d1690421085e0008bfa842317e45ba8bf517d62ff4a3b84fd0bbe127c41a936083e707cc5f882110e0230b2108d193026a1d7c000898b1886309c5c48b5d0bbe0fc4153937b0f8a209ca3641fb80022fb20f9c1f31f5a30b20f9cbf1117a2ae418e8bd083df154452f4001800251520d5d36323ed06461db8631144a06448d941a1855a189a0c2c67f06f9054e95692cb1781050e02d81a682730fcc9704137a08a43940fd40f1957e3f9c61640e58e4e2f02063cfbd18b60194108402785b6084a010ce0d1f7a002e032811c8003002c0d080c713d60004063800b004223442ed893f138d008607880010bee031c00589db13e2176c2c480270016031c4ed80010bee27c492988450ede211c43388430f32210440b858909c2176c43a89bd114a04e4890891f0fb226544f1839f28124ca487e80e5004204dc05689a90eda0b1a09cc1390016234209cc001018e002c4da834f13c5009e4d68139004e218209cc0c713b616244ca8153135903c600580c71396002c0638001034227ac43a89bd07d6276c2ed84110825000600580c7133a27a420e813901e251340c2800103de06aa09cc139001627a406381a1056e0c9209cc00b018e050c0f989e88003002c0d0813927ce513410b85c90b4224bc7c58001204904e6005841d02720fec8c99121270a3efc46d86b123d507be0f781f2830b181c10e851f09e2061210ec1ef289a03c420d81ab8016068406381ab000226f20f7c3130016031c9f385c9289a03c420d81a10c0e0ff40d58b0303de12f48af82410ce626a47c989ac83df002c0f741f38016031c11d841d027206841fe8b0307062bc40f789eb018e26940d089dd0c0e276c4f1858905f62074420886b0fc2205c7b89485124a035c8af8f79138e40640b88303152107be06389f083570ab448f81aa830b03b47bc805b0241050e09c82e5132d039e00a80e682630ab420f891f26fe03ac0778645112d036e1968a88816b063c0f14025878607a2005c0b50bba009400580db055a270c4f4941522fa106c5558bc31746237c2fb8415028618449bf8c0d1816210c09885ab0f3207ca06dc00b016a177401280db07f250545bc8c13030a2aac1148c08830b2f0c5bc92551efa1b7c4828731181a099c5828727199d036e00580b517c22de4609899b1811002e05a80250016270c4f4941522fa423c35288df0c0e167c06d861310823cd40c2869509e2377a0c2c59f17b62ee458f90bb02861a6c6208c3b0b5637a206dcac91532097c549400b816a27a40129415030a036c2cf85dd043a139c34a86131082210c79a8799001617dc20b93470412035c0b882ed023a029c0f7813503c20efc15942ed81120ace3528da880172a6412f8a9307ee002c487425f8b3e139c30988450ede210c3cc86950bba35cc1c5825f28122afc3a98a3115850a162f585410a7614f210ec0b50bba2b2426a8c3481b7167c2ee8b8b043a2a245b684e70d2a0fcc0a18ceb01b62e0c61e8171026a16ac0f28de9077e1a920c2c59f004a27a4a0a83f9084e02d42ee860724aa10747be81850e9e1cc458182670d4a03b41c18fbd050a0acc27386950c1621143b787530e0e13c47ee42b3986a2f6c6208b1f08ba1a6c1258e2a850b02d40f582b3065906161fc841d086e3de40c5818503a6273a073c3bd1322456a05ac025224229941428353067600944f4912105da02d436f85f7282a181c50f8a2f14aa0e2c36b80e706f60efc2788ea085db00948908a4a850b0d4c10e802513d20cec890941514523dec1dd83e105da0a121a9c9e906760d4c01283f9231a080c89094150c0e02d41cc82ad08360fe48c6917d282a17ac11b875526fe3f5409880eb01de1d6432293670c090e662fb8a5b145e282c387859522e221fca0b4353804a45f48908a28867700948908a65004a27a41a99121149627fc01289e9224202d45868607286e287c52a837b01ae3de419d818b030a08921bdc6d726c2205c4e68a0a86a74484a0a85a113fd0cee278811e862b0ec44e043118b22219204fc3e5013d0206006808085f7176c2c342c381de20fa0c1c3bd03050aee2bf83b884ff0fac4c942178732085a11dc9d90021060620882fa82fb03142d9413986261282098c1311b35031e0d880c681870ffca334081802a200a03aca1f0dae2952012c0251692020403a80250c0e237c2788b5b0b3e16ac6ee4081810201d43808025018628442ee83fd16a22d345468415167e460c59540d188ba223a061c5f5004b030c068802502fa17dc4bb8bff23810346012817d0bba17dc061859f0c1e210479a808102720ff463a808101a2463493c413980ea17ac04083fd02fa17dc0128c750186000412089670d4a05f401283f502720aea012c08100ea1c045208081018605f403a870114ca1c040d8859f0a1a25340128a4a827308b434d8d888187030c0448081077e05f403a870100020ff42f58b0322be4034205823b045640dc16181810bba0fd409c8a010afe04d406d418184fe289c5ed8a5d0302287213fc27f14510b0e2d5850103d2417c29e427f87e2292c50f8a2f0d86) (ReplayFast.packedGroup 6 0x18c18480ad14aa27fc52585f90262287c05b8a2f0c7a2902098c27f25622682056c001033216bc1ce83eb015202dc39880ad0bf6237443d92131b622f445e487f10aa6178c24f87e6816f00040cc85af030e04c2056c001033216bc3988a990e4e2ae43368eef155502a61ce83eb299202a454488e317022df42fd887b099622849098c3d0fea1fcc05b80ad02e205fc0bd88670ede1db41b7854f15b902a6a64839d07d609fc3f787f10fea3cd43cc87bd10ce0c742fd88dd1fce484c7008bd1183605c4450949506de04d458881e30d2e02a4037926e863b2ae430a8aaa861300040cc85af073a0fac61a8ac91f2e2f6c0c3830902622e2a184c411242903c6031839d061203c461b8a5f158605042f0887b1ece5022078c0f1064a0cb44ff8a5b0822160c387831d145e26dc505888b226a43ea196c39d065a10442fd88dd10f61d343f78f350416035c48f8bd2865b2afc55c8ab111b2178424f878710450c9650f874d170503c613f87ef0fe21fd479a882510ce03c452a8615148103c646c80f08613310461d874d14c9018e00081991c82445c4e187311f7a018c2d78303061230bc6068b870627185494e827e86131b7c1848b6d16f20bec5c0430984fe1fd43f988670ede0c245e1861517a10c2639383d10dee3a1a181cc4118262f6c61a82fb8e4e3bba031c3eb05da038c61b8a5f17ae050403140e381c628bc0558a5a81c70bec13f8b6d01c62e0a17dc7f10fe620943b788d917a60f4460542ed98822f6c61d80e314c904c648f839f010604c2173c22502450b6e59a800103320b6c720911705ce16bc5ad8a11167e038c5aa42e79f7a2d445ad87311692306477742db94f600041f5819908220b6c2d78b5b16be2d3446b8a1116a217ec1ce85e30952132c43d921327fe2cfc3fa87f302e205fc0bd80b7015a219c3b7836f0eda153c56942db96b62d543a68a1085830b6c98f42bb9b4e1d0c6d442b78bfa225214dc29b29563aa475687411e350a6e38388391d523c4c3a38eae844745e45a4404786120aec1118047090e3b2a111c49327bd06860008c1082df0644013805524aa10140b782ad0836463445e81a108360f9c24b919282df009c02a816f0445098e537825e844700040c8802700aa4b048c98f95028a2894111912b04c5088e0c8919303b6088a131c45f0d4a4d4c36f8df48447009c02a84fb24aa03f436f8a6f000225744bc898912a222ac4c04191804e01543b0816f8bd213d48c84125905e10aa013d1a3004e45a444d84f517622ea45dc829b1745009e013875f056d00e63988db0804f049401c82b7004e4df48b4816f153202ac55f416f9f2e3e54053802726fa4fd45ed896925ca2f42092c039056e009c9be8aa522d22f0418e8bf48157049489a892a807345a415b911701562b240558039056e445c0c891930ec604d41608a7b14e605bc55f4191804e107c88b85e90a9210141568f2903fa064409a8abf073a1c3c11188790fa60bb49c942238b061c3c87d8a72815700e41ce83eb015626348fd87ef1e6a4b2c61a40ab8072088c15b826316aa1d8c16080aa84c700e41118411073a0fac387858308561fcc3b7875321f61a5415b876305822c12111c027083e0adc2f48549080a0ab41118f2903fa09840c8813505ce098c176c30126fd0b9e2fd839d07d6261479e843101ae307458987f505fe139434b886724d9098e208839d07d61c3c18f87d3235100e68b48bf500721c3c2c18f95056e1d8c1609193028a1024013841f0bd2152494a86d924961cd417a835d061e027434082630a16175447f86192956434436d42c1804e09548c98409083e445c2f48549252a1b6417f830f0d020b048718f871fd60e1a01cc2b7004e088c7948bf50e1e15240c88261001e107c20282ad061e1c0c19590c11f0e00e438f8e0b15fd064620f936d10b2064211dc001163908a60008ac682df1c3c2c1915882a300045ae4039848a00e40a8834a804f009c173919516ca0b9c8ca80270452259c3808e21232a22f45498bb102de2e5a114c2ed047615241739117004e1cc48ca919322d22ec45cb85830e4e0e4411442ed85ce009c17d423b85ce009c17682fb06060b9c8ca80271526299c11d430385ce009c79480a7232a2a4c20785fb01ba52045d484df17450bee8ca8b9c85db0b9c8ca802712cd0b9e01391a303e700045db408b8002022a0c5c00117b1009e0f982b71c42445c013919322d204d45ba83eb17062db4031c70f09fd009e15b82e703e6464c0a28f9522d210242f486010a92009c6ba924b1c1e02742ea85bd0c76142a013d193028a478c7ca91690bd2445c30083130a92088c95980c103161b7c25180270baa018c032850b0dfe103c2a4873105da0c0c1c28349125607743f78d710fb61c9c1ab854d1ccd0bb65ed8bd1073a1b5c25b42e7856e07cc88b85490e62388447e42e58d861be215bc54900020adc3b042db8fde3cd496542c78002037c06e8b7e856f22f45d242a780023332133c0011711097e000898a847717eca2941f383e608ec12f94c9081231740538b8b12be2a249728b8084bf00041f58a8512ba17ec79e80df16fd08ee0f9825f232604d48b48953081e0fac55f8ac904fe1c3c3f787f509fe1f3440b886704762ae212fc3eb0bf6514c4c69169130a0e7413f870f0b061fcc3b787530d2a)) (q (ReplayFast.packedGroup 6 0x2ed43fc919514be0fbc96c427f90a22f44311827e81571b5c4848415185a0e443938bad015622045d787f90bce3d3c96c83ef14a9089e0ce875f0176445c87f822706f61cc42168909082a1634984442da1fe1b7c73c8e4106f63ef487f86df1cfe1a940448e6308fe324220ac6d717a1102e9c7840b1cba125472f440b88fe120473a42fb8ebe0dec72091170ebe02ec87f819d196e1b7c1138fbd05f616bc39883871e323be43528fdb01123b6c23a8cc8870f03945fc437b8b5a02d2192c4d109ba2f8a17dc75f222e39047de819d17e21cc45fc80e51ddd06760ce81a082af179c31240b5a3aa43fc72091cd031e055c28b80e9203e142400f8805016a079c01e83c30b7242fc15fc33b0af1089e34a819da1fe052e48292ec81b71c9c5e140d18076048a05dc75f017343fc0688b8321fe2e0405c801121fe2df424f80db21fe2e1c5bc845d0b1e134434a80bb0816031ca0786231ba102ee05d83a901b643fc5c38b7908ba13442fc814b143e0fbc61e842d08421fbc25f836682970ea487f9133044e443c5958b6d16ca490c0bc82be81b702ec05c80d1002243fc06d85a91705036e87f91d5280e036c5c18b7d0a02052c50f89c5041a2cac5b283ff0649036e8248b8281a302e487f89b506f602ec87f80db05f64754a03819d280e0344509437b81b60bec28680b900f617a43009385098252d47ca42fba1fe2e1a155c3ef27b5036e06d90ff1701036e27e80bb0172036c0088585055602e4008850d21fe2de422590ad143e488c26342ab817613f42fc80db0172004417d85490556003c21f80ed1c1e4c3c09042fba46e3d42155d0ff143e179c8c991331f2a1b5409a8b2b014e251c5b2419d871e388c50f40dba1fe2df205dd0ff16e902e60ce90ff04062e041558549239602ec06d840b143e2df405c8b78855743fc0ce8e4116f22e045be8b870a1a445c225845d1f7a2e1c5b687310d2a1c9c77b8fdb1d79067687f819d1706390488b90ff0b5e2bb47de873116da2e0417d8b86833b43fc5bc40d19872388a05cc3ef01724c9c00840b9a22e43fc22580b916da201c43c83910b321a5406890ab170e04545b240b9901a1f4c22584dd0a1a445c2f190ff16da2e04257914912821a5405380b90d722d94595804125d21a946e341158b5a055a07ac4111e75002608a800881e74c0c384826c819308b40f9409b815e054200dc17702f22a5a000c921070e026c7bc841d042a17247cd801b006e13341fd9295000203cc15680f48003388420e821509ee0fec7bc85c9252a3e6c36f800126e6032424b841506f6132c6f1409b899a0154013841d07f6067488d93250b923e6c7c58037119a026c1f382ab086d13367108198870f388425440f5883a0fec07a8215025a0f9a07ac41d07f617247df8f8a81930d7408184f701920e0c7bf838681931074512835d020613dc06080c90b9a03d46db80d71ef229bc8e493f281eb0d7408184f719e203d41c3c6df0002378a1aed029070e13341ae44d5842e133c1ce81f2899f022c12f44c3866a0f2a25ec48708ea38a2021c225003e0b547e68042896f0f7498b407983a6197a025c4651f46217a011c47f004609d403c86511002012c3bd87791f8e1b84118824f0f2e3e82209c4890c9620cc2094131826a04c225ac3ef254d00060009352888b0004222419980020662008c001002112a60008ba480a3000402844a180024e3224cc0011509125e000898888bf000460b4415800225e2209c0010b4d0ff60008c3e87ef00044fd43f580022ab21f8c00115410f960008ac487b300045f343d1800227ba1dcc001134d0e660008a36870f00046184385800229421bdc00113010d760008c2486af0004530435380022ad21a7c00118850d260008c26830f46840aa81870b5e02f4485880503c50cee7c68f8e865b056c38d8540864b1c6c142431d9a86353c2398d48861313742688a4285db25bc4b388d512a50b6e04c811526b905f6002800302fa040213fc45d09a23b820bfd0051ec905160a28e4110dd034626880d082f70f6c85741318bd24962056c08902364d02031c001033202b403190ff176a2e1c6208c0d062630ba031c0ad00c64a145da8a5f073a494461140e38d4a383460740ad80020664054c0a921fe445c0318731015a04c407190ff222e501c4cc87f30ede1fd44338601163613140bd817f0d8609fc9648c0882ff2f241e88c0282f70e742b78bad148104c688b82ed222e39042d78fbd060502b605491170e6243fc7208bb91f7a02b2054c063026205ec0bf80a915722ac413fc3ed0bc6132c05c86c3093e12cc40a87f90f96133a054c39d082249443a68c1d0b5e0e742fd83ed242605c470080d70822494425482b901522f243688b091b3a4e520bfc9ff082226643fa886714aa292c26586c3259229020bdc06314522a4c20893a5175104c60318ac917722994208839d24a230a2078c7311ddd02de0008a6280c700040cc82db00c62ed451480b7152617ec46e8b9702622d940788bae8263247c4db80d715d20e9c70040f188220fbc58340b797722ed4720911713863ef439880ad972e2d9436f8ba3175e1c9c36b910c80c700041f5840703320e7403180f10b5e02b49428a5f158631046178c230bfa3ee49a788a124262e1c3f880a702e20ab43cc8f7505a252541759086815b) (ReplayFast.packedGroup 6 0x4d443842538072096c5f088bd034217a47c58001068e14648828977181a274c2c88aab02ee04d45828093075601c441e835518b21e3c20b902f00d2019c79a8c6b18c64d5c129425b981a068420491431556096c1c989d281af304c06b8c0284b706841e88b05084e17a4606802707163d3c18e83b701123e548c987631746302c4858461073a1c3c12d829f1b790f4621381a10bd23034204914315560e4c4e9838b1e9e0c748c98b491746302c60181350e1e177ca36882923010e4e8b08b62863b061c0134315862a0c746a184931a8d0c7624684871a9d03e67de800d001e03e2104c1b70021070681e801083170e4c5c64105863a04146a6846f1a8d041623c84851a8103660c5944b2889035e213810308224aac520819100220ea4272810501ae0362082c411255629042138103032200441d484310fea1e140e0810507a107060088b0500e20822082c4310fe61e4c3fa88670fe220343e187ef1e6a10449558a41081213940e081050d72088c4ef91f7299a1c1c1158233178610a45d143d1875210c43fa878508224aac520923116f107060ba8bc302e2139420f94cd04aa2b645a4822314ce07049bd420989ca49f2082c209040a170c2dd84b3014e0414966834a871744cc0c842cd9786274c5f08a4110ba302a15ac4a30d660ad2153c457285e1152131c40d1785036e0908262807300e406d8c0c8317116ca22847108fa3942078c18b03325054078418b8332468c0b740f183161d842c3825f083a02dc254844307a203c430192f9054e16940d042a7859a0d22078c38b07fa0a9c0bc80f0895349542544587816e08a412f808b03e60fcc250821125c20d222c2c1b119da33cc6778cf503b2104c67244998bd2212c0fe931500b240ca159c69705650e1638d93ba856709c41594353a5960e12163cfe112860dfa070c2c7093203841a944bf8fe21e6425f4443811607ca134c2691ec2110a2c0c19904bd15be31784688a37146c0084553917e406221fccf519e21214677442d9bc6375c23d8c72882b31646ae847b1ab50c0e398830280f301f403c435186a210b420a843f1959006e00d8c408aa33a1c3728e728a9f0a8c82b82988a97296c09f8a288a3f18b44a4451b82d206b21d0c1f3074208ea28cc75f0331145e73e86e51cfd13fe2f3819889f7107c89c44ed883e2912274c4e311d5139e33887fc89c722dc01f8f3e824b2ee409d812489c3338477484ab1d69135e26b8d411a9a12246a544d789ae35442388d4689af11f426b44db88a63f3490644d788e63512266c4cd09ae3c1c2378ed889af11e42398ec8899b3b9475e84851ded132e77a8ee3090a3aea18dcd970636348a263ce8b1d2611d464d44c18b5223041b89122859b178c16644138a22104a25fc0b725a20d22257c4af1d163a342478e8e895f12bc74d84851d4d12be24484831d39125e1d7915685b305a41e58d3e85071c6c16c821f079109f624b8b0e84ef27844d289ae84eb09dc6268cfd04ea33ea13bc27d189209dc623427d850609f224fcd330d2a2b6a24bcadb14e110fe2168479197910de1d492a4885b0d4420a848f08ee32ba20ac4930922204a1a8c3512502125423f8ede8173103c05c8b8a85570aac614423984722ff21f2cded18e606e46b1437b8b9642c21bac3a915fd0d8e1d49140843f0ffc10f4359871a41044dc43578a963a62124c2491ff2233c446431598a231542428c5686271cc46d8819b83362c620dbc363036e06cc0df8d5e836f31bc0db8c58862319846e642ab96fa1b5c60d424b80a23102124cff90492121c2378cae8493329423d8eb6847332dc5ba422791ce383a100d07f2321051603e8083023604646448804815328e40548a5c81e3164410040a98206089c0088051015203c41ab843307c903c6028916900a216bc054854913fa294c88b8e4117b63ef40788a3e815301442a48203033245a42d780a9116a056c9a2871b0a86483c43e844103c501460a28a651876014411c89f1027a2d8a11cc0510e9a2ee42c184fd11ca08e420183ef08222f6c1d8833d04922d7c1198b1f074e485461a4249a18e30d211cc0510e9a2ee447285fb08060fbc5ed8b8b07620c1c7a98239062a21c458f8171074e484a028cc3b18262b241a78051222e43fc0a285490152092c0b8824908ba30d2124c58309fa2f6c5c583910e4e1564418882b0ff21f8c43b843d06b21fb43a88b5f04922c7c34792ba8497445c2a487310c0243fc72082131f7a30d422e8bdb17160e443938e99077a462c58f824b1c5901461a78ac91876040c4f88051055605c40bc8b0b220d0516188834f020607ac1138ac91f2a464c0a2801081e31c9c0784311820607ac11385fb03320bec8c98bb9026a30a461d84fd0e1e177c61a8f59093e1fac41142fba32a0042113c05114ca464c09a8b63159104965dc813f14b101464c68199044e26340cc812517b629940bc838f0362164461d8727081226348f185490e62109c887901717720f14473914d1d5635ec68687db0c464b1443b8ea51d3201443a84125869e089c092427f87fe24b2113c42111762992092c4fd17b6530c532913316be0fb41c78c350bf204941884201840216ec1ba416b8a0214240b540ab8332089c2d69117033a0bec05d85af1c8243fc36f8fbd015616b4398827f17ae30bc30a831310da))) (q (q (ReplayFast.packedGroup 6 0x4f943cf8f6481cf0e941ba40d589fe101c00a8505014501860548c29177243dc2f187912811007600e84ff070a011c0d28885070a0074022cc07007100760908385033244cc27f801d0ebe03ac07794c7003e01143ec91910e6200e494b82490d4a039c03183870599011606a801d01de03ac0cc875f053e0e1400f87d9008a0f147f181e10352159c15d8038808b007407780eb003e01840228407055a13fc8a2915505e6042c00e87d9008a03ac156829f070a0664203862b0c661b1c6e682d30d6e0ce411981a90d420ff206ac061008a007407780eb055a0a7c0cc913309fe101c06a816902fa455400f801327ca175425186af1b9a0ce416940d580c2011400e80ef01d60e140cc913309fe46444c88123252e031412480f7034a13bc34f40618c320662022c01d01de03ac0cc838509fe16a43368249034a1a7c31984a30c320e1427f85230a5e0e84173401d870a066427f801d0b5e16a494b8249034a1a7c319804500c20eb430080e9041e048c2518f630449011627f8385049206940cc801d0d3e18cc06a80450c0203a410a812309460f84112852f2279011601c85af002216a402240d58332007401c85af002216a407680458dbe10b420a84b102ee242200ec385033244cc27f840701aa07d40968045036a402c080806503061d7436386190946048c2ea82cb26fe1c1428591910022059c00e8038830713fc1c280d5036a04040328249034a485c8058323049200e435291530306193c008801d98a6105400e81b318d9011602281b5817e048a022c0d5025a07d40cc900b0202485c02280650ebe10940da838504920d0c25e91df0d4912f60cc913302ce125c3524417987604f4054434389fe0e1412481a50647474434f41b589fe0e1412481a507c20664899840705721d7c3ae8619084a048c3ac82cf06460c549f2834303690c8e14c906906f906d6212834704920c5400883cb04e2092401c869f0646314c3338429036a137420b4315876e1a92096c015001e040206ac385033244cc27f84070ebe180407480ed024608940628fa9097a04b41f0820f01aa1d7436382cf0eb22ecc095834303c20f1403180ab062a28e45dc814117e507860f080111fc6231206ac4ff080e1d5416986630672175406a812b0e3e08cc19a81e100220b1446243398ba6128c099833921a104b60cc937f025a441a25ec3e329763d8a259c0c509650e161c28122896b08d4259cfcb03e912a600a8758870b0e1420384ff21021d721c2c6610246031422b4047808e00e20b1c163070911ae01c86a5008d118626e803888bb2a8c0bb8bf68497092c1c3444d87560ea457e435586aa36a2219c01100721a94219444b9a76121469b44339b521a3c10c8355085234b42428d2888532ee4092813b209202a220ecda1090a36921aac6e91b49007600e8354882f361c32884171c4e12f46404417809209443da8ca087fb159c12443d1a99a06a41614319863220821d0c5050a890c5601c831508d6314a188c87d0622115a1cec199099d0e5627f85e7099d0a6e2e98509290e007a148c03300be43cc70690790bfe0e5414883ff0466023c048811f0a5a051480285d305ae525c3aa829a872b188c2d6899e852311a431486351c1a017c83c90f31f92101c019824505221d5438f82d70aee526c093900485230a4414d4393852a1a921c8cfa30d3a0bd21b1c45d00710d56634847b1b810d462088794867b34844c3432386460cf4654847b1d8d0c8e77183231d750cf6237847519750c76265831d08de11cc782431d9d8e11e476b42cd9ce6325423d8e66858b0b141d583a7072a26fa162c36319050aee2638c99192e11ec744407780ee00e2152c35100710a7e87f819884d3447401c4249849200e2131c7770071096e225803884a7156c2e085588447028448a41f19f3606420d0c5452022486a0cec08b0741052e6da8db708f236ea098c5a5007300e40f88be081af36943738dac80f74da49b74039829604c420880d707da0ae40d080390bfe179c6018c13044606748c889d3274a4c7c52087f10812464c44887c3026a3e54824807b014e302c1629167054a11345d1419d8572304c1118c03034230242cb8a41179e36ac31187af0efa0aea098cc1301ae0684555937d1482271460140d782622aac06b8131034225dc5a48aab22660ab42088a411826300c0ce8ba31ea62f0c1c888a1014e3d941598b04833b068489984111806101c5208039073a4d3c45087f1014e1e647ba925f292a1d549998c0a8263068487f897702622d2452084230072472c4e9819d04b62e8a0ceca411ea6098c9558c02826306842568b48821f2bb4219806280f7098c5e18039034216a4605807b17461c3c09f826880f72f0c1cb843117860e5c2bf81b1084e00e40d085a9059a01ec55581750fe61e4c09881c680f710040d0803900f64df462e897716f2029c21887f50f0a30240878c028073303401c89d304a629040f8819d17c1096e9c185e31805067625a8aab075206744bb84310fe21e649688c02807300e40f8c75f034100e61298a4103422f841f78039222e2aac20881f112ee30249708c0283e32f840d08c0d04a6290401c911715560fbc03183070762100c45a8c0b0b0613f42f0833d03e208cc58283a71b3d07c620883ef16924c7c3f787f11e6a1e6492e81f102e2) (ReplayFast.packedGroup 6 0x175428193630d9213a4311851907c60ab484e82c9023a0084082887d0a76058c259910702e2008c00880ab031a0c0a011c6df070600e408181b107960f1412e80231212163c6d34023863637ec6f68c731bae008c6c541058c460112020c199003a186c02040ff807a12cc3ee40bf839e00e43bb86a5076e0b0c10e40438072003405f8fbd05a243243bb40418eaa010427f80c301f2010c0cc84070f3e493429f871b007244cc11b82d705a60a4c05f80c50eee03fc232863321dd03fe07f863308c62ecc00f40ff9f76003ca138165099241b207cc199003a13fc20386c90cc60b4c30d879e808713fc0cc840709b6030c02185ff013e474419b80f90089027e01c869f08ca1dda021c4ff00821e7c2ea84070eaa0b5c16980bf066a434425140418b9e174c02085371ead010602080c30089010602084ff080e1d5437f80c30a323eac07f871f21a2027c02140ff8a0214ac07ccc5b01c7078c104409f89fe069497d40439f561bfc2e783c30796027c19383e3008603e462d852b03c5010e2e9856b0ada0e02020c01d033213fc20387550dfe173c06180390e3601041948337066a1c6416982d507c60abc158811723b20d9c07186a50eee03e42318bb30085038e1de8497002206dc0d480d78ada301a061c1990c46007202ed20b0946028408e40518dbe331c31f8de8803b030c00e805d0112066435284ff232238340da840709b600e402886950dbe25d473f84dd0555030e00e805d0112066435284ff232238340da840709b600e403e808300a244cc3af80d7002a1f6439884cd070e018c0a391550186077c19f875506aa0862061c0890d4a01be607803880bb066400e840700de1464061805d055a08dc2bd875501c6335c44486a681c701bc061805d055a08dc3aa8519080e15ec0cc9049002200740f080391c1a1a9407f924d050605cc7f0405d8dbe030c02886a500b9030e0cc806f2092007489984ff080e021401c8e0d0622038c80a837b0a7e335c38b871b0eaa4424061812d020a036690280d8820b1b7c7068039181e0e4c7c7828f263630f484482d281870664899801d01c60dec27f806f080e0214188853f19ae1c6c88487170072146402880c30fb23fac1e28fe3095d038e2038199003a0214037807f00a244cc07180d70186141427f81990c3246ac06a40e3803a01bc07181990dbe042c2038085062201fc02884ff0eaa07841d08225020a0b42085c051003a101c169810587260172071c01d00fe021427f8199200a141430c879e80df06643af819922660074028801100de042c01c40c380ba0e4c1478fcb05b60be2037c199003a13fc20385b50bfe030c03786df053e0ab40718105018a00cc259811e820b00e4048805f09f60f24162814a81ff001c007809081c7021403f80d7176614248f640d7844a0e7c08f40c3833217fc00e84ff080e069435283930d3e021403f863317660b32037c05d00a1018634a803880bb035c6d44051833200748998c2900c2030c6b3851900ba0a7c36f8755094e03fc16d823900a2067c484405d83320074030806f01c614640618d67185213fc20385b50bfe1d54253805d00fe08945d982b12466434202ed1331ace30a425382db018a00e400886a50122113421f805f00ba4d341638da9020a10cc1e484c30f1a3d4c7f8849e81c7030c030801d1ace02243528039083a36a2037c01d00c20664037913309fe405431285ff0ebe060c89980e303b730ec20b859d1a5d030e0308199003a44cc27f84070ebe1d743648ffb018618942ff81db041e004461d841728c9083e04480391c1a1a9426b831d043e51c412541db833213fc06186250bfe4054030801d0ebe01bc8998183a1c6060c071c0110112038c01c4183815230ec2ce8d5f28621172061c4ff080e1d74030801d033244cc30c80c30062076c0b393e50951030e0618199080e13fc30c8061003a1d743648ffb0d8e1d7c89980390306083c8c881df1c1a0c74082821f200e092e5dc91ef0631087e398824b0999083e0c18039002216d45d9820f043e0b2c01993bb2521083e22681250796112c16c41838072021403f8089002216d45d98225003e047c97880a1024a158408240c38332018400e9133240a1a9404480c3002204941074061803a066427f8407036a060c44480610eba335c0f086a507260e84042807f059b0894a524061803a06d40c18011033244cc38d80610a6a481428c8429041f43dc69a4061836a060c00e871b116606648248f2720f222240088c2900de44cc27f8407202a0dec29f875f0eaa04d487182d300c20ab428986df121203fa0dac01d09fe06642038b1b0b5e0224041807d0b9e0c44142832d0a7e1c5c3aa824502921b720c1c1992092007489984ff080e0044614875f03061d7436481b50c3200e470681e1041e400c282828308520412141c19909fe101c3ae875f003a087c97882cb00660a0a10fc2cf044a0d0410f807f07910b2e08f92f10d55083e3cf924d0a8907860cc86190a4a14bc3ac920b038b028408f41b589fe101c0cc9133003a0044614875f03061d741bd90e88307066482480a90bc601bc27f87070e362ee421490f707e6060c80a94090f361e4c3ea81c5063e11741e9820c8307213c29a80391c1a04120bec75905ad042e2d2806f1cd20c9418484dd09a210dc60a40ed82d2)) (q (ReplayFast.packedGroup 6 0x4cc3008215084649ec70741338c0208541f08e0f01060464473837b0265032611d808b076a06640c880c904be4754279821d07320fc41ec81fb0162078406f8cd3202633c210ec8930fde1fc479a8799043a4b441fa92cb08bd032604583b5033210bc0ef819f1b4d022e2c0808b019203c40a840c9869e0eec07890a90476032434b86a51c1108761a983f68117022c1e14039893600e210cc48b0071083e34c80388413123401c4201891200e20f0c4df0071076e268803883a3166401c41c189d600e20dac487007106b62428038834b124401c41a38b1e00e20cfc58d007106362408038830711fc01c417f88fa00e20bec47b007105ee23c803882e711dc01c416788ea00e20b2c4730071058e238803882b711bc01c4159892a00e20a7c4930071052e247803882931a6c01c41479f660e42096c5ad0401045e1ca82e8821717fc26041058bd60cb2027c04f09cd03fe081819081f30e546fe40ef8cb23fea05dc0bb033103b61ca93ec81cf0e941cd838f15bd03761c6835913450366706940d008d035e01c8c071fb6102a06ac483007103160d180ef04c213b2061c59b007102fe00885af1fb5007600e898c816b02d4a4f8a68816b037406f8ad480e701cc01c40ad89a600e2051cfc9279a4bac293871d08ae51ec7a340959cda145c73686e70dd23a0a03fc68b00d62442011c03902e60f2c04982ba803b260c36b895e802b101c0cc84ff003a1464011811b02320054706805f08d217fc3198bb301860a4416a84b705a21d54157879f200a012c402856d00621f3c1e581c0802b066400e86230029012e042807f003d005600e80230232046c0cc8095016a005430083670842283a00ac023012a066400e8407009600e400a80a3002202fc03f86a5015902fe203801d0046025400a80a3016a438c018811b012202fc0a7817e817f066400e84070046025400a80a30022012c05a90e3023200e489991090a0a0a1405f82ad018a481405640c58dbe02b4793828f06fa4c6c61e40bf8332007400a8023080e0254051811b0096004401c82d1072602b62d29444814700c408d807d02b605249cf9005015900560cc801d0c36008c04a8031033244cc00a8167004602d404a8015017e1d5404481d90d4a1a9a00ac01d0046046c27f8407002a04ac05140b580460254018801d0232046c0cc913309fe17fc05a80c5269a03b404840c5806201f40e6829b0ae902d60cc801d004617fc203804b023651bc45b80d528f902560cc801d0046101c02581190236146401c80c5002202d42d280d7012a1b7c11c8dec816b066400e80c50022008c203804b0232046c01c80b50b4a035a05ac1990046101c0258039012a036405a4095818a066400e802309fe02542ff81190236101c48f8f750a1e4c643638bb281af00e41b383e305a20e4ca2240b5833200740628011004613fc04a85ff0236046428c903d00b6035c04281d1053602d42b9837106e64dfa06bc199018a004401184070096146401c80e70d4a3f82062c199003a008c27f80950bfe101c08c811b0112020c03e86a505361e7c2ba82d703a61d54353409583320074011811b0232186c04a80c506ce05ec21083030156010493f812f0eb10316011805b0332007430d811b023213fc20380c5008222a400a812f016a05f2062c02300b6066400e861b023613fc2038083016a0b5c3aa805b0106074c05a80ad28e24f0419f40b58f3e04bc80240958332007401184070236146401c9133016a004404486a5012a0b541688755055a4eec36f806304722ff434a8df4812b022435281e509fe02543ae82eb28e21cc438940b58046066489980b50a32076c01c903d240a1a542d28de8817f0074011811b033213fc2038dcd05ae52ec8cd879e816b066400e8023080e012c08c811b09fe150c29f83d729361d542e9814505aa004402080952079012e01a83108083016c9878855034d008e0208023016a012c7d5940d18b6444c13d837d062502d627f84070046030c028853b0089027e1cf82f880a307a40d680108083066400e8623033217fc01184ff080e010428082850f3e03e438d924d00a2517c3aa832680a300e42b98f8f0eed010627f8199080e136c2ff8039008200540078bb3266a18ac3198f5f0d3e1dda020c1990bfe13fc0118519080e014405a81e903ce010407f89b113a2479c08e40518046066489984070022146c0d68167018a00f41858755233101060cc84ff080e136c0118519007244cc05a81e903ce03fc2b6816d13a21ddc0e886a4804714640cc801d007244cc27f840700821d7436386c90c36188c02e85d50046136c02180510a0e4d8c04f80b5017e078c2b681930eee0894352811d052612d4a5240bf807203fc0b683bd06661a943bb84630599027e311804300a2186c01c91330022027c0b380bf018a03fc16883e301ae085204fc03901ae06da028d3b9013d010e095812f01c5008e0cc801d080e13fc020861b0eba1b1c02e85d50c461b2428c913309d214142819363004649342a18043017e0b4408b822500a20a7c2bd862f07a102fe19990dc80a3493401c9133018a0594198805118b6301a028c227084a0ebc1b086a50e25010e9268043007244cc0ad806302b2073c3228227017e5034336823917fa1a54028402389fe101c020875d0332007430d86c700ba) (ReplayFast.packedGroup 6 0x32840c18eb286070c0c10c81671db90c0e6558163196906f60f08da52406196c0de8da6858f31b40b38dce84ef0ef403141e18caa18a42628277185207844c682c7094a056c1328dd4858f19646d0428d98d205f46e04277838209dc146875f04bd0a360cc875f04ef07042c08461038225f418184c50cb2195432b86291b9a0f6c1ef8f8704ca0a341638089052e076c19a82770dca0ea472142c7865e1b9472a81b519210a3626282f722e6245c146833b065e0b1c2a886e50e76391219ace5502b6398a197c32f02b605f4653432f9d7206d465842e58452188c0fd41458ebe2fe462085e921da308c0a282fb00222d6c5da86c31f2a464c8b480a7026a459c61b4145984631042f490ed16b60fb41d482e523f61fd4433814485cb17a48768c4116b62b0c05d829f015600441978bb523fa214c5eb8c23014e0e3c172432f988217a48768b5b073610f43f887c31f2a029c19743318bfa3fa2197cb87234e308a196c629087600347dd42c985760b2463481ad18e10b260a782c88653330477e814f036a05f47878ecf20ee3baa164cdc7036a0b22193d2ef24710c9628f8f8e8647098c43e831a8643444c8468c5b110508b61168b43159a067c63c422d86420c8c63c8149045a38440c18c7a86472bf43618af686432ee43618b9a858f0b1c7718cbb02ce3b1a18fcfcd063b1d54874431b86360c740bf818d197d0c7665881591dd10c6e6628f0d03063bc218ccbeb08c22ff2189c313197e329c1008cc486270c4c76681591da50c4e10482191e1907e65018afb15ee2be456681f915c10c2e6c3933b005a3282163c2c71d7605f465442c7836a0b1a0cdc7311b6231dc0cd422f845e3102184c18d18d90c0e0ed8bf086034334153846c85cf0fbc48c42bb859231b2141cc6f02fe31aa133cc7105b231ba11dd0cf1272048a115c62105760a0a114c2e70452371c0ad8dd2845306b40bd8dc0840f01840cf875083e70d8c27041dd8276110a0a8c3630346094a086c0730391022e3b08267021a0e740f9834f04be07740a8808b073a1d8c2049395040e084411d84d907460ecc96d4207a2be0ee20eec34f04be3e54053822909424b94108408b8836102438088bd231a436c8c9808b03ba13e444d846a821b1d84133839d02de277c383840904be0ab420d94a11f3200441698301014e0d749a4822b0d9a08a4108834903e6522406f83a326be043440c881f0fa61eac19081b3040d0bce7da828885d70d3c12f84f9205236da174c19f00c239d2173cdcf1b8605946ef42d1855a107c7a985468513106c15683f920363e449a4893d1eea0b441978288821b5224086821106924d943c0418b81ba062c575838915c1062e820818a85b3080463442d7820613d2167c2cf05ae34640b98d1485af052c0bf8d10859f345c689817b1a3d0b36635816318d10b2e79f93e10dd9009e01380548593377c1048dc2858f32cc0ad8cba858b02b461a4251877a0322111c5e50a02448c11185d4845f1c9c5ed421b83f600fc99041bd9b02086c16286a504e20a5c14681bd04a2060c10c8e67058e386472586752196480466d8e630eaa3984702864d045e1aa402487ad0e461d92128c1d118fa321c64a844f0e72321464990cb2402311464882510eaa323a128c67700ae086c326822f0d521eb4370866f0e4609420decd81043619ec90381bd18fa321c64780570cee058c3268c85219648046228c91045e1aa43d686e10cde094437a83470e5d06f633d8183043206f472542c79cca1ce473342c58d4a19f46c08271052e0a341628c7d20ee32140168653217e312c34f862b0caa195c6478c93058e21cc64842c7843619c402786a90f6e1eec38590a6858b0a3410c82c520ee385a162c2191b02086c83b867d1e86395c39c8e590d3e1954729862d217e0a340e88131058a00446808271077a0edc7c28e5505f219c402782e30d521eec3858b60858b19f434f862d1e86487400883b70e6617ac2b540fb81323ff44eb80fa856300d422b82af8c5211a20e9c1d30d450a2e04486a48507371c1588de884d7383494b8120848735e41218e950aaa3aaa121c54d06ad087e0d187fa843b509c7dd41d998ce36e40dc8d5883a70a2c14682a4828b1b0c099c46100c21bca064c0790ebe032205ace6b02e6397a052c061131901e606481d303be076409986a500f208746d440798d4a051406481df03b201e41bd827a80f313d40a280351bce483c05a80790192077c0ec807d023624e422b8fc905aa0af412e86290cc2174c2828805043e029413593bb1fe2018c56641458d4a02d40ef8e0d03f502d606481d90556077c0e980c9050608dc35285ff03f6017c90f90f321063eac23491bb0c524cd405a808302320514547931b0f5e090c15742c39fe22b2a05ac1df0d4a07ec7d5805f2106152410183831eda38dc2c2856f016907ee14281fa85770aec0d682011bb90aee6e2814b1b850ac606a8dde816b4c6c7f880b512a90abe7f882bd15950aae01a82a685370d8c6e84285850a05fc1008dc0850b37440b28dc48507172c83f90f3289d09ee01a845504bb1794a19424b9dae035478842378bfe0dec491812c843f0e7c78b421d8292018453841fb9ca2397c0b18e7480f303240c881d90bd207f41ee884b03be046c05e837b00f104ce0998e0f257e07640ef81d30192)))) (q (q (q (ReplayFast.packedGroup 6 0x101412a84ad01c22e1412b812d0e6217fc899809b0bd2039c7d7857481cf059c00982550e620384073913301360f147f18b850ae2059c899809b08720762096c1672266026c1e28fe3080a17a47d78167020617fc2be808d28bd04a60b391330136004c12b8b85080a0ab41f083c7020d044e89f81668217259c46a896e81cf059c899809b0021037607380dc820f059c202913e820710bc3988e490352154c6b6401382ce44cc04d801301c2230a07bc42f03521cc412140f182ce101444d815f0621004e0b387d92266026c00994cd22364e143ec8b85299a4db420282ad083e0c3c078814710b20df4081889f02ce1014899805909ea03da081c2930cf206aa07bc16706220922009d1e302ce44cc04d80132325031601680c481e3059c2ff85a90445004e07083cb02ce10142f481ff01820ab420f830f2266026c17b82f500260df41bb830d05a23ac4032810b0d0103863af816681b71a0c068cfbb0017017c005409780b60472045c67f00ad021633e8264810300d4068407b810a034203cc0730382044a000c10300f201ec04082ad294200043af82dd0116106c8c98f9521b604a451284f705120bcc19580650cf206f2040c079020617bc1fd929480f7000408180fd00f31d7c081800100f20b7420d808b0d5a01ec365901b244e3ffa03dc41b0ebe0b74000808b0d923e1c39a40798ebe000436f834f088a038467b406d9e0a3b1c1008efe802f041c00b8079032a17fc2d6862100da020406d945d244a448ca278031012e174c07b81f1219e01ec0fd408180da005c31085ad00f206540f384c903c60ec41da86a5032202049d480f11f761cac38940f18b5a078c2ff944f04c6174c4a580f6810316b40ca81e30bfe01e42bb897b09c622dc3958fbb001a0842036c5ad00f206540368c610aee05bc4bd406d8b5a065404081e30ed201b2040c0170c4216b42ff8079032a036c04b811901065174912944f0ba6142407b8081100901b60ca801700f616b41b78621222e01e40f381e304c60ec41da80f1025a003400193a900ca0e2c09b8149083e0ad40364149830a01840a4827d03b906166f481d118ee2c4a096cfbb0e56157c6e68117802a1eba03dc6a5076e00a403d410789e2005a078c36b258d005e00b85ad020e424c0784107876a1d82078c199022d01ee0f081850d3d005e0ca80170af201ec0f082a4819706940b980d5193d01ee0ca823700f6022412f80db002e06542bc8079069e07840e0902680f704b410b85190832036c86d80f100f6097c7b680cb033a041a10bc761025b065411b4017832a005ca2e80db876e032200bc1951f56005c2af907f025a078c29d80470cfa036a108c76908ae10ec29c40178e563eec00b80db868a036a00bc195002e464482481e3072a4ea20f0c6a500523e3a03cc07902ce16b42ff85e709ea189203cc1670b5a17fc0ca80790aee448c0c3816f8e561a1c8798fbb023a03fe00a940080f3059c3af81670b5a17fc7ab80ff0bce1d5c0ca836f002a09048e88f4321a22ecc36d807904c63eac1a2816e83bb098c7d58275163d05be17c931b1fe22b7203cc19506de01f40418079117205b491240ff82ce16b40ca80ff0f39059e0cc825f069e13e40e08da4822f13541754097832a16b41d8945d072a46442bc8729012e045c04484f4822f0c1c0769363022d03fe0ca85ad012e0ec4a2e8f4303f5031e2088b6a818b26340ed8982816f103c1cd921480db03148eb856b00d901de03b8c64813746540b7407b8332097c03d80c7000202dc04d92d280f7066426780c70002097c078801102ce03fc665807b1a4903fe06380010332097c05b80b10691031e07f8199036210848ea842f042204c406385b7053503fe0088199042e097c07f84d5097e10c201cc5150071062e72785c71cb9041e66c8e3d020e33fa073c0e70315070e05d8b1e837b092449a82a482cf077405b4165830605fc0b18c651b5222246d040578d4a00a434f40539b9237cc0b28dd4809f11a4314811b05224382016c1c1058900a60f08659005200b41478fab054100b632d81e10052361c0de86590caa195c314827100a63a7c7618f091c6200b486187ad0dc2015c23483451a363e1c0274057837a0784014865500a63a7c32b8f090cb6361c13886591d8600b486187ad0dc2015a029cf870cb607840148d87037a196432b86290c8e09c40b38469068a431418580530462070c0278d0b1a3a42f467341c39c4a38cc64082191c5e070c16b404f809e32e4750827904323c2c0e18efc8463389c762804f1a1d014e3db8fc704620b343db8fc704620c5c7518e2519363a846858d7704321aa417180531d36070c7524317862e37920b3c65b03c2361c0de86590cae09c419a87b71f8e059c7264335837a078432c827100af38f47268e1b1cb6058c02b883b1f4239a48078d6f068e39cc2b4928c85af1cec71a42cda8423a2a150c2c71c99059e0168e3d218639c2014c4f5054218a40b3846905ae196c32c86550c8e09c408c811b011236040cc862300220af419a813119ba393c25580288543195432c82d702ce18a423485810c46394c73081631ced059e278862305423eac32c82cd18de48840b38dd0859b0b3410c81831b810a860de862905410cde0168450866b341468081631a050cbe4348dcd07b63dca181c3031d7e) (ReplayFast.packedGroup 6 0x36e2017c6a51b7500ae0b580c901e600c40f2802b0ae241e4740402b806636140188d2b033a05ac02780a3015a00bc01880170206245c6e086530696364c6e88cd104e614440158a0512ae1ecc05887ff066d040e064816b043503ce0ce816b009e023a05ace891d2a3a5c2098d38815b06740b5804f02c61404a3789e4814706740b5804f014651bc85140a3815a06740b5804f014603246da40ad81de06740b5804f0146374c3a480ef033a05ac02780a3006a3b9c1bf87451dd9028e01a90a4813f058c12e8083800a308203ec1db015a2632036c19d00ae0784a56406b80da092c0a581ad1da1019e8d885d480c7049c0f1403b800605ac0ce804f0326079c08180250016118c00780631f56005c9d481f7224200ec033809f0cd60a6c283829d1f0e01ac170403b82d6000c01d823e80cf05ac0ce804f004a000c22a806503fe019a035c4350785019e7d5829d029100f60b5819d009e018c0b58025033a013c00b8fbb0c66019c0c7856d00d600f408e8f41053500f601e900a80d72a3c0758f5f0535019e01d800903ce03841e1403b80ce00ec0814067801200946b281cf00ce090c023807b04ba08ea033c009004a359403483bd1f563eec62d829d0c5206740c4856d1f92019c12380051ebe08ac2ea4067846a089400f811d007b028414d403b804a00240f383bd007618a4345829d007a0054123403b804a00ec7dd4063834a08ec023403b8012079c1de8025001a003c001800b00d60a74232803b02da44843b1403b82c605542808015140d009600482a504c601f400482631f92009414e82a3076e0efc1de810300ce00ec14f80ab1f622ff4314810f08a500ee1318fc9053a019c0218261000a00ec08e921704b2018a021c441035e1154021825c80c7019c06b827520da07f2012c0e10012098c00a8fc9004a0c8c18d8005129600ec01f81171f9a197482d811d03d2435c36586b100c60f0c0e8836505ee402a031d0d7076223dc0cd40258012098c00a8025054a1ae403e810303d2018c9a28f5701d9018e1318fc90786005c1b48063045901f60938769007e14a409482110baa028404e811c804b002413191a31136055438081870049002603e804f0b9e06747de8009020e0a2444d815504f10026027819d011205cc083820f05160ac404480c903f2002403e804f033a3ef408382cf02e61b3404180a315fe02d414084b917dd028e11e900c810705cc3668089019207e400482f90146020c12290a90c523e9420f80f2814701f4027819d1f7a041c2e481fb01120324051428b81120324027819d00c6041c03e8fbd0b92028c144410791120a2a06ac0d5020d0a2e158807d009e06747de8107009e0674158807d1f7a03520b9c28b056201f4027819d1f7a05cc03e804f033a3ef40418f8708ae0a220fcc2b1023e07e4075807d009e06747de80890dbe0a2c0b9820f9212067c73a806121d505ce0b9820f1dfa05fc770420f829605ec77541739e1e3bcc0b98f02816b083c05a8e7483f3013c2e7808300fa07e4322825c83f301f404480c9010607e48aa8991002a100c96e41f98562013c0ce80890192018c28c8319002a42a4352828103f10ac6094804e81bb080406e42ab9a0e080468042a7822e0992083ce5d020e39a213dc27b0a02073412e41678602059a14dd43d02cd05160a281668523214c0b3428f865e059a144c2e502cd08ae115816684fb0aac0b3427b92f6059a08ac11502cd097612e816684f309ec0b342758596059a138d24902cd01fe03f8166817f02fc0b340418082059a136c6ed02cd0986153816684bf12640b3425785f6059a113c22702cd090e1bd816682af055c0b340b98172059a0c3c18702cd09062568166846f4df40b34231a442059a111d14302cd085e6e6816683ff39040b341fd9182059a0f8c8bb02cd078e8c8816683bb31740b341d986ce059a0e8d11702cd06f670781668357422c0b341a5a092059a0cec5ff02cd066630c8166832b185c0b341858b52059a0b7c5af02cd05ae2d6816682c717940b3415f8c02059a0a6c62502cd051e3108166826f187c0b3412d8c3a059a094c61b02cd049e2f38166809f013c6d3410782b63712027c04f02ca368a06ac0d51b9e058c6e140d582e603546e0404fa0f2059c041808900fa013c58d8625047608aa027c1671bce046c8428fab08d22a3c08b804f26360af416a82c2820707940f18089019103de0b381b1207a01440a188a90a0a0972073c0e71c9e082464540e782b20b6202ec6af00b9037684282b11ca61b8c72a409b86aa36aa011c0810491004e0b385e9080a07f40b3810301ce004c0709133013612b41e5810700463e7c06e80f680471014156841f1f7e008c89341078206008c0b39133013610142f481ff16ce16d2011c1672266026c08380e101ce004c13080dd078201ac0078103095a004407b8c012406008a081c167080a17a40fe8167002644cc04d8103000601ac0338aef02d616a4a27410382ce155c0b380e7002644cc04d8405000e003c284814d024e040c0b385ff0d121a2c2be410385a209b2073c1670026095c12a8b8501c244cc04d8405055a12b47f183c50252039c2e983e705de511c284810281cf059c25680e12266026c009825504b2095c5c2812d0e623e3407385650b52116404680570c460922073c1670026)) (q (ReplayFast.packedGroup 6 0x1ac8d288e70a0a1752035c06b2635025e0318fc900b621f416a82bd169e03845a284570c561154056803d0082003c0128011012e077414888a707b60fa45dc89b3016e2ca204bc0e1168a10446148a11041a03e45dc400f804a00447e480e100b6000c22a887d05aa480c05c85010a520d2c00780f7057a0e0c5a28b5914f20b9c79b400f8006003c11388e7012d02e6901800308aa058c00684570cc215040948210804b009401d816b08a61154316862b000e142c05c4063807a010490180ad03f5010602d80d0807b480c01e86891f5618a40568025008207ec22982df08ae07f401a80f2808300f47d580ad0d1218a4020845303f501067d5802503fa010413182df08ae038c82e80508083058c0af81190426018c020800708ae0f5a01ec0ad017e0b7401e801101ce046406440e78c66016c08e91a5015a02fc16e803d0c52039c346826308a60b7c22b80d301c601441b6892e81cf18cc02d811d234a02b4314802101a6114c06540d3833a529a01ec62900b60094004802108c6047401e811503ea115c06540bf822e02b402d80bf0232032c7e4829d05aa31dc15e8ad0817f0be45c540ad80ae045c33f80e100b602b408c92030012004417c8393240a02fc064c1311c3902fe16a8b7316520ea470140ada40602b205cc195025a001487740ad80b63e5409480e100ae016c08e81170cf619f43198629185202b414f8bfd01d202e425180bf08a60b7c29b81fd00a21a94054827701da178c00888d3177102fe05f8056815b04a402b805b023a045c33f867d0c6618a405680eb094602fc2298537051d02fe33e8044815b07d4443804480cf19f402b405b80ce016c08d80570cfa0266901804480d709bc0ec4067a406016c08d810280b74184867862b02c63d0402d8065832a14842ea405b8236432c86790610c5218ac7a0816300b6323473a818300ca397a02dc1630892016c645817f190e01967dd85c700d206742b5905280b7058c0ac818d031639740ce856b043901263668deb0dc6397c0c18c8c807705bc0124023802a049c0918121013200ec01190cd0a4a14d412480650341008e01d81850246048404c80152326034ca008fbd004500ee0918121013208ec1248065007605ac7de403b8b6a049c0328f5f0ac1007e48681668017002c9018137033200ec00f887d0092045c0568fc10492016c0ea85d50ac604bc03340498076002c233801f0076002c7f680c510fa480c150401f81c200ec0059203003e021c08b80ad1f8208a200fc03b0016119c0059203007603140358003000a01249078093045219547c7877f00ae19fc9028db7003e1d6c7f19089261901266e7806b18da0b1c0c68dc31bbe3f247e685310efe015c33f8d87030a379415c86671b2a19444978347009101ae0b781d51f9a0aec6e19065058d019e02088e70285018e871922b0062017621081971cdd00ee01d800b033204dc901805d018a019c03580630efe1d6c1508fc910fa42047e5927a80d7019c907803b00ba0a24005805920e204dc3bf86a5052a4e7416d875b1f964a0a033c05d018a00ec00592031aba019c90782290caa3e3c43480570d4a19fc9028db1263612ec99c837d069a36da033cdcf058e31b46e1818d219a377c69681b3017d018e1248fcd10fa1484002806680bb00ec0059203010e02b4114405ba41607148d8403b8016480c153800b2406031401d85c71c1a503415d403b8016031490181851f9a00ec02f846300ae0aea01dc00b030a3f340b5855d018a06649018fc31f761ebc15d92870eb1002e01d800b00ae017433e80d480171d54031805b0016031401d80c9008e017c879806a8193002c27a406380760a2202dc00b007613d4144806301b100ae144802b04d5002e01d8117015a002c2348288801702b408b803b04c6016c1a2800b002a04746b28fbb1f56500414e919306660d6a01dcfc91f9a439c43e920f0192038c003800301ce03fc00580ad022e16e47dd83690076009494f40ff89ea039e7e6816304860c72064d0e7241e014202ec0ad09e900ee0a39203063d002e90181290d4a041c06481b109ea045c012805d1f76119414d800b0a0200ec12b80fe8197039c7288e7504323232064c011020e1a9490180c918e237a40df80cb21ce34c2064c011019213d2079c8a901c50326901810701921a9408b8345023a420409880f304cd041e3529203241e13d408b846903f5016e152804700b63f32081c26701960564079c2090461032e6f482191b8d03261418159031a374205acdf51bda05646394087810221f200fc3ff11920244979801e80d7024c046806b010e00440988f010e6e3bea056c11700ad027e05685c70a0206740b185d5065a115c16f8003013d02b67ed84531272115431492290549028e0ce8163291900ce18180cb060600cc651815b1959016e0d285c701b1013e21081f080670c0c0be81b51d69005e0178017010e05ac22b8455055e09ea017c02f006643cc0b5804f08d23a04389825123a1013e0b5819d0a02516c0e68900806700bc0b581fa805f005c014869f0cfa07840b582971cba36c43a08db480570674115814c802f00ac051816b00b6017c00b82bf03f500ae05180c902d606c4079803103ca00ac0178d391a6e34f483c82011a7d00be2a4802f0d1e02d42b880331d1a1cf474840338826) (ReplayFast.packedGroup 6 0x1fd43f988670ede000c030807d0fd21d4a003c003000e260a002c3a908621fd43f988090f261dbc2ce80730382018400281ca800f30d452a83a908621fd43c28f95014e01e2002c0390ea5000e0038005026e003400a803b000609ac2ae85d50042012c050800e8043000c002801504ca18cc135813700762eca003c00700060b2400a8003217e048200ac007005d003e04e811e801b1a94002800d026e00ac003803b0512017c2ae8083001d001e00a8007000a4334001808104c2022422b4015802a000c040808708ae3e1c04a4007802a001c006c0210009001e00290cd002a00d413e8007045e010c070800c8083104481a403b8332001200ac0030029007e0048031030a480c44d801e80372a54892400d807601ac0068289005601ec00485b5002214cc43e809b0152006c0208bb9027634c4695817b1a5901062998531075e401a00dc1a90036010201dc06b001a0a24015807b001216d40cc81630a66148483585d508ae02f421d400d801201ac144803b006a023400680090b6a058c29084570c560664877408b80120042028c13f0282263a021c15f008500ae004802a801f0244007808e805304c40864025a69a41ba007c005001305bc004800f0006048c867801e801f003c00480252406119c01d402589ea1a94014800f03ae00240b780250cca153a012c009003d003e0b78009001e1a94014802503c2019c02840258006009400f400fa406003c004c1d50011008ea48842e801300240b58e0d2406008c11481e100a303840b58050804705ac70680092406077c0b780ef1ff6213c0208e0d01de038421780230113147c6d840238aaa3762004c003001202240b586a504d6008c144405180a210ba00fc01f00ce0b22042d2031e15003e007803a80eb38340374055828a015202cc05901f501ae00184f48063097c01888e9284606f2034c1850145011e023809f0549019603f846d00d20e0202ecc5f021233a2029c2d500a5016e02d88f880a70bf44ad403b8076014a028c0511b61007e00f82a0801f05ac007940d0591016e28186fd04d900ee01d817d029e374a029cdcf0612377a028c1111aad01260af948a8087108402e82148083356c6b0817b1ab900fe09281c1127500f603a8a64805716d4901816f0056024c00880c518da1a9403980a51bbd00ee638817b18d500be0018da51b46056c6d0402b8006061413586a5000608a4001816f010200ac0b181990a42115c3158f410ba9007e146815b003d00ae00186bc804b000c0408458804705bc001823a8043000c011401f836a31aa00ac081110d003e0b7816b1205001e02f8035003d0016003800f0009001e00280151c1a374400380031bd205ec6ee401787520e5c5df4007800e22240024015800a001c49c80030349001600380030102048c00a8005110e0a9200ac163219d001e00180070055003e0048014800f000c04280d4800b000c0a6819d04d5000e017800f00b6000c002845b20f201040109085002e045c0c280151bd500160178003000a222401d8011241e003c9018007026237aa003c005004a000a002c289011621a40178003000a480c00480110016046402d82f9000e0e4c16a82bd164a2c9c591813103e500169018004800f000c08c931a800b1404036400380b604740018099005e016c02080210c6646940694003807a003c00186290cb2197402092030091000e01e805b023a00bc00782df08ae00140018007234a3d7c8d8863324064fc47a18048800f115c00182df005e003c06985c7007e01440718053000e02ac18a8042800f0b7c017805b08ae000c01f800701a6038c7e4803d02c6003c00881a702be0a7c05d85d50a4e002c6c78dad12121b5c0d182fd16a1014e01e800f0016012605a8049063500fe0b18064807b016c08e802f007a46d401f86a5007600440298f8705be115c06986df053e22a490181b680a700f401f86a52406098a01fc869007a016c08e803f05e20a747e48268807f00f402d811d205a09a47e484572856000c04b81f4805f00bc01f92031b4605946d3403f80b641e485f811c805f480c0358fab08b6002c029803f08a6016c73e8cdf1ca201040658e1f1cea12ac34181191c1a00bc1558e7f0ade004417180c316f501ae01f8453240607ea029c03f08a6002c0299203007a0a12029c00f00a61b8c9018e55040237aa029c00f2406014c18980dd1bd5018e60d825b185900fe3149203008200fc02b81fa807f24e406b401582620042007c063001e0054012c0351f0e115a00ad20300b6047403580631f92003c00a829d054641ec1788369205a0b7c0714015801e018c00a8f8708a50056007806b007a00fc031802501c200540288077a68a0f2a00ac00f002a018e901806280d721a40074063801e018c43481fa80c700f4007403f801e045c7da403d80b6036a00acf8705bd003e0568063007a0104007802500223f2402d806b000a00d401f811d00ee0d2c00a8101016e02e400582bc817303845a28b4f15a229e4173829d04aa17f45e58b3c816f003c0038fc900161b7200ac05b00c601ac01f834b015a00f4020802500223f2401a8077001e0384614829f17fa025c0e18a0928d20054568409782be0a74151922d1f6101ae02d80ad00c600f4020800f1f92115c22a887d0c56058c16a82bd012e29e40af829f1652))) (q (q (ReplayFast.packedGroup 6 0xc003896e80133d4c00940078006001c0018015030a261c4c680610afe002400883a912fa10c43fa87f3003a219c3b7895b02661d4c20386b9003500760018009002226344be89c50376253402a8952802b000c4c6801d002a0ba44c3401d80ae000c0048011002a261c2c884270c52007433e800b004e01dc0019205052601148308052804f00240088591075238fa00ec003002a261c00e8027000600240088591131a00a44ac86971ce900a600480110b220ea42138db900060db41d7804905d9009e001801d002a261c0048011084e009c4a6910f009e0bb2013c003001200444be85e30e261c6c9c18966802b000c280800900d201b400a401d800625a400180090022109c00e842f004e00a40c28501000626340308131001601b478640298006001e0038984804f000c4c68007084e00742178347001200441d48027078a26140c285010085009e00386b900064d144c2401d804e000c206898d003a001c3938009002205e43218591075225f431c8af3079e0884182824d25b21fbc3f982a90ede524c3a886930e21009e00480110fbe1fcc78e401d801200440bc87270c86000c0038009002205e43938591081a0ea44c6801d08561fbc3f987db10561dbc31c8af304a6524c6a98751060a093c3498714803b000c4c6800900221c9c20683a9079e0072003c009000d007631c87db10ee081a003c50d000d006e38382168013003c004806b02ad001e001801d12a6000c213801d004e00441d4897d0bbe00dc003898702163cdc91c87c112b20fb43d1833d12b6209413f4007800600dc008801b03d625f42ef898d0052011c003896912b210244ad82ad0026127411982d3014e1ae44c1833110224592023c003131a011c4be4029800626344be8029008f257c7dc89828053000c01b89590036004400181eb0052004c023403780060acc4c6401b80360076001801d002201344ad83a9006e253481a83d3298a4ddc02540378022000c4a6885d12d1007600180110b3a01344ad824104e200dc19e87310006031400e86df010a3c5201bc003080a07740608113006e090400f8bd502ba007436f805907c901360268055800625f44c686c300220ea47ca8237014e1be44af404d800626344be89c51299012e7a98966803f000c00f4047800e256a021c061026201b47534041893a004a014c41f0051005e00b858a807700ac48e403980564e1201ac055149d00ce0708bea8057000c0708190805309542008ad9075e0c1c53b92df23ad009e001802b082225ba011c1710091006e008800312a625340208984801f038400d800f02be2b2200dc003001e057c4a9815f001e008c55c400f8006006c0af819d001e009c0c085f128ee082c79a87ef00521b7c07e8cf728fe00f2014c00302be51dc36f80fd0065006e001819d001e009c00d898d186a2ff4532841107de4b84614401b8006006c208896f17e2008e26c8003033a003c0048029085d006e001819d085e006c011896f17e24a4c5a380351ea6241a01ac00312de2fc45ce813917d5008e00180231306000c0078009033a10bc03e80298252067c6ee40238006006c1f785f12556147479e401b800606740078027001210bc2e7894d1476295406f9277058203d43d28a1107d620b451481051ea6013452d400f800600a4008819d085e05dc007815f0046006c0d48731006a0ea46ac403597820394957402380060044007815f01fa1b7ca3b8023006708e467b40238752008a00dc0030022006c01983a912dd00ce00d80110752000c00d802900220674217817717e20e8c1d59357173a2bfc3d290d5105a1c840a8401b800600a4008819d085e00e401a803310b24db401d832717e2037c039801a8077000c014819d085e05dc2f8896f018e256a01cc003002206742c8842e806b000c20f800f033a057c0198255233a435484483791152218c17f830d299a3e1c0a18247053100ce00180110052003c0ce842f006625bc4c6895916c6175c0858135216d00ce001819d085e00a40088177006601c400d81c901be1e3c2238bf0806700a42f88b11112a2bfa014c003001e0674217815f154a00444a985910752008c0198ac908621fd43f987bd0f2600d40148a73107a1a5c03885a3050d00a6001815f12a600441d484310fe61e4c8ce8171005100d60af8ac908621fcc3b78721040d00ce008815f033a06a43988a9902f25182011c00302be03f4a3b8cec801f04a40ce800f0b6a008c06a8fdb00dd008e0ce890301b1003e0948023033206740078074804706640948033004600d400182a500fe0674217815f252e00440d18db119e651dc19085531a4201746be40338046067409491130549008e0948003006a0674217802328ea52440ce802328ea00cc684805a804706741928035007200ec83b8022807717242e7853d119614fa011c003033a008a01cc01100060674217803500ce000c019865903a6087c0d18869065201cc441801c806b06740af88a903520d941af836d006a00e40cc8129110e00ca01cc19d0cfa019201ac19d0332316c09482a4805f000c049402b8006254a010c00301f9005600184f5008d003e001904a801b000c2808185036201cc098806100d201b465e4007800e0034007800514c9003e00182c1000a2b242ce801f1b4d00360018007129a26341d4859d0862) (ReplayFast.packedGroup 5 0x52004c009046e00ec01c8059037900260048131036205a41d4800b00aa47541e293a11a4e480c01f8db68017000c2a4800b00460032005c3a90016152c0e3400d800607ba005c7930fe610c2004c0031475001e2308da48007000c02a8591001201bc03680370362000c00480550b2200bc0f58071006a0a540f5800b009a0b54006400380da0024037800300d631b2001c009000e04c403781eb0362000c009813d006a0024003806f240a2fd403583a91c79004e0358d2c801b006c0148b4c80132ff40049271187500260f581b1026201b4614806b003600340c28009186900460008ac8801b00b467180711969002602a836300e600247068dce801301cc0368c6c8003000400b80270bfa009400480e117f900260198001002e006c02780450f060f3400640018002004c004400180020042009c0130002005c01385fd00ce104479e8a1100be01141f583a7014e28a424e8a0a80270004532401181c228ea004c001002e009c10180210dbe00f467b4001802e01cc0158017004e17f4008806300022ff40048b4717d6005c0138065003a1e0c02287c307aa0f3402b400980022fac0008bfd0056004400b80270bfa080c7dc8b7500120ab4009805d0f461e9c40687850ee200640248aff0d9a01041198047014e3cb41f086b90eaa41d402181610bbe2fd201bcc6d240631ba01ac0611bd2480c03a401780f200dc03b8037002e01f401b803517e20ea4193401780fe01ec02d8b5103620024009801703da2fc45e88c2d086205d42ce92630fe5018e1d48e0080b701ec03f8c3516a2080c010818117e2016c1d484310fde3cd410280692406061403780f100c6370a034c06f075201a40dc8cf280f301e403f8081006e020c5198a53000e0014526408380da04c45f883ed075245841a84081806e00d403f81bb17e101fe01b807d94aa00ac008407b806e295203cc03700ef000452a407580c201bc6ef404d805a334c008806d0262480c66a8c6f009a23ca029d2031a5d00de01b841100a6306a01bc0e117e100961f78f3c801b1e6401b4007801a001a002c005000d000e00180248063000c018403f800600fa039c00300f90006000800680e3000c97a402d805a001a037c1c1000d01b6039800680d31dcc00340678582001a032d267000d003e007815680bf0adc003405d82a6001a00cc019000d016ea21800680b3000c9b94057a6f6001a02ac003085d014e9558006809f4b54003404d80060332025c003019d01269af8006808f000c9a44045a5ca001a021d26b000d00de9178006805302bc003402781be001a00ec0b3000d006e0588006802b003c2ea400781c2)) (q (ReplayFast.packedGroup 2 0x48146cf40058012100c00580050446003400f92030e6236c4117800717290036005800500d606aa002c001154a00045648001000a2afa005c0031476000c52d8003000a2992004c001000606c40048abf0b3a002c4fb816913fa27d4230805100a634b2005c12703623e548c98039270e012c09592b30946) (q (ReplayFast.packedGroup 1 0xc0034001805a01b40988001000a06c4018910f0812088c7f183c51936480c64e4007800e2992000c001154a0044003c06f00da04c41d48035006e) (ReplayFast.packedGroup 0 0x1ac007808b01c200040018a3b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28153 : (runProg 6 (evenMask 217) (s28153,get4 s28153 0) p28153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s28153 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z722 u77 77),Z5074,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1532 93),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z7494,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z175,Z3864,Z175,Z175⟩,⟨Z1004,Z5228,Z1004,Z1004⟩,⟨Z1828,Z6810,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4556 u100 100) u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1254,(R Z5376 u100 100),Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R Z7108 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),Z7801,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R Z4878 u103 103),Z531,Z531⟩,⟨Z1412,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1412,Z1412⟩,⟨Z2243,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2243,Z2243⟩,Z3392⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5117 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5803 u102 102) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2475 128),(R (R Z7575 u24 24) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),Z5263,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1879 45),Z6840,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7708,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4647 u63 63) u103 103) u127 127),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1331,Z5420,Z1331,Z1331⟩,⟨Z2164,(R (R Z7173 u16 16) u80 80),Z2164,Z2164⟩,Z2999⟩,⟨⟨Z557,Z4940,Z557,Z557⟩,⟨(R u60 Z1428 60),(R (R Z5613 u100 100) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2260,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2260,Z2260⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,(R (R (R Z5156 u63 63) u100 100) u127 127),Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,(R (R Z4250 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1117 u24 24),(R Z5299 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2001,Z6865,Z2001,Z2001⟩,⟨Z2747,Z7742,Z2747,Z2747⟩⟩,⟨⟨Z478,(R Z4743 u103 103),Z478,Z478⟩,⟨Z1357,(R Z5455 u102 102),Z1357,Z1357⟩,⟨Z2185,Z7248,Z2185,Z2185⟩,(R u60 Z3062 60)⟩,⟨⟨Z581,(R Z4992 u100 100),Z581,Z581⟩,⟨Z1460,(R (R Z5662 u63 63) u127 127),Z1460,Z1460⟩,⟨(R u45 Z2302 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,(R Z5183 u120 120),Z979,Z979⟩,⟨Z1789,(R (R Z6779 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,(R Z4408 u120 120),Z310,Z310⟩,⟨Z1161,Z5341,Z1161,Z1161⟩,⟨Z2044,Z7002,Z2044,Z2044⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7772,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z504,Z4827,Z504,Z504⟩,⟨Z1390,Z5514,Z1390,Z1390⟩,⟨Z2220,(R (R Z7301 u16 16) u80 80),Z2220,Z2220⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R Z612 u80 80),(R (R Z5032 u103 103) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z5084 u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2446,(R (R Z7506 u24 24) u88 88),Z2446,Z2446⟩⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1017,(R (R Z5234 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1832,(R (R Z6821 u24 24) u88 88),Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z7688,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,(R (R (R Z4588 u63 63) u100 100) u127 127),Z360,Z360⟩,⟨(R u93 Z1286 93),(R (R (R Z5389 u63 63) u102 102) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z7115 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2949 60),Z7809,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z542,(R Z4894 u120 120),Z542,Z542⟩,⟨Z1416,(R (R Z5580 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u60 Z2248 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5126 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),Z7597,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z251,(R (R Z4120 u63 63) u127 127),Z251,Z251⟩,⟨(R u29 Z1057 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,Z6845,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z7715,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4672 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R Z5427 u120 120),Z1337,Z1337⟩,⟨Z2171,(R (R Z7192 u16 16) u80 80),Z2171,Z2171⟩,Z3041⟩,⟨⟨Z561,(R (R Z4951 u63 63) u127 127),Z561,Z561⟩,⟨(R u60 Z1432 60),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2269,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2269,Z2269⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R Z5161 u102 102) u120 120),Z936,Z936⟩,⟨Z1712,Z6735,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z4260,Z290,Z290⟩,⟨Z1128,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1128,Z1128⟩,⟨Z2032,Z6879,Z2032,Z2032⟩,⟨(R u126 Z2778 126),Z7746,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z489,Z4755,Z489,Z489⟩,⟨Z1368,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1368,Z1368⟩,⟨Z2189,Z7257,Z2189,Z2189⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z590 u16 16),(R Z5004 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1464 u124 124),(R (R (R Z5679 u63 63) u102 102) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z984,Z5194,Z984,Z984⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6783 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z328,(R (R Z4420 u63 63) u127 127),Z328,Z328⟩,⟨(R Z1172 u24 24),(R (R Z5351 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,Z7061,Z2048,Z2048⟩,⟨Z2852,Z7777,Z2852,Z2852⟩⟩,⟨⟨Z508,(R (R Z4848 u63 63) u127 127),Z508,Z508⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2225,(R (R Z7320 u24 24) u88 88),Z2225,Z2225⟩,Z3320⟩,⟨⟨(R Z617 u80 80),(R Z5043 u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R (R Z5721 u102 102) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z5101 u63 63) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7533,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4019 u103 103),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1029,(R Z5243 u120 120),Z1029,Z1029⟩,⟨Z1836,(R (R Z6825 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u60 Z2633 60),Z7695,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4608 u102 102) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1304,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1304,Z1304⟩,⟨Z2151,Z7137,Z2151,Z2151⟩,⟨(R Z2971 u62 62),Z7820,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z546,Z4907,Z546,Z546⟩,⟨(R u60 Z1420 60),(R Z5590 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z5139 u102 102),Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5828 u103 103) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z7607,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,(R Z4156 u102 102),Z262,Z262⟩,⟨(R u93 Z1077 93),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z6851,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z7730,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4707 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,Z5436,Z1345,Z1345⟩,⟨Z2176,(R (R Z7196 u16 16) u80 80),Z2176,Z2176⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z565,Z4973,Z565,Z565⟩,⟨Z1442,(R (R Z5637 u63 63) u127 127),Z1442,Z1442⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z960,(R Z5167 u103 103),Z960,Z960⟩,⟨Z1737,Z6754,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4314,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1142 u88 88),(R Z5323 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2036,(R (R Z6937 u16 16) u80 80),Z2036,Z2036⟩,⟨Z2791,Z7751,Z2791,Z2791⟩⟩,⟨⟨Z496,Z4779,Z496,Z496⟩,⟨Z1376,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1376,Z1376⟩,⟨Z2203,Z7272,Z2203,Z2203⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z595,(R Z5015 u100 100),Z595,Z595⟩,⟨(R u29 Z1470 29),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3563⟩⟩,⟨⟨⟨Z158,Z3842,Z158,Z158⟩,⟨Z989,(R Z5204 u120 120),Z989,Z989⟩,⟨Z1820,(R (R Z6787 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2588 49),(R (R Z7664 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,(R (R Z4467 u63 63) u127 127),Z334,Z334⟩,⟨Z1193,Z5358,Z1193,Z1193⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R Z7074 u16 16) u80 80),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7782,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4859 u100 100) u102 102),Z512,Z512⟩,⟨Z1402,Z5537,Z1402,Z1402⟩,⟨Z2235,(R (R Z7336 u24 24) u88 88),Z2235,Z2235⟩,Z3335⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R (R Z5053 u63 63) u120 120) u127 127),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z7472 u16 16) u80 80),Z2382,Z2382⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z776 u77 77),Z5108,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1580 93),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 Z2467 128),(R (R Z7569 u24 24) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4046 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1843,Z6830,Z1843,Z1843⟩,⟨Z2647,Z7703,Z2647,Z2647⟩⟩,⟨⟨Z386,(R (R Z4634 u103 103) u120 120),Z386,Z386⟩,⟨Z1327,(R (R Z5407 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2158,Z7146,Z2158,Z2158⟩,⟨(R u126 Z2990 126),Z7838,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z551,Z4930,Z551,Z551⟩,⟨Z1424,(R Z5598 u100 100),Z1424,Z1424⟩,⟨(R u60 Z2256 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,(R Z5144 u120 120),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5846 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z7616,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,(R (R Z4187 u63 63) u127 127),Z267,Z267⟩,⟨Z1095,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1095,Z1095⟩,⟨Z1987,Z6859,Z1987,Z1987⟩,⟨Z2734,Z7736,Z2734,Z2734⟩⟩,⟨⟨Z466,(R (R (R Z4720 u63 63) u120 120) u127 127),Z466,Z466⟩,⟨Z1353,(R Z5446 u103 103),Z1353,Z1353⟩,⟨Z2180,Z7239,Z2180,Z2180⟩,(R u60 Z3055 60)⟩,⟨⟨Z574,Z4980,Z574,Z574⟩,⟨Z1450,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1450,Z1450⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3801,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R Z5174 u120 120),Z969,Z969⟩,⟨(R Z1762 u100 100),(R (R Z6764 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2551 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,(R (R Z4366 u63 63) u127 127),Z302,Z302⟩,⟨Z1146,Z5335,Z1146,Z1146⟩,⟨Z2040,(R (R Z6971 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z2813 u63 63),Z7757,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z500,(R (R Z4798 u63 63) u127 127),Z500,Z500⟩,⟨Z1384,(R Z5495 u120 120),Z1384,Z1384⟩,⟨Z2213,(R (R Z7296 u16 16) u80 80),Z2213,Z2213⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z605,(R (R Z5025 u102 102) u120 120),Z605,Z605⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5701 u63 63) u127 127),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2330 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3570⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z997,(R Z5218 u120 120),Z997,Z997⟩,⟨Z1824,Z6799,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4512 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1197 u88 88),Z5366,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7082,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u49 Z2908 49),Z7792,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z522,(R Z4871 u102 102),Z522,Z522⟩,⟨Z1408,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1408,Z1408⟩,⟨Z2239,Z7346,Z2239,Z2239⟩,Z3351⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5066,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z5077,Z724,Z724⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2421 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1005,Z5229,Z1005,Z1005⟩,⟨Z1829,Z6811,Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,(R (R Z4559 u100 100) u103 103),Z353,Z353⟩,⟨(R u29 Z1255 29),(R Z5377 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z7109 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z7804,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,(R (R (R Z4882 u63 63) u103 103) u127 127),Z536,Z536⟩,⟨Z1413,(R (R Z5571 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u60 Z2245 60),(R (R Z7400 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5118 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 Z2478 128),(R (R Z7576 u24 24) u88 88),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1041 u88 88),(R Z5264 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6841,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7709,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1333,(R Z5422 u102 102),Z1333,Z1333⟩,⟨Z2165,(R (R Z7189 u16 16) u80 80),Z2165,Z2165⟩,(R u60 Z3003 60)⟩,⟨⟨Z558,Z4941,Z558,Z558⟩,⟨(R u60 Z1429 60),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2261 60),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨Z932,(R (R Z5157 u102 102) u103 103),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z284,(R (R Z4251 u63 63) u127 127),Z284,Z284⟩,⟨(R Z1118 u24 24),(R (R Z5302 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2002,Z6867,Z2002,Z2002⟩,⟨Z2750,Z7743,Z2750,Z2750⟩⟩,⟨⟨Z483,Z4744,Z483,Z483⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨Z2186,Z7249,Z2186,Z2186⟩,(R u60 Z3066 60)⟩,⟨⟨Z585,(R Z4994 u103 103),Z585,Z585⟩,⟨(R Z1461 u124 124),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,(R (R Z5186 u63 63) u127 127),Z980,Z980⟩,⟨Z1811,(R (R Z6780 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u113 Z2557 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,(R (R Z4417 u63 63) u127 127),Z314,Z314⟩,⟨Z1167,(R Z5342 u100 100),Z1167,Z1167⟩,⟨Z2045,Z7009,Z2045,Z2045⟩,⟨Z2841,Z7773,Z2841,Z2841⟩⟩,⟨⟨Z505,(R Z4828 u100 100),Z505,Z505⟩,⟨Z1391,Z5516,Z1391,Z1391⟩,⟨Z2222,(R (R Z7303 u16 16) u80 80),Z2222,Z2222⟩,Z3317⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5717 u102 102) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5087 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1553,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1553,Z1553⟩,⟨(R Z2456 u64 64),(R (R Z7509 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z188,Z3984,Z188,Z188⟩,⟨Z1023,(R Z5237 u100 100),Z1023,Z1023⟩,⟨Z1833,(R (R Z6822 u24 24) u88 88),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7689,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4591 u102 102) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R Z5390 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z7120,Z2133,Z2133⟩,⟨(R u60 Z2950 60),Z7813,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z543,(R (R Z4897 u63 63) u127 127),Z543,Z543⟩,⟨(R u60 Z1417 60),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R (R Z7407 u16 16) u80 80),Z2249,Z2249⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5127,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5819 u103 103) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z7599,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z4122,Z255,Z255⟩,⟨Z1065,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1065,Z1065⟩,⟨Z1943,Z6848,Z1943,Z1943⟩,⟨(R Z2705 u61 61),Z7716,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4691 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R (R Z5430 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2172,(R (R Z7193 u16 16) u80 80),Z2172,Z2172⟩,Z3045⟩,⟨⟨Z562,Z4960,Z562,Z562⟩,⟨(R u60 Z1433 60),(R Z5626 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2272,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2272,Z2272⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,(R (R (R Z5164 u63 63) u102 102) u127 127),Z941,Z941⟩,⟨Z1723,(R (R Z6736 u24 24) u88 88),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R (R Z7643 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z4266,Z294,Z294⟩,⟨Z1131,Z5313,Z1131,Z1131⟩,⟨Z2033,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2033,Z2033⟩,⟨(R (R Z2783 u102 102) u120 120),Z7748,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z491,Z4761,Z491,Z491⟩,⟨Z1369,(R Z5474 u102 102),Z1369,Z1369⟩,⟨Z2197,Z7258,Z2197,Z2197⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5011 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1465 u124 124),(R Z5680 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,(R Z5200 u103 103),Z985,Z985⟩,⟨(R Z1815 u100 100),(R (R Z6784 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2578 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z4422,Z329,Z329⟩,⟨(R Z1173 u24 24),Z5352,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2049,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2049,Z2049⟩,⟨(R Z2861 u64 64),Z7778,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z509,(R Z4849 u100 100),Z509,Z509⟩,⟨Z1395,Z5527,Z1395,Z1395⟩,⟨Z2229,Z7323,Z2229,Z2229⟩,Z3325⟩,⟨⟨Z671,(R (R Z5046 u63 63) u127 127),Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7469 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5103,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7546,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4020 u103 103),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1030,(R (R Z5246 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1837,(R (R Z6826 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u60 Z2639 60),Z7697,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4618 u63 63) u102 102) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1307,(R (R Z5402 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2152,Z7138,Z2152,Z2152⟩,⟨(R u126 Z2978 126),Z7821,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z547,(R Z4913 u103 103),Z547,Z547⟩,⟨Z1421,Z5592,Z1421,Z1421⟩,⟨Z2253,(R (R Z7414 u16 16) u80 80),Z2253,Z2253⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,(R Z5140 u103 103),Z920,Z920⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5831 u63 63) u103 103) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7609,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,(R Z4158 u103 103),Z263,Z263⟩,⟨(R u93 Z1082 93),(R Z5285 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6853,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z7733,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4708 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1347,Z5437,Z1347,Z1347⟩,⟨Z2177,(R (R Z7199 u16 16) u80 80),Z2177,Z2177⟩,(R Z3049 u124 124)⟩,⟨⟨Z567,Z4974,Z567,Z567⟩,⟨Z1444,Z5638,Z1444,Z1444⟩,⟨(R Z2291 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z962,(R (R Z5168 u103 103) u120 120),Z962,Z962⟩,⟨(R (R Z1759 u100 100) u102 102),Z6755,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z7647 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4318,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1143 u88 88),(R (R Z5326 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2037,(R (R Z6938 u16 16) u80 80),Z2037,Z2037⟩,⟨Z2793,Z7754,Z2793,Z2793⟩⟩,⟨⟨Z497,(R (R Z4783 u63 63) u127 127),Z497,Z497⟩,⟨Z1380,Z5488,Z1380,Z1380⟩,⟨Z2205,Z7274,Z2205,Z2205⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z599,(R (R (R Z5020 u63 63) u100 100) u127 127),Z599,Z599⟩,⟨(R u29 Z1473 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3564⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z991,(R (R Z5207 u63 63) u127 127),Z991,Z991⟩,⟨Z1821,(R (R Z6789 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z7665 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,(R (R Z4468 u63 63) u127 127),Z340,Z340⟩,⟨Z1194,(R (R Z5362 u63 63) u127 127),Z1194,Z1194⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z7075 u16 16) u80 80),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7783,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z517,(R Z4861 u100 100),Z517,Z517⟩,⟨Z1405,(R Z5538 u120 120),Z1405,Z1405⟩,⟨Z2236,(R (R Z7341 u24 24) u88 88),Z2236,Z2236⟩,Z3337⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5059,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),(R Z5734 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z7474 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5109,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2469 128),(R (R Z7570 u24 24) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4047 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1037 u88 88),(R Z5258 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1844,Z6831,Z1844,Z1844⟩,⟨(R u60 Z2648 60),Z7705,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z392,(R (R Z4635 u103 103) u120 120),Z392,Z392⟩,⟨Z1328,(R Z5408 u120 120),Z1328,Z1328⟩,⟨Z2159,Z7147,Z2159,Z2159⟩,⟨(R u126 Z2991 126),Z7840,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z554,Z4932,Z554,Z554⟩,⟨Z1425,(R Z5599 u102 102),Z1425,Z1425⟩,⟨Z2257,(R (R Z7419 u16 16) u80 80),Z2257,Z2257⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z5147 u63 63) u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z7628,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,(R (R Z4188 u63 63) u127 127),Z270,Z270⟩,⟨Z1101,Z5292,Z1101,Z1101⟩,⟨Z1996,Z6860,Z1996,Z1996⟩,⟨Z2737,Z7738,Z2737,Z2737⟩⟩,⟨⟨Z471,Z4733,Z471,Z471⟩,⟨Z1354,Z5448,Z1354,Z1354⟩,⟨Z2182,Z7240,Z2182,Z2182⟩,(R u60 Z3056 60)⟩,⟨⟨Z575,Z4985,Z575,Z575⟩,⟨Z1451,(R Z5653 u100 100),Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R (R Z5177 u63 63) u127 127),Z970,Z970⟩,⟨Z1765,Z6766,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,(R (R Z4367 u63 63) u127 127),Z305,Z305⟩,⟨(R Z1147 u88 88),(R Z5336 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,(R (R Z6973 u24 24) u88 88),Z2041,Z2041⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7764,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,(R (R Z4812 u63 63) u127 127),Z501,Z501⟩,⟨Z1385,(R (R Z5498 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2214,(R (R Z7298 u16 16) u80 80),Z2214,Z2214⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z606,(R (R (R Z5028 u63 63) u102 102) u127 127),Z606,Z606⟩,⟨(R u93 Z1484 93),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z998,(R (R Z5221 u63 63) u127 127),Z998,Z998⟩,⟨Z1825,Z6800,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4529,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1198 u88 88),Z5367,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7089,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z2916 u61 61),Z7797,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z525,(R (R Z4872 u102 102) u120 120),Z525,Z525⟩,⟨Z1409,(R Z5552 u102 102),Z1409,Z1409⟩,⟨Z2240,Z7351,Z2240,Z2240⟩,Z3352⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5068,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R (R Z7483 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z5081,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5761 u100 100) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7503 u24 24) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,⟨Z1009,Z5230,Z1009,Z1009⟩,⟨Z1830,(R (R Z6819 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,(R (R Z4576 u100 100) u120 120),Z354,Z354⟩,⟨(R u29 Z1267 29),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),(R (R Z7111 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z7805,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z539,(R (R Z4888 u63 63) u127 127),Z539,Z539⟩,⟨Z1414,(R Z5573 u120 120),Z1414,Z1414⟩,⟨Z2246,(R (R Z7402 u16 16) u80 80),Z2246,Z2246⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5121,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),(R (R Z5807 u102 102) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2483 u80 80),Z7580,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4117 u63 63) u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1042,(R (R Z5267 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1936,Z6842,Z1936,Z1936⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7710,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4670 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5423 u103 103),Z1335,Z1335⟩,⟨Z2166,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2166,Z2166⟩,(R u60 Z3007 60)⟩,⟨⟨Z559,Z4946,Z559,Z559⟩,⟨Z1430,(R Z5618 u102 102),Z1430,Z1430⟩,⟨(R u60 Z2262 60),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z933,(R Z5158 u102 102),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6719 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,(R (R Z4252 u63 63) u127 127),Z285,Z285⟩,⟨(R Z1119 u24 24),(R Z5303 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,⟨(R Z2759 u62 62),Z7744,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z486,Z4745,Z486,Z486⟩,⟨Z1359,(R Z5460 u120 120),Z1359,Z1359⟩,⟨Z2187,Z7250,Z2187,Z2187⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z586 u16 16),Z4997,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z5672 u102 102) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z981,(R (R (R Z5189 u63 63) u120 120) u127 127),Z981,Z981⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,(R (R Z4418 u63 63) u127 127),Z318,Z318⟩,⟨(R Z1170 u24 24),(R Z5344 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2046,(R (R Z7038 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2843,Z7774,Z2843,Z2843⟩⟩,⟨⟨Z506,Z4831,Z506,Z506⟩,⟨Z1392,(R (R Z5520 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2223,(R (R Z7304 u16 16) u80 80),Z2223,Z2223⟩,Z3318⟩,⟨⟨(R Z614 u80 80),Z5036,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5718 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z750 u13 13),Z5090,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1554 29),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),Z7522,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z189 u100 100),Z3996,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1024,(R Z5239 u103 103),Z1024,Z1024⟩,⟨Z1834,(R (R Z6823 u24 24) u88 88),Z1834,Z1834⟩,⟨Z2626,Z7690,Z2626,Z2626⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4592 u102 102) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),(R Z5392 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z7126,Z2136,Z2136⟩,⟨(R u60 Z2961 60),Z7818,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z544,(R (R (R Z4900 u63 63) u120 120) u127 127),Z544,Z544⟩,⟨Z1418,Z5587,Z1418,Z1418⟩,⟨(R u60 Z2250 60),(R (R Z7408 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,Z5132,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7603,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z4130,Z256,Z256⟩,⟨(R u93 Z1070 93),(R Z5280 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z6849,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z7720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4692 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5433 u100 100),Z1343,Z1343⟩,⟨Z2174,(R (R Z7194 u16 16) u80 80),Z2174,Z2174⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z563,(R (R Z4965 u63 63) u127 127),Z563,Z563⟩,⟨Z1440,(R Z5627 u103 103),Z1440,Z1440⟩,⟨Z2275,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2275,Z2275⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z954,(R Z5165 u103 103),Z954,Z954⟩,⟨Z1729,Z6742,Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R (R Z7644 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4310 u63 63) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1139,Z5316,Z1139,Z1139⟩,⟨Z2034,(R (R Z6935 u16 16) u80 80),Z2034,Z2034⟩,⟨Z2787,Z7749,Z2787,Z2787⟩⟩,⟨⟨Z492,(R (R Z4767 u63 63) u127 127),Z492,Z492⟩,⟨Z1370,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1370,Z1370⟩,⟨Z2198,Z7259,Z2198,Z2198⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z593,(R (R Z5013 u100 100) u103 103),Z593,Z593⟩,⟨(R u29 Z1468 29),(R Z5681 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨Z986,Z5201,Z986,Z986⟩,⟨(R Z1817 u103 103),(R (R Z6785 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z331,(R (R Z4465 u63 63) u127 127),Z331,Z331⟩,⟨Z1186,(R Z5355 u103 103),Z1186,Z1186⟩,⟨Z2050,(R (R Z7071 u16 16) u80 80),Z2050,Z2050⟩,⟨(R (R Z2862 u24 24) u64 64),Z7779,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z510,Z4852,Z510,Z510⟩,⟨Z1396,(R (R Z5531 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2230,(R (R Z7332 u24 24) u88 88),Z2230,Z2230⟩,Z3327⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5047 u120 120),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5727 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5104,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5789 u102 102) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7567 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4035 u120 120),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1031,Z5253,Z1031,Z1031⟩,⟨Z1838,(R (R Z6827 u24 24) u88 88),Z1838,Z1838⟩,⟨(R u60 Z2645 60),Z7698,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z380,(R (R (R Z4619 u63 63) u102 102) u127 127),Z380,Z380⟩,⟨Z1321,Z5403,Z1321,Z1321⟩,⟨Z2156,Z7139,Z2156,Z2156⟩,⟨(R u126 Z2979 126),Z7828,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z548,(R (R Z4920 u63 63) u127 127),Z548,Z548⟩,⟨(R u60 Z1422 60),Z5593,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2254 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,Z5142,Z921,Z921⟩,⟨(R u128 Z1639 128),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2512 113),Z7610,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z264,(R Z4174 u120 120),Z264,Z264⟩,⟨(R u93 Z1083 93),(R Z5287 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z6856,Z1950,Z1950⟩,⟨(R u113 Z2726 113),Z7734,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,(R (R (R Z4718 u63 63) u120 120) u127 127),Z459,Z459⟩,⟨Z1348,(R (R Z5442 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2178,(R (R Z7227 u24 24) u88 88),Z2178,Z2178⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z568,(R (R Z4978 u63 63) u127 127),Z568,Z568⟩,⟨Z1445,(R (R Z5642 u63 63) u127 127),Z1445,Z1445⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z967,(R (R (R Z5171 u63 63) u103 103) u127 127),Z967,Z967⟩,⟨(R (R Z1760 u100 100) u102 102),Z6756,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2549 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4332 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1144 u88 88),(R Z5332 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2038,(R (R Z6939 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2794,Z7755,Z2794,Z2794⟩⟩,⟨⟨Z498,Z4785,Z498,Z498⟩,⟨Z1381,(R (R Z5493 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2209,Z7288,Z2209,Z2209⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z600,(R (R Z5021 u102 102) u103 103),Z600,Z600⟩,⟨(R u29 Z1474 29),Z5693,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7456 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨Z992,Z5208,Z992,Z992⟩,⟨Z1822,(R (R Z6790 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z4469,Z343,Z343⟩,⟨(R Z1195 u88 88),(R Z5363 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R Z7076 u16 16) u80 80),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2893,Z7784,Z2893,Z2893⟩⟩,⟨⟨Z518,(R (R Z4864 u100 100) u120 120),Z518,Z518⟩,⟨Z1406,(R (R Z5541 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2237,Z7344,Z2237,Z2237⟩,Z3339⟩,⟨⟨(R Z696 u13 13),Z5060,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1508 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5111 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R (R Z7571 u24 24) u88 88),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4048 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),(R Z5259 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,Z6832,Z1871,Z1871⟩,⟨Z2651,Z7706,Z2651,Z2651⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4636 u103 103) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,(R (R Z5411 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2160,Z7148,Z2160,Z2160⟩,Z2992⟩,⟨⟨Z555,(R (R Z4936 u63 63) u127 127),Z555,Z555⟩,⟨(R u60 Z1426 60),(R (R Z5607 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2258 60),(R (R Z7420 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,(R (R Z5148 u100 100) u102 102),Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5853 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z275,Z4200,Z275,Z275⟩,⟨Z1114,(R Z5294 u120 120),Z1114,Z1114⟩,⟨Z1998,Z6863,Z1998,Z1998⟩,⟨Z2738,Z7739,Z2738,Z2738⟩⟩,⟨⟨Z472,Z4738,Z472,Z472⟩,⟨Z1355,(R Z5450 u120 120),Z1355,Z1355⟩,⟨Z2183,Z7241,Z2183,Z2183⟩,(R u60 Z3060 60)⟩,⟨⟨Z579,(R (R Z4990 u63 63) u127 127),Z579,Z579⟩,⟨Z1453,(R Z5654 u102 102),Z1453,Z1453⟩,⟨(R u45 Z2298 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R Z5179 u120 120),Z971,Z971⟩,⟨Z1770,Z6770,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,(R Z4392 u103 103),Z308,Z308⟩,⟨Z1148,(R (R Z5339 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2042,(R (R Z6975 u24 24) u88 88),Z2042,Z2042⟩,⟨(R (R Z2835 u120 120) u127 127),Z7769,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z502,Z4821,Z502,Z502⟩,⟨Z1388,(R (R Z5502 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2217,(R (R Z7299 u16 16) u80 80),Z2217,Z2217⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z607,(R Z5030 u103 103),Z607,Z607⟩,⟨(R u93 Z1485 93),(R Z5710 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z7461 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3574⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,⟨Z999,Z5224,Z999,Z999⟩,⟨Z1826,(R (R Z6806 u24 24) u88 88),Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4550 u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1199 u88 88),(R Z5369 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z7101,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z7799,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,(R (R (R Z4875 u63 63) u102 102) u127 127),Z529,Z529⟩,⟨Z1410,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1410,Z1410⟩,⟨Z2241,Z7370,Z2241,Z2241⟩,Z3359⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5069 u120 120),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2397 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5083,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2435,(R (R Z7505 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨(R Z1014 u24 24),(R Z5231 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1831,(R (R Z6820 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,(R (R (R Z4587 u63 63) u100 100) u127 127),Z357,Z357⟩,⟨(R u93 Z1281 93),(R Z5385 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7806,Z2946,Z2946⟩⟩,⟨⟨Z541,(R (R Z4893 u63 63) u127 127),Z541,Z541⟩,⟨Z1415,(R (R Z5576 u63 63) u127 127),Z1415,Z1415⟩,⟨Z2247,(R (R Z7403 u16 16) u80 80),Z2247,Z2247⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5123 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z7589,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R (R Z4119 u63 63) u127 127),Z247,Z247⟩,⟨(R u29 Z1044 29),(R (R Z5268 u100 100) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6843,Z1937,Z1937⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7712,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4671 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5425,Z1336,Z1336⟩,⟨Z2170,(R (R Z7191 u16 16) u80 80),Z2170,Z2170⟩,(R u60 Z3009 60)⟩,⟨⟨Z560,Z4947,Z560,Z560⟩,⟨(R u60 Z1431 60),(R (R Z5621 u102 102) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2264,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2264,Z2264⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R Z5159 u102 102),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z7640 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z287,Z4257,Z287,Z287⟩,⟨(R Z1121 u24 24),(R (R Z5306 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2031,Z6870,Z2031,Z2031⟩,⟨(R u126 Z2769 126),Z7745,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z488,(R (R Z4750 u63 63) u127 127),Z488,Z488⟩,⟨Z1360,(R (R Z5463 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2188,Z7251,Z2188,Z2188⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z588 u16 16),(R (R Z5001 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5674 u102 102),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7447 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z983,Z5193,Z983,Z983⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6782 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2575,(R (R Z7658 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z320,(R (R Z4419 u63 63) u127 127),Z320,Z320⟩,⟨(R Z1171 u24 24),(R Z5348 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2047,Z7060,Z2047,Z2047⟩,⟨Z2846,Z7776,Z2846,Z2846⟩⟩,⟨⟨Z507,(R (R Z4837 u63 63) u127 127),Z507,Z507⟩,⟨Z1393,(R Z5524 u103 103),Z1393,Z1393⟩,⟨Z2224,(R (R Z7305 u16 16) u80 80),Z2224,Z2224⟩,Z3319⟩,⟨⟨(R Z616 u80 80),(R (R Z5041 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5720 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7466 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,(R Z5093 u102 102),Z767,Z767⟩,⟨(R u29 Z1555 29),(R (R Z5779 u100 100) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7525,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4015 u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1025,Z5242,Z1025,Z1025⟩,⟨Z1835,(R (R Z6824 u24 24) u88 88),Z1835,Z1835⟩,⟨Z2628,Z7691,Z2628,Z2628⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4607 u102 102) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R (R Z5393 u103 103) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z7129,Z2150,Z2150⟩,⟨(R u60 Z2962 60),Z7819,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z545,Z4904,Z545,Z545⟩,⟨Z1419,(R Z5588 u100 100),Z1419,Z1419⟩,⟨Z2251,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2251,Z2251⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,(R (R Z5137 u63 63) u127 127),Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5827 u63 63) u103 103) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7605,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z4134,Z261,Z261⟩,⟨(R u93 Z1076 93),(R (R Z5281 u102 102) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z6850,Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z7721,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4706 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R Z5434 u102 102),Z1344,Z1344⟩,⟨Z2175,(R (R Z7195 u16 16) u80 80),Z2175,Z2175⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z564,(R Z4971 u103 103),Z564,Z564⟩,⟨Z1441,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1441,Z1441⟩,⟨Z2281,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2281,Z2281⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z959,(R Z5166 u103 103),Z959,Z959⟩,⟨Z1736,(R (R Z6749 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4312 u63 63) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1140,Z5321,Z1140,Z1140⟩,⟨Z2035,(R (R Z6936 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2790,Z7750,Z2790,Z2790⟩⟩,⟨⟨Z495,Z4777,Z495,Z495⟩,⟨Z1374,(R (R Z5484 u103 103) u120 120),Z1374,Z1374⟩,⟨Z2199,Z7266,Z2199,Z2199⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z594,(R Z5014 u100 100),Z594,Z594⟩,⟨(R u29 Z1469 29),(R Z5682 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3542⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z988,Z5203,Z988,Z988⟩,⟨Z1819,(R (R Z6786 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,(R (R Z4466 u63 63) u127 127),Z332,Z332⟩,⟨Z1191,Z5357,Z1191,Z1191⟩,⟨Z2055,(R (R Z7072 u16 16) u80 80),Z2055,Z2055⟩,⟨(R (R Z2864 u24 24) u64 64),Z7780,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z511,(R (R Z4858 u63 63) u127 127),Z511,Z511⟩,⟨Z1400,(R Z5533 u102 102),Z1400,Z1400⟩,⟨Z2232,(R (R Z7335 u24 24) u88 88),Z2232,Z2232⟩,Z3333⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5050 u63 63) u127 127),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7471 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z5106 u102 102),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5791 u102 102) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2466,(R (R Z7568 u24 24) u88 88),Z2466,Z2466⟩⟩,⟨⟨(R u1 Z195 1),(R Z4036 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1035,(R Z5254 u120 120),Z1035,Z1035⟩,⟨Z1839,Z6829,Z1839,Z1839⟩,⟨(R u60 Z2646 60),Z7699,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z383,(R (R (R Z4620 u63 63) u102 102) u127 127),Z383,Z383⟩,⟨Z1322,(R Z5404 u120 120),Z1322,Z1322⟩,⟨Z2157,Z7145,Z2157,Z2157⟩,⟨(R u126 Z2989 126),Z7830,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z550,Z4924,Z550,Z550⟩,⟨(R u60 Z1423 60),(R (R Z5597 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2255,(R (R Z7416 u16 16) u80 80),Z2255,Z2255⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z5143,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5842 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z7612,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z265,(R (R Z4186 u63 63) u127 127),Z265,Z265⟩,⟨Z1091,(R (R Z5288 u103 103) u120 120),Z1091,Z1091⟩,⟨Z1984,Z6857,Z1984,Z1984⟩,⟨(R Z2731 u125 125),Z7735,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z465,(R (R (R Z4719 u63 63) u120 120) u127 127),Z465,Z465⟩,⟨Z1349,Z5443,Z1349,Z1349⟩,⟨Z2179,Z7238,Z2179,Z2179⟩,(R u60 Z3054 60)⟩,⟨⟨Z569,Z4979,Z569,Z569⟩,⟨Z1447,(R (R Z5646 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z7436 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z968,Z5172,Z968,Z968⟩,⟨(R (R Z1761 u100 100) u102 102),Z6758,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2550 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,(R (R Z4365 u63 63) u127 127),Z300,Z300⟩,⟨(R Z1145 u88 88),Z5334,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2039,(R (R Z6941 u16 16) u80 80),Z2039,Z2039⟩,⟨Z2797,Z7756,Z2797,Z2797⟩⟩,⟨⟨Z499,Z4792,Z499,Z499⟩,⟨Z1383,Z5494,Z1383,Z1383⟩,⟨Z2212,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2212,Z2212⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨Z601,(R Z5023 u102 102),Z601,Z601⟩,⟨(R u29 Z1477 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z7457 u16 16) u80 80),Z2329,Z2329⟩,Z3569⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨Z993,(R Z5214 u103 103),Z993,Z993⟩,⟨Z1823,(R (R Z6794 u24 24) u88 88),Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z347,(R (R Z4510 u63 63) u127 127),Z347,Z347⟩,⟨(R Z1196 u88 88),(R Z5364 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z7078 u16 16) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2895 49),Z7785,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,(R (R (R Z4867 u63 63) u100 100) u127 127),Z519,Z519⟩,⟨Z1407,(R Z5545 u100 100),Z1407,Z1407⟩,⟨Z2238,Z7345,Z2238,Z2238⟩,Z3341⟩,⟨⟨Z714,(R Z5064 u102 102),Z714,Z714⟩,⟨(R u93 Z1527 93),(R Z5739 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R (R Z7476 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5114 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5802 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 Z2473 128),(R (R Z7572 u24 24) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,Z5261,Z1039,Z1039⟩,⟨(R u45 Z1873 45),Z6839,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7707,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4646 u63 63) u103 103) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1330,(R (R (R Z5414 u63 63) u120 120) u127 127),Z1330,Z1330⟩,⟨Z2162,Z7152,Z2162,Z2162⟩,(R Z2996 u124 124)⟩,⟨⟨Z556,Z4939,Z556,Z556⟩,⟨Z1427,(R Z5610 u100 100),Z1427,Z1427⟩,⟨(R u60 Z2259 60),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,(R (R Z5153 u100 100) u120 120),Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5856 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,(R Z4224 u103 103),Z276,Z276⟩,⟨(R Z1116 u24 24),(R (R Z5297 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1999,Z6864,Z1999,Z1999⟩,⟨Z2746,Z7741,Z2746,Z2746⟩⟩,⟨⟨Z475,Z4739,Z475,Z475⟩,⟨Z1356,(R (R Z5453 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2184,Z7242,Z2184,Z2184⟩,(R u60 Z3061 60)⟩,⟨⟨Z580,Z4991,Z580,Z580⟩,⟨Z1456,(R Z5655 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,(R (R Z5182 u63 63) u127 127),Z972,Z972⟩,⟨Z1788,Z6772,Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z4394,Z309,Z309⟩,⟨Z1160,Z5340,Z1160,Z1160⟩,⟨Z2043,(R (R Z6976 u24 24) u88 88),Z2043,Z2043⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7770,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z503,(R (R Z4825 u63 63) u127 127),Z503,Z503⟩,⟨Z1389,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1389,Z1389⟩,⟨Z2219,(R (R Z7300 u16 16) u80 80),Z2219,Z2219⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z611,(R Z5031 u103 103),Z611,Z611⟩,⟨(R u93 Z1486 93),(R Z5711 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨Z1003,(R Z5226 u102 102),Z1003,Z1003⟩,⟨Z1827,Z6809,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4551 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1200,(R (R Z5372 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u45 Z2089 45),(R (R Z7107 u24 24) u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2927 113),Z7800,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,(R Z4876 u103 103),Z530,Z530⟩,⟨Z1411,(R Z5561 u103 103),Z1411,Z1411⟩,⟨Z2242,Z7393,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5072 u63 63) u127 127),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28153 ok28153)
