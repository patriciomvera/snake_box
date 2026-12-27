import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 1108004263508508752) (lf 57349)) (node (lf 1269907) (lf 7084369475098456277038) (lf 1269907) (lf 1269907)) (node (lf 5167980613) (lf 882806692436803640) (lf 5167980613) (lf 5167980613)) (node (lf 7047274567) (lf 1098997066267033620) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499207) (lf 6420169582758764707864) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238059478307651596) (lf 1130494775062216712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 1071984265065775208) (lf 1679563) (lf 1679563)) (node (lf 62129856946281) (lf 12348489776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 7084333436405832597532) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 972862741193359374) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1153029265873731592) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 882795691481890852) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 109962840309806) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 2056436) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 8560181039900245147660) (lf 1826971) (lf 1826971)) (node (lf 3408193) (lf 134155988697136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 85771570872336) (lf 1153051261475323992) (lf 4630585349)) (node (lf 52228882882575) (lf 7084369478396991160372) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468229559387742214) (lf 972885282054144068) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781927) (lf 16375791638) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 7895981166252251250712) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 134150821576712) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 630578719991365640) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663541480) (lf 129754720993336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361882121) (lf 131951865233436) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930791) (lf 882790749048438804) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 1098997065461727240) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 109964048269376) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 1130522264732368932) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 108861181181966) (lf 1843423) (lf 1843423)) (node (lf 3178833) (lf 972878680488017976) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 1179664) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 1044943975603830854) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 7305739397988488773654) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 7896107267041817853976) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 137998104920076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528134) (lf 1098960781577469960) (lf 130856783528134) (lf 130856783528134)) (node (lf 135805995245751) (lf 129755660517446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10134659219) (lf 94568603549726) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 891797948437413910) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 82472767504396) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522845) (lf 8560181054193896308774) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346057) (lf 131956428636256) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 1130511269750145062) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 972855590743834638) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375457) (lf 1062957271447371844) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134610055) (lf 7527136352371890192400) (lf 10134610055) (lf 10134610055)) (node (lf 126456052375686) (lf 8855401037858544992332) (lf 126456052375686) (lf 126456052375686)) (node (lf 110514274869385) (lf 138004682096720) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218402152620) (lf 127554355527716) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7527046286980775231620) (lf 94568469331996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 134150821609484) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 828737101985349640) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 3113068) (lf 17181638744) (lf 3113068) (lf 3113068))) (node (node (lf 86321931657363) (lf 112160789856286) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 13154607172) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687640) (lf 738667310071709708) (lf 123159866687640) (lf 123159866687640)) (node (lf 3457325) (lf 972886377069330480) (lf 3457325) (lf 3457325))) (node (node (lf 101715094446217) (lf 7896071249239915102252) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144030826654) (lf 140748629696550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693605) (lf 135249863294996) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 1062958370958999622) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1161938600137375748) (lf 6346364587667236257808) (lf 134155988697168) (lf 1161938600137375748)) (node (lf 1279038238836817932) (lf 8855256906177794457646) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 138001057972280) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1153049057888632852) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 7084261376612771282968) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 1130511267736879112) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1130534364192292972) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 14496235568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480967) (lf 7527082315773431414812) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 1071941932995690510) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 8707754990291166740488) (lf 65426915254295) (lf 65426915254295)) (node (lf 3514795) (lf 134151424835620) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 1425454) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 2097307) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1062926485121794060) (lf 2056395) (lf 2056395)) (node (lf 3178821) (lf 1108016358136594480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 7084261372214724771856) (lf 1108019664321953896) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 7527172400960118521908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 1130533261996294212) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 738672805482364950) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957888523) (lf 7527055291976643887128) (lf 24740957888523) (lf 24740957888523)) (node (lf 91276186993368266130636814) (lf 140747891343368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464516) (lf 81372987424776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750796) (lf 100066161770526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633258023) (lf 972862741596012564) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1099005861554880520) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522833) (lf 9076689887159191650340) (lf 3522833) (lf 3522833))) (node (node (lf 118209782145159) (lf 131954281152576) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 1130533259848810532) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 129751902421006) (lf 1826975) (lf 1826975)) (node (lf 3342673) (lf 8560262128882793775160) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617319431) (lf 7379472327789397770256) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682631049348) (lf 131953610063926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933703852101) (lf 1130534361642156102) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194605) (lf 972859988790345750) (lf 7584194605) (lf 7584194605))) (node (node (lf 112709673787525) (lf 112160387203096) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 1130511268005314572) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783495310) (lf 108860778528776) (lf 130856783495310) (lf 130856783495310)) (node (lf 1112522164304265398) (lf 14496235600) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 8855247890182446678046) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1130534358420930582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794713) (lf 9395634188) (lf 794713) (lf 794713)) (node (lf 3522847) (lf 1107976775717748774) (lf 3522847) (lf 3522847))) (node (node (lf 48932092846101) (lf 7379481350381815316524) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592311) (lf 137999850012710) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 7896107262643771342864) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 131955757547606) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 138005219033168) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994217999302828) (lf 135250937036836) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 25840603750411) (lf 105563585773596) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 140747891376140) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078722576) (lf 1044909887320358920) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 25502253116) (lf 135255500439656) (lf 25502253116) (lf 25502253116))) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719541) (lf 655387) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 76971183046668) (lf 778323) (lf 778323)) (node (lf 3211569) (lf 118753162035248) (lf 3211569) (lf 3211569))) (node (node (lf 828746454143238280) (lf 8855337969871575646252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 108862053597232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1062930883168043028) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 8560262136579375169606) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 140753326932048) (lf 1138823)) (node (lf 121506572181645) (lf 105564793733166) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649892996) (lf 1130534360702631992) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040927463) (lf 101165136543766) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 98966247473176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674276) (lf 137997836746760) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1130538762373087342) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 1998896) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 8855301932278463594524) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 1107970730014720014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 972852292208951304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 8560118002699601379364) (lf 3227913) (lf 3227913))) (node (node (lf 87421443301511) (lf 131953475846196) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 90170355744804) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 8707836057283482812428) (lf 15101304989) (lf 15101304989)) (node (lf 3342661) (lf 8560172056890246201400) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459926) (lf 8265105214304626065460) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575462789254) (lf 138005085454404) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110461640) (lf 8560027923010472411158) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217707533) (lf 6715425574329711493144) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971431) (lf 698140415009931276) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 8559955857719852957704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 129755526299716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 117658348077086) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 134150821675028) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 78074720927756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375385) (lf 9076770951952484466724) (lf 3375385) (lf 3375385))) (node (node (lf 7896026202252887867526) (lf 123158724870216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 138005085192228) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 7969732108252646506510) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359063) (lf 1099008063799394360) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764852231) (lf 7084333429808762830864) (lf 4764852231) (lf 4764852231)) (node (lf 1324114368627269638) (lf 112163071557696) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 48933166948361) (lf 1130538759688732742) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873101) (lf 1153049058022850582) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049477) (lf 131951596797976) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 137998105182220) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388905489) (lf 129751499767816) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986683961) (lf 1998928) (lf 7986683961) (lf 7986683961))) (node (node (lf 15944596496403) (lf 7379562407478526738462) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 11007123492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729113) (lf 9395896332) (lf 729113) (lf 729113)) (node (lf 3309861) (lf 1044936275599491120) (lf 3309861) (lf 3309861))) (node (node (lf 10330573028832560988168) (lf 7084360466799689891884) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309023) (lf 1130531060959739942) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 9932505108) (lf 1990887) (lf 1990887)) (node (lf 3228009) (lf 8707908145663846449220) (lf 3228009) (lf 3228009)))) (node (node (node (lf 40133852274697) (lf 7896125277042280857616) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053937981860438154) (lf 698136016694919176) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044953874296258756) (lf 1130531064315183192) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194347) (lf 108862791794726) (lf 16175194347) (lf 16175194347))) (node (node (lf 96216999387275) (lf 131951865233436) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579237) (lf 1130493675953225742) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8560117987306438590472) (lf 14430134419) (lf 14430134419)) (node (lf 17248813248) (lf 17181802604) (lf 17248813248) (lf 17248813248))) (node (node (lf 702645114753925252) (lf 105564659515436) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105565532897460) (lf 15570526312) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 7969822179145682452492) (lf 1827037) (lf 1827037)) (node (lf 3522869) (lf 16375218224) (lf 3522869) (lf 3522869))) (node (node (lf 972878684850667656) (lf 112161729380396) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197744825) (lf 138003205521456) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 8560181044298291658772) (lf 15906676901) (lf 15906676901)) (node (lf 3539321) (lf 1099005865715630150) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1089541) (lf 6420169578360718196752) (lf 8707908156658962727000) (lf 1089541)) (node (lf 990895282651873420) (lf 8265105211006091182126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468229559387750471) (lf 891820488761327684) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16577847527) (lf 118757322850326) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 1130531058946473992) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124497688531386380) (lf 140753998405750) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363561) (lf 108863999754296) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 26939175854089) (lf 112160655638556) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 1130493676355878932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1107960283043332104) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 7969876235535350530084) (lf 3195149) (lf 3195149))) (node (node (lf 118207768879239) (lf 117659958689846) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 1130511269615927332) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 90169483231246) (lf 6510338135) (lf 6510338135)) (node (lf 3260743) (lf 7969885253729721565240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (node (lf 1315079681447600132) (lf 7527136373262611120182) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259987013) (lf 108862053679174) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582792) (lf 891795194289455126) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 81000834017446539126980612) (lf 7084369463003828371480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 1130493675819008012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681615) (lf 7231799291609604079624) (lf 16040681615) (lf 16040681615)) (node (lf 134706416615604) (lf 17181474884) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1204243) (lf 7084324430306089467934) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 16845553686) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 5534689831825006821388) (lf 6510288983) (lf 6510288983)) (node (lf 3391773) (lf 7231952430489609371686) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 131955086458956) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 91269867372582) (lf 499741) (lf 499741)) (node (lf 1153045214564942040) (lf 1153029266276384782) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440987) (lf 1098987173883461700) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597689991) (lf 7527082309176361648144) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 8855355999663247949896) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 127553751547984) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 107763145932836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6346382602072256233604) (lf 7084261378811794538524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 1062934733606715404) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 17180983304) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693418338057388088) (lf 129756868477016) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1946361877) (lf 7527172388865490616350) (lf 1946361877) (lf 1946361877)) (node (lf 3825655861) (lf 1269808) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 16375709708) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227943) (lf 107757508788272) (lf 3227943) (lf 3227943))) (node (node (lf 119307280507029) (lf 7084369473998944649260) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575583) (lf 134151559929894) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 127553281785876) (lf 7315726437) (lf 7315726437)) (node (lf 3244397) (lf 140753864523844) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740205143286557491204) (lf 117657408552976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 16845438984) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 138005085618264) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194287) (lf 129753513033766) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 7379472334386467536924) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740197) (lf 1130511268139532302) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973254165) (lf 8560172030501967134728) (lf 5973254165) (lf 5973254165)) (node (lf 3162371) (lf 16510779510) (lf 3162371) (lf 3162371))) (node (node (lf 810733705035423876) (lf 1409068) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105565532881048) (lf 16846258284) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 7969876222341210996748) (lf 1810587) (lf 1810587)) (node (lf 3473723) (lf 1062968266563715120) (lf 3473723) (lf 3473723))) (node (node (lf 253979) (lf 131952938975276) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 130852286480432) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 1044916484390387732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391869) (lf 140753864540230) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 140751984590928) (lf 90117)) (node (lf 1269899) (lf 7379517380278345973806) (lf 1269899) (lf 1269899)) (node (lf 11953940561512800755716) (lf 1130511270958104632) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274535) (lf 8707908119275567382548) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 85772107743256) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238057828838834188) (lf 137997836484616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1130534363923857512) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946257) (lf 13153894448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480971) (lf 7895990175650529263644) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 1044920335231418382) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 891787498379329544) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 891802890870849572) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 112161863598126) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455200006170) (lf 16509747227) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 8707754992490189996044) (lf 1728715) (lf 1728715)) (node (lf 3506497) (lf 1108013059601662000) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1108019663248212056) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 7896026217641687826484) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14430052551) (lf 1130522266879852612) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 135249997512726) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 8855211858086892765208) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 138005084962824) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 7969624018563054534664) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525096) (lf 16376070200) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44533509398541) (lf 94568603549726) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 891797948303196180) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1153040260990173192) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260687) (lf 8560181053094384680996) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488007) (lf 112163071557696) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 1044925283906158628) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 9530114062) (lf 15101321375) (lf 15101321375)) (node (lf 3211601) (lf 1044936275599687736) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 6420241635954756255760) (lf 1105927) (lf 1105927)) (node (lf 98967590576260) (lf 8265105215404137693238) (lf 98967590576260) (lf 98967590576260)) (node (lf 57730333745223) (lf 1130531063107223622) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 7969822184643240591382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 8265042148516679974936) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622125) (lf 828747552983023628) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059348295822) (lf 9127198728) (lf 122059348295822) (lf 122059348295822)) (node (lf 135805928259798) (lf 16376184902) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12013707411) (lf 7084333437505344225310) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 85222218137622) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 675616913140924428) (lf 5973401673) (lf 5973401673)) (node (lf 3359007) (lf 8781541983078813581350) (lf 3359007) (lf 3359007))) (node (node (lf 48932092846103) (lf 1835104) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 891803996086911014) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652184) (lf 1044913185855504398) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408225) (lf 134153572581444) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 8855301925681393827856) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 123158993305676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 16375832656) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855504637150434525356) (lf 129753378816036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980976582788) (lf 95667980976156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 138005084995596) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 882780298319101960) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 25502253116) (lf 129757942218856) (lf 25502253116) (lf 25502253116))) (node (node (lf 99516071190675) (lf 8265105202209998159902) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 16845930564) (lf 4362543157) (lf 4362543157)) (node (lf 119311374549144) (lf 7969732107153134878732) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359023) (lf 1044943972181000240) (lf 3359023) (lf 3359023))) (node (node (lf 119307280490633) (lf 8855301941074556616748) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 138001057775664) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 17181081620) (lf 6778560549) (lf 6778560549)) (node (lf 3309935) (lf 134153706799174) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 6420151563962208682000) (lf 1108013059601662032) (lf 1106053)) (node (lf 1279055281468424212) (lf 100067235512366) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125907840311429) (lf 972878684984377400) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 140753864130580) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 8855148807692109463576) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 891797947497889800) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 138005085782124) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 15570108464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222791) (lf 98966515908636) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 1130534357884059662) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 1098987169856929800) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 1107975676205858852) (lf 3547567) (lf 3547567))) (node (node (lf 87421443301523) (lf 105565196386356) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 2097403) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 134149814485004) (lf 1663131) (lf 1663131)) (node (lf 3195205) (lf 135256305745968) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 7526983229984559317008) (lf 140753864818792) (lf 4630683653)) (node (lf 105014031999119) (lf 109963242962996) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503909063) (lf 1071964473856475204) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 6789140491931134230550) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932939) (lf 7895990173451506008088) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 698136016963354636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990904631520952460) (lf 666607514862911496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 13153992772) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 105563719991326) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 1044920335634071572) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 9076842994153359736840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490067) (lf 1153030367264423972) (lf 3490067) (lf 3490067))) (node (node (lf 6715326495144419672198) (lf 1572928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 1071946881670430756) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 16375726094) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 1098997068682952760) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764803079) (lf 7527046280379342618640) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 8855337980866691924032) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 134153707413574) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 1107967979624726550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293082253) (lf 8265105198911463276568) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 891797947766325260) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978770662473870) (lf 9127460872) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 135805122822326) (lf 15570108496) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14161436819) (lf 98966650126366) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 134150821691414) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 101164465455116) (lf 6510288921) (lf 6510288921)) (node (lf 3178789) (lf 140748629082150) (lf 3178789) (lf 3178789))) (node (node (lf 48932092846089) (lf 7527055302971760164908) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 972868789379727398) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 675621311187435540) (lf 1925349) (lf 1925349)) (node (lf 3539297) (lf 8707836088069808390212) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 8265042144118633463824) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 131956428636256) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 17181139024) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 17181212708) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 109961632350236) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 698140415144149006) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461164236816) (lf 7231952413996934955016) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419248833) (lf 17181769832) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 99516071190661) (lf 95669054717996) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 1269840) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 972854491231944716) (lf 778315) (lf 778315)) (node (lf 3244337) (lf 127550328799280) (lf 3244337) (lf 3244337))) (node (node (lf 972861642219094152) (lf 109962706092076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702576) (lf 138001997414448) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 134150351093780) (lf 15638241445) (lf 15638241445)) (node (lf 3375481) (lf 1098997069622476870) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 5829873768000938803216) (lf 1108016358136594512) (lf 1204359)) (node (lf 846763051944411276) (lf 7527172397661583638574) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125357748953220) (lf 134152767889464) (lf 125357748953220) (lf 125357748953220)) (node (lf 16577798375) (lf 107762206408726) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 100065759117336) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 972862740790706184) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 140753461534830) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 16509747248) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9346855575561) (lf 105563585773596) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 698140415546802196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1044909887320621064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 1098979475154468900) (lf 3293449) (lf 3293449))) (node (node (lf 100615985504407) (lf 1474612) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 137999715532836) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 1098997065730162700) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 8781532985775163473976) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 95667175669776) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 1107993270875504708) (lf 1646665) (lf 1646665)) (node (lf 131957033582820) (lf 9076536757075279380502) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217805837) (lf 7084360455804573614104) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 9395462156) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 82472499068936) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443654372) (lf 130855037943876) (lf 16443654372) (lf 16443654372))) (node (node (lf 9731948684) (lf 131951999451166) (lf 9731948684) (lf 9731948684)) (node (lf 101717107957911) (lf 138005085061140) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7231763265011608305676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408153) (lf 8707908128071660404772) (lf 3408153) (lf 3408153))) (node (node (lf 7896026205551489900678) (lf 131954818023496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499765) (lf 1107975678689460260) (lf 499765) (lf 499765)) (node (lf 193520556769360) (lf 7231952417295469838350) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424599) (lf 1108019661100728376) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617434119) (lf 7527055287578597376016) (lf 2617434119) (lf 2617434119)) (node (lf 1324114369164140550) (lf 117660629778496) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729259970569) (lf 140750777180230) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 91270471270436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093893) (lf 86871887822876) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672337) (lf 972862741059141644) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 130851011411976) (lf 62128917192781) (lf 62128917192781)) (node (lf 7047159865) (lf 16509747280) (lf 7047159865) (lf 7047159865))) (node (node (lf 29139004465171) (lf 7527136360068471586846) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 16845668388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 118756651761676) (lf 6510288969) (lf 6510288969)) (node (lf 3326245) (lf 134152767078448) (lf 3326245) (lf 3326245))) (node (node (lf 10330573028832560971784) (lf 7527082324569524437036) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 1130533259983028262) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 101165002326036) (lf 1990891) (lf 1990891)) (node (lf 3309929) (lf 9076843027138708570180) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9739988966106397196292) (lf 8855355968876922372112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 698139315229851656) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1130533263338471512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 11140726822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956875) (lf 1277980) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 747682759824424974) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1098979473275420680) (lf 16309182611) (lf 16309182611)) (node (lf 141303352131776) (lf 16376512622) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 810733705035423890) (lf 109962706092076) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 864792845495992472) (lf 16846225512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 1098979473543856140) (lf 1810643) (lf 1810643)) (node (lf 3359031) (lf 135247849717808) (lf 3359031) (lf 3359031))) (node (node (lf 972878684850651272) (lf 8855401020266358947884) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197728441) (lf 127553751547952) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 1098987170662236180) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 9076843028238220197958) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 872488965) (lf 6641530507245635469328) (lf 1099005866923589720) (lf 872488965)) (node (lf 8117414155484147122316) (lf 8855401021365870575662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468220762355195910) (lf 1130512371275055172) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911047) (lf 127553416003606) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 123155503644696) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1130533257969762312) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 5460866824533992112136) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419347177) (lf 12348686392) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361898505) (lf 8265105201110486532124) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 747682760227078164) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 140746615816200) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 8560172045895129923620) (lf 3244301) (lf 3244301))) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 891802896575283236) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 9529851918) (lf 6510338079) (lf 6510338079)) (node (lf 3293511) (lf 1098987173078155320) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 112159850332176) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069726666756) (lf 105565330604086) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 40136939708425) (lf 138001997496390) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033566408) (lf 82468741185558) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 86321394720907) (lf 100065759117336) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 747682759690207244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14966907023) (lf 7305586267904576503816) (lf 14966907023) (lf 14966907023)) (node (lf 16443539636) (lf 13288210502) (lf 16443539636) (lf 16443539636))) (node (node (lf 1543675923) (lf 7527046288075924013086) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 738675561106538518) (lf 135802505339063) (lf 135802505339063)) (node (lf 729175) (lf 666609713886167052) (lf 729175) (lf 729175)) (node (lf 3440925) (lf 7305739406784581795878) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301653) (lf 1671244) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 137999849750566) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 891790796914212878) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 1153030369411907652) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (node (lf 100067236438150) (lf 117661166649416) (lf 100067236438150) (lf 100067236438150)) (node (lf 57730333745161) (lf 138004279394384) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057627309) (lf 108862657576996) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7526974222789667537028) (lf 7526983236581629083676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333661712) (lf 1130533258238197772) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750363153) (lf 7305658325498614562824) (lf 53331750363153) (lf 53331750363153)) (node (lf 206715166064696) (lf 130856380121176) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 3556974613) (lf 109961766567966) (lf 3556974613) (lf 3556974613)) (node (lf 35737953558553) (lf 2056240) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 135249326424076) (lf 119311441666201) (lf 119311441666201)) (node (lf 3309863) (lf 972885277557686320) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462601) (lf 7896026213243641315372) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 138005085208614) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 129752305074196) (lf 7047258181) (lf 7047258181)) (node (lf 3309933) (lf 1153056757691367492) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740205143287027277830) (lf 131951059927056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926672416805) (lf 738675560167014408) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 140751985139800) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911023) (lf 16375922726) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 7527046286976412385308) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740181) (lf 891797947900542990) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922882973764) (lf 8707745983091911983112) (lf 186922882973764) (lf 186922882973764)) (node (lf 3187075) (lf 2097396) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 98967723868206) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 15973179502) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8560172032700990390284) (lf 1827027) (lf 1827027)) (node (lf 3506491) (lf 1108004263508508720) (lf 3506491) (lf 3506491))) (node (node (lf 221203) (lf 7084360467899201519662) (lf 221203) (lf 221203)) (node (lf 140750441922744) (lf 138004682096688) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 134150351355924) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 1044953867785797712) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 1062977062656868432) (lf 90119)) (node (lf 1286173) (lf 7527091332868290822190) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 891813891691561016) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1099005862360186900) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 1130504670667014152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 138005085749352) (lf 1925323) (lf 1925323)) (node (lf 62129856946225) (lf 13288128560) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222795) (lf 8855220867485170778140) (lf 11745222795) (lf 11745222795)) (node (lf 134702859493557) (lf 1130531059349127182) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 7969885227341442498568) (lf 65426915254343) (lf 65426915254343)) (node (lf 3416479) (lf 972867685371478052) (lf 3416479) (lf 3416479))) (node (node (lf 30238650327047) (lf 123156980039726) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564861) (lf 16510050422) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 972854491232206860) (lf 2056403) (lf 2056403)) (node (lf 3522881) (lf 140753058463792) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 6346391609265000529936) (lf 8781713156148537688168) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 100067638165556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 1044942876092203076) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 17181098006) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 94568200896536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1107970729612066824) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 9076428662987640897544) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 95668115193886) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508519) (lf 1130512368053829652) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 8707908112678497615880) (lf 135804116164759) (lf 135804116164759)) (node (lf 3408145) (lf 8707755005684329529380) (lf 3408145) (lf 3408145))) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 1130531060825522212) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 118756785979406) (lf 1827031) (lf 1827031)) (node (lf 3244369) (lf 134152767275064) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1006706695) (lf 6641602564839673528336) (lf 1006706695) (lf 1006706695)) (node (lf 125355869642884) (lf 117659958689846) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 1130533262130511942) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 9076626829067826954262) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 8855337958876459368472) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189365777) (lf 1130504670935449612) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855441318030) (lf 101164197019656) (lf 130855441318030) (lf 130855441318030)) (node (lf 135805928259766) (lf 135253218738246) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161191059) (lf 8855220868584682405918) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 1130533258909286422) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401625) (lf 7969669056758351577100) (lf 5973401625) (lf 5973401625)) (node (lf 3408159) (lf 9076689888258703278118) (lf 3408159) (lf 3408159))) (node (node (lf 31337759285257) (lf 1966192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 1130512369261789222) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 8560262105793049591822) (lf 843877) (lf 843877)) (node (lf 3440993) (lf 1107993268392165444) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 131955086458956) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 16846323792) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994218401956012) (lf 130852890460196) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 1107970729880502284) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226405969936) (lf 74772159791112) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3113020) (lf 130857453863016) (lf 3113020) (lf 3113020))) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 13288824902) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905540248) (lf 828739301008605196) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3457327) (lf 1062958370958917680) (lf 3457327) (lf 3457327))) (node (node (lf 119309428007061) (lf 105564659515436) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806208975238779568176) (lf 107762541953072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 738671705970737172) (lf 15906709733) (lf 15906709733)) (node (lf 3342703) (lf 1107994367903793222) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 7379382255796850196496) (lf 140753058463824) (lf 1138821)) (node (lf 1279055281468424204) (lf 7527136368864564609070) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125358017413317) (lf 1130533261190987832) (lf 125358017413317) (lf 125358017413317)) (node (lf 7986798631) (lf 90170020102166) (lf 7986798631) (lf 7986798631))) (node (node (lf 684626317392527492) (lf 86871619387416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812884109) (lf 1130512367248523272) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 134156391768174) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695761) (lf 15838576688) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745353871) (lf 100066027552796) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 134150821625870) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 9076689871766028861448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7305739405685070168100) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 747687708499165220) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 140746884251660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227973) (lf 17181868080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 8855148803294062952464) (lf 140753999134838) (lf 4630814725)) (node (lf 855771350710796430) (lf 8855355988668131672116) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14430036103) (lf 1130534361507938372) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 7231862349700968775702) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 8855220865286147522584) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 698139315498287116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 7305577260705321746440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 118760409858116) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 109961766567966) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 1130533258775068692) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1153049057083326472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 8560262117887677497380) (lf 3162391) (lf 3162391))) (node (node (lf 7895918115861830975622) (lf 112163608428616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 1130534359360454692) (lf 532541) (lf 532541)) (node (lf 1585320401457315920) (lf 135249460641806) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 9076770962947600744504) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1543626759) (lf 8855211853688846254096) (lf 1543626759) (lf 1543626759)) (node (lf 1324087980348203014) (lf 109964048269376) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120437257) (lf 138005085470790) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 140747555340310) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 8855401009271242670104) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695688721) (lf 1130512367516958732) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395977) (lf 118756383326216) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986815065) (lf 15838576720) (lf 7986815065) (lf 7986815065))) (node (node (lf 7748434236364146507923) (lf 8855256897381701435422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 138005085077526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729161) (lf 107761535320076) (lf 729161) (lf 729161)) (node (lf 3195173) (lf 1153040263003439142) (lf 3195173) (lf 3195173))) (node (node (lf 10330573011789929414664) (lf 8855220876281263800364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592287) (lf 1130522264866586662) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 675621313334919188) (lf 1990885) (lf 1990885)) (node (lf 3178857) (lf 1098997069488259140) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7305658333200028598407) (lf 8855337954478412857360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 698134917183275016) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 17181925456) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503521126143666995246) (lf 101166210285606) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961448974183116652550) (lf 112160655638556) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1089971177462849682) (lf 10403037198) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 712787) (lf 828737103596027912) (lf 712787) (lf 712787)) (node (lf 17248944352) (lf 16376496236) (lf 17248944352) (lf 17248944352))) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 2056272) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 1062926485121531916) (lf 778267) (lf 778267)) (node (lf 3309873) (lf 129749620490288) (lf 3309873) (lf 3309873))) (node (node (lf 972878684850667668) (lf 7896125292435443646508) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047669808) (lf 10402529328) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 1098986071150592020) (lf 16443613413) (lf 16443613413)) (node (lf 3424633) (lf 1153040265150922822) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 135256305746000) (lf 1204363)) (node (lf 990878240020267148) (lf 7896125293534955274286) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358017388676) (lf 138005085356088) (lf 125358017388676) (lf 125358017388676)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609030) (lf 105563317338136) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763674252) (lf 1130522262853320712) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 138005220065398) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 2097200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854093) (lf 7527172387765978988572) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 10403086356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1062924286098538504) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 9076626836764408348708) (lf 3326217) (lf 3326217))) (node (node (lf 118208171548823) (lf 105565330604086) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 828752501791981604) (lf 2056383) (lf 2056383)) (node (lf 123160135041180) (lf 1099005861823315980) (lf 123160135041180) (lf 123160135041180)) (node (lf 3211591) (lf 1098986073566511160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1130538759554515012) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 7305658333195195957270) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 80999653353768227677749252) (lf 7896017195049270280216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 10403020812) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681671) (lf 6124994647185017716744) (lf 16040681671) (lf 16040681671)) (node (lf 134706416615604) (lf 16376168516) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731948680) (lf 1294366) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669491) (lf 140747891441684) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 7969633027961332547596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424537) (lf 8781695104366632828964) (lf 3424537) (lf 3424537))) (node (node (lf 7896026205551422750854) (lf 1638472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 1130538757407031332) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490649) (lf 1098979473678073870) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359067) (lf 140753864425528) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 8855220860888101011472) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912193109417990) (lf 123158187999296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333810761) (lf 118757658394704) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307900154029) (lf 11006246948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 6346391615862070296604) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446929) (lf 1044920335097200652) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395921) (lf 16375676936) (lf 53331750395921) (lf 53331750395921)) (node (lf 206716105719864) (lf 2097232) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1946329107) (lf 8855301933377975222302) (lf 1946329107) (lf 1946329107)) (node (lf 1515577) (lf 11141341222) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 127552744914956) (lf 6510288921) (lf 6510288921)) (node (lf 3162407) (lf 1107986671322202160) (lf 3162407) (lf 3162407))) (node (node (lf 84122774184073) (lf 8855247897879028072492) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 1071947981182058534) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 9932767252) (lf 133056612319460) (lf 133056612319460)) (node (lf 3342697) (lf 1153049061109858372) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760533807327459983364) (lf 112159850332176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 698140414741495816) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 1071975468972752984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 118758396592166) (lf 16175194343) (lf 16175194343))) (node (node (lf 87420906365063) (lf 6420241642551826022428) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363464596172608782356) (lf 85221681004558) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 133055269986450) (lf 882780299124572168) (lf 133055269986450) (lf 133055269986450)) (node (lf 141303352131776) (lf 135255903092846) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 810731505810817156) (lf 112161729380396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 15838576667) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 7305793435686459179020) (lf 1810635) (lf 1810635)) (node (lf 3359035) (lf 17180524592) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 106115624304824) (lf 138004279394352) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 9076689878363098628116) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 1153049061244076102) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1409359877) (lf 7084252365015470014480) (lf 1153049062452035672) (lf 1409359877)) (node (lf 1302559) (lf 117659421818926) (lf 1302559) (lf 1302559)) (node (lf 1468229558448218118) (lf 107762542051396) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911015) (lf 129752439291926) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 1245208) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 1071941932593037320) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 5534653800828964536328) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990184) (lf 118759604551736) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44533509398543) (lf 117658213859356) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 85222083657748) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 8560262102494514708488) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162383) (lf 1098986072224333860) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 1130512369127571492) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 101164599672846) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 9076689898154307928120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (node (lf 1315106070263537668) (lf 7527172402059630149686) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933703852103) (lf 972886381565771846) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 972859988790083606) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 8855301930079440338968) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 1130494775330652172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040648847) (lf 675614716265152520) (lf 16040648847) (lf 16040648847)) (node (lf 2023543) (lf 118760544075846) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 7895981169550786134046) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 747682760361295894) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 666609716033650700) (lf 5973401625) (lf 5973401625)) (node (lf 3473693) (lf 1098979475288686630) (lf 3473693) (lf 3473693))) (node (node (lf 48929945346069) (lf 131955757547606) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 1130504672680280102) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 7969885230639977381902) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490139) (lf 972885277557784644) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 7084369458605781860368) (lf 11208302727) (lf 11208302727)) (node (lf 126456052433063) (lf 123158724870216) (lf 126456052433063) (lf 126456052433063)) (node (lf 119310502125765) (lf 138004547862608) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 11006509092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046280383705464964) (lf 8855148809891132719132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1071941932861472780) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 747672310303211528) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056435) (lf 16376332376) (lf 2056435) (lf 2056435))) (node (node (lf 1946329093) (lf 7896125284738862252062) (lf 1946329093) (lf 1946329093)) (node (lf 4362543159) (lf 12349300792) (lf 4362543159) (lf 4362543159)) (node (lf 123709622395033) (lf 17181016076) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326247) (lf 1044942872669356080) (lf 3326247) (lf 3326247))) (node (node (lf 119307280507017) (lf 100067101294636) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292319) (lf 1107976778201088038) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 130851816718356) (lf 7047258149) (lf 7047258149)) (node (lf 3162479) (lf 972886377069412422) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205143287027277828) (lf 85772107743256) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926672416781) (lf 1130493675550572552) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 140754334449752) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 135251071254566) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671497359) (lf 8855211860285916020764) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025331) (lf 85221681266702) (lf 134702591025331) (lf 134702591025331)) (node (lf 186922882973716) (lf 1098986070345285640) (lf 186922882973716) (lf 186922882973716)) (node (lf 3195139) (lf 17181884534) (lf 3195139) (lf 3195139))) (node (node (lf 17044108140563) (lf 100067235512366) (lf 17044108140563) (lf 17044108140563)) (node (lf 499739) (lf 16846274670) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 891789697402585100) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 140751984590896) (lf 3350935) (lf 3350935))) (node (node (lf 1286299) (lf 7896017207143898185774) (lf 1286299) (lf 1286299)) (node (lf 140750441906360) (lf 16846323760) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 1107966880113098772) (lf 7449944167) (lf 7449944167)) (node (lf 3441021) (lf 1062968266563715152) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 1071984262045827152) (lf 155655)) (node (lf 10478020865789331144716) (lf 7896026214343152943150) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 112713432342661) (lf 1130512370469748792) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 9076843000750429503508) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499205) (lf 6420178589958019465240) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 882790748243132424) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 140753058881640) (lf 1663115) (lf 1663115)) (node (lf 62129856913489) (lf 655408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911367) (lf 95667980976156) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 1130533258372415502) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8560181037701221892104) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 1071946878650023972) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 131953073193006) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 16846340214) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1044912086343876620) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 140753326932016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 6420178585559972954128) (lf 1153051262549065832) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 105565196386356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 1130531062973005892) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 7084333434206809341976) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 1130538755527983112) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 78074452492296) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 17181376568) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244958226898321416) (lf 98966650126366) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424767508503) (lf 85222083919892) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 8781695088973470040072) (lf 135804653068487) (lf 135804653068487)) (node (lf 3457297) (lf 1098987171735978020) (lf 3457297) (lf 3457297))) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 1062939682415673380) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 127552879132686) (lf 14967038111) (lf 14967038111)) (node (lf 3293521) (lf 1107986671322398776) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1543577607) (lf 7084324422609508073488) (lf 1543577607) (lf 1543577607)) (node (lf 125356406513796) (lf 123157516910646) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729259986953) (lf 1071965573368102982) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194637) (lf 882787995705966614) (lf 7584194637) (lf 7584194637))) (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688749) (lf 882790748511567884) (lf 62125695688749) (lf 62125695688749)) (node (lf 130856783528078) (lf 107761266884616) (lf 130856783528078) (lf 130856783528078)) (node (lf 135805928128694) (lf 17181491270) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12013723795) (lf 95668115193886) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1071941933532561430) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 90169349013516) (lf 6510288969) (lf 6510288969)) (node (lf 3440927) (lf 972868784883367974) (lf 3440927) (lf 3440927))) (node (node (lf 48929945329673) (lf 7084333445201925619756) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 91269867634726) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1153040261392826382) (lf 876645) (lf 876645)) (node (lf 3490145) (lf 140750642348100) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 7527172381168909221904) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 123159664394326) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 135250333057104) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 16375906340) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603766799) (lf 100066027552796) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 1130538755796418572) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755344) (lf 972852292208689160) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 25502253116) (lf 16376463464) (lf 25502253116) (lf 25502253116))) (node (node (lf 86321931657349) (lf 123155906297886) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 16845946950) (lf 4362543129) (lf 4362543129)) (node (lf 123159866572952) (lf 891789696731316236) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178801) (lf 1107994367903711280) (lf 3178801) (lf 3178801))) (node (node (lf 119309428007049) (lf 7527172396562072010796) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806208975238779568176) (lf 138001863180336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 972858889278455828) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 140750776565830) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 8855121781696298680336) (lf 1071986461069115472) (lf 1204357)) (node (lf 103914386137229) (lf 8855301942174068244526) (lf 103914386137229) (lf 103914386137229)) (node (lf 112163609419908) (lf 1071957876786708536) (lf 112163609419908) (lf 112163609419908)) (node (lf 6912794663) (lf 10066722838) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 95667712540696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 85221278613512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 1108016360619688046) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695729) (lf 15972810800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6420178585566483398790) (lf 7527136358968959959068) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 138005085011982) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1153030365385375752) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 7969822192339821985828) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 112162266251316) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1130494776941264932) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 8560262104693537964044) (lf 15101305037) (lf 15101305037)) (node (lf 3293509) (lf 882806687403638840) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 86871082516496) (lf 9463472261) (lf 9463472261)) (node (lf 999886538786652302) (lf 112162266251316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503777927) (lf 134153573195844) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388489) (lf 7305649325995941199894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143965709) (lf 95667712540696) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 1130484879725854732) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 666607517010395144) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 112160789856286) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 1071941933398343700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1108019657879502856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 8707836070477622345764) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551489900690) (lf 117661166649416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 134151425712164) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818520) (lf 17181032462) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539285) (lf 1099005864776106040) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617368583) (lf 94567664025616) (lf 2617368583) (lf 2617368583)) (node (lf 1324114369164197927) (lf 8855355995265201438784) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745221) (lf 1107994370387132486) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016382146554406048989228) (lf 8707908120375079010326) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 85221547048972) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 127552476479496) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986815033) (lf 15972810832) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1107970730551590934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 108861046964236) (lf 5973286937) (lf 5973286937)) (node (lf 3227941) (lf 972878680487821360) (lf 3227941) (lf 3227941))) (node (node (lf 10330573028832560988180) (lf 95669054717996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309039) (lf 1044926383417786406) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 90169885884436) (lf 1925351) (lf 1925351)) (node (lf 3211625) (lf 1153040265016705092) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 1130480481410842632) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1044953871208480856) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503521126143666995246) (lf 107763280150566) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87420906365067) (lf 123155772080156) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 738675560569667598) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 7969822176946659196936) (lf 16309215443) (lf 16309215443)) (node (lf 17248944320) (lf 135255768875116) (lf 17248944320) (lf 17248944320))) (node (node (lf 6641530511650192507012) (lf 100067101294636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 16846094424) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297153620230170) (lf 1107962482066325516) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3424565) (lf 130849266335792) (lf 3424565) (lf 3424565))) (node (node (lf 7969822186296669536392) (lf 8855355984270085161004) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187618913452080) (lf 16844980272) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 891794095449096212) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 8707908146763358076998) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 80273610948740) (lf 6346382602065745772560) (lf 17181868112) (lf 80273610948740)) (node (lf 990895282651873428) (lf 112161863598126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 140749837656120) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 10066984982) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609028) (lf 109961363914776) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 1044920334828765192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12248998395249496195084) (lf 17181868187) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419363565) (lf 107764488110136) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898509) (lf 109961632350236) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 738675560972320788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 134149546049544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834823) (lf 109963377180726) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 882795697320525860) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1098959682468478990) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 1153029269094957112) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 140750642962500) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108541542600) (lf 747680006884605974) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000833945388945089052676) (lf 98966247473176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 738675560435449868) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 675614714117668872) (lf 13624729743) (lf 13624729743)) (node (lf 16443654324) (lf 135253084520516) (lf 16443654324) (lf 16443654324))) (node (node (lf 9731932296) (lf 6420241643651337650206) (lf 9731932296) (lf 9731932296)) (node (lf 105015777091751) (lf 10403102742) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8559928838321111941132) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 9076843009546522525732) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 117661435084876) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 140748495478820) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 882783597659455502) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391835) (lf 8707755023276515573828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 131954281152576) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 138003205521488) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057823949) (lf 101166076067876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552966797) (lf 6420178592157042720796) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 1130531059214909452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418129) (lf 135249057988616) (lf 62127843418129) (lf 62127843418129)) (node (lf 206716105588792) (lf 127557845188696) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 16845684774) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 129751768203276) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211559) (lf 891820483057057840) (lf 3211559) (lf 3211559))) (node (node (lf 101715094462613) (lf 98967589650476) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575599) (lf 1130534359494672422) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 118757188632596) (lf 1876069) (lf 1876069)) (node (lf 3195245) (lf 1108019661906034756) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740205138888510980100) (lf 8855401004873196158992) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350181) (lf 10402988040) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 1130534362850115672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058031) (lf 127554489745446) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387271) (lf 7084324429206577840156) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363464596172608667668) (lf 882790748645785614) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973368901) (lf 7969876220142187741192) (lf 5973368901) (lf 5973368901)) (node (lf 141303352131776) (lf 17181818990) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 810733704834072708) (lf 131952938975276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897432) (lf 15838961772) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 882782498147827724) (lf 2056413) (lf 2056413)) (node (lf 3391803) (lf 1044953867785797680) (lf 3391803) (lf 3391803))) (node (node (lf 237595) (lf 123156845821996) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 138004547862576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 972858889278717972) (lf 15369543845) (lf 15369543845)) (node (lf 3375485) (lf 1108019662040252486) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 2483101701) (lf 8855139796094808195088) (lf 1099008065946878040) (lf 2483101701)) (node (lf 34636696838159) (lf 131953073193006) (lf 34636696838159) (lf 34636696838159)) (node (lf 12027736550504451858438) (lf 138001863278660) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781959) (lf 130851950936086) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 6420241640352802766872) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 1130534357481406472) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 76974940848136) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541484) (lf 127555697705016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175837705) (lf 123155772080156) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 828747553519894548) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 8707836055084459556872) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211535) (lf 9076680879959936892964) (lf 3211535) (lf 3211535))) (node (node (lf 118208171532435) (lf 1490998) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 972867689868099620) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 107761669537806) (lf 15101321431) (lf 15101321431)) (node (lf 3457357) (lf 1153030368606601272) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 131951059927056) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 109963377180726) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1130522267014070342) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 1107967979624464406) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 105563317338136) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 85221546786828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845455) (lf 8559964864919107715080) (lf 16040845455) (lf 16040845455)) (node (lf 7986667575) (lf 127556637229126) (lf 7986667575) (lf 7986667575))) (node (node (lf 82814444134824463330082835) (lf 8855211861385427648542) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 882790749182656534) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 7969660049559096819724) (lf 6510288983) (lf 6510288983)) (node (lf 3490077) (lf 1153029267886997542) (lf 3490077) (lf 3490077))) (node (node (lf 31337759301641) (lf 1753174) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 882796796832153638) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 8560181040999756775438) (lf 140752589668572) (lf 140752589668572)) (node (lf 3318163) (lf 1044942872669454404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (node (lf 126455515504774) (lf 131954818023496) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595147973) (lf 130852286480464) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218402152652) (lf 118758262374436) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7527046286980976582794) (lf 86871887822876) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 1130534357749841932) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 8560036922513145774088) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056427) (lf 135254426697816) (lf 2056427) (lf 2056427))) (node (node (lf 3557007381) (lf 8855355976573503766558) (lf 3557007381) (lf 3557007381)) (node (lf 3825655833) (lf 16845832248) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687688) (lf 7305649320498383061004) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375405) (lf 108857020432432) (lf 3375405) (lf 3375405))) (node (node (lf 119309428007063) (lf 7527136367765052981292) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 1130538757541249062) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 16375775252) (lf 7315693637) (lf 7315693637)) (node (lf 3244399) (lf 1044943972181082182) (lf 3244399) (lf 3244399)))) (node (node (node (lf 84122371432583) (lf 6346382606463792283672) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 747682759421771784) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 1130533264412213352) (lf 5167996939) (lf 5167996939)) (node (lf 1974385) (lf 17181229094) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 94568469331996) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 137998239399950) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922882859028) (lf 9076680864566774104072) (lf 186922882859028) (lf 186922882859028)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 105564793733166) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 1999003) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 7969885229540465754124) (lf 2056415) (lf 2056415)) (node (lf 3375425) (lf 1071984262045827120) (lf 3375425) (lf 3375425))) (node (node (lf 1302683) (lf 98967723868206) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 138005219033136) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 140747421122580) (lf 7986815079) (lf 7986815079)) (node (lf 3473789) (lf 134154914824272) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p36556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc00981aea33300e41215197879a166c87546bb8902130a35bc6b71bae3a740dd8e188d6f1adc6e981c31b911ade0e481bd1c2119a635d85cd0d6d199600a80c3209d172e33485cb0cc9465605890f10c9a0a043ff87618fce1d828c9c4c90982028c087519184ca0ab28c7c5f70491463604e80d884670e2c1c285a304650cee0818016866b0cec19a83a2a3170f741ef8262a3130f6c1a45187828206b26c9cd931ae546162e491838b9619f28c0c57f098536560ff80e304611f563be87d49b27364c3698d94a2fb45f4804517f804a09fc11d517d9ffe1b4c7d2517b828205d28bcc09d021d45de2d2858c8d97027406e46c78d8e17443654f6f9eda3dbc3408f6aa0cb07fc832858ca2eb17bc8b9c4a5082945c62c790fea2df0f5c859516b8ae245aa8b6c5a10b7645ae2ba84c08b87163c20a42318b5208c22e0c5c30ae217028b4c6bf1175459e2f98414a15b0f7c8565165868214b210cc1fd0431458e2d185baa2c3027406d4f51840607f406d4f4f9e9e3d428afc269002d44be025912ea2bb0c94129515b87ae0fd28acc0f902691e4e38686fb8df61e4c20e515782423b42811c60f08393ece7d986d32045455602b841ea2a700d420a515185c20e8a7bbc1dd1eed453e01f8170a29b18742ea4f419e82341c02b8cde9e8301240258f40a297094c8a4d0470e19451e0a4851709e944062209100a28b11b431851438b42130a8a0c61d227f017412f513d80b243da652c123024a329289dc0770e9b1d3489cc7f50e1d1dae3f4876aa26f18ac1289135a08e1f323d3c7bf0f4d44ce3f98766a253048c6ac5101a20244a403b5131a2261e82897c41d225b01dc895c79322531fcc386512788b210fc546512584ce0ae2891cc1505e62cca890c15f1665447e02c84c28f5b1fbc3d6511d88d6446e01a8412a213175436e86ab0b1944063aa879304a61afc20f50fd8bda1a5c32f91090942126c252866122361bbc88085b50d761acc87d8393073a43f288dc6970dd944663088632a1fb0ef487e90768d531aa435947f987960f9a382c6e10ff21c143e185aea22f0eac1f447ed8ffa1b5c383c7070fd944563a591138fe61e4a888c5790b1612aa887c05900be130a371c3b30dc544363088630a213442434b85ed0cc2197c37685b50b6e4434100820307260e742c584ab01aa1acc2e8867d002e042c15c806b0985443634b86ed0b6e16d485a85ed093e442e35990fb8dba43ea884c6970bda197c376858f2201441e2ed844b0805441638d874ea20717b435951018dda43fe2d085baa1fb0c2414750fb8d4e163287cc2f30bba00a411e50f784ce028408750f5a1ea048c08a8da2a1eb34c408e8d5081c705040b840df81be0034071504d87ba4132875d0eb0b5d43ce0fc83d102fe0892868c3cb21a143c61db90ef8c9a1b9a876c5b121d70fac874c7c70f921e0a873c1ff046105e628990970e8d05ce0b9800f02f10ff601983fb8bea0c24123409787fa0e141fd4095812e002c04a4f7780b602527aac03f081d1bfe38786fd80121bfc37e47358fde1cd27a8cf771ea21b447c14f4f9eaa3d3c3678f7a9eab1b4c3668f54a1cb17a420650e3867a0982870c5dd0475437e08f90dd82423a1a86dc51d0861436605082af021d435e30f86a506821b2286ac2e90745434e170834aa1a30eb41f550cf807e05d2800d0011f423e8c3668fa6a00340047fd86d12015400636986cf2001433600a81aca19705040d850c98082005a863c5ef09421032585c5ef094210523eec7f30fb92c265858b090b1943162fb804108211e3e3df878ea1871fd43a650c18d4a1b2285fc14307451d4e28e86c88e071c0c3a940a58406029285ac58f0e931204255470b8e9216c438587ca8e8742d43a150bd8c42098285dc147035542e60a081aa87df16441f750b7821a0afa85ac8050f8142ce13382bea16312f475d50afa13216c2856c5a903fe0434119509583fa4252855c62304c542a61df83f88e371fa438d509383fa424a3ecc7e90fb1429e35286b2a14b163c25547718e161dc2851c7f50f1542863118260a13f00042ef864f213b100c3ec87e90f191ec640287b0a1371ce43e15099a07e1f0a84bc7070f6542562c99093877e0862848c78f0f7e1d42847c3bd20dd1c262c98708a11b1e2c3fa87cea1170ecc37250898c7e1982843c76f0fde1ff2842c267057518ee2e486c48c7318e42e4863aa1073a8c76e86d31dcd42061f68800a0ff029c322906ea0fb1864362507b876a416a83cd03f20e941de1de83f4a0eb0ec4372507386de40da838c0d3043141be1338294a0db120c2c6432f87920cba835d05507d141a63c087398ff61ce2833d05507cd41960a48230a0c714ec830c4ed09f9417e2768512a0bb035411f8296a0b71924373505985c2415e13383c10745082e0fb820aa0ab40fc3c05053878605a410b505187820a52827c219042a0f0c0ba432f85be0cba826c1ff032608c2825c5f3082541263a590478fe61d523c2c70b0f0941160cb81f08ecb1f9c3b24763900a1d8a821c141002d41060ff8232a07f1fec3fc503d8efe40ee4028742a0730e1c1a5503787760fd239fc3c105211c260fe80d707df0f1410c43ed8e121cfa10bc1fd042d0dee1f7837b07d940d60fb83ab041540ce0fc859b079a0892818c643073a1632817c4850981) (ReplayFast.packedGroup 6 0x10f472d5285a4a618e293ec0bb002d494e3758096a49b168c820522f8b2208528cad1951e4210fc79651dda046183c14e91daa37b1a6431c5071a1fe16843f04f318c3a097a77fceff1e4210d478c4eff889210f478b4db18b421aea03ecdb11e5a3bfc798804f20e201f28d7c1ad03620f748d2c5a9208141c6301804f0eb61e6c8388f21087e10728cac455087a3c8a8c5c6230861440630a8430a1fb43fc2d0928ca0e31f5c3678f30a09f1834880503180ce4a12402c061235d1fee02491a48feb07f482747f38c0649f23f7c5d924a51fa60ff918a8fcf0edc8ca47c98c7e43f23e3c6df20611efe022925a8f771a1492647b7809247723dac05723791e9602b922e844f07e411347878b2641c2106c1f70419081e0fb8206841307dc104432f86ae0cba114c1f9045108960fc8224844707e411147418f0e1d02394c7870e5104fe3e4813e8efb1f243e347158efa1c523cdc7bf0f351e7e3f3879e8e4f1f9c393476f8fde1dba3bbc7fb0eed1c063fd87008ef320143bc4773900a1dca3bdc7e90f491c663fa87188df31fcc37c456f8f7615ba3bcc7b50add1dde3db856e87071dec1c1472b8ef20e0a380c777070504fe395813e80131c0400446f98df200228e3c5ed238d4a762e98660a3ff01448ff51ad80d246b294dc1e70635478602b91e0a3ab11148ea517f8bc245fa811c05720454a661eb9076a1b3018c86c43ef83fa0fba0a6c20102991ac636e86b0842707f4109421583fa085210dc1fd0435190e36f8642845f07fc117423583fe08d2116c1ff04594a5e1dc86e4a17b019c85e47d78c3e1f5a871c06721c542ae03590aaa52b0e5c1c8834aa50b06bc07d825a8cdf062c00b45c781de005a14cc5c70cdd0a4e149838905311f862ba84c68e5f19e434e47238e5e03b43f087228f7b15bc1c192850f794a4e00a80d8a523119428e91b4a51f15c4946c575098548162f79204a517168c2b2505987b64162942c7c90ef50ad602e91410c3a0ac415a928486070fcc181528985de05d2943c05d23dd1d763be875ca50b0984941c33107454a0624084aea4ff1864361527d853e1a2489b527b806a11ac8dc52798c7e40ba85ec3472179462e8c5822ca4ef472c31552758b0614d2939c33f24e3188412e526f89021302332c5930cc949b628f85628f571fec3d5526b8c420cfc8605269828a1632933c2a704a11e4e3008792a4cb044c03b52638bda429a930c6010839497e00e81c700f11ee608280168f67141c20f45118a2215bc3d987ef0f71497619e90a0a4b7180c8ee52598bb617f4344862aa347047c03b47558fe61d548d151f58d4a17cc8fa51ef8c4247ba92bc63f0cbd1f5638a87d50c5549563ea8714a4a71a3c3155251827606f40c4524783c2491a293d14900e5148e2938522a35701a48d5524f897616323ebc0690a5210c2264c7f50fad1316262857d09911c763f9871c8fbf1fa43ef524d84fa177c24a920ea49744cc16b521783be485a924c1e3248f00c404947e58cde1d743be87e4a3bf17a48ef52458076104a921c09901d9490613e8495017148fe07f80948eeb20143ba8382a47b06dc2b151f18c2a47c291dc5a10b7148e606b8170a46f1a9436152358bca18fc34a8662a467171420e52318e2a1df43ce841aa45f0c8c8f0522d83c600c404751d780ae475c8f0522b83aa024a914c0310119475e8eb875ca44f1074912c0ed0e421e5a911c6130c6547ce2c1857d0a551e2e3c587f500ae47ca910c25105b244ce8998754a237183c02b911aa43f0f541a4838707e9487630b921b88da47e2396c7f30e5948662c1852aa40b00ec902430386060de290bc521068206ba90ac30324270bec1d151d9a3b201e2908c481098d483e31e864ea41b0c2c0b9520b8d5a1b12904c5010d8d08c61189178a357185423191aaa3a30ccc1d151bd865a46f48f091d10f35481e2f2803b08be48162528410a407128c24e858ca3e317a48f845238a46163286dc61308c6436a900c63d0d0a181c33751ff8c0e10728eac04b23a947f62e2912ea3f7185422f91f98bd218da8fbc00301d947d618586b8a3e71e54811515d802a038203ec60d22b901ee03d800100f947c622f8630a3df0cfc13050cb83ae432a8f6c60f225d47ae8e2865ea3d303fc09a51e78e721d128f2c4bd026944e689c878aa3c7083c0bb51df807e477a8f0c60f04a5438e30b90e2a3bf11a4209514b837e0c8c8a5807aa3bb0a7412851db8f36474412851d98e2a475e3be879d204547563058505083d474e8518794a237446c3ae51d18f7e1d6a8e7c57d0951473630c907d0a37174c33e45178a36145c2c651cba2261f328e4c29f04a1471e33091c58ba61aca88dc77d0f3a1072299c461223514c6298857b0a65470e2b384230ac147062f9911ca37f0cb48d14d61803e006c6b051bd8c16143c20f51bb80f21c4e3df8712a37307748dbc05b012546d630f835180be10c21a7c34f071e0d428d9c02f02561b2a8d8c5e70c6d46be0d881af001e03f404747218fd21c828d6c5d12357147c21851a9801e002c0d551a7801606b28d2c251229201e28d1c60300a6094a8d0c7e10e5d0c6e2378094862f0c6c1c38316a33f1694211852aa14301ac850519d8b4216fa4e8c3ad076e27428cdc02f011a004406e41b38366374c0e38e9c836707140e58dd6835f)) (q (ReplayFast.packedGroup 6 0x3c8e2d586f48967012492f44ad895a15d42594f218c1e015c14f91da9e23188c07f825e9e0f196c34e4f018c0210fc20e879722261dec3e691dc9ccb0adc131c61d04c539860a085c7230d395e15b8f309c534ad471347b380aa1eca6ccc36d07e901f603e8d989c1b122432f4dcf87aa0fda3ccc027092213943d187a12146444c788475580a247fc150922486070b8418842b58c42097a0c1c14d002d01f63aa805d00fa10cc72e8e29082e01440c1928716a22d4c734860b083a1e5c3cc87df2342395c237861721c6397c12f826125b2383414d831d24a2399c7358dcf0bce07841818633056a395434d8e652402398a72bc051086639847808e5f03ce4a3472a92e7256d060e71484170eaa01f472b8f0708de397c36881829e0f395c73086cf1cd23c1c7334f0d8b02162c2614f09882e131272dc5cf0cbd38a63aa807d1cb63c2479083ff0c4e38a45cd8b9d08e23c340f38f271e56131415a830507e60de2786cf0d0d9e3ca47938f078c4248da72dcf072552396a790cf2d1e4611bc7904f2d88ca119c7964e299c5201f2780cf011cc14b46713849122694aa603e84671cc13c1e3aa86271e034b4436692871cd1396696d92bc9ca70f641fc47559b32394c03e84332552394c03e92e900fa1d549704e2988ca397a3aace5d00fa10cc29b92d11e0211c402f8e610c061b347148f070eaa496c82387cd257a39628d2c3d923494bb630885e50d2a18ca975c59325bd4ba62338e5aa5cf16ac2b052e5891e441a970ce5f08ca396a961d107226b3c3c2724f09a26a119478451359e42118478c418383061312780c07d08c23c8c3668f011e51435e2f28632a1834a3c91d4f1f871208620c1c1831cd13c5e2f784148307060c7334333866606c2785c6ab24fd3c262358f169e033c9c0c184c48eab180c7808f0b1e124af430f90c10f9a0c743aa4e2da4b61a4c89a4e298c06013c3668e2d0bb63c1c31587cd208e13e492d82531bca4b0c7144f078d0e1a4c7838f0b03063c22716ce2d1e3e435c78e5277883a1a1c93b52db8f9a4ac6889902290d3163c254407d80fa01744348095012638be01781329c4f009c95841838d4a49fa03ecd9900fa38bc96d8e2710d2060a8eec4e50c5612248ee52db90d201f402f92bb012a024c088802f00624b6a0c1c1832546265a96dce0d009a394c6a38e6525b6026c153871f01d9265e44b89af030224b20c1c897135e060c4cb4009801203b296bc035256717a420852ab8cf21312717c8690ac638ba946c11d1ca946d62be85be9e6b172488e4e338c2618da717ce5d251a017c8808f3490d3366471791b51c6621a4017807d25ae4b8403f92b325554b860f38f1b1cb6389c72b91d71ca54b5e96b805d1cba131430e8e6104be395433c92e0a5af079c96b52df877e085a959c61704be3bfc26251dd8bae1042717c07d1c6646d47068e5b25be397a713ce27009e38bc8ee8e28a5470f7411651d78646475a8dac05f236a440495981e72546395a971c4c709024b5604f80daa5730b8c0a652b380be44048da92b29dff19e431c4e339cba3bfc71952a18d3218c278dc05d01213bfe78d8eff10d200bc20786bb0b42157a8cac2e702993c6e77f8869005e397496491949dff21a401792b89c57164c10a48699a8e397496a886900fa079c7198e2b1cb2124472e92a1251e1d2409988669c57017c8da910123160d3c7158e571c62394a075c00901d538ce7198e5b086a3962719c05f220239642258e6080131c84004486b8afa16ea434ce5d10d64b5477f886890d74b547198e5d25423bfc099886a9e1f1dec3c64e33a5aa46d47874e318646265a715ce311c561b3c7194f0f9e3607847874f1b9cbe373c27c8e589dff3bfc02f91011e363c642258f2c90d3397495092cd00fa04cc43452e18d2626ca96fc507135d4b762d1822ea5b7013c6e78d471c1a04ec011809b0df921a643492d99cb6397c2838e0ca5ab4b3c96a52d79ca6395c96b83231c194b5e8eb8e5aa5ab00d49478413081e4b4e2f79280a5a339843698e56a59f00d495cc05f25714b3602f9100a59700d4964c5e908254b1e24180a4a58b2e6c5ce858ca55f16a411752338922100a788d233080501f603e8f10a55b179431ac6950c694a2e02d91ae80fb4a2c02d807d22024ab401792af1cb94a2e02d807d22024ab401a800f1cba3bfc0ee81ad03620f74945904080fb01f4788c05b255a003c8d7407d9e223974956800f006a00bc03e92af83ba021443592a19b32045c6a3486b90d243f443585391cbd3c46956800f00b646bc3eb81db03ba3c3e9508f1080fb016c78d92af0fae462c8d781db03ba01f478752b5a11a4af289ad13525794abe9578f2308963c5a78dc45508923c6a956d2ad00b64ad22b2c5a10ac94b0e18e90ca918314fc2aa88c0a583121c263525b809e496a95fc60304a14af62ed862aa577186c21852b98862172420952b78c021a4c20e913109d14ad604981db1cad4ace7308e5f0d9a39a279ace6108aa397a78ac6930d163cd2788cf0f1e2a1b3478852b18922441a957c43f086a3c6a956c05b23724a8488084c50c224ab431a86991cd54ab62f38e66a557366472d8e5325533954953c05123b9476e8ed9022a54b17bc20852a39cc21b3c7344f338d261a4479952a19cbe1b4c730529f8af6160c261528d9cbe) (q (ReplayFast.packedGroup 6 0x521656784951839520e300912ea9034bec870547f8402080c00b547d84f62adaa3dc18104454e1e311806b270d51e6059820c8ca3194432b85d4a8ef108c08692aaa8eb101c23d5473833e069400b54718ace14c2a37c26d057d51b61ee85a7034e439aa35c59914a551a62e885c90d71519e1ee8193045951962d38195045d518e2d3819521cd51861ee81a304591ca6a2b909b0b5d04a62d981290e521f2aa2fc5f326a2104ca2ec0d30435516e2c1857d0a5d516611392758e8616ba265c5a524ea132aa2bc3b5015a0832a2ac59b12ad514e07c842d09895146333869ca89f13b429e84fca89b1e041f350878ae215d4a0f42f7a10e0bda160c0650a690af61608391057950be1e1942ea89703fc33c82bea89317ac1245447a07e4a5aa22c59120a5510e0668214a8831bac2e047e784ca0b143f3543f89e20532a1ec42d0d7550ee0188090a873018c12d5437a1421312a1ac7d723160d2aa19c4ed2837506c3fe5431890e0292a17c169042550b61eb90728a37174428d542b8b2243fa85cc33d00ce42e29ccc6ad273150a63f69296a84f029ca1350ef8b224672103d0ef2102081aa13c14f042550962a485aca12b033484a54238a9213f2a10c4810951507e33c80ff098d50762b484fca8371eb427e540b890e502aa0cc2572311505e32c86530ba9505604281369b330f546cc541390064a5a9f8c3c50196084c0b0816700fe457c9f854118b1e16eaa06c0c72819503e3af834ea81b02f400b540b81e60292a04c2e10629501e37785c0a80b1de43d6848b09f5500e2f78412a8031dcc35f832ea7ff419c37247718ee21eba9dec6d7277a1b929fed0550dcd4fee2c883ef042e00dc0608161002d4fae1d993ea84bb187412e53f98b22085a9f9c3c527e54fde12b80f705714fd63a087ae8fe31e143f853f38b224eda9f8c0cb04260a54147816727d94fbe14793ed8be2091a9f5c2f50ede1ff437253e9877a4f229f3c86b095d4f962ac90fea7c7018c00b53e18ab210b40cc8530a76317349d853d98b224f629efc8010efa16b29eec65b019e0a529edc30b0cd14f66375919ca7af168c82653bf87be4efa9eac15704154f4e81f908aa7a315a427d53cf86324f361cb8290a7970e4414853c987ae0fe29e3c3d7057d4f162c892dea7870ebc05993c182be081a9dfc0fb24994ef638387fca7771ff438386daa7731ffc3cf8498a76f032c10c47338e721cca9dac28f04d6197a9d9c5ed0d6a4ec62e9865ea06f0f541b49036a12700f41214e358b22424a66dc00b04bd32ee2c88218996b38d465d805700aa32d265dce3519b6014c65d4e35808e01240258e34a75f0124222860f00f244ac20f53ad8bc64c5a9d5c1d5230d4ea62f593a780660912966c46725994e96022811900e54e8e0e293150e9a01ea821c06120854e86092807aa73f183c128539da62e047c89d539b8e2601ea9ccc14305d94e5e12480d702e54e560318e64a1bf007c08f913b26f11d9686f807a8e57180c02492bf04a60b7c1e782ad0eca1caa9c9c6030bba1a4c3154e578fa618aa3afc0631cad0a9601b927d02ed0a8e2ee801f0c060114387870d2186411c870823d0f7e4afc12982df075e0a8c15287750ebe0a029c8c03904894e3e1798238a71b1d6c219871300ed4d0e01e93429e4f178c793538b8b4e41029c4c13501bd478e01b91e2a70f17dc02092eea70b097c82c8260a70700f42fa830f048d4e06436842310ed14462cc84ed0a214dfe251937d8076103a9bdc45d08254de62ee9316a6ef17dc0208414a6eb0f5483953738ed60b5a9b8c601088e007c9b7c5dd0fa94db613883a2a6d719041385369804201e29b3c14509e94d962ee85fd0d124bec98b52658036011493253638a3e11748c55361803617f409086870fab1f5403b535f8bee0104209535d8a3214542c6535b8912100a9acc1cb00f54d5e14283a2a4ef17f493b53558bc6100c11d848904e61b2a9a9c04125e14d4601f904a8adf12643cf856ea69f09e416b534d891243929a5c45f0825493e25b924ea39318248e4534989ca4d1e3bd8710a68b09e405c53438bd64d061838246a67f179c318533d89124cee2f18402a6730bcc4c652338bc648ca99bc60700360484897533585c20d32999c03b25914cc603b914904a14cbe30a932d88c618da995c6170c6d4ca603392f0a64f0ce41bb53258c46097a991c05d01254c86349843f0c551c5e37c871701714c7e3bd84e4a63b12444d651d3891210748e98402a637100c846862aa633016409581dd011d4c5e012827904754c56015931385e608f2988c46f006646e2987c5f5048d480690087cea61b0b841ed834ca61715c429753098bd6119c983c6150c6d4c1606784aca607063c0a6530180b6076c04952ff8066017497852fd8bd6091297dd0c30f9e18aa97cc5e90a654bde2bd85baa5eb4ac43a552f3a5b618aa950c61125414bc630b85eb25df098412f824720b20912974c5f7048d05f60be86f8a5cf0ef41fa92e187220a5296cc5f704894ad601a840ea55300cc121528d8b4a4842944d0c306b208f2928c5a50a554806861823ca3ff017c2338090a3bb16a487351a1806a11b4048499986aa0d3c19189989e5b05a4795c3c30b26085a794c02d0bba18ac3e790a32186100c11d848904e646ca793c02d251208f2716c6031c59) (ReplayFast.packedGroup 6 0x29b454385ef21920a3c53d9365153a18fc55486970cc12c365ac81510402080c36986cd1696432464b926315c2304c5d790df26ca01240228c8d17b22c3419f8e64992f2b945d990df26ca012c0228c8f189e12f45884b4b985e498c6194aa182a21b345a58aa124c62a925a5cb5902a21b4c5a586cd0e1e1c4c85187d324b242e490686971932498c64b520d8042176c2018489294e52947138ae0a173323c9318c8c96bb012c20f4b4b804213e45ae90b9023e1d9403b81b7169601240fe8bd9241a2c6a5a5cb4b217307f45568ae1061605cc0db81d700f2011c5584b4b83fa07fc08f876500ee06dc0e0804b295a42e40b9830b169552b6591925d162552ae10081fd007a05c2a54c07b0eca049456754a78042100c2448c63294b17b49319257191d528e31f914ca94308040fe8170a93f08040ff851f035952762ed85dd17ca01045c8549b8866104aa4bc04b292b072c03c54858b161604308861509814d862e78666a69b47843ad879b08414cae1008393073207fc0d681b503be0d2a920c5e908d24caa3a6c74d00e505460a88b58a47f048c248884aa26b0bcc4b64b9583ce48fa0a8c15116ed132602381b900e512c604d8115017105461c5839d052a51fc264815114ee2e5401a8b610af2162c01a84b124812e5600c8a6d006a00cc0188ac715b22adc5ca8ad50c222b8489a846f236144d65568ac709f22b4a5cad0e10ea21e3c9728ace8df344d4201415182a22ad2327c04b0d1e176422386010fa90546327811f04fa01bc264947f00320e2c1ce82950b1615e425786f9172a124ca428c591872010472e93790e961d4438984bd02622bf4022815127492e562c58579095e047c13e806f07160e7414a8b94974f116425e8c408df3162c2bc84af0c9e047c13e806f28fe0e2c1ce82950df22e5609b884a8df3012c08f8493290a3164020868f26e23972327c4c928fe006432785e1174e1be4025939d0882318a37cc58b0af212bc5d385e1262e1d44389874f0e361d2c08f827d00de00641c5839d052a2e540398151026212f46254151803207f4425881709265214055803f0df205445934b95800a011405c849317292e9e2f093170e9e1c6c08f827d00322e9c05c8005273a10cc2f3811f04fa01bc1c5839d052a162c2bc84af109604c425e92a118d611046294ba78bc200642499485269a10cc22f939d009630e25cacafd097a30e23edc4030edb44e403b464f84fa13241c5839d052a193c5db869912ee1a4472e464f84fa0e2c1ce82950b1608042bc8203219212c4a42897489930e743ed829b28fe00641c582950eda13245ca936104f6178411d874f0fb2193c54e80351855193e9b085e104f618f4342864f292600d4a424b9587160e7414a829b0992162c2bc83ff09622e545d3949394da048c5474ba780662d425cac5df003209ec11d874f0fb22e545d38adc972b177c1ff863d0d0a524a264c019172a1a142648a6d006a00cc5638ad9156e177c16b823b22ff430c3b444c98d0a09f416b87690992430c3dd917f26c34d84020803514f54d865438033172d2e562c5857915ba2a7413e803509622e9c615476d873a0e4c3ed82bb053651fc00c876d15b22e542f0823b0e9e1dac84f82d70d0a1a4462f476d873a0e4c3ed82bb28fe0e2c14a858b040215e410190c909621db484fc125023e2b3a3b6c03d04060804864829b003207fc84f93610d0a525ca4a827d05ae1da43b684c90e261eec0398b21036e06e40e28b3f1802526619e91a8a92f1a141018201219201dc387871121461daca4b536195ba30ac920c27d174d427e1018201219200149b0909f00f61c3c38890a30e321daca4c8add248230aaa4cc685292f0b5c13e8ac70bbe5214201509f808e012c1018201219207fc0db9497213e06b40d59499067a2c8c0e28c04a933011c84f925d2932147c0e281cb1651427e342863d1562427c59f54998d0a18f45618c01213f09f424a909ea92f011c0258b2f188e2d1c0e2925d181d4d86002949526c230ac2268c5ea92b2b1c2268acea6c31a1413e82d70ed21c64a4280b8972b006456c8ab71756047c34282d70ed21db426487190e261eec5cb803f162e2cec03980050172124c72e4b3b840207fc0db81c503722e5459d833d03551f6e3ed936116a1523692a8076a6c34d8453b948d0fb62dec56c868522fe1d3c3b5811f05ae0a7c5aa858b0b024c94260548f8b365162a46c7db16f61a1456c838b073a0a54a468977291e2aea9b0cab50af2162ca3f803509620e2c1ce82950fb62dec342863d15b24d842f0917f0e9e1f64a49d4850c9d5246150811505ad4d8601a8b97174f12544ba47db8fb62dea4e5c61704bd1f6e2bc858b0406080486484b128fe00cc00c838b073a0a5431e86850fb62b1c53685df174e2aec12f86230c2e2b2c56a843b009649dc56747db8d0a09f49b084950bbe1eec4e589ef0fb60a7c3c78403291e29fc2268bc6a91f097c30b869ca6c309f4543948d177e097c31186171832309402584470bb24d8460e548d853e25aa899c29f0c12012416b913304a151f622c8c1c974f0a7c30480490fca094256ccba728fa2b625d3c27904fa2e9a584cb0905420a745ea4b098b1616042bc858715e60a7c584548b977e0a7457b46fb88661beaa44d14900ed521e1e683e8a90b5214249848f158d)))) (q (q (ReplayFast.packedGroup 6 0x72c58f47dda64a1c6e07f883885331a6c31841538d362aa2055cb59073a08041c982030e3602ac5368a8f14fe048c4c1815305762a7414f86090d1627248648a7b004a09e416b87690ece430c3ee82990475272653f8a8f14da162c1c98579073212ac543844909222a4c86d91ab154a0d4c53a832d1409054e4c184330e3618540a9498381561c6c30a82010406260c4e490c9002e2a1c01e815314e6118c27c8a929393054438d89830d2a18fc2f2858b073a0e2c2bc828f24ca12ac3314983815629fc536871b16b20e74100838b0726080c15d8a9d053e260c864845f051e29ec13c89c893072a3c536858b0af212ac5438491130502ae5ac909f0e3605440558abb00924d3c9a4912d00ee1c3482391c925da2b729a4d34f01562aec0248b59213e080410190c9269229c456e937180ee45248e4534f81562aec5678b59213e1c6c1008203089a115c5638ad321924d248ef91ab14e22b745568ab10372149a5a3c2ef0cd102ae055871b0c2a2d1a9a4c71b24ca05425a3c4330b160e742c08393040607fc0a982bb168e131a5f0cc1d172e1a2c9a745278092149c8e44153a55a0542055cb59213e1c6c0a880ab25da006c30a82010406054c00b803d17c2012403b870d0e22411c3bd91c918be30ac597849109f2323463a8463267e19fc2724be182a6080c1008017007a006c5e38bd5177e2c6c3458491269201ec26481c7167a46ac5e541538036054c5e38bbf171a23e69d690912465054e00d804900ee1c3c38690c3208e47245d593ad185502ae5ac909f0e3618540a8839d04020e2c10190c908be0a3c93280ab0092054a055c203040243242f280ab02a72f1c5ea8b8d0d1609e44f4869b17c102ae00d80770e221dec38690470e1e430c1018201219207f48e48bab04f208e447c8017007e2cbc31881530cfe1bf405584e518bd499634a91f08e3705f45ac839d04020e2c1018ad5152e31645e7811f24ca320438d8c2521920a3c5d18279182620c238dd2651902012408f801b0922113403b870f0e1a428c82384030b8a1edc38d52658092047c00d820104061a2c14f91c90eb21d6c3b5871305ae01dc13c844d17464324612520d825a20ca8eacabb17aa2f0c3aa8af2a25b006c0108ac6a20b185c319486387160e4c1fa48439086358442382c710c5358616182cb1099210e421885505a2214264bc607225d2d0e38790c3275a30da580c5cf0c612a2e88280b894e3007c00d8ab68e3712f45814511809644b48ea44b1951610e4543417d82a22c04288843316b208041018c630bde43240be8a6d14f62a3c13c802526f210fc3a78a8b0e3612f453884b1091210320bec38b073a080c100851118c643241478b0108662d640ff845b08b2111c84f8c55159e358472e8c3904f24de425e92bb0e961d440988afd0a3e1c4c412809b008a2d0c0be93a496031444100820316024324631cc6308a651f2631ca8f08962a1a580c51116b2080c0ff8b0114da2a7453d8a8f0d1209e49bc81230e9e1daca4882d714e20a6c5a3c137021d2c06100820308b6114c22c8447213e307462a8acf1ac2317c72e8c390d1209e49bc874f0ea21dac38982d7053e2f1c9b18017168600fc2648b26954331d492c8c2090ef44b45ae451198c62d6453b8aa102a207d484f8b0115a62b3c349920d26e2105c55b85dd003e523438887130ef61f4c31585fd0bfe2b7464b851d2576117425e8ac709d21394098848b0a2221da580cb5914ee2c045a394ad0d262daa5a3c58b0af2080c1008b01219212ac0a885f118c6495c5ac8aa114ee427c5808b470d26318c09b883ea44f527c59f4b47840608048648c5518be3074344926496032d6453b909f1542489ca598b51168e2c02631cb5914ee2a840a8867f213e529400d8c63295a520ca59c58b0b0215e42c392c521be4d940248045188e2f0c3af8afaa963306485c8b96a95b006c84f86270b1608042bc8203219212ac23a94ad29063062a56c01b263a30e4300804b24d5318e53b815116b22a84a5286270b1608040fe85790406318c62a8b01173e432400b8c21095611ec01e8e2709222ca43c8891502b21c543b24b01a1be4d940228c75097a2c02631c15116b22a8453b94a5168e2d440a88b5914ee2a84a528c630cfe427c100820321924994a568c2ea95f174c33354ad82a2080c10090c924c630cc3678c01294f0c243345265803649943e787d321461c4ca538e270eca13240db949f1685499692c92d118bd318e33f909f168e0804101863f0d2e186c932870f0e26428c3e98bb70be243242ea8c371c4e4af42ff8c630d4a319aa53c2010406432400b803d164e389c590526580361d949328077036e011ca4f94a6968f4de486f93650ea2011402387130eca06dca4f8b47294f12f457554a5a13e19fc569920d26e22adc2ee801f291a1c3c861823d05de19a4570548da95201dc0db804729194dc69068201040617c48648017158e006401e8aad26e252a426481b7291b527c55853718e261f4c92c92bd15c22b742ff86030c7e2b9455d86a522994836100820315964834300804b21922b1c010926ba91a4af2913c01b2905483655b8acb2173012c9b84e6580ee012c5b24c998b1616042604755813604543aa4c13897a04c25a5c051244d2c3628e926a95432d640a8839d04020e2c1018aa1161a) (q (ReplayFast.packedGroup 6 0x2812612cc41087630928bfc5ef081945160cd81eca277075404651118be20a2c1224859825602aa3dec5e5265d0886005802f0155087e10f82210f79093614e81bf06464e948a4824c908b21140598858a21b0e741c581fd0406036c06f803905211e2e3c5933aa13f00bc0484f158402080c03580169e1f117c9504e598bc600b4637d13b047530f62c581fd0af2080c06f80d9007612a260bc1bf00f52f8601f8176976f1164301936e974f11045d34ba395b209fc5c84b4f9e1e100a5a1c5d90c552cd6631926b18392cae5f68c5f23922f1a594c3b90dcd2c7e035932495bb10fc95b4ad38b1616042634ac7853a20ca55bd379155745fc16b4aa5a4aa1fba54bc441266d2a1e14f924b239129ee2588a9694db070428393ae922b02ac5ac8ab5022a047c576805914ed1e3e01685e315564eb20a8c78f02a210e42278c3c8f1f3064612844318410546620843718dd02ae0558201040624540a88acf16b21e3c53d875f15fa04540558a87183a162c2bc84ab073a0e2c0fe828f14da51fc4ba8aa5080225ca555d091080528a69bc85dd25f505465ac81510f1e162c2bc80ab150e12ac53d861d04be2ad4091839d04020e2c101801700660a3c5558a291c4e1e44381937916a128a601981fd14522a944b94aab8d26112c33c8a2912ed05460a8858b0af202ac54384ab14f64bb45ac8ab5073a08041c58203184a124400b8033051e2e8c13c897494ff0f8c1bc4a7b94f6162c2bc80ab0f1e2a1c2558b59073a08041c581fd04062aac53f8acf18be31643448c99264a005c14d8033051e39749bc88e112ea1d3c057937294ff02ac1008203122a2d64055878f14f62aac2c58579150e12ac1ce838b07260a3ca3f801900623264992829b057e29fc0918ab701fe48fa55bcc25172e30ac5f0917f26f129fe56a8ac7089629fa555cab7155629b255bc03328fd2aae5438a291556112c56a827917452aae5438a290402080c4388b29002e00640188a7f024609e42488ba31e2a4b0a53fc1fd156e2b5456e8aad0bc6496427c87cf15a6430c232823d11d7057c4754a7b8b1602ac3c781510b02179430b8a7b098129b656782791cb928a65148ac6800b12440024a058d3618ca3c7cb59073a0e2c1c98a05051e2c7c3c782bb14d929ee233863694db25ac53f8ab48f1f2aac5ac80ab16d628145368a7b0f1d2ca62c585810af2161c565827925892c7e5558a6d140a2dac0558b59163e29ec5748b58963f1e3c574cb55053e2dea3c7c58b0b0215e42c384bd15964b1462093790ea21e3c7138a8718312aae1c5839d140a0a3c5b580ab16b205445558ae916122c7c5948b0326f21d443c78a871c4e522a581cb03053a2f3a594cb8d053a2bba58fc58b0b0248d434a911123e2130a574cb6b16b22aac1c9839d05720e2c502828f015605442c58579150e12ac5748b1f12d609e45cb844b17452c7e2c58581163d2ba65b58b591556048c1c9839d05720e2c502828f0156162c10081fd0af2080c2558ae9002d2c7e91a84c695d32a944c04aab873a0e2c502828f16d602ac5ac81510b1608042c0857904062aec55584c7002e00d42558ac715d248d47168ad495d3162c2bc84ab158e48d42258ad494db105c1c5839d140a0a3c5b580ab16b205442c5857914da326453d8a8709562ba421f843518492ba609181fd28fe2a9498e8b60954b021c54ec81510762a4e0598830950f00d4a3f4a7f84f22d4253dc15107160e74502828f01561794a4292350d2a45148884a6d882e162c2c08abb156e29b48888a7b15aa11b40be84c094f710fc53ad2db272529b6100820314da2b1c01a801694db183c21a8f2115ba48d456a86931cb128a613c8b96940b080c10080ab122b00cc00b48f9873a0e4c10181ff021e12f415d4871882e326214cd1ed177d001621a802709ca1e643d180050e3202e20bec5e50d2a44320aac0770e1e428c8fe840281572d640be80ab02aa05442c5858125da13020aac58b040207f42bc820315aa2a5c62c8c410036427c220804b10e20a6413c8ba3219212ac23a89150152005c01e8b2b02aa1c3c03b415582aa1bf214ccad5152e3164620909f10e211042c5820103fa15e41018299174643242558475122a279c00b803d047e2cac0af8a288533012c220801b053121c60258441003608041018491184a43245d18299a3fa4e72055c17d01562dc20a9c44d11f102ae0a892ed02a2179410182010156005c00c862316b2162c1ce8581072615e42c391fb0956054c92e9325265e47bc15f852f22023c4414c909f10e218cc34d8c6a90e310cc4388c2b184230cc59f868b0a124e0434d8c3690e321c4569849110e921c6219887115ca323c5a784910d16011c0e084e5268e01d2438c43310ea124456e8ab10d1614249c0869b15d10a662c085870a5e162c2bc84ab14da2a3c5438a7529262a4c55284910a1221c20a9c1510bca02ac311815308660a648fd8153155230dc2268c6a8fbb1f74610844d18a91f7622884571839054e8fd82030402005c5ac81510fba118c0a98a050d362ba460b8c7b039652a45a18c37176e00f427c8b34940b02ac31190d702a1054e0a885e50156188c0a9863293930a3c2e547dd8b1615e48fd84ab16b205443ee8a6d151e2a74543868b0922054c52c47dd8b02162c26380ab16b2427c3ee49839652) (ReplayFast.packedGroup 6 0x1f4c95f91fc8f232bcc62f872b80921fca1a3c06f11f2317c08885fd0d122f1c0248b34854707d435c87b505461cac0888f1500722ddc0fe83470f9e428c8618ae501be09cc8708e5c8e5712f45f6870382322bf2151c6b91e2a1ed401b80390bb61e440fa806f16ee07f4151870f2146430c5728347097a3974870827327110a8e78a80370072176c3c88077054612f41a3cc5f24b22d62151c04515f907d635c87b50e062ac401d8037007207d41518b590d260d1c25e872b0bb61e4492c92bd17562cbc2ff93a3191e303c92c84f9191a2c345504791801607fc3e787d321861c4c03b807b008e06dc3c88b132932527c4c14791959e2cea395c1ff172e2c842ee8c2b0bfa18ac3e787d321861c4c87c807b099230040db9499167d0d1e349803b054600e45bb8347172e2bdc2ee804500ee1c4c3e9862b0bfe17f46178c330e5630aa1a3c69300760a8c01c806f16ee07f41a39107091204d406f82730f221c3c38990c30fa6438492c92bd0bfe2ad23c8c077008a2bb21a3c1ff0f22428c38a87cf00ee01ec95e8045008e06dc2ff8aeb16220d1c8d44acf82b608f255acbab17662ebc395c63f0d4a17b48a642a396ee07f4088812502362f9457a84bd17f217f434392bd0f9e428c8618ad5159e037a0facab100161ae40fa8111024a046c47c8af483eb1ed4558803700161c0c35c81f500ee01ec0248047036e2c6c59e949f038e2f2a0fac7b5156200e401d87030d72029c38987d3156a0a8c02481f485471c4c3e98b7717722efc8fe86930c7e186c95e8bd90bfe17b45ee86a50ba907d62ee870f218608f487083af0e261f4c386904703ea4e4c5db92bf0d0e0994151872a956b2e5c5c88b8d0bb61a4c301862a95631c0c35c87b516ee08041018f15156a12242528b4116062c8c03b870f0e1a428c8238ad5220e2efc3df801700ca2ac2591c2010406010c00b4b038f6a1c0c55a8b410d723c545918b0296832ddc0fe82030222049406c8acf21222b52591cb77094a1224387871321461f4c56a910727262efa55ac6b91e2a1c0c3da81fd040603847a8827302222ad487087510e262c0e03b804916a92ad67a8811116ee080c0fe80e1051609cc78a8b91171a1a4c0248603150e01dc5d5870d0e26411c3e987bf257a2ad2381c7b50e062dda55ac4bd15611ae63da8b7719322ad435c87038032008400f8703158712945b0470383fa080c070828b1e2e2e5a35ccb7703fa080c35c8ac31606044406d80d915ca09cc14587910e063972581cac3290630e2572c489256e2aea561c6b9024a2b0c3878e64958704945bb858b03fa16042bc85870406428c8618ac316c2441c24480e104e60a2c870948325892b0e8ba8b768d732ddc31f800b007600e457286b90912032456190a3256e306455d8b9715f70494577c69321712b9601c800b04e6031c56190c321c22d42561cac30f2a49845b24ac3840607fc0258049008a2f0c57d82b7021d1ae601c8037007607f40ff80df02221ae4387807700f6012c0248047036e30645918b9b17862d042ed93a32932301235ccb770d7252c433f86630bda30ba35cd0c316ee176ca418b23173608f462582ef02b617b403d86b90cc61c4c352867f0fa6313c2ff92bc956b2ddc0fe820317d2012c3008ac3156a01dc38787132146430c3e98acf15aa0384a4e862b0cfe172a56ac489094a2fb48838be4959f2ddc139828b21c22e4255ac1fd04062ad2561c04b16ee07f410181111586006401080db094a2f92561c11116ee07f41018ac301b6036424484a517da09cc1458be5220e2e443c887038e064382561c1110c0207f401c8b91158600ec5f2949d0c02474a561c0df04e6438488a841c9577129460e4ab183fa080c57b8ab115dd2ad600c8021003e2f945c88ab1894a0a2c07047b581562c0c9068063156a492c3da8abb17862f5499b8bc68f6b02ac9068063156a2c0c9258acf00c2010c48a860315aa44b400d801d15962ac43da8aad22962b0c8fa8ae095ab180c0558043122a01dc3869047257e2b5414f912f17d12b563018915225e311a567c0ab008624545f98ad5179e320400d9370956b02ac9068063160624545728ab518822b545e7801b23d92ad6581920d15ca02ac021800b122a2ad43ad871300ee01ec00d801d036e52845564ab5960648349328ae516ee18fc0558043122a2ad4300912f083a44b400d87970bde2afc567877b0d2638342724ab5960648349328ae5156a2ddc055806100c62f0c5a091bf189e18649358c52956b02ac0318043053603dc5d38c4117862ad495f4ba78156010c48a8ba715aa2f3c00d860f26612e9e0558043122a2e9c55a92bf17721a4c41f4ab58156010c48a875b0e262ad403b4ba7959e2f1c00d9489257d2b965d38c59088e30e23dacad515622aec57284470f6949969328ab580362ad2932c91501562c0c906806316ee1a5c62992c324ca47b45e752c38c02111c48a912ea56f176c20152a18c1e1eda935c63f0d2e19f2925d24b088e49962208c58a497310422c8c38a41b2c0c78651fd979e2f5492c8bbe960702ac48a806f16062fcc5f68459249542be85786e6960702ac032806b122a01bc8fe8b03241a492e0328427026220e2906c459178e0a7457e51fd872602ac032839d00d60ae448a806f241947568ea8bb8a22300e48884a058bca))) (q (ReplayFast.packedGroup 6 0xee41064be98b1e4a025f2c02d26752f7602b939e97b301a4a4f4bd580b64eaa5e7c3c5276d2f2e01f937a978f17ac1234bc380d24d8a5dfc3d9249919b63428607054219b25dccfb30d9e1b347d5478783fa1e1a5b2c5a916c909262f88248955b17cc5564bb780824b625d9c46d25ad2ebe035918a975701048c74ba787b2518a5cfc4d30b612e6e1d885550b5e426c9ea4b97a18a48141474b9182b22e361dc820a96f710342c9945e96cb0f7c086823496c34b4c2554b55878a4fea5a8c05905792d06065942e967f0f040fe80cb20b215dc10d4b3d8b3216ba59dc36706f5069e0d392a2966b163c2dc417982f20892597c39116570e141484b238b3a06041124b1b81fa04ba58bc5a30dd616fa589c5a9162303f48204b0d8a72417a584c19307ba0d22581c2bb057e02749f14afd87824f341894af7875a1b9256acad5098d2bd6032917895e700fca014aed8b260862575d35f09592ba6385822695c302bc1064ad5a2f20194260424980720a2c12444a1893612842c64ad38bda528a565c0210c02154403c870d222614ec5ae466d8c7a19b2561c037041e45748f14abb80924afa558d0c31e4d2ab601f841494e317a49a54a0380b605040ea81b09307080410186b891f317b48f54871888e114c60c47bf80d21f5c3df4859a1464ada3eec0690f7f147c995479180c206d23b6c5db089e1fca14cc05910b108862f1829882ab05543b6805f044251fa3c5c17f166d1db60aa82210b16160488f947e853300b43ee415582aa29da0fac02d0bc608ea0aacb7703ea0554219817d0532326231ac06511f10a663c8820104060a640328016853305542198b7703ea18542f2863515a5055614c815516c91c0e100801685331e441018201002e0a640fa8b77240e1e4478a8b59008601943b691110e051db630a85e50d2a109c31847038e061e2c3b68c1d16560084a44478b83fa080c5d58c2b003e396403b82730e1e0384851933c8edb07f4101868b0f1609cc07084890eda472498f87588edb2e345df801f0eda4cea3c5ca87171a39645df429985322d640aa80ab122a010c5bb81f51596006c03b870d208e3c340318bc323921efc6234299815607d40328b7725da2b4a0aac791040207f40aa801b003a0a645388aad02ee0c3c570429996ee07d43c88155003e00842f2829922e62e5a14ccb770f22055401081fd04060a2c56180e082ab21c44c1841716b22ddc0fa85e50b0218fc34a865f0cc2122425282730516033c0aa86bb14060a640928bc70f162aea14cc04b1cb20a62501c20303fe0adc031810e8e0704943814155809639745cb812502a9260e20b8b7703ea02ac4c187bf8c7e1a5430887be9307012c48a80770e1a411c5ac8b7703ea17944c18a030c2e44bc30386330d36324a501c41723aa2c249cf49838096245403b870d208e02ac0318b7b23922d523dfc58b0b021efc33e47dd8806424411d47bf8216130a3c8c79116b11ed655881c523761d423c8c791193207d43da86170f222ddc2c585810f7e0adc26147b58f6a1e4400580ab007200ec00c8b7703ea0e740fe8393177e2e345e1804b0876326430887bf178e0ae407f812500ee3964387827321464cf406f47b580921e4400c8b7703ea1ed464c86110f7e0a6c3ee8983189e30e430681252661260e30791da8fbb2ddc3c881f50f6a326430885e50c7e175400c86a50fba04945b547dda3da312a3dac00b015600ec3da843b089a30e23dacc19088230723c8c00b015600ec0fa8b77073a0e4c30a87b504961e4486d91ab08c64ab415d87dd16d611345b047dd87320e4c125835315d22e1459b832d14051e460248615007200dc01d801900162ddc2f287dd0f22260c58b8b27024a01dc72c870f0e1a09cc8519047267647242449235165d260e01d87dd009200e400c8b7713061c3c38690a3208e472456a812515d613e42018b9f18ea122472c827324692bae01c8b770b8a178c1288bab05361efa56ac4f918a9260e03b925f024a31523dfc63f0f6f1a5433e47918fba01245bb8b21183a30843c8812524be149c3868c2b185e411c31f85d50d4a30cc30687b7097a2bda3dac1f50c2a2ddc3da8125140a31aa3dacb7703ea002c05580390f6a2d543de803b0f7e260c56a81c700f61c3c8618aeb09f23002575c00b015600ec01c801915d613e45cb4aeb96ee2ac49c78273185e30dc572c69b238d2b566108b9f18162ad62f193a29563178c98a498380162ddc1ce81fd07264bb48508b1f057e3c4440a815902be201c1b588348f7f002c055803716291ed60fa800b015600ec5bb85e5265e1f723c8c1c70f2230820fac06f16ee1ed40fa8433240a318c5b84791836e06e491346b98072005a0fac1f516e10d1e851935b01c10a8e2f7803b22e507d63da8b7703fa080c0fa82a30032008400f8abb01c20a2c72e42a383ea1ae43da82a3068e1e4455843478f6a1ae40fa82a3068e1e4678a803b18390d1e35c81f505461e441008203068e432472e8c5f17da2f1c2ee872a868f2f945df834700922f9457b811900ee2f9458489828f23010c03587be854707d435c82a30f22010c3dfc06517da1efc5e34791854607d435c879115632f1c0248bed097a1efe57e811929121efa3c8c2a30bb60ffc0fa86b917da0d1c5848791008a260c550c11900ed260e3868713208e) (q (ReplayFast.packedGroup 6 0x550e30b910684170ec40af820aaa8341e43c053eb82be4faaa9fc3c907d141fe1dc8739207e41faa9ed4b3210231d2647c3d1191d41fe5fc907f0dcd4ba602092e8aa77179c35a5539814e12b21fbc3d707ed54de40083ed181d54d6007801301191ba61dc86e917f154ce14a8291261f00e49875531807200dc188552f8a2e3a22a96ca472a571afc53355298236330a9ded527277a0372140c3a90501549e008800b01b95496316842508e9547e1e1951eaa47542c0198310aa4310cc5f2551f82d24e44a1748c38aa21534461551d8bce1acc2e88632aa371bc475355198776456aa8bc5cb1de1545633c9210a58f09b406192c687cb0f241f255138bd6179c18b551188464e4e2d29392a86f50dc15e550f84da50c2a86c4f10355542e18894f50489173e2e786608347068c0ce8016aa1352f403382b89f571b747d55507806e00e418b54bda97a0afaa82c61d04c1540e2ba848722e54dae050936aa5a7164c1e192d2aa031a9431d86b2a9ff13c42c653718b524dc2a7ec3a907d553ee3bf8b3aa9f31d1c0e7c735039d463e1e181fd0b263cb43c38665231d53de18a94f52215463e8c78c58a72353d49c8831085530ca415454f5862217d418a54f38d7a14d2a78c069036153be81d8870a9db0c4c2f891eaa9d70edc37254e9806205c2a73c0610355539602c808ca9c700ec8c654e1879e1dd2a6fd17900164632a6ed055252d536e2478be4a9b30f6482054d78e761cd40e654d582b2041aa69c5a92421534630f86c4a99f16a482645138d7e13b429d81870a25533631086c48dff1bfc03c536d87b241ca374c7410dd1028e2c480a3090a4db2a65c2d506f51cce83483e882f31afc276859d02f1074e39981d2a99345e40059160a98f064495754c58756530e0ac820aa98333140928e9aa97f016402e82b8a97b19ec13082b8a833065ca0c4f0d9e1a269aa27c159289d52ee20a937700760a3aa5cc3c1047e4f529f8c61327e21b12a5bc57d296b030405254b387722b82a4bd4970e8d52c619d92aea95b109426254a982d207a2a52c65b0d3d52862409484a93f1bb404b549d8cf21bb2a4cc2e10691525e39a81d08dd3200c37454958b52439c0309040a9270f040b680d104255246046948b0062084a86eccc321ba3522a46c3b925ad522e017808ca91343dc8bc8294a90b108ca41c5a5098151f61cb828ea8f704946d154798d660c628c5c5a52315504e02c94130119517e30986c4a8bb01640489413801a043a9fdc4f50b194fc62e6863285ff0bfc1d14b0983264fc4584535b8b52439c9ad9040a7e30d34310825f00c608b29f1c05b03614f56017828ea77b003c0d853b780ba0ad29d6c2bf057218749d5c05d04c14afe06092be84c701741314b018bca2c0432f50b784ce42da33bc6590ced42de1ef90b6a747124c373539fa4e60974855825b28724e5e03384ca81af035c9035393a53e14b29c7d2712156096c0338530a7130f241ad83e8a7031bc474a537b8de22e2a9b9c77f06f542de33c90b6a6e30cec820536f832a07b29b1c5a5175d4d6e0c5833aa69f196c149426f84de190a8c5d18b0a594d262118472a67b47ec256533b80b201840f5533783be439a995c6f71d294c9621184c4a63f16a433c931ea6431e041f5531f821a48425b2c19516c94c7636f826b074519be0c8866ea62b0eb48a583eaa5f7016404851bb81ae46ea932d26504150cee084833aa5b30f4c11347b982161ee282bc20105c6415a083c3b9237e082a080c10702014b5e2a893bca5a705b4a2e4237846e0c4264cc0e707a63262962c23f22c14b0e8bc800b0d954afe0688016a55b019c12f52a3a1022bda93bc6b3062949ae0b2816d002d499683483eaa4bf064c5b2524ba07a0faa91cc5f50d6548ce81e8226a44f1194261520d806e48e2903c593250147f61cb8389062504060808016a3eb058c00b51efa1ce41940d851eb86260c548edc03d0489190e2428642a3ab0b8c00b51d3a0ae0b942ea51c7a8ae46fe3a0941296a301745a851bb8b26086a8c7c165002d462e2c184c0987b0aec88382be8af315e42c58c3d095d45d601d847aa2e7085c86d8218a2bb00e497e514b8f0244b681f8af6a22b018c8f7510780c6098286dc03701b943461e190918432085c01b86caa0bf41a41bd4fb3a1ea352474381171b353eae17283a28d9317342e486c8852f0a5c18c4e29878238a27a8c24105253c4601d84149e1f00540d84f0d85922612732c05d04b509c605082709c5b08fc1494e298522383617c83a29ac30b248684c998b3a089a649c3cd044d323e0c3859d044932363c08c81a07e1b9263ac6470dcd318e83d908128ad0a5e1cb829698bf19c433a85d498b30f0c10b4c558b4a131a33bc3c10482099c14846738ce619dc2ea4c4f806e4e5a625cb4127e11e6621a8798959710e4565424d8092093256ec11d15b92d0e3018b42988f0124a4a4c41888a525a288c4450a2130e621f9276986f18049904c33889638a2617c44b1c5930ae024914a8ccb00343324b7b8be62dea5b0c48116c12c362cc8b0c984317a47874c19859235820a9c01f02a521c62ce947a8993007426444b190e212c2607c3b127a912ce22d84b2981701ac78848c1804a48ca199c147066507ee2a988c0827f07ec09f4c05876a51e2600c5a124212cd62d08b3497f3) (ReplayFast.packedGroup 6 0x1a6c23d85ef161610548658f07048a584c0b881452be61b7432847c7a06e428431a83bb00ca1a7431791fb0f8e0fd41c783d907ae568ca44923f82e2542a3e3d0370d8e15241dd85ab07e21f1c25484ad0aee02748c695c92bcd1f1e8b08595247e4bf4865961302e2051418595790f8e1752865c2e3219548fe14a839f23de43da885d629206e428431a85ab23860eec7888423084a12ec25b923f0d3658ac23d94750bde00fc020859522160c6291fd629206e108c00794f1001a428431a85490b56470c1dd8f1100ca12ec25b869d0c5e47ec9fd83f121ce043c842923f2c4a12b2b16d5790ba952be2e694aeac57003c17290cb0ca21652b14c5ab0de11be624785df0df1585640a94d5100d4fee00795df267a165486594f7007a5852865c39b05ca4fea788c0650b560f0c788816904261bc483983d907ae45e2788c5ab23863c441e190cb0d3a11ec58585ef082a129410c50cb9e220f0c21180650b561a6c8fd85490de258ac86592e725320fd404e83d9021d432e81b90a103fa01941f89629210a08c48658c590aee38a4ae4c2852b9158ae8fd854925fa5722b14c3f10141589e2c984a881430f0c0fe80650426086417d8577074602849354f118b56470c969816d0786589c34e847b1e22084ab13c16d07861a6c8fd85490426589601c95c8a9df166ca4785af07a21f0452294ef1175588e1d69486ac4305ecaff561f87a657fa4aec0af11a924f649e864d12b958760648016a6c30f4c4bf530385c64c0a93ac5c926c1088e2cd92750445586ea948119023a332ab0cc00d0016043ab0bc1f303e2058c0da5615a2160c4ab09c31921f651e2b08ce891d9239d476b8da5185e3ab2aded5bd0dc947d601b91f4ac1f3f747fd84471a214f3e1e093cea4334864260560d828a493a788c5ef1e21582e1c78385063158261718318ab93572474456059d123b6c73a8f211d79580e495835d12515726ae48ed904f6397a698cd312c0658146a8560783c2076c0c156058226332ab01c1170236327ab00c05f1b4700cc04847438e860892698cda31a620484653523f81be152491f55299b3654a474355ed8a9257b441155ff8b3649d411248db816202b446d4e0d80664bea180c3011c19224e449835d112957f60b58163067557ee26d883b899a20eaafcc5550aa6225aaf0c5f30d650a5e1e0803b007e0a5aaead5d52bc157deafb8d51023e332aafbc123024a327a99ed33d0d394dce81d9372abeb10c42e884f4abe718d492755f185c6058c0a6412989aa04a47b684951eb157be2f58e32a47f3b647448d531d923ab413e923ea93301840319498abdb166c38255eb859e248aaf4c8530586212aae5c8332b95579e8ea83a2abcb07cc0f4851f0abd578e82a837aabc324e44a182c51051572e4bf95cb12e1577ea9895070d5217b42f3869c9067570441955dd8ba2172435955db8cb6035aaecc62f0829575e411892b05922492094c4d502512bb60668aeca0d72bdc1d6906aabab575449b82c91049575616182cf104d3c166b5827f1e09574e2cd83cd15d109c61e181fd0ba609c47d555d187a6523aae7c4db09aa284aae6c4d51359572e1628836ab9333347568ed91cbe3b24226848f0441571e2b9814c932f07ec4cb5479848a51e24cbce191d5a3b5c75e8439132d51662cd83cd28b1571618a86a524ed570e164888e9bcf38f467381b91bcd56ee3be85b2906756ec41955c1859e0b244b55277a9ea49da42ec35f10b956fe1db89c69e1f004478755bd876e25c2addc2c3106156e61e181b1277a059410955b78ae61ac2adac0fd28c956ce009800b02ed41a6602906929f956c61ee8b12a7db0a5401e93ecab5f0dd404b5183a23218448c155ad830253e45914b118b520f64588433187460cc415c55ab8302525a7c6c6691f1912ce55d914909651ad62fa86b48f6b00843da4791ab461e42ad4d5a329cd3dd63468f749a7b03441a2c1670425051e1a28146994332846c281c71a79569e0ed90e6ab4b00cc04655a3802a004c08755a1897a11c20a3c1470d5a0bb29e0c3b12781567e12d8e6500ce07a2acbc59302ce565aacec3ad06ae422c82a87f8ab37066402c81f0a3770f148dd5541874e5502accc067217547761ec91dc85eb0e9c17a432f82f60cbaacbc0d3042901b6216806cab2b0eb4373559380761b2aa63c33b298e005aac8c61f22111b063608534ab1f19a477d470189da100427d43af84ca0ebc380558d877e394a844d0890c7e557aac5c5a90b261e1c240906526e141e61d89078ab1305242c655878be2197aac2c6bf0a761b5aaa0d54107d5560e3348e90aa7b0ee4a9e558181aa0a3aabfc6af09e20bb2abec3572a7d1f862b887e0aaf70f6c842557989e61ac2abbcd4b1d36048c74055759eea363408f8d1aaae73a54ab8cdaf023a3b52ab7ce9519b2049476a556d9d2a36bc08c8cd8aad7005400780daaad3005406d55678dda4fa2ab2c42308f1558eaa5820aaac300bc06d555f8b9219f2aaec2e70699556e1ec9559877a0fe23fdc4450c1e1feaaabc6150ba94a4e1c3834ca3c700dc94991e2839f073c39d5079a0f21e049b5c36307d10ace159936aaa9b17c4aa6555584ae0ae2aa9c26720de5546148954f80722f1aaa6c033048d552e3a08803211555262f58292aa6f54dc83a554782be0bd2aa2c6790d3d))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3c108858d279a3d542b385f90baa13bc31a53cd88f24dc629b90dca67b0bbc2d5830b22ce540462c84750ae6159c295863583f618d2962d49303fa4d5c9e7816526e1484e1e08291258a0a5217dc2fb014219e4072962907760fd41ec854921b9365623a84050ba90bee17d80a1056619c433a84b90cf21a6434b867f2c520eec1b783f106d24e546ca85791f56175490994df28a1484e2d59627080a4f326cad2c30f8e3654b0a50d1a6ee11d26cac1fd21a2084c2bb921285f7042408181ff01420acc25f84bd0d321a5c33f85ab2c520eec1b783f106d2439c7d5939520fa0bec99e8d95279b159cafc95c89b2b11d420384051b2a4754a3c533d8b26581217dc5ab05f6037ca2842fba2e656e42b985770a560e8c2b382fb08ea564c109531d8afe162426051d381b608fc9e69530a1b311649b240a38482028a817c4531f79028e1e0810303fe08fc17c830928e60cec98e86c72c59028605083c1014658a4817933d21b2042c8e9533d9e0e196c24085a9020604241ec90e7098257b406a933ca3a73c1c32d84812c3252248e9806522d551d61e0836f25324b9ca4494c900c252a29abc3c105f20c1c62c82130aee4d5a817d629014657cc86c806100ca40bc29b918b03f60dbc0f8502fabe6436403280a30016103c0318061021658a433f85ab205e3f74a3a94c929dd3f762d585671fb940be1f185ab06de159c81750d9814258a481b83c1014616acafd810525320f5c842836f2142159c8b590d903f62034b02d26b042d57ee8bc94eeabe758a481b83e3014604341ec9073287215242d585670cfe40baaf6d47322013f768f58d111f7a3e847248f471fba10ec8eb55eb87560832af2c72911b1577e49595eb104557362f886668c6b3b246668ed708b218d2ae4c2ef1d92333476b8b6f08b20c0431a5507aa0e1b2aa86c64502a94c0e2789302aa17542c47b82c911e9542e16782c5120153c66028741100643c2910c4db2b99028605080a30b561bc4a3a9220a9df1f1c420522186de0eec072907324420f1c1ec87c70a92523c41154ed8c461942a46d439056a4cd2a3ac36f20a605a4af2916a9b1309ec13c8d88a47f585476484db0c6947aeafd95cd1071265e2799276897743142068f550be60c5a050c0a10b5612ec37883bb07ea0e3c1ec83d72c32568c91f44bb814216ac0518567078647ac96984810b26474c10c869d240a1bc481b83f507b20f5c56a95a90b4a12ec4cb51eb87861bc41fa838f23d61a748e294eca7f745fc34e5221abbe46328e2c5ed238a199a8f5d2010c6e47ac2e886b2a403179c2f58312907720ec43750d98b4a018c88a939f0a5614c4086950c814302842d2962907c616ac05185670cfe436426085830a5644542a4902ea1b358a41b490a107c616ac05185670cfe57e4817cec91d12333476d8e75024a012414f86092441028605181fb014240bc406c5ab0ace3b247448ccd1d7a0494220882129aa2032817c1fb0b56159c03284310ba217243598edc814358a405181fb07e20eec2d5856703fa02848b5821918b2027417d9173090213042bf85a90746436481751d38d364b24254502f9d92333475e84412c0902860fe84b709760194880843101421a742e49275013a129c888926b25a64754b094f179226294405788648c87152c44146359dae333476c8e751cbe17645a1801f24010a5e427885705862192094c041052d028e31a80a30252190c23a869d1e0e3c5a321d62902520f04051863522d603942d5869b0c5a18bc817903723a64fec1c7839107e20f5c3218291052a52242ea809d01b6018424084c1290a12a42bd86c708d21ac41878549110b07c435b94ef11094fee2d59037220e10cc8399475090252142b093faa8eb4584a2851d383fe16a408183d921ce130483985890902442c20a819f0ac211ca817c62f0c5a1a6cb148129014618d48b580e50b5607f406b9053082a11cc29b85610b4a52148178589090e31640b2910b23a60f5c86e51d381ca474c86e510b878204241ec915f2bcd43764c495d1126904a686e80a30c6a45ac2d583c3025211e410c90530d9652842b041298786028c31a916b086616ac316821920a61b2c24094850ac21524b149037220e5812051c6350016442c05183c1047e04a423a8479007600fc1478397072243dc18885a9266e51463e396148253028c11f83c10c6a442c005843301ca1a6c3168293052200dc01d80d5072e0e441ce839f21ee11cc18893850b5214dc99b96150252174e48c94d5119104a609484d51d9e39cc172cf211d75028e2d58635014611d423c8407081200fc020962928a2174c24286b3290a0c5c1b7856084df516443240a38b5618d400584330d3618b431780a304de175437883bb07ae0b94234803b01563eac15793fb8a925812172c5ab0c6a1a6c316862f014609bc37883d70776442c2ea810d08e640dc1fa907323520d542b085a5290a13bc240853501be1af43e38821291a2042051d61903fe16a4260902f0baa0b9437883bb07b2028a885d16b02da316286ec84111e6471c4bc50cb878605b401d82128c6b18d425d84b72c52432c322907307b20f5c56a87c72bd9432e21180650d3a118c1b783bb03e63664afe96169e233eac35947c7abee437231acf110846109425d84b70b5658a41dd90372386428431a910b0f8e) (ReplayFast.packedGroup 6 0x10cc1cd8585002e59f461fc43300660244b2a839f071a308c5db90c527ba18e461f96911876110c62d569188aa10f46214c3f987e31c421f8c569847308cb488c3f086a315ab48c449086e30ea611cc1b183e10f4611568f873e0e3412182470be20a52b3ed1b924920532b2ac4332d1e59f4b48969b0066017c049969f2cb6079c9489654ad3f59f4b2c9690ad3b0a7c4c35693a3825a4ab4dd68d2cb2309ab37d68d0bee42f45e8966f176d59f6b3e968d2d1e598c613567dad1e10cc22d935f0dba308c601967d1869300e3678c030d6a30c2b4bd35f18595a46b47966315115a3e36f86dd2d22175421796912d1e112c227845308665a5c5485699953e2a041cf8395057659845415697873e0e6c2c280332c02091462b91b92492053400b9695a81a502ab49d24903ce0c52b48d68f089617d4632475d8eba0952b47cb732d1b17acaab47538dba187c3a9564f8c42301cb278c42ad17008497250bd8dbe1b7485e5689824a1392b43d23100f15a16349868717f548e636e9238861f0c3c12456838dba188436156818dba59f2b3fc6b517b5534636e94d0acfb187c28e86c2acf71e6c93056798bee1b7c2c483a10afe15dc6268c792b221b3464a567788a6307ab3acbef24b6472457fcc61187612f457f46b58dba1ad292ac62b24aa4552904c70d2226482484e46b586121ad2b39c61b188559be139964900922fd430d8c832cde2b5c1458c7f18b659c63428125150d59beb24861b190609cc0248bf5023e2a1c3458c5aacdb113461d566b8a421b0aaabc6df0dba555ab34c6df0b120e842bf8577186a564460d4aaf803600745574681ac9217dc36f8589074215fc2bb95910c361b3c64886811ddd599e00d812100ed599624a8402acc710cc9af536988a64da2b30c29f1415597e1c6839507ea1bbaa2fc6dd28bd596eb2d8c230896315ab2ec52d0d8d305664a86cf1829596e2278455183d59662fb8532acaf31a4604c6cf1811595661a96538d9e300ab28d651087e112c60d5651987610e460f564f8d9e3142b26cbc900ae30eab25c5bb0de12016232851f03ba2012b24c6df0dba17dc2ea47ef8fde2ef46018603257a1a4c60447ef8dbe162436e83a10afe15dc3f795910baa186cb2486cf1869592692c86cf19211fbe2f885f50fde180c5ed47ef8fde322a5a7c6cf17bd13ae24785df169e13aa89bc057226d591e13d823aac8b013c14e91369ac709ec6b14da380ba368a857c4d30c8e42ba439c6490c9a21cab21c3bf042544de30191368e47013408881b721422c7c18e829b0e460622a9fd0e92a7d073e0ac81cf298559062c7919cac7f0f342cd90ecac7b0edc32490ae95d3166c574563b86ba54fab1cc5a307b2439ab1bc37906994c3e184930ea457016c018922a87331a2c543439387320e4c1a45635a5f61312b19c31d208e47828d1c01b234558c600f8076a2ab012403b509d8c1e45523ddc495004e42743dd562f870a0e1c3eb8baf0691296652c886d099a21ca52cc4db09aa2962b16d5b32875427e885909e90cf136426f8866ac5715542d9562782fe0f44aff54258b5a479e84c92968ef32e348f38224891b1fb457b437d8a9213b42cc94250f821f0c3d5903f09f61b94370837d091a1de2b12c3bd1b31586e1d682d10c924ff4a7e561785a20f9a9b5c3a726d558562cc853f0b5d506ea0d908aaaf3018c4e54c5598aa1312289c59d0a252b2e0258aca95bb014456e4c41803e3102332c1fd0cc9543e082950e85d70bacabc5613873a0554322838b0529581600f8e5c843f07e410f5355805a4d524ccc17b133139860308e60a09f015c827543580d250d2afdc3c32c09537e8e194dea8f70eaca3d54df88ea159a86ec0fd026902862d586f10a920284a6f80ff01ca2c4486e55f391be535444655ed8a3e474a90cc5a5243156e6adc80e0ab930f2c1e48a0a99ef33dc2258d1cab8b0c4c9a88310ab7300540b85529876a0832a81c59b126953de1c2834ca9bf04d405054a98022002c070547b8e660832981c163260551e62cd859912c951d607395d0a8a3166c41753cd879a2c8a88bc3cd222d028605093718c6a21029abcbaf09894b6607392d8a67b52cc47f52c58b56159a91fc57f0b12131a906c699098947f62d2852ca3df2ab48fe51d380d210c2885c011001603623a1c7430b6142f631185d48e6f166c39b873920761f0c113811d0b613f7601d8410994f549c10c4c5598aa10c2442c83706ce201a406d0bd0a5518d6a94961b28f6329a25fc129081d0bee2e484308423540c26141fb858a279206bc015001e0372051c4951aa1028617d83c1014212fc3388675097a12e433c86990d2e039433f962901ae028c81b83f525ce0e3c1c8839307b202748e982912b46522412080610baa07ec9b881f083f70f0490683152b8a53dc35384a30a6a11d42b181fb110904260a281708147035c25f84bd097203941b783f106d24e5405193cd2bf22032051c36906de0bbc2d590e7021208442b380a32bf248fa108c10303fe11e423a8d950ac2101c36e819f22150426873810903fe16ac9098595073e47bc28b847923d657e476440d7878212f406b82110ebe40dc1fa839107b20a44a3a95a926ee11d4afc8fdc8423035c0fe83c1097e12f425c80e505de16ac1b783f106d24d5ca49939505220a4c1cf933d258a)) (q (ReplayFast.packedGroup 6 0x2eec21496490bf62edc13985f718361b7c2c483a10afe15dcac8861b2d0a1fbc5578ae717c6304450a8bbc95cf2d3c02486cf17fe2a1c648468188522edc1399649188a2fdc6068bd30c361a040248a8719111e4e20b86df08521b742fb914d0f252a0e2d586ec8f271cac21496490f262a0c5738bf717ea44443088ac1152e2fea573cc1b085259243c98a8317761cac2fd8ae70c22186463f9111155e44ba573cae717761cac214964918363c846448c832222184c57c8c910036413a541c417211a2a623c9cc1b0f262cb45418a811e422a7a596c627082e10a4b2486250e56306c0258ae7165a2eec03b801b15f24444b488bf697771cac092812117ee44445604b2d8e1a58cc9044af995823c8456f4ae78e562f4c5eb9111152e2af23c9c4292c921864573879317be59fc3678bbc8f2710a4b2486190e562be45ad804b183604943c9915495f3189c21485f7003a2abc8888eef165a1b3c9a08c0c8f27306c3c94aaf885217dc00d8aaf26821fba573c4292c9218649748aa70d9e2a14509c30915451cae21496490bf617dc60d85890afe19143958a1315ce2a6434685d915f22a34260861d25e62a0257cca83073e0e5485e861b15021a7454f82bb2d392b9e2148bb70c8a0e7c1c6829515f22b9c214964925d201042c4857f07361614261867b00b204ac04e810f011a4324afe8b438cde053257cc429176e19141cf838d052a4c74573c429176e1184b0080cf21892b162bf85772c951fbe56b8ae70d9e2b12395c72b00de10a4b2487ef2cde423423c86b4907f0124b3847ef8d6a189c395806f0852592421284788e5710a4b24872b0c3a1ad422e85fb18362be434685d90c561f3488987ef024a2fac8118bba8fdf2be434684290fde2edc322839f071a0a5441f80cf26ed2be621487ef0d6a11a45fa869113891fbe214872b0bee1b7462f472b88521ad422e931c8d6b4d7c214c72b0d6a4e44b4d9669085242f42fa8c3088531cacb34968d08521ad460d8bdb0d1a17643f78be7178259140248af90fe612f461647ef8d6a1cac60d84292cd25a345ed868d2d16428c3e78b43177659fc3f74bdb984e2fd45e880210bbe123c0928a3dacae100a3c6c603024a1a4c92a472b8e561b7436f96690f1a322430d85d50bea322a3c6c72b2cd25a3463f84290d6a0e7c1ca866b0d0e1e345e98b1f17ee1a7415f812501fe20fa3c6c72b185259a4b468c7f0bb610a460d80490fe62fda395d66d2cd25a3421486b52722306c36e91110be2561cae69417217a186c3c6849115ae2b7c5608abd0bb61caa3c6d6690be25a343c68c03184d285614f9330885310a4509c5eb2d1a4c7436f86dd0c221752214c78d08522d9a4dcc5890afe447a214c6b5272226e42148a1315362a248889587142a29bc33f85fd1865285635a93910dbe1b7488885f12b0e175433f85fb0c3630cc56f4a138f1a30ec50993910dba48e463c86cd19163254ac395cd0c3e505a509c0330d6a4e4460d8395073611949488b0f2cca46e48508491167228f45ab8853865a2e1a214c9b90d6a4e4460d86df073e1b741ca8c7f184e2a6488885f115ae42f42ea8bf509222f4430d812319060aec14f8a1310a61194214808b18e2285429e88a893732dcc4dc8b62961f017c2329291012646e40f3834c937326e485e85f5170126e635a848f0d1a19149c88c1b0dbe1b744dc861b0baa17d45878bdaad1f079c0494b0f8c06123c34685d90c561f443bd84bd09ca2ff408e8b0e93731a744dc567d891e26e289dc05b22752aee14f8abaacd31e345b35657a2724552998c11f00924cc261dcc290be2300e60196688d6b31943c68c3b2d1a316c36f8589074215fc2bb85f52b221ad4b2b55cd8dbe5732ac3c6df2b0d46062c491808f1b1e345b1565580a24982846c6112639321634c931c8f1b4e44b3e969b0f1a17acb49478dacfa59540158c1b0f1a17d46428c6525ca4234b47478dacfa4e443c68c5b2d37123c4dd478d8f1a59f49c89693091e1a344dc56938dba5a4a3c6d67d0bbe59540158c1b0dba19fc3c686010c561f3c85192e52d251e3633f967d0bbe59540159391082e306c36e8c5b091e26b420184750f1a00cc3ec824504e6483c62f8c82acfb1b74b3e8c5d0be25a4e3598c64acfb48e4b498c8b2cfa4bb46425693a4721804b328c330d262ff2b32d2392cc945368a6931cad1f180434692bcaccb322c8888ae2acab59545b64027804e5992b2ad6552d1e59b2b48cf2119115a3e248848f27062b8c9c19111191559f620b931cacdb4e444dd5655acaa1b743598b32acab17d4599564d809600740e28078a9eb1b74310833f0d895236a9a8174a68300f49a04c23853e260260dc433184652348628c1b29ea110421d8c1ea9eb2a4421a8a889837308c219948d218a5954546966d18355236219935f272316242bb84ab222212a2893d1271522111c61d4c23984601642bf96550b12130a61fcc43184e10d462d4c23886600cc049838d0736308c61f969325d1308e2198033012259f400a80932caa0e341cd8c232492079ca46940d2722090aa46c0330866024cb2a8589073e0244b3e8c2303ce49248dc965102221b7c36e838d072a15dc1cd80a5095603c4b47948d2a4653d413982950baa197c33f964d16c610d45b3564d98b62fbc5e4964d0c222a1c630567d8066) (q (ReplayFast.packedGroup 6 0x12a4632844d08922a546398b9515352a56031848f14f223ee1cc838d0aee491c8d9821b11f609ec4bec27d157123ee1cc839b071a0c6447d912113a51eee5c586390d3248fa2ebcb8b0dbe0e7c1ca96690bae185425e8699057219f22ebc615169228148d88bfd073e0e5415d86150c6e175c1cc838d052215dc2c491fb0952105c41f805f18aa03948d98c790f762bfc54a8bc88f771eec644966512fa30b23ddca9517a62f0455e84490f752a5614f854d130120fe1cf839505760e641c68291107e31dc61192f318ae113454a52f388a211245484c2392e64bcc13d8c2317a531de1cc839f071a0a4454f8c7718c2599422b897296930e7c1ca968105762d6c1cd839523560d4c5ab965716922e1ab2bd1ab16712d265be832d2cc1214e2bb858909520e6c1ca835310a62f245e98bc1168b09ec4bec48f13e1214e4be88531692595c5a2497d92fa25bc14f9664907f0e6460f8bc118522a245cc8c2d04f620fab34cb8b190b321431c566587322eb413d8c88acaf0a7c13d896aa69b183c02b934cac9f045455b564b8dba0e541cd834b0692184cb3556498dba179c359561d8b921b0a990c669170141960a29065070a085a39bc3cd0756083439c873726412bce2578af30e91555616a84df21d954c61ed826705c2416482b82032c2654c400b94992aa9081e1dc80b3040d528e1cb838906212ade13c8ab6a4fb02fcb0e51a7818a49f27fece11198a06e46e948919f9622541b188909f970d941b3898a965b056c5964b4b8be2528a4c1c9830155000e5a58003225d3ef600791a69b2336447de8d85091e35e27dec493092a3ef26c8cffd1b2212447e5564786d64c32b19c50f1d79573616794fcab770eacb1d558781f6519aaafc4df0b6554fe07d83df216551ee1d494869807169c601545b8dde4672a21c0a10de94ffe2bb857f0b7d4cd61ea9334a7c70f5c84253cb81960a3a9d1c7390f8658aa99ac36926694e4607f82bca5270f549498d98a71715542d75389877e36627b6c27f04f23db29b2c08b026d4bce1cc8bb097df0e6472e827b17dd475e1cf91d6a5df078c10b528386ce51ea92ac36d2531373e1dd8dcea4130ef49e59558844309ec110502d8bb600b498d4c0381f6300a815c0a702653ed6248848f1aad2d667da902d0d9e40aa53dc15524122d62258c4b114f548e61e583eaa4131a3c5b840a39d56028c76651d787320a42612c08b02691d763ae879c94f7309453d51b9876a09f410651758a9216ca8a6c399073e0e341485125877e0fd288fc3ad18e943a61d690eaa07b4f3481e9486a19306047124a59875658fa433ca5909a6219a0e9d4c302b2074a846d0e907d142062b08ee0a0cf56ec400505b87324bba27ec20b27ea13f2827d055290d3dee2c980cd0435373e1b48dce9ecb164ca214f61865a3e7278ac43b199d3c0e1b780969b5f0eb49ff4da58766419c8454d67875a4e2264ac2e106d20f541a44c91980a426c2d94c7187322ea463f8c8915b64d945fb4c6f942638625ddcbbb1ec131461ec938a989b3d94781827f1acd31261c883f498770f5c8924c278bc2591a60dc571042d304613c8d908e87166c1e88742981b54fc2d94c07a3ae3a92601c3df20812ffe2d0858c97f70d8ca434bc5978a2e3224bc79f092d2fc61dd83f897d701bc23a4be789263ac25f1c3b917bf1ce481f93a317f12f6e248848f0dd12f168408b28820f13e40834bbd805e45d25ddcf7b0a1e38f25a7c4590bb60084201913916490cde19b9282965b23940ac8890822701749234073822601ca592c0450236116403b4aaf808e2aba57cc04b003e31ba573c5dd0c552abe00f81bf00f1009e02491a32272009a553c1db27c52a361df93c8950b0edc82d478f89221e3a3c9c69d052627a2013c5df004d1cae3c98ed71d9210fc75e472380ba04ac0ed81e70116491c943802f0e562ebc58f90a126c6516c1b6852f283e15cc27893e5002e1bd404c8daf1c4a378c0458baf0a0204ec391472ba50e14c43958a15935e284e5098e150a123b12509c5070a0a388a4d8cddf09f23ad2395c72b1cbe0ff476e47efa18a033c5db47938f263b2c2218eba8f27115421e8ebe8e573af46d28ec9082e3b5c395843f23965952395ced71d7a3a2435ac5dd186d197e31f955f0cbd1a064e08629136110a602083991e2a4e1a1d0c46926bd0e661cc923918c90e6621485f7073214cc98e842926ee17dc1cc911d07421cac5db868118e62fc432d869313891a0621496490c3215fc21485f7073214cc88e85850a564ddc1d0872b176e1b743598c4d19162ff464a865b0d2614144de43a1873210a435a846d16e50e6639584290bee1e4c1cc934107421a04b3784292c9217ec60d8c4518862c9488886110c2e00745668beb189228545e2468188520e6497483090f26313421485f7217a0e64b3f84292c92186cb4292e907422eec1cc83090f262edc13983ff009259e422e9697150e2ff21d0c42925d2284c1ccc793085259242fb86df0b120e842bf83950aee0e6c1cc8a8d150a42f4ac8861b15020d2c55383252d310e663c984292c920e6430b86232c9d0e665dd879308522edc13996490d0259bc6218beb178a1844024839918911a065dd87930e5610a4b2485fb18361a0488887ef159a2fac6038bc500364cc4367829f18a2186462447ef8c4e) (ReplayFast.packedGroup 6 0xe641cf838d17161bbc34d82910d32162430a805f18aa46cc39589d680fb0e541c683f507320e7c36e857f0b0a0bbca9d876717fa1da48ef866703c61bbcb2586990d36517c15d82910f7623ec02f80590a6a214c03e48fba4921d9a3ddc03122f51da61ca838d07ea2b123b3c39922462ec2395c39912e62e4c560827f17ed1c8e1db893a8ccf017492446618c2e4eaa327c8c12272599a2ffc0492c6117e62fc845908962a222fcd6771521175e36e95e0875f0ebc3c042db85b62d6a24ad651187d0b6e24a82db006a500c24a82db006a175c2c485770c9e199c2fc8f1b01261c8c39545f98c9e175c24a8aff0bfe0e7c1ca85f905360aec15c84bd13d61e4c13d8c7f188a2f4c2ee8693226d17e62eb849505b62bfc333864f006a17fc36f87670bf248fc330861b0bba19f433f89eb04f62c1cb228bd28bf316242bb84bd0bf21a74257897318e227a432389e68ecf193c333849505b600d42ff85890afe130c2fc897313d5199e4dc82da8c9f0b6c2c4857f221e2e2c2eb849505b6193c333472b895e103a333c0350126079c395464f806a17fc36e838d0afe15dc2c293010126079c2dd8b730cce1d9c327923f257614bc83e8d990de11d9e5e484551799199e2bf8585250e14bc5d7466198b631fc34885e104f62f44582829d009e047416b87690ece430c38e91f70475193e1cf8395097a1a7415d85f90c9e5a143478c5c8bf315fc1ca812b0bf1193e2c48577095e25cc4f789cd053e3224630849315bd0b6e24a85ff0bae2e2c1cc82db0cce19843dd8e5d1e662e945d48a7d173a0494025864f00323c023ddc7bb224e27aa3ddcc5b18fe2a6462181250bc2110457c46618bfe1b7c2f786610d2e4c72333c5ff07321b7c33385ef240a198433f86970f76397453e8b9d15722a5c5d647bb84f22b5c5688a6f159a049485c466787321e4c47d81250cce2ea463f8aef1889199e47d812512e600ec1cc827b0d222e945ce804b1e010b6e24a85d717160e6433382db11f61eec5d2827b18fd23ee1cc8a7d04f62a6a3ddcb8b0bae125433382db16f21e4c22c86930732176413d87bb171e26ccb22869d097a2bc23ddc399217a17cc5d8479397de317216dc41707320b6c3c98e5d1522007c3dd90e08f270b6c33385ff14f21a4c22c812513d221248f2869c85b71e4c3338399174a316c63f8a990d221784092801f04761d3c3b5877b05b60f8c9be84892c52139a3c9c6670bfe16242bb84af12e61e4c62d8c7f15322b5c3488493024a27bc4258c130d391e4e33389730aee162425785ff073223ec3c98a9b14de124c4ba47938d261164092879292e70e644b9897d175125ce13d827915b51e4e3c98c13109123ee20b83991cba2a4456893790f771d2c82387bb179242f42f98c648f770124b3a46678bfe0e6436f86dd0bde481433086670cfe1a5ca7688fb0f7639745488ad118c22f2408f829f156d1eee1cf839505761eec1cc8a81171e2f5c86c8abc8f770e6430189730f7629f45d68ab908b20a7c00d93308f77177413c87bb14dd25ce4b9896b08b20a7c54f48fb87322e9462d8a9915ae320c5e8812504f244ca2ffc399073e0e34147920523ad12562eb8b73092a17fc36e910318c917fe24a8b8b07320e7c2c4838d0aee2d8c47d8a5f0d2e17fc25589c88bff26e41cf857f072a0e6c2c2802f0bfe2b8c8c082b90c462ebc943925d04c22c3c2974ae3805e0e6c2c2812b013a581c04745ff8bfe42224dcc05f1371297e5be8aff0bfa112c34986df0f1e40b457384890f9e430c0fa82730cce17b45718f29247d23ee5c5849516c6112c34983990dbe0e7c2c4838d0aee23ec255828f0cce172c2f6869714be17f46198ae294bf0e645d6878f15bd23ee5c5849516c6112c34986dd11f6297c5a28a9f15a62a8a5a2c39914fa1b7c2fe9259205a1f3c24490c303ea09cc33385ed1545297e24a8b6314be2bfe1cc8b5294bf2e2c225869314be1a4c09280210896176c36f869716fa17f492c902d0f9e1f4c24490c30e2607d411e807b00ee09cc0ad80470cce17b42c4857f098e02745998b4d159300dc82148fb96ae112c2ed869307320e7c1ca89b30d2e0aec4c0829f175a2a7c016878c8f77116400f878c8bff00bc36f857f072a19f432f861b0d76033c02c85f9811e569c8bc449596c615dc2c484a90bae0e643dd84950bf217fc6328ac90732112c47d8bb095930e641cf838d05221b7c36e8ba518b609ec247869113ce27bc21a869d2ce617522ffc6df0dba17ec2ea44958bae1eec2bb858909520e641cf838d05222b2424a85ff0c062bfc5a2848f13ce09ec5da94f5171d2d1663494f517912bfe22596512cb65a046344ac987320e7c1c682910bae2e945a28c5a892b15dc2c484a907320e7c1c682911592112cb28965b08a62a4402f81e715fe12545688b19805e024a57fcbef12e92b2634785df073223ec72e848f07324c6c01593db163123ee34785df005a09eca4047bb873231745d48c7f0d2600b42f1844b19161eec95e87cf21862d1c11e47bb8bfe180c77794f517a5175e5c583990dbe0e7c36e838d0bae185c2ea8639140a46c42f482910f7655e45fe88fb16f20e645a98a9584f625ca47dc0630aee16242548399152a307c5cc8c2904f62bfc8d988fb09262b2257fcc1f0b1215fc5448125283e20c254ac5770b12)))) (q (q (ReplayFast.packedGroup 6 0x37822efc46908de3adc66b848f0bbe008402581250fb52a463f6908a93730db4363498f845e08b42b889b8800f008409c800715621c3c03c46e9801e002c0d846e780664c8a1d2c3b705a2578c373431384025034b09423587b6099c15c825715a62a448598313046a4efc0d39467132623cc4e189bf113a303c84d8ac0846b1ba449a83db04ce0ae412b8a9515a608d4b0983a3074a2a44859831313260f341b18b7d11e5234e97484ac8dd30f6c13382b904ae2a5456982352c260e8c1de89aa846b0f6c859867907b6099c15c8257152a2b4ca06820107460ef41d280c7017a033c0538a9121660c4c4c788d3277e068c11a85970dd223b447890af11dd1ba637489c50c8e26ea469c93311a6316c497498f97f63174323898f2ac623b262ec8f12ac626425fdcc5d17f61ba44784bfb8dd223b44728c7510061e145fd4c5d9352268c4748c5b8c8e1ba2569c3db0dba4534859826705722b4c5c04a9587b60e1c17382e9281a2a52189c3c10625315e64087c2988b0d8c5e64c439eda35a261fc20f23c50a261cc82888957164c255417987a205e216dc39905b530d60af9062986301248d14c2d87324e1a611c39926a5307e1cc9328982b0e649784c13809247225a6c0a716993026018913a87ef0ef41fb466788de199a5fec43f2ca92fde1cc92fe86630f6c19849999e1e4ef2125c24b133112fe8bf84be97df0ee4aa34bd7804a4e72180c39906012f4e2d2951497a30f34ae64bcda11a16ba5e4c3cd26c12f06067934e977f552c5fc4bb5878a4f2a545c025151608ea5d8d2bb0d752eb62ae85c085eb0d5c16f82f494b30eac1e6859b14b20fac08b923297530eac9324ba58142270a5d1c55721fd2e868a3858c973b15649b74b9983be0dda5cac0fd235d2e4e29d848c971f0eb41b1904f21152e2e57b8b6da13258525b3c5570b812d8e5b38d5716c62db46a34b7da9ba0fa236bc5450d7e1b5a0bcc18702f11cce1d5873296f3166c9c541cf8aa2073a3f8cd6b1ade14246a1427f9bca34ec13f8de88db30fa43f886d887cf112c98d438183be2be2140c7ff10061d843c2828107020f9a5b7c58f27cd29f62ce818114f92db613d8d488387070c6664b6796c6398c13c8e8c96c709fc13e8e5495230f6c13382bf03fa0f141d182e705d24afc5484b57816202bc47f4b539f621b4480f487390e6212c323884c969b05543228ba2969742849f1431385c254c436e839923ae2b4c18940db8022002c06d4b498b4a108c35d41798a7605e2567c01100162b3a5a3cea51d3a1b3474f4b458b461d4a595c3cb058641a2583c3cd0592492c96c4b0587be493257fc1810a8257fa57cc0fd255d2bc61ef80fb04592bbe3268aa295c713542d84adf89b658aa56dc4d52c7d2b5e1ef8a808ff30b0c3fc4ad18a9a10047564acf8b4619bc07a822e959b179c8534ac98a9216ba562c5671dc12af61df859119762af410b4ac18a822cf255ed63913ce2efa55cc59b25b12a8e1d693fd07d52a861ec958a953f108c8fe4a9184ce2a4254ac26721662a4615c906f16960a3a544c26701820414a184a818b46493482190e694fb0f3453cd4f9044929be1b383ad2079297e1d583670e671ccca6144fd82be13f251ec44d0c9d28b619e8e6485130a1c14483a290ef007c092844110ed27be0448083002d27ae21f84e1226249824f4c021089a28f24f3c09d159127562289358939341044dcc385043126ce1338b2b210926b6014898da1862b3a4bec045154125ce92d91492749214e31f861b0ba901ce022801b00e520fe7698dad0236335a255c40701a612aa3b3c3ad0dca41546b347538b1e16fa2fcc18d032e49f22bfc441274113ae22694da84a7180c024801f09d6094c2bf835f00f115fe2ee92890e1d13ae02485dd003e1d5c3ad90c30e2608f41b28078892b046c89742db807a4bc203ec2db00fa13ac42989b5073216241c6857f072a0e6c24a87530fae57b41a585c90c36131c40285f917960c442eb876713251d4e24a839507360d243a989730bae20fc4be844b181125f62eb965292e712541ca839b06921d4c60a44958736449c313849523821b741ca927b0692305479a86c490a7214c4da48fb805e4c62429cb8b05b601f4275885316ce10fc5b648538736189c4298399071a0c4c9904853a17a17b4429869d2cbd214e1cd8baf0a3a0e5431195ed069a42ac33c965e907f30d42258c688ff70ad41a6825a8f7705040ea803115611e4e08e80ec8e5715fc2c294d12cb913ae03e82db16de1b4c5af44a98952274c32389d4895319343248a2c873f072c3fd407d96e60b6c5c58399073e162436e838d0aee01f43dd953b09d6597c34d829117fa2a8c395876723be12a4632879310a61134618479387322e645d4844d091e26b2395c399073e0e34148898d12da1e4c22684410e5609ec5cc91fb17391cae61491fb188913ae5c582db0dba1eeca9d872b0bd217942e486390d322ff498e85890cfe20fc58f806b18aa03fc47d85770b1212a41cc8a7d174239745cc8ba9024a115c8f5802109d523ee47d8aa31862113463248fb87320e7c1c6829110a72a5464547bb871a0e6c900872baaae321203ecb7305b60e641c6839b00fa5924189407d96e64b2c5c582db00fa0e541c683f50dde1a6c2bb858909521a642bf872b09811da61b392d68e57) (q (ReplayFast.packedGroup 6 0x3bbc01a84bd08c23bd49078489081d12562ee85ef1da630dc2998ec485434de48708c271ab609cc77784a52365000e0398ee9000639a42ee82a1092a335c2308ec51da62ff48e58c36892b0a8421980031cd201cc77480450232437c38f83e787ce356a16bcef50bfa1a2457342a1800639a40128e7d00e63ba46f0802905ae0a6c1508ef5092a3bbc8a08cd702321c7e0398ee9000639a46f08029184e1d44389868f004a39f44be84c92172116c7118ec517863b7a24ac0031cd2009473e80731dd2378401482d705423bd430e829b0bba17bc9028d5b022a026c13c8a8b0912336c20842d785ae335c08c84951dde48146ad964f0cdb1a4c76944958d1e10a6613827b15550b5e0128e7d006a10a46ad92051dde1a3c613827b0e9e1dac16b81111e3510a62ee81150136593c13c8a8b0d1e12249528eee800701cc7748de100060004011801d1ab6335c24a85f7008203945c2805d0852444482d8ec51dde187477a866d0e961f8c219967a800717dc02080e500e63ba45c2800319ae1c7c02e842920b63b1430e80511dea1d2c21992610eaa1e5c6ad87df222219b4777474b9b461fbc099471f8006335c0398ee9092b39f492d875b0f3659647628bfd1da5000e2fb804100e63ba46f08119016a07140dc8ea51c46000c73e925b0eb61c4ca4d915480070cf492e806704b60984762829b0bf6111c00140b5970a25cc73e80b504a330b476242398f6a3b7a05ad35f08664e943869113008a4982039cde104a236b474984951d8a01cc73e80250eb239a2039d2f919ae04640228a710eb200ec7348d5b04f2026c03980ed05362c7a039c09b003a1c7c390871921861c4405a823902ae01ca24aced304a236b40288e930bd2378408e84950c2218dc20b8b85086611b42348cd71dbe00748f681c71cfa01d4387870d2186444c20e841b0b8a284c03390e318463a949898e68892b094478443a188821252128cde104a2018402c806500c6388c66b8ec51cfa093c734801d14da0e82128c2511cd21d2c1d0c3a11dbd1d2e1288e690eb21d2c762475988be4d7a3a5c2511cd21d2c66b8b85184639f46f081c7003a012422291d88e9711b49af42519da6093c73e825124823b7a128c24f1cfa0944749874b0eb2335c01a80908eb3049422b88388e9737847498029086611b422f8cd71d8a049464b85278ebe3bd21f3c2a31ddd094607f9578849f3a4c012c0251d8a094466b824f1d6e4be47748ed30d260f9c6d684bd1dea0a7c293811102562adc6ad4527849e3adc1288cd7004a3b1424fc03515a50f9e1288cd7004a3b141278eb725f23ba4769869308c20a7492d964f023a1d646ad876b240a0b5c13d8eee849f3b4c2938dad004a3b1433185271b5a094466b80251d8a1824345824f0f1e356c017812b1e523ba42338c06849f1a2c12785271b5a0094762825119ae2e145c38433089611247748edf0c2a4b34af685151c46493c0298a8704e609ec13c8eef1ab6129c8d9424f8a4e36b42f1802d04a2335c0128ec5170a2e1c0888ed30246356c017824f184e07d4777827305a61b2c24484a7093e1d2c77a860917f60f9c2248ee91dbe4d74966474b8a4e36b401284bd1d89093e2938dad004a3b143a59047049e198e25e8ef4849f3b4c2938dad04a2335c0128ec50c120a7c5fd91c9049e1124029831d1dbe201471145278a4e0474769452784a2335c2938d5b005e013c14e80251d8a017c7698c2f1dd21854233866313d207d43a5874f0e3a1dac3c982d7013219fc3488eef0bca4cfc42982eb002d27a60128ec504a2335c233861504f6316a331c0251d8a094466b846700be4b342d286151da6013c0728ef518aa48443458485150e09cc13d8eef0bca198c34d8efc8a4f178c13c811501362a2c2488ed284a3094475b8c5d0a4e3ba41288eb70bc601247698125152a27a472c8ef50912123c13992351ddd149e1288eb70bc6007c2298c6484a301240128ec504a23ba430185272392496c77a8757897a36b2293c01f0eae411c8618a7526f2309c2198d5b240a3bba128c01f00920094762845f0a4e2f2c6d6829d12fa1c3c38690c3208e309c1288eef0b8a481498b8d5a9797009476284bd1da62a5477a4527804a3b1422f85e90c2a01242938dad097a3b4c77a812508ae472476f875b179657b43898de10992388a293c5271dbe115c769452782320094762845f0bd2185400f8bcb2bda378471184c903721c3c29390c31dea47c461386951ddd31762268ed2804b009462e8cd708823b4a62ec02518ba3adc634c4351da53176012843325963172012cc69004a335a634ced3003e318609291ec98bb3ba42ee8c5d18c2335c00f8c658f1a3b4a630cc5d004b00947694c5d9dd210fc7694a75803e1774386874b0f9a01dc11d82d30c5500960128a751dd11e2696d8c36804b4a9c6d68059004a356c01792b102561d2c3c4935523423ada012cf211dea1e3c75b846d25ea00943088c2718b73bbc77c8695267d28a63498a28980f47fc603805b0121301e7628c0725363b7c50ac5311429301e6038e2297f73c847628a9519ae1a2c3048111023a048c6d68d5b005e2b4c75b8f2923fe3ba2569c05f08c2024254ac1250bfe452460947d58d1217f40928459192e1f54762804724ba388a3edd3831df11ed63698ea48c9f193c3da8d5b13ce) (ReplayFast.packedGroup 6 0x4eac01892cd1dbe272c1ed8a13028207546048bd50686005c730904104da15f41d180a5041e038a014c3e71da600a471180b71d4a011c0018eb7089a008430b8b85170e28f46ad8037017236b43af9579220e0abc7498ef5066e049464b820f1cb23b141398c0b231902e60018eb7089a008430b811b00ee1c3c85184eb1dde281477e40b780063adc2f1844d00422abc77c870f2146430c275823b1dde09cc07640299da6185c0018eb7170a05048718067255a3a9416d829b1cd200a476291ab1dbe072c05b8dad13ce3a4c0a98d5a816f000c75b844d0042011408d8a3d00f2356c38680370e3a490c00b4029970a019c16d8e6921c63a940a080031d6e3b4c226802100de105c0258a3d0c9e356c6d6883f006e00a403b84730e1e0764558400780063adc003957913962c7c02e8ec519ae10ec05b40079da6000c75b8007268639a48718e230c2e02e466b811303c210cc2338ec500aa106c3ca90a329b63bbc77c8a0506160de4546817281733b4c0018eb7000e4d0c73485e3005a438c7118617170a2e1c023844d017236b488382af1d260cdc5eb812500ee39646ad870f04e6027401b820f068d02e60018eb71da6113403780e5023600a409a883d016e108c76240299da6046c07280031d6e1134037813e800f000c75b802919ae001c05c8ed3107e113409fc135107102e6003802919ae55e47498ed300d7000c75b844d024a1c6a003c02919ae3a940018eb7170a10cc05c8ec508c601ac8508edf1da60b6c18e81cb1cd204fc749878f024a356c4ea89e7006e1c3471181f10e5a011c0038188827f000c75b8ef919ae3b4c6d6883f008a275472c870f04e6428c2758eef01db2b9477e40b98052335c0258b850172018c3af82db1d263bd4734860710ee3b4a05cc029086602de66b804b00063adc010883f246201da014c05d0062272c14d802924560504604843308ce005c08880f11d8a02646d68051244a106a014c05d13960a6c30b93ab07b62e145fb8e690062000c75b8e23261a0d341738017013200a421984671da63b1402a80b71b5a0274749878f1ab502de20d87970e421e4c74940298062017430b93ab05ce005c1cb8f1b054a502a001c02919ae02e47748003243a39f2001ce93016e000c05c8ee923be3b7c0148cd708da48ac50985311c460094734934304963a9205cc0b91cd200a466b85271da611ac76f8433016e3b14300800301da1f3488987b317fa388c6d689e71d2628a46ad40ed817239a476980b71d8a1ad474940b98fb6000a05bc02919ae1184293402980523ba40768e69016e1d6476240b7800600a477480ed1cd24d0c7528b85007e08e47118c1f1cfa01248ef8edf0396053c5c1844504a636b44f390431ab6026400d87650dfe0e7c9d7870f0e1a140c38c904723c20c8418f813f26ee12247698121016e02e41da82650705094e0768e6900523ba45c28003007e08e47118c1f1cfa477c76f844526863a940e58e93254204649cd875a8473000c0148ee923be3b7c0768e6926863a940e5806f02f607c411c85311426226211cc00300523ba422f84c881db000c0148ee90bd200fc076934b1d8903b600180291dd2477c76f84450096105c00f80ed1c46284c0e0968681db093c73e800300523ba48ef8edf088a012c11c8489003e01bc01f814121c6019c752801718820264387870d0e221c64861871d0ef63b4c1298dad107e0e8407684e50b8a3a4c163823a84a7279c7498d5b194a4d1211cc003155a3be2014c0291da6094c9bb8e68805300a473e871f1d8a149c219806f0006101476982531cd208e49a0806300ce3a946d6883f1c462ff48958c1684a71c7c7628afb1d2500a62938253091200a4388877b08663b4c74986932d11094e9bb80b4805300a405ac24f1cd100a601485270866000c2fb83071d2630c46ad9377189e3b4c0db93a080533a4c29384331d4a000c0148d5b04a6006c29384330e3e3b1402590df1cd208e403180671b5a388c0df80b48053149c21980030afe1c7c014457f9d4a094e73e825307cf1f6c73440299d8a3a94014823900ce15fa014cec507ce3bd43008e69003e1d7c0148dac84733a4c38f8ec50c02149c21980030bee4d0475282391ab6006c08f912e84733b1411c857f9c4606fc300852708660a8c7698eef154a15fa11cc003007e050400b874b1dbe076411c93768e9701bc29386270a6e11e21f3c04b1da630e454b85d907cd1c7e293845d1dbe000c3698ea527b63be2293c00309934d4477c42398cca038a039c24f1cf900a61d08ed280073a4c0148e690bee000c88e8073000600a47348239092b0ff477c4251a04639f211cc2391dd1000e0148e69000636b40398de119ae007412884951d8a598c66b8e7d00923ba4769812500ee1c348238abb0cc5125666b82511cfa01cc7748de1003a111c6308ed284a3000c6d682510a4d0b5e77e87c91df109460398ee91bc200740148e69170a3b4c22c8125192e0942150c01d08b2049464b84c900f63b1471181c524ba3a92014c0031b5a01cc7748de100520a8438f8eef05ae1f3c86193790546356a16bcee90e96335c7748495097a0b5a38fccd7004a39f477480290d1e309c86187cf092a2b9c2fe8526892b116476942a19dd21774150874f21861f643e784951dde1a3c13d871f0e973b1435a8ed28e3f))) (q (ReplayFast.packedGroup 6 0x942258ed2804b3a4c0128cd700063adc010806b0fa61c4c4be8dad0f9e428c0148e7d004e001c77485db1da611d40928e27097a01dc03d8d5b1dea011c3ea8e231d4a279c03940759836439a035c06b1dde001c77480031d6e496403c406b800e3ba40018eb724b23bd40128cd70bb61a3c31586011d8a3b4c2478b4f0ead00a60018eb7004a335c01080071dd2176c63240259da601d47778e9300d639f40128e690066001c774860300063adc3498c33005230bc6ad8ec51b5a04ac04e82490516017c8d9918d094e57ea03ac0071dd201ac73e86031d26000c75b85db0d1e18acb2287cf0f9a36b485192b11d8a3b4c97280010fe6198a035ce93004e001c77480031d6e2e1402e80750bf6180476284651da63b7c03580991dde123c1108e6920b617d477c4099800e3ba403a85fd00f30b5c77a40759d26001c774866d00f2009c0018eb7000e3ba42ed862b26361f3424491131da6123c6198eef1ab601d42328ec517fa36b479491b3051639a203ac0031d6e001c77480790bb618ac7698c331ab64c6c24587cf21461f443b590c300ba3a4c0138edf08e213dc27c86231df2378403a8e6903ea08f43dd8f2904ee09d41778e231b5a1fa408e8099011607844118ea505e2087a04cc02f1e4e050c8508b1f07b60a6c1a68a7f05b101e60018eb7005600b41f38de080e707146f040279dfa009c66b80031d6e001c774802100e6428c95b8ed30922356c9728eef016a01e476284890bb602dc77a85fd0c561f343e990470e262c946d68065013a0264734824900720a2c0708e9324d62aec6f082a11cf902660018eb701323be205bc0031d6e009c66b802100e6428c0038ee91da64b9477780b500f23b1425e8697107e04d443640b5800e3ba476986931d2501e674980071dd2000c75b802719ae176c5658edf00f2180402587cd0fa6444c3898b5d26d2140491e40739d261f3c38780031d6e009c66b8021000e3ba42ed925912fa3bd46d684bd00f23b12013c0031d6e001c77485db00e63b1474980270f9e01e661b8ed2804f000c75b8079004e39f402e92491bc2001c77485db21863be405a8ea503ce0ff444b89ad1cd102d602e80071dd22e1487c8e69006617d4aee905a8133428c8618be503ea122413991c480f33b7c03580071dd201cc50a93010f6901ce0138e7d175e01cc28f805d21422c7c03c8e690066368c373968f01fe08d4b23824280f301cc0138e7d00ba49246f08b1f21422ebc28f8e9300f2356c017968f1d4a4c3499c407980063adc3c78ed280e73b7c03580271cfa2ebc9b1805d00063adc8508b1f012602440cd96470a5e13c427c80171bc20a94a87406b80063adc01880b6808b0b9ca1f40279d26009c7628ed30053001c77480031d6e176c3c44027849e39a474980071dd2180c0018eb7008a36b425e8ef5004e1a24014404580063adc0038ee9185e3b4a014cd5b18663b4a013c0071dd2000c75b960102563b4c7498c2f1b59001e0038e7d016a009c66b8495004e335c0228edf2622388c2378029000e39f4752834f1c61011602287db1bc1011600184f91d6d00a60018eb700523b7c2248ed28053001c73e80b500063adc2f5932f18d23b12013c0031d6e31740018eb7004e02dc0148ea5000e39f49a180b4804f001c73e80b5008a388c0148ea5000e39f402480031d6e00849a18de103723a4c03c870d208e304c77c8ef5261e4bb46ad80271ddd011676f80071cfa46ac762804500d639a42f58e9318263bd430892ed0c6e3bbc2ef8ed2808b3b7c8d58ec5000e446c73e4029800e39f402480031d6e008402280290eb61c4c3cd8c4700f23b7c0df8e23235601ca03ac0031d6e100c27c848f09223784777830f1ab500a60038e7d00063adc01080751b5a00a4711824d1d2500a60038e7d0092000c75b802100ea01bc0148ec5107e01dc386871d1da636b40358e69235601a476f8099016f13e46f04099800e39f401e8141002e0264749829d0f2501d60148ec5000e39f425e8ef518263a4a014c06b1cd2001c73e804900063adc01087a517ba4784711829b063a01d43ce8715005201e403b8de1036e044401e8141016e0cecad440b780de20fa03ac00704a101ce8118ec480d7001c03940458006317475b402988765932003c0b70052335c0018eb7000e37840158b851da6113405c80751d4a2ad47348e93008a018c3af9579182a3bd40358039192e04dc762880708c607ca022ced3005202e403a8ea519ae001c6f080031d6e113455a8e690bd602dc5c28dad026a011441c880703e607a42318c1f1d8a441401c867f0f32356a05cced319ae049474940758052335c8718e23008e000c75b844d016e001c6f0802b0c2e01d438790a31df246c405c8d5b261e39a427584f91dde3b7c97684631dea325c76240b980063adc46094a71cd102de0148cd7000e37840e281b91d4a438c7114029970a2fdc7348029016e3a4c6d68d5b1da6045c0018eb70922026c2f18279151502de0148d5b170a2fdc73486170ebe3a4c77a8ed304f2000c75b81230d1600147628467016d00a6017802900063adc02e80071bc213e476f846f2d1e024c003861703da11bc05bd1b11df100a60018eb700ba001c6f080b703ba00a205bc02f00063adc049846f005313e476f40078c2e2e145c380070a0200a466b866700ba) (q (ReplayFast.packedGroup 6 0x1bc411185ff2b1d088e2118223091917fe2d586f1034a1c242ff422381ca069429b822314e209bea2885af0f8640fc1378af7105117fe5588eb910ea10044374223a58a088c246c5ab0de2092e2a48ee0844716ac378958f01ca14dc0d2824b044603042ad84330b561bc41e285010bfe085c24685730ae253ca111c1a502f62a9411145ff93ce49ac7638e2500b2018c66c8e7f0c1e4274615879d1d4e1c5418385ff1cd50bc6408885b02b60bc2125c24b157719a42d585f58de23bea178c81105e2216a125c3c5042606942ad853701ca092c2b985710bea123435e853502f6088e111882e8beb05942fa465d85c20d4a246c86510220d9c24646558cba19542ea476790ca20443b3885e88ef2f1c9748476956b23241d08a5095630f145bd84be85ff0e6417f4aa581822a92557c4d514c92ab68458a269557056c1784aa581a251ca550c57501492a5e927853495170e9cabe418f8332063a0d2c1a515162a562cd879f8a921e7c2d74a8b8e12294426a8a878b5629fe3788ed494eb0f142b984f10496085c0688174834b1c2453a81a512ae22344b0855509aa1e7c2d941a5834a29d453f946d0e1216ac1b98a8706ce546a543c8c9117622dc26a854906ae0e9c6064a7f94ea1c2452884d528da29fc45f8a3b06be0bbc1b98e9a94ff06945134a758e1229c44ab896109aa45d43cfd12d0f8512662a484988b5b10b4298418f831e005a24cc4d30c8e1b843fe87ff10021eb43cf877d0b5a15ac2b48499284e508a3acd1930332462a0d2c5c7292652c419d81a528e6457c3ac4a71907a040ea31838f28ca065408194c7094e50fa536c3d52ab129661eb9124947b004c0058174945300c4a464a159b0a3da408a8dc0919715242a888ca93db538ca1049e986c6515c9f5873906fe51324eac36720be53124e5c013086126b62a4908091430dec1b388a0931f1df456446ab8d56052427a497d8a9215847be497385be0d649f5410187be099c1e2883d00ea149c080866f296e410203ac18b02c201d2460cab920761f042cd8ae29167173494e489780b606d243bc03503e521b69d99532907f0b7c9f5476587961d9241ec3c51a7920e606085731686531a128c65b04a20a4406a8bc70e5d20362d8909921e120162cd87508fe7511c3e18ac88e3716a4acb859304ee4abc38d89c88fdf4a5c3f4c8010efa45d23f1c3b90b361c5a073c0e707a61524a47470b8b361c2c55c47df82d207b23edc6470c9227b21fbc16701a2590a06cc0d907ed028e33c869f01461a823ecc40528411f5636e90d48f9f0f344b247c9879a4a0a272c59109c91eee5d88c008e3f1c7c20947b5878a068a3d9c679166a08e423186a08f4b03543dc479987ae0ef413391d125310fde5f494032169028e32281550bca0ef41fb826722de4f8c3298617220e175436e833680e701cc051479780fa493a3bcc1590ef11e4e1ff84fe8f1f2ef406e86cb25811e261e181a28ed7433c85a47658792281a3aec3cb14391d6e08092c68eb3121ca5a4757aa56000a3aac6691db91d461db87168e9f52548c747378e6e296408a81232ba51d2e83f87c28e5b119426247218aa24eec94b41a38b2232ec10b803707ba068c04e924c861f505c187471f801e13d238ec7812b750e961b383a48e37030c337471986ce2f3238bc6e521322b22106c739207e0ee45c6820d18ea04ec01187168e271bac5464345a34e0d12388c5f308191bfe32292808dcf0da4a8c46b98afe410235ac2cb154519b604f80168cc7164c0fe84810b4a2d24255858d01e603e427880168bbf0f642d385df18a1193e21691fc874b19241d2422d9eca03342c9959702c208b2303c09d03d64cec01780168c0705a4981942f234e066403f81ea84ef040c13b45f582da0cea2efc9e721cd171e278819f02ca4ae22e2c18d032e469a16bc57f131d08b610c83850afe08b44e4819105ae19ba2bfc0f50b8d15f61ec935a8a4f0f7c080822c8a072db484542d78afa0b5a27bd2e12ab113ae01d904a89cb0f141f780c1042e034456b44c98d8e000a17dc40f081a002c17d408f806a017c04744a782c2531a24ac557280d0d6e1ad873281731b1c05c448b884647f48c5939309de13c434c95a118be102419d446d8ae62a7a20dc6eb2ab10ff62d185910b7d0f9e2c885ba87430d9c835439f85aa191c5514383811604ba1a3c64716510d0e1dd915086430a14180431f8572572a187c267070e0b9c14886b920dd0bc62a5908b283620042b4877d27150b6e1ae835f06b222ca16cc06522010b5e8d38f1f014902d66c48c4280e701cc05a42af82c2469a152c03508da4b22150c0372ad205c20d1c5a30346439a144c3a92c2d09de2d484810b260cec13b8395071a439c821821684ef07f4832858c84eb0efc5504253a7462e42128c65b211d093e3749300849b14242828e4084970f1410c42398b4249ba110c0570eba408a10fce411c8a141472142158256522a107c289048907d6341868d1efd06261098215070a15c4873415388ca4a3a09fc1bd038e32da08dc5ab270103b62c893e481731afc00140b787862bb205acfb51a99026606685930b5203f44e44079819a481a039c0a31f6a2f9a035c4df2c79011e9ef908a8053157487f402786c636ba012d0a11019002611f91d4800f013404d80088007000c75b80071dd2) (ReplayFast.packedGroup 6 0xef41d181470b0a108c18749fb917a423c06a826707ae0804a4e8b02828f0e8c7148146917b196c376433585ca42b408385ab172e0cd43768679145204148b7430f8b4a0c3c08590bb0a6a1ab483e88bd27c50cd608382e5172e16ac03e833513f52e5e0aa89150f3319148864335a532099c1de83350f320cc419b9471097a4f8a4fdc2e5020e4a641eb83bd0b5627ec5fd8ba506e927ee08382e500fa42b494c83d704ce0ef42d5886716d6306c7149215172e27ea60dc3bd00fa0f5c13383a3028f159c0a34a29884616941eb8267077a19e48b5948522de4f8c55d858302160e8c17490bb117a1ab454b430f8b4a45bc61d867b2b32482c29a42e985d2096418748bda176533429a41478b4a22f42c286ad028e1b14215852c93f716ac433856713f52606180828e90fb4a5c43e494d8bca5522493c571239d1b0623c84730bd24462172c981020e0ef45148c1b15061b0402c8c41042a5244ad282930d2e196c44e82e509aa535447646c1820e2a0c5148981077a16ac5d287c7186645e403086c11886249a360c4230b4a196ca5086710d3219d423a84791b2a25342ad84ef0d820dd260dc5a5287251b46184a299302108c2d281071692308c94f8c511f6618d460d92df1812544441d85350a6e28a481b95011da2313e26a8c4791922584b138a40988713544dd4c418b4a0ef45d387590d2e522261cd37723dd30dea2388f29303260426d89b4930316ac083897b13021bb45d283bd124e30ce1ec8ba728da0dd41fa4c31963e1d7c03191928c77173431d46898d123b3a4bdc107077a25ec31a4c2d938a0b344c4497b812a16947d9802f0122004402d805f0d764a3c9c992ef2ac1249ea8185b10f8640fc845897b0e16249a4c0d45d174e0252496c9810e1624b2265c61d099530ae27786c49847108c94740458342011208ccdab1d22046466a4c1fa2f20a3a557c4df155d0b967438e7305ca3b3a60dc5a51692130c2439560835746a406d81aa833f1694873819f06750b96219842305c9305eaa88294835755a40d54c15806a459a4fdc9fb1d5613e46ea41c984ce0ef49f7908e836706cc6548cc503923332606c5c91cb5301e2c38584969712f45a54bfb84ce52fc048803327a92fde7b78be7200a1a248074be78d0a1a3c8034be5840242fa5ebd3b505250976446870b115d096e855943904ba096c93893969797147c9474bb19bee34440dc8e488b5b45e403085ac9707568cb0c81748cab0a542f8828e84d7146c33e865504d522f62c285a5233e22f403e83a28b0b1614abf83a295771624a42807c929b0ef41fa839125d20a4245ed57f0a5614bc21690ba9077156c54f41a588b6113c67a4107820e2194b148107034a20ec76a84db28aa152477085af0f861ce4526855b176120ee0d2894d117a196c0838abb10762b864898a71a9aa22fa4a6d629020e29c476a48bd95c222f4b148107034a42b4a2a85491dc216bc3e1873917ca137c4a6855b179522f645e8ae1820e219245ed629020e06942a48ee115c22e0c26f894d1222156ca6a88bc970716cc3e0903b17062ae43f7890095c3041c5f38549034a2aec5708bd709be295a5f3d629020e293c76a4be58fde244a5ebc5b30f861ce45d84bcb92222e4445e4bb192262e4445f4b838fde2362538c4d514a1292e9c5909b1721253626f84db149521be238803508f11d9e1e0905c891b19e4a1b426f95c61ee2083c94d091a14dc0838abb0ece196c137886f10774c0c1e0946328ca0e4482e833a8ecf1234b14826f020e156c41d8ed484df123429b81070ece29c4a3680e504dd25362468537020e2534a36886e929b25342468537020e2aec3b3886f15c34c0c1e0946328ca0e4419d823f2b012ac65a480e528b125362468ab1034a041c24685371e462534a3694510b5e1f0c39c8811298a2082504cc5f085649ba4a6c377110a3a9a39ec61f0c2611e225fc40d0be612fa24bc5551191041e2d58bb1092e041c32d86f12a89041e5d88abb078228240838b82892f16ac504937b17622e0c39b83ab15761bd45c49059178e452c1f582d52c762532083c74b0e6e0eac4b084d515c202bc2d885b30e7a15ac0838496978f0f244a74bb194122e0c39b83ab17622d744924bbd8ad22b225d8cb830f021ce4af587830efa16ac8ba812327012e362d5932a9413282485b8b83229651b41d595c907d60b244c44a09a15a2e0c1d5946d2b922e343e5878507d60fa416a82c906ba28225c6d46d2b922e0c1d5914b0a920fa4aaf835d14912e1e16a82c9143d2e162158636970706944794b7b8b56159c7644b6d87964c525aec2c924712d3ea6188b696874d7c14945f58cd217d2594d46d06e60b6c75347598ab61d62592c94b1556223225ac4b526b92bee4338ed495cf2b9c57d84391e292bee75f845319912b9e7548eaf088e331a558c55b15612b8e10094fe95a700d401f81ea95970e141474ab190ce3c8c76a48eb91d628aa510c47908e617a420a426b84d60a5242ec36710b927ee4338ec886cb0f1410b42db85b60d923acc4230eb122c6500835913f50b6e16d88b0917306a40d0801691630d9c1b188b086cb0b6c45c83651441293e26f84d5149d088e1af8994834b15240d2822314e251944374aa58ae64c2a538c767034e1524437d4510b5e1f0c3ced03f0bff2bdc43242238b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c81f8be32116245c5f3890b264a32546e780a10cea44fa0a3c79b0e1608440a38107113e273432385d88e17069c0a382110e161f9c3858107109a0efc24c89f8909b213443f953d0aaa228a43fc55510fd21362d987c30e7240fca5988fd0fd3191c370470b820e21cc385879b8fd243c2385c10710121766b1587c3207e1b8220cd0f1109908461088147020e31748338b7a8423152476481a70b4a19fc0a381070a0216ac29b821107b21c2c1df94d92122159c8e190e70aea10cc2908ed5290a3aec00186990d2e182c20c8ecb1d9a1e6c2ec8e568e1716cc3e18739020e25ec3f3933c842308443854b83a1e2213a108c1a7077e16940a381070b56159c8e18ed504224244961916b2c861a5c5c1807308d60282385c5370b661f0c39c8147020e316c38589c692bb02c44ae4c5b828e25ee083897a986743c44a04c2ba1e224fa5bdd0f1139d051e2a481a716f6051c2d987c3207e316c6308c2b05ae22344a790f106be250474d8ed101960c2cb214c2b877e30cc6154c61834e2dec0a385b30f862c4481f929711bd316e2d987c3207e51b481b8c2a828f316c0a38c5d8aaa22ba62dc1470b3608742d887c3207e22bc27f8a93a1162a4a0a3c59b0b621f0481d83d315d20894072817b028e314629b9510828f166c2d887c120760f4c112817b15d2039476481351d0e1194040829d028e39ca627c6591ea12deeafc8b7a9857422c4a54be7921a589c4414ab58f86511c48348c5899a134c2aa88c4952740dc4ff49c79282301446f497b9042213c2a48c9092b32d5c549882089ff282cb138946843730ac4b041a7834e086c27f8ab48be3257c26c8958868b003c1a244a782ce129a127c1db049d083e2f8820e834f12240d34853938e04444bd451b8a36214a186c69117cd0bfe18682fe81471bac05147df86de1f7a110c60f044117762ee823c86870f541a14bc7879a2f1a620c591005130c608389be96fb1184967408f88c2023a10ac0590429260694c826707ae584c1de898085030ea41404b2d87562df236bc35f0dad2bbe0db8b2c8f1b0f04a98471d88b21e320d3c1a70e3a2bbc10d4c2b8b362932577c3a1150f0f2c1e68946834f1c7454384d50436069c0838b2915dd069e07e81a72b920e82594c3cb10ad1c7610d871d152a223238eca8709aa086c2d586f1102203f459481a7110622ec5f1871c983f15541b383cd075a2f32570c3a90e3129361d687198aaa1c6227fc3cb142d086e5288a8704361334526421b95c22a1c60f8a5109aa51542a485af0f861eac81f89571422219455683d321e20f0ca4789e50dc20394065848f184613fc10d4c1f95c216ac3788b29020e274260dd4d511b12f7e5bc83b917be1f0a27fc14f09fd30661d590350376521a5c2c3cb1709276687889d895df213c14b8aee8ad72034878864d0ad64ee24e8c9d110c92fee16188fe972f30144f24b8585862bba5a7cc0f169d2d661e582c329f92ca616b8b288ff30ea43fc4afb81e649aa557c133026e03e40494aa1a81a04ca16bc5a70b8e0b5c06280bb0afe51cc11742d78b4e171c53682d728e615fc4fd4a6d878605b41094a29a41a21ba507c64713f1271e5148a0f05a6271a514c2cd058a278a0fdc1fb142127ee8208391154227224e8ca1113ca1f9c528497b85aa306416789cc925b047c6624853a30a214a492c3b313a122f61eb82670c9e47f45a594bc84af099c12b433584ce0cd461e479982aa1e64b09483bac4e217a198c0330661132e5dc901a866300c4a5194b8856b14ac0cd93f0848f096c2d28b1f24e60cf429a4107820e21020a3c2b50996097a083c107028e4fa40a38107077a20ecaad824700b2504c19894891e065532123c247169225ea41dc1472add1ede68d8e4d037237fa31fc68f20210c3eaee8b58848f041c0a380970c7e091c77b8e95077a0fe41ea83d9078e16949cf8e7f053e55c4072830f0eb2573a31fc1471d2a041c1de83f907aa0f641e38097048e3bdc9cf8e7f053e55c4072941319b20494187cae912490ba6350869f098a17942118b8484bb30ac2984251831e20ea123c251028e041c1de825d174e58641748059227a45e419886551e06091a174c10704a209745d39619097a0ba42ad830f08f257649a442e9820e051c128825d174e0ef4174861125da18dc4a685eb052253241c890a885d3041c0a3825104ba2e9cb0c84bd05d21a8c9528ae723d624b22cac63f0c221eda12ec251028e041c1de825d00b2023472996188b0b17b418c425d828e041c5368097020e051c12884b9172e161425e85a5077a16ac45e867507f20e441ec95a90b2a4bb4317829129764d049a48537189e332c12e8e17037237522cac4750d461964a0b84150dba13bcb0c858d2b1a165245ec251097a051c8c1918508ea105401d8aaf2ae916160a392211da90cc687b8c1e861f156c36042e9828e2bea172c3d50fa90946ab98147820e0ef41728267028e50b418782511505095e12b82e913060e8a187c2e5061e041c92a8146861f041c1728b97028e16ac198830e866b091c34b829086630ef494c942d04ce0f5c2c285a50dda19e49f190a1222a14d40ef852a861f45bc61d861d275618d20a3c10705ca0f5c13383bd0b564a648568335117a423c8a680d513f60e8c0a382e70f720cc20a3c3d7117a453413389fb1c52) (ReplayFast.packedGroup 6 0x4f049fa8c3481f7561c1ef80fa988f01fc00b4c3785c2547a60cc0f900d90bd60af82f485131e141b1828882c7058c0b58016980b0b2c4c2426984d2502a5f5c4ed0a7613f25f3cc3527ea4f0a5f1c42322d62e8a5efc3cb004d2f3e2ab8470976b0b642634b9fa33a56dc62f4b9b8d3e1a843de916a972f184c364863696f70e24136917296eb0f0c62c8165234e08621d7c3cb06ae0b7c1d787f8967f0b8418c4aff81fa04ca57dc55726912b863458ee495b73efc7fd84511a252ab66e884f91d112a7e23d861508e52a4e3348eec850f0a1ca514585914a53c4441439797ae0e5c2c24a91a57e0fba53fc6bf152129e606b9527035929b60ac815b1211285e01b95b8939b03f457c87e1098a3c3c62c806924d5214e3fb94050ff9210e42988428e33166438c49c78b3229324d6c369060525ee0cf89498b5626b247ec2cf12f1231e4ee8b591415207e40f85ae918b0e5c1c4831490ff511c473484d909a16ac378819f137e15042d59080909b067c4df819f109a40dc36388678006215635f899e909b140c4c9482d937e02e442f481f986e1f0a3f4c7c3207e1fa2407c0b9129d1c2e33a86a081f703eca848af089ff1afc4a7427181f209c2254d1e72c29125e8f385ae86b70f4c57f419f8226067c464421b879a25820cfc35b028e044c5288961079a086a0a3c1131192051c8568147033e12a408989610226051c2aa859b188e24645cd86e7145d067e24b8147033e300c27f44978e16041c08989f1092e20361db8c570b651c2e0a38c03033f044c0cf44ffa8ee47aa1add0ad028d044e0a390ad022508d647f89dd07920d6a089c235022622321afc5ab2acd09c60408134846b09c411a859b022622fc4688347973e1f0c81f911e84e308d408981470b3623445cf87c3207e16ac1388347110508d608984ff046a041c45f8811114a0b3c1d48ada846b13fc2cd8113028e22fc1af83cd0f821f0c3e583ad207640fc3c294872c76089c87883551176039411a88a489ff13fc08981070b36204445284d5101913fe0a381130b360d7c3e1903f21e222941de81a720fe220a20cc64d127d044e08986db08321f0c81f8113020e30ca20cc113020e106427f84d50e151e6e1ed91508e17166c432884f079a2b8227fc5ab14fe106608984190f8240ec2cd90f30226041c38587c3207e40dc27f470b901a2772059c8130166209236dcac928a213548ba44198f8640fc08384d517050cae07f92aa82271064089832b09a645d2195c14712d245d4266832a8c5f2f940ba44198f8640fc0898419028e30cc1e280cb20de191437042ff81e203dc00b41138b364e2c31782ff02261f0c81f859b0f8240ec879911f1491044e17f859b0f8240ec879811314750bfe17f859b183d0bfe20c8113028e2de43e1903f05fd095e1cc825685ff0f6c0fe8aad21e227941338b3f05fe2ed220cc6db0c5e106436d81130e162de236dc1130c5e1b6c3cd85ab0dea1f9e1bb96031d4d1e6e2cd8b790f8240ec879899e8db7051c08985ab26f618bc37a8b8920b21b6a317c62f028d1c2e3e087c30f9640ec39c87850f3640cc60c88ff06ce1c2a3cdcb97122518be07f8679026a04cc317945316311c2e602947b12251b6e1bc88911d4d12a61eb84a884e30f5c37690a88227044c0a383d704e212a654190a88227051c1eb8271224a03fc33c87e1264a04d415e811325bd069e13384a9034d18be07f932489ff43c438544a981962602246c0ff091910664b489c709a64e8a195c32b12b50d7e2d795f9065703fc33c93248653479c5bc4271828e16ac13886ed27d24f241dd85cb1de2191c32684a92a6e23f2138c14704e20f5c07f867928de0aa60998135005e0382138c3d704ce512a0bfc17f06be29e20d3c3bf01962ed49f69642828f051c50b8147034e2322108c4df20ce2a120d3c1a70422051c2d2810710ea27c424b82c504ca0edca3a896129b20394a3687170dca29042b687f7079e0d7c3ba876305524b5a108c1a71622051c0cfc49712c2166c62385af0f8640fc8459037145d051e0d3814709a6135410882730656067c433880f10e621542e584190b4a108ca7883b704ca1fdc400881f20761df41df87e7105a0f64a6c909121ce51b45ba854b22d629249ca8ed9079e39e429087750652000a0cfc32b028e135442b832b042209cc0a384d5034e16ac2d28b8323d653c43fb88010846208481d877d077e1f9c41783d929b20bc4848946d033e09c42b9916b14da432c83e8c5f005e14ac31794de8657069c27f81a70422051c2668b1104ca0edc87887f70ffa200481d87350f5a1c1c3be879b08461f9c2a4888d0b5e15b4426894f29c20d7c2b492d70db613ec195862707fe2fac0e8484da06e2c923f3c59b07a6089c11285af01ca05ec628479b92b62de44634211828e13541088107109d084610881a709ff2c444a388af18ba2de427f87c3207e2a4a108c211028e069c58884d30f3627e458884d3179e032cb218573026604dc07280f301f200c493590430fce57444458aab12911f9e29b8a9f11891e6e26988d112d22f7c4904211828e069c10888a50aaa2c444a0962716f227743e19037207e1c2e84589d684232c4410880cb2c8604cc09b854901ca0164ae88afb164908462a482112be51766a6a88de842313342cd83d32c3e523c2d7817b01ca)) (q (ReplayFast.packedGroup 6 0x16641a343a5874a2a544a34585952a221a1d2c8a712862de43e1903f074a033ca6a89010dc2164c37f43a582620e942cd83cd149a22b4b0d889e874b221c4a283a5126d04c64a1859b0261152e2a581070b561bc44a4454b8b561bc4ae58e94826356fc38b40a990864caa011c0a9004604c45088ba7299e09aa24cc0f5156a16cc26f8ac114350846482821111e904f642688a6826302a424c89ff1a2222bc09e89bf02622ad45604275920e215c39489ce8263463c098826a827b0eec13a813c8a67202c4408729113d1266054802314210f3e35782ec815302a44c94383815e02b44e9437d8aaa0842054c0a900464db44d543458d7e217a08dc9d9147102a601180a902362c4445f884d016e244a08dc0a90046046c45f811b122621944268549068a041c0fd85c6868b0d1452b946b2bb61d444f2434590ca137cb1582110f8627943d591bb18620aae0a790608237046c1dd88831022152415589bf028f09d40a342ab85562324159c4d506f90aae3848593114a3164a75814f286504c61ec83692932518208dc11b0262213415581070e1226fc56087c50e0e1b5c81b890c855721341dd85ab055615a42cc89bf04ea152441088ff058a2e941db806f0dca1ff43ff88010f5a1c9c3be84fb15be0ffc48b8b492942039434b9539024d0aae1ec874f04c71d4447f413182362134098870911e504c642683bb07b207fc131854904ea208447f8751058a0edc09885690dca136c3fb87fd122e1d8c3d68b49294213ec07282b30cd619d41ff91911f5619441e79421121a15dc1a142758b264b7c2ef8218826331b4406813084c721342d589bf0b3215042b08c7d0ea204c613a88fe823716ac376958d11e502a6054802329aa2c4445f40a9815212a44df40a9820e02a4a6a88a4815353548e388108047008c05489fe81330d745c940238152046c01182630261008e054811b0046026415540238152008c155c84d116d064607e85a916262be41c2818b0322469c1a289fb298d04c657c818b032204c48d3890a84c703f457c818b03222a8409880a72bd61ce43c08b5912d904c6589839115f22c6ca058c7081330264485402380460eac05488b714662b0484d8b4e8047169c1d580a90236044410e80fd0d762d24908866b0046275c06780eb0eae461409884ac81d7033c32d8aeb178102a608d80a904c6344407595b504d5098e156826284d71b1c0018a0b0d7e2872131c0b7027b241ca6a88ae81eb152c29c88aa8153046c05480eb01ea56d409e423586ba267a09ec6c7000626fc35f961510fe1f0a075c3dd05c20dac58440a9815203ac1e0813d109a08d446488830932234211ac205070504f6054826b01d70f8c2d586f112f602dc1d680eb027a23fa054c3e30b561bc40548235109a227211ac0cf0cb6529425686a30c22486c58d40a987c616ac37880a9033e213411a88830ac2152407e95b1139a04d46e3897d04c60a747a64235840a161446440a9816e0eb411a80a917f60eb411a80a907960fac3c1877d11062b0448e40a9879602a416189f50e32229211ac23517f60f8c2d586f10b5603f46524235875a02a4161823481530f2c08880fd01520aaa1c1c3cb109a067c46488cf11062344269859907560b2c876426b819e0f0407e85a924221aec30d826b019e196c2568c4f026314cc09842adab6a03f42d48af90316064415640f5a0a650bc06280bb01e90ab635d927d24220e0c95d413d8796586c49040eb8b5203f41e58111043a1204263866b00460aac16589f880470f2c161826516b22ea43bf87810ec604f439c91912bd6026c01180ea85572ea40ac88a481530f2c10e82c304ca2cac5ac8ba90efe1e043b187392bd6008c054813d01d619aca69884d119103ae15580eb055904f60fb813d0ee9046e08d879d10ad344e8dc95949a232134457411b8f3a046c5c58c308237273c167811a97271afc5c94d0385864c5267cca2f0c9a275a67bc53f137d336e37a8948996f00bc8c6479d996e0eb43ce8c3119af166438b479d87c60a5c1d683e307960fac3ce8780996f0b2408dc3e30235171e0cf92d30b8e16ac378819f0b560cec652cb490ace57e47be4235a8da08d44524c6587565552469c0cf0cb6234c5e04183810a07840c142f7a116057c17b48b3916613d20c6c18d2ab904be632812e9197164c4654c85834a321264bc38702993256007800b0369069664a81a515b53256224845508ae33e2648ced919a2071c6ed4c8b9bae37240e08ca89913344cb0784431a05321667b8d10990700fc2084c8180d206b263cc0870102005a63bc141229d04fe6f3813f1b9607046554c7594062be2602c269002d27060638e2c8ff71fec1a449a7934e30144e04771836e1dc2075c04f01d531ce0f681e90116157a60cc1f1061607aa12dc197031a5032117d303045e01fca06422f817a4c0c0c7825b1832503207ac66f0ae615c4873822f071e03d42bf91f5029931c6042866e98d3548c0f44c5b8cf24e42579c0f128dd291e571927c930b0b0c4c248cb8cc63dea3b8c54511951d5e07e85a92422146c35d415d986a1dc45f7413b8d8e1d5c5234007827605740034663819a12043318af298af316c0428c5681f7099c07d4c6581f2005a630c0ff1849316e5898af90722062c0c896950cdd315e57c80fd03160644a06812c98a3) (q (ReplayFast.packedGroup 6 0x3d60508b8b117e02840c2802301ea0f2c4e340f586b6213407a859914961c2446c40f592720edc66b40a98b56336a050c9bf00db01b405484890226008c29180f504323c0c9ba80a10912044c1b7851b0b3608bc123c7f311fd08be2cd94f104c50866011818501ea086408388c1109e041c460859b29e2126210cc107030a008c07a88c1109e061401180f511821224089942f014e041c0b483d303f20dbc1dd826517060edc326822e81eb1224089836f048e3c0c9ba821901434c0c050808500fe03d210cc4890226146c10c4247820e1b6c3e1903f186502a6036834306de061412385230b0a146c054907307220e3c1b78f0326060f4c1dd84fb0b8a0394a4785372b3649f4050940b02c6548a2e2c135026601fc93e45858686091c2c281070b361d444f845859e5a1f8c083859b04c5148e036834306de16aca4f451ba60605a4a1780bb018a469c0c7807f03d112663a888168687091c291819f00da0d0c84a818507a615240cf859b291e16bc07287c3169240fc24c887d0b36292c1314343830a15240cf85a5212a0444ae880e5251a2d2435d91850856146c33e8641068623440268882868716acb13807d0ace1bb43189021200631ec80e83430d1a2922291c06d033e041c0c283d30b361694240828301ce1524aff948f0b5e05ec07287c316921aec39c807d102216145c893351042164c2914585907620422b4c085188d152e4f381f08a671c8c38b42c7858e2372141d50d0af1091e0118934846f514438b422f8fee1ffc3ba876105ba08dc141406d80da26fa10cc94129e2237a07ac22f180903a62cd881e80db03d454a806c815315242cd85af0f86511c48c406d8152061407a806d0b3608642a480e9122508663f9890e80db067c10c88c100da2d04618406d82d20f4c2cd93030566414c301942f0ae614dc8d3948f00fe066407281e9048e01b2159c751108d08662cd85490e2e51d41db88611682277a07ac023030a02a415980f512c2152407488de81eb067c98180f520a650bc8d380f9085a4a3a07ac3cb020e575498a40e9a52e1ff43d683b90fde1c5c5ed93d08153086454a8a53043202a40c280230a6603a42a5930301ea15241e9859b21d216bc16187c3288e23fa2a5c5ab0de215242d58ab1158914ce0c282190b3614cc7968ac90f8640fc94b89128a670f4c2d586f10a92523c0728b49158913ee1c8838527ba30c210cc0a9030a008c10c44db819e4d94075449981d630c21d0c5b3105e136c4ad42199262086498183a101eb30c4075855b01e90e8624c83cb1a06250210cc0e909320f2c1d040e99e5a152410c80e900f21b7455d865718bd086624085a50b260f0c0fe85ab26f608642c68ad50de213bc33a8ee118be19443ec85668933126446c83b928aa1c5a24ccf2d1112306ca2a8717076e576c49c43a191be297c44642c7950a2352074c3c3119502deaee933e809b0f4c02640a9830a0b1c01180a9016e2a542cd80e90fe62442074c54901d1083607984c281eb108c0458b4908e603e407980f481d306141e9811112260136aff948f01d201342cd85af0f8640fc83d820c858f008c4b28023030a02a405b82c712d216ac37b82cb1d290b1e46c82c70a9225541dc87170dca1fbc2b487fd09b21eb44a884fb0ab6022c1ff9348858f2364a6a88888567008c4ab40b785660b1c05b8b41109a22621bec5a528790ace15985ab06fa1bdc24c83a11e5a172c77887db13e62e1453043a187a6166c1d08a4d11990e862a483d30b360b2c1d044998b361d444f043a18b5e43ac3e583a90f0a22821bec59b07420df49818169285e180c06280bb234e14dc0c7807f0b5e07a43e583550f0a588a1d0c59b06fa180c29b85af0f8640fcade42b3971a0acc5a0895705960f2c1d0888a858f2d04163437d8786067c7bd85930cc601e48448aba858f02dc0cf42b385660b2c161893e856725541638938815316ac4df81070151061603589fe81370f442cd85af2bfe523c3e181850e72083404d8bf882630b841e18169285e17146344007879a166c3e087c320761ce400340f5880e005a003d033044e40d400395ea80d701ac0988023128e03d42cd82b316820df2159c59b26ea41cc135838f05660df63f9890685670dbc1dd81692c8631a405d80c5031d03d6098854b004603d44a341318046251c2cd879f0a92008c03589470b3616bc3e1903f0bbe05a40988b41237630c442882b3141909d61d48bcc80d701ac4ff413d8c8a01e2035c023027a01ac4574211830e1d0a035c555109a01ac84a8907128e166c24b406b9a22251c2cd821100d6152c62e85328423251c035854b0aaa166c13a406b80d6251caed80f58b361d444e7406b9a2201ac1088107186203d42cc837d101622b444084df28490df61be806b156a2de21bec06b0422041c4438499104d08461be859b0b0a15545bc87c3288e084440c406b80d6041c61891bb01ea16640a785af0f861eac830406b86fa166c42b89cf00d6287a2c2c80b115a01ac44f437d910e209c4a2837d126d152e083903704d504f6011854b1a2204f42c28a950b8e535446b45c787863dec0a78c5d15ee0eb41d2c7fd0e2e1eb4a0e413d874a250c453813d0aaa2de43e187ab207e171c2efd2971201171e1e18f7b029e04c432d879326090e961d2819f027a213445588ad1152) (ReplayFast.packedGroup 6 0x42b40118193074e0f8c0a988212a160fac4c7878283270f2c4834153a15a008c0a9820b07621ce43c087c3055a0b7cb0a802306b21d741a183e9209a064c1aa85970b5e14dc2a3835686b351b40118a8b118d0d5e0f8808b135d0d0e5458a0716b2276a0a9cb11215a56d4ad8815312390b7e58882df05f356d452942df80d629444f28be7144d0b1e35f890c82a7054c57c817b11fe2434489890706ae1fe4a00877e856751b44df42ab86b2561213ac35914fd091e16f835902b908de052866282a742b401141318fda53aa08dc0a50b8a03dc074d27d282a005a035c2ef01d2008c11080a10b3208dc035811b1e5a15242d787c3207e30cc299411b8ea22352035c2ef01d2028429f824702a60bbc074806b07a608dc0508599044216bcaff87c30f96061c81f878504ea05a47b2813115ee046a13ac27516b256f213acaf711ed091e17780e90142140467b82ef01d201ac05081530b3251d45c582b282a70bbc07480a10a7e054c177822101d201ac1e980a10b3214042d585af2bfe1f0c0bd87ab0556091a0a9c2ef01d202840a9850119ed054e177822106de03a403583d3046e02842cc85010b56523ca3a95ff01ca12640bd816920a61f7c13a81530abd091e1b78c72846f0bbc07484a9014105e61cc830281d308dc11080e920a615c42ba941f044208dc074813102d23d9416383e3048e42b42d586f70b963bc417c83430a9224f4b0181788687180c28d855b06aa18e41bd8eeb0d1e24ca17cc22102d23d943c08783207e1df417c86030a6e156c2d985f109a630aa17cc549167a24f2163c247058d09d60f981e90a6e5882123c221046e03a4123908720a5092e50789f0848f1524123413186d604c2123c24705f2092c2cd85af0f8640fc5428a5684970ea48cb82d11389091e2cd82f90f3e279211bd0ad046e250411b8246800f166c00385ae846f42b440288df100a1524856824b046e09d4a78912d0f8616bc4b0859706131204a0f4275844250b440290ad04e908de1da8309215a08da125d0ad06121524402882f29e2092ca3c896912c2177c4ad84d90fdd092e2d79099049509d6a2a827486130444074c54905f20c242cd85af0f8640fc07495bc848f166c123430981d20b1e8568221058e50b4a2a42c7844242b4a1682758ea224e2125d297058d03a62a48a95044209d40b483c307c603a485695df06120dec3c1877d0b5e16644df822126060dec3c1877d04964b4c3dc8b4907410c261aa960305c2548a13ac549075a09d4180859b232e16bc3e18739207e20546898830860342b441742758602166c1e6873704ea43a2180d0ad11be471c4a04275859e2382117c95d11b624ea074c549045e166c11080e906de0d542d787c30f9640fc3c296232b7908be11080e906de0d5485695df045e50bc79680a7049624e4414895309aa15aa125c37b0f061df436d8960845f0884074836f215a577c1aa822f28aa42b41bd87810e720d0a117d5df0b5e1f2c3c2837b1272579441441798b32092c1178179132908be2cc83cd2bfe2f340c3822e849724ac4918929079209d2117c3a912dd03a607482f9045e092a17cd42d044108be2d5944281d314dc856951901d208842d586f11d4e580c11781e902f657fc1e8899e845f166c110814f02d216bc3e187cb0e7240fc3c2859b2b7a08bc81a8bd1093103a6a8c8221186e14dc85685ab0de23a5407495de852b239c1ae88e8845f25c44b795bb11c10886054889c81e3000c70b850f1d7502a642680a907820bbc07a8267045e16ac07893dd0cb630c4083876720de1cfc8a682210de22e243cd85c70fcd088633b826707ae5464373905706020c2417c86c71606161c358867281e302a41e082ef01ea099c11785ab0dda4fa407882211862041c9bd85c717121e6a110c0a905de03d442680cf0782099c07882950c8a166c2a4870481e316ac17780f5045e02a442686ed27d20f0413380f1186216649bd8b890f36255c5e38a4c81e30bbc07a822f01524fa41e08267019e584c14783990f361f9a054c0a9033e08bc426947901e102a6054822f111a166c078c751114902a62aa80f10b36307c0788b790f8640fc05495bc81e308bc05482211e56053c07883ad074a120a078c22f12ad02a62aa90370152589c2cd875113b902a6078909501520bbc07a822f105e25041db848310021c5c3be947915be19e4a50895a890753ac4a040f18aaa03c42cd85af0f8640fca7582468687237c41794571281088611795f281e308bc2ec40a98442067c2c280a8817f0d0c46740a584da03c424180bf0149198e63c8135026e03dc93e4641a75a04d22efc0ff1691171e0d790c9068508862d585850dea1524770856708660bbc07a85df063a252414d85c72386528476382b7044239fa2e3c5ab0dea152477085c70acd177e2d585850dea08bc77085670fce177c07294591355177e2d585850dea171e5a489488b0b0bbc07a83d707762a0c1fc426f8b4a12041374523894a04ca27dc4411fd10d6e1678976868714043639169000509966f181c519b1098e43794e484bb0974296422f85de42b407a4113a4d6084a07ac0f5206e044c0508501004606bc44685010b5615842a48e19030e22ea10ccc8f20761f04b0a411381420614011835b109a150456087c30f561664af9871720c20edc0a791bb1281)))) (q (q (ReplayFast.packedGroup 6 0x41641b5817881cf28dc1cf8a2e80db0f3403680788143011c1e281fd004602840738107951219e407a40e780f2008c083942d01ce0d62083ca511476135410840f584ce0f6c3ea908504b2095ca0b8290814301e42cc80230142293c5288a570fd216c2050c35f008d001e0508007044222dc10980070046140c45f88cf171e300c44640a19022008c07380a1285a216a050c0791716219203cc047000e30c2011c02301420a72011c0f500f22aac01140f5814201e414b88ae814301e40118aab01ea028444180792ac6008a07ac0790046039e02380070431028603c80230142089c281908b119e200c0a38785117e2d6438488a4814301e4011804d033e140c4df407980f2039c003826880f301e40c280e7000e2aac457407981ce001c07a82ad01ce041c1e9800701ea0284163804d0426576c03c86451556289c17889d681430f4c0038883000e084c45f80a100990bc61618aa2820f039c00380f5020e0ab619480072ac622da083c3d301ce001c07a8107055a0b1e555890a855b013410980790c8a2aac51386b5146d041e1e9804d000e220c468821300f222fc32286b481cf041c0738946820f039c134810701ce237c0738047186214fc2818496820f039c083826981ea2c92083c047020e30c413480e72c2a1f2c3c28d6112ae4e244074269905e039e0738269053b0e044834269853a039c55c94750e8a1ce429c82690a7230c402382ad0c850a7607387e31041039e14e80e7030a140c5558c31008e22ba14ec29d044e03d4178429d833e26fc14e88572c2a14e41e987c32bfe40fc0c3885f271217fa14ec4fd119222bc460881084ef080c08740d381a609da14bc153008d089e3848046833f067c08380468433140c6184213a12a0132104c617069d054e1048161094e054c00892be841320f49ad838f078a084c41c821682a716a40b38161094e0cec4fd4103a8ca040c0ca815283270b1c48e4189859a0b4c4b5413d80b606b207dc0ff17a503ae1c394f681971afc51d40bf8cf2316c07f93568173316c07f8679098a30945d7409b8136140c05c804d017e42542a085990b5e1f0481d80a9144e02a49e6894a817f026c28185990152292c48540b9809a140c0c4409b800e088404d40a1abb62294161813d15450136003804d0b3602840cf84fd04420d5c45a40a1800e088427e809b8a0622da036c3a7052d013600384fd111a001c0cf84fd2b6202fa003c00718c2001c04580cb009a166c09b8135014e03945df818507a6089c3a2873917f101360658047009a120c4a584a904d101360c980ca800f133407580470b560134ab380eb009a032c1e781110aa6271403680070136267a003c553019603ac0268047138a136403685b30f8640fc31485ab0dea01f408886390a4e321c0039059144d01b602380fb1269013606580eb009a011cb1282f90702154c10c84d90c5216cc3e087c320761ce4036859b07a62ba411280e502f6028409680a704124f040a781e906de264a050ce650c723a2c14e8e7680db253c4b9894b014201b405c4219819625a4524821904d2064c51b43818326061217ccb11009b03ac06581110aa60be41c08a1114ae01344ab43818a660b7e54382de85f316ac37a804709060e0428182f88703154c770804709060d8c1c08ea681d703ac266c0cb099a1f8c4ad44cd98ae011a075c04701d6315c06585530fc6258426691e70b6514ce3f184979296125c2cc8268800f0a6c0034527a0ea032e02380cb11e50b7e16f936a8a370dac3c642eba1f60baa128c3db286d04be27882508197032c1e2821302c220f462580bd025d0ec60c7852e85ef0ec417b41fbab8207ea0a3c3bf028d069629b81a48a2757e4461406d8a0201b21bec0f906f90f3e1398046815306dc05440f585de03d2134c2ef0141052e0a583ce817b02f413444fd836e2132269c5a50eb112662d28a96890703ec01140b5816a39721d4c9ef208a005a105cb531ddd011e1d480470b360d5c10543a18742456a1f5c5a504b90fa61f48f0504fa358a1f4cf2f18223de21e5d093255207ca1dbc54b03e50ed60458c25026e02740708037007607ac9a48c9487430e241d043af826a279c09b43a9900a011a1d2c5ab0dda563a1d0c0ff278d0dee2898a2486b30864512435787661c5a1a1c69b2ac90aae33c9482808f011c49a42978b3214fc6224275aac6289a0ccc1990c9d082e03589d6832305dc10092688317142471d4189a63e008a0a9c00f02ce181c0c44075ab2e01d40c5875b0cdd01d61ef852721ce058403a857b192d011e0c881530416011c5d38b6513a1011e0a98191137e166429c90ad0046533c13a908b008e1ff426a87070556290213ac53904ea217a105c191075a082c4df946316ca51b41e38023052e57041f582dfa7a61e0214bc3e3052d082e0c890ad0a7216641f18023299e5724105829790ae0a5cace885e82a71c6c0a9420b875a570487541918322054a0c9c20b0e721f0c2a48bbd09f9054e0a9819305be01ac15687390f8658544df8ba713550b7e0c98153215a008c10587390f02057c1d582df16ba57044f489ce85bf0f8c594829717510ab6105885b28ae275a0c9d4cf03260ab45d38912855b16a40c9891d122658541ec87c121ce1ec40bd82c71619064e2d4904d215a008c0c9856d11fe24341d789068327) (q (ReplayFast.packedGroup 6 0xe6c1cc831087ef2af403543d39d4233440e28dda879f15843b88754879317a42f786a280130f041d195e70012031c1cf43a7abba46c215cc26701fe30ec15c83db06e10c361868bf70d161a4c81243a580fa2b8a1cfc38728f9060e0ed81828703265caf8437f889a1be21bdc59d03021de2003c007134d0d8e00389ea86bf001c340435d800e3c321acc00715b90d5e00384e2868f001c274433b800e226a19ac00713350cbe00384e68653001c2704301800e259a17cc00714d50bd60038a6285bf58b40f842d184ba19d48c542cb86f22244163caef1ba509961328ea6858702740959560855b16448298252853b167c57c80fd179616fa144c5570539084e2f2925681631b7436f85d4815f02bc47080b111d902be05680af12e907e62f5863283ef3a044968d4a830b0e14970415d896e4d7209dc0210bb61c7204dc59118b101362c79162804f001c013809b009a28c448d836320ea1fdc40187730f0a445c3fc89631432561c5788a43030a0cba026c09b004e04ec48e93bf27ae05741b18765009a0b1a0aed3bf27ae1d9451189fd06ba0b0c6d7413b81360bd4519409b800e026c01386f102ba07dcac3813a83ef001c4c28f8c82bb001c16f81468137057401381f7277e4f5cae4809b2a824efc16182ac83ef084c0aec02703ee07e41b188f3186a05743d7837f051107e60fb80271216252c16883cd0b3a53f43bf878120761ce464980e5205654a20fbc99317d6009c4c9892111be0f340fb80b9120d07de1b1804d85863692013c00703f2299c0fb804d03f20bd49df93d70eca0d8c17c802705960b1a17cc9030596009a17ac363123a41d44018785222e2592178ca132c66000a176c08b0c710b7e1b1822120ea200c3c2911712cd088600388ee83f307dc5f588f2809b07dc026800714ce24741b1907510061e1488b87fd0ede25949eb82f5148901360fb8beb000e247c02693d701370264486404d8cd223fc46f859d03f2248426d84ed0a76026c57b8919009a1ff47ff87ad0aba1c0447541f783ee19fc11041f79466001c51a890b03ee084e9eb821283ef26441d581f713ae252c469859d145e19a4276853b0dca214c76842c7907e281a156c24714150aaea068136830f01d44df9465030e518a14ec59f28210a5e66a8ee71dba12cc73d428189962ee47d786d12051072676e8ee70d9a000a0d2c00714b9040664281a502022b6c2268fc882031164817404384a60fdc03a89bf078a010c13383d72712301c0e480c1031e22f4129804327d24a649c483c507ae099c1fb8075137e07f42ac855b03ca01f410b86ed074615d408082ed002652f45a582aa820317342e883348087094c1fb870900ea26fc03585590b3e16445aa85bd00861bac3348c41081e18e49f08281271e47340804281a712094a097c015025d09a67688cd5024a3a4212bc69b182d04060808ee684a717d4113c591042301d49f289be820339ec75a8e911dba1db4779407580ea03eea22806a80eb01d44c94079a85601aa03ac07501f601aa03ac22700f226ac129830106c6095c0808075013227741088a4084af02644a74253971e26aa113c9ab00d62e3c9eb893484431bbcac74219879a41aa108c2cf0c9a02c414090f083f7001c4fb40a9a28e493a03cc0a900d651144ff806b288a02a403c885b157a51149c481fa80f301aca2280a900f24f5c108821381322892108c06b015208420fdc94b19321d1c84b837a80f301ac05481fb042201aca2280a912960eb403c4211a88a289a0fdc06b288a02a442d41798a7650cc57b41538a7650ca0a3c007146902a60a3817902a60bbc0548abd27ae422c3fe870703f65724ae5802683f728044589584815302a40a9814702f21c6c620859121161ff43d690ff0a6e2f7c16482c32bd21c04424419fa5ba439c0c3c385212105e600381470a02533c09d415382a6051e16f80a9815205e49ec8146815302a443281fb05de560a054c0a902f305e40038501271204ea0c2c0072a5905e60038a54828f01ac07d814682d3192432389de828f01ac17786690152210c74840a98b220f14054821681f74f14054c14f013713b429d941a80f31674583406d8d4e13d2035c00713850136429908a808f0e14873402381fe16941be8481148e04ca003c047044201e4011806b0782001c83f87c3028e2cf2003c00711e5011e0118047009a0e9404d806d01f628ca023c0a9008e05a403680070046216c48588b713ae13f4a2b87390f8619e45608adf1466528451540a9830e05e4023806d030a22da023c19f008e061c0a380a8833f061c0b48023008e01b442d8a270e6e42dc4a5418780da001c4854185986215040544179800e01b4011885b1216289c39b90ad129505a603680070046216c4858a3709be318c12989d7116e30c42cc85390152289c39b8c6512960f2492f8a24828f14fc03c40a9804630c41de874b167901b6ab180071556140c03c8882800f001c054806d1325041e240917681eb0b544e2406d9556001e003806d111a42b4011406d800e166c1108357116d001e0038023008e040449a4007844e001c011804700f201b4073899f030e310c3a140e7878a07f408340a184ce0f6c3ea867301e901b605083cd00f2166403680e7030e14e4aff40e794820d1c524406d81420f340118047078a07f403680e702d2) (ReplayFast.packedGroup 6 0x2e540d643298bde4472000c32906c61e8c0008858868b0d1443c43098b420c2213ecc4d04fa357c13d8d8284fb09e413e8f248447088c44941cf902e073c404422188f208844da43ed8792104a1e7c47515ce26d21d9c40113690e8674386871d1d0c0619a9281060230021cec53d02b2535ca61438b90362d5c484438382be08be1c18844816708bc059882a86bf166469f433b89c62272189c823106a0d7c41b42f98a0e3b0a17bd35f2b890bd69f982ac849f1a4c8134007867a019c0038260839f0ee40e74007800e188c310861d2431001e92e90e3000e11e417b833d05ea1322003d0e3067a019c0ed8aa7275628b40d795352a0a093c818953f277e11c400382f90d3a148c93a42f7a1c60cf4219824f04410bd652d86bf147d090e1de955325da179412142dd811215f215cc3bb13590ade5d1807c85631bac5d6400986260022154c53b2851069e13381a6848744149f142378d063a1a0c1c07f030508862b5856d09f615e468242059dde12c434286831ee507ee1eb83f90712069e02283d701fe1902098c5cd2c3901160358045040a04c20abd469246d04c692989c4808b011481b833f05720db41aa806b040a069c12180450d7a04c447f90752852200429b83ed0b821bac60788a2826307ec121836d040a069c44e813114ca055c478413186aa01ac02286bd0dd6170429b8130840b069c121820506da2274103d53711e508160fd9299048619fc12586e310020fb40d388f312f24f0c4dd41fb80d6011407f85a123d245c494886ba82af055c10341a784860f5c02286bd2712449444e835507664b5a052c55d26ca022c1ce8134808b011481b958e808b02941b681fb067602940d381fb206e19a4102836d02e60aa41108237008a0f3a110c1a703f608141ed86ed0cf20882154c1730ace144c5778e0083f702940d386eb07e640dc334820506da05cc1aa83db053604440fd8a3721161ff4400876f07da0bdc5f7815f27820b746f58b3316620e8c55b827904ce1c8445141fba06e19a4102836d02e60d5444e872102b237ec3498dea834f23cc03581fb0dd640dc0d390950b96092c5494243a06e264a110caf301fe45bc15441fb951a23ca0a3c243233200cc09b412d9f7a024a052c3a1012e0ac417a83db224a40dc8ad838707160e341a5834d056e07ec052859b025a08840a39537067504b62fc818d0ad204b22cdc13324fa0524105c58f09022ffa0fdc3db22b60e1c1a582b7077a166c0fd86eb04960f6c89290370b4204d409982a9005e027c2618b0f0cd2082a0fdd15b077a0f6c89281fa85eb0f6c9fb41fb83f60884a7882f485630ac494a459b8d2e172a056c273015a2a722ccc599038e06f464e45999a72070464d4597a1ca4fea2c3c60924cd125631d8e32891745ac8ce42df9ab2455c66a42d18cae28243284103820606562ac806a8207040c0358195174e12542458b66820701ac081946527ae56d40ca8ba70b4e1334a0382d10c76429c2c395fd06e20b7a2c3d463070a0e3c9eb8195174e07ac5ce960106320dc22c2c9a115a2268a0f7cf55081e00d40f74397851e55340c24007962219fc85686f3000e3a5211fc3c1138208fc1cb828e8b0318cc54f86388af7394469681b91c1115e62b6843f1a3915b62b584fb08aa10f468344fb88b2115c27d456b9912583c22d84451fbd15862b992f68abf0de42af422386ce088a2afc8911ff9156e1e08b3e8aab2e8c209424d849a3e72165c1730595152670e854919a1154e21684270ac5152e5ec816e8a9306e46ed45479c3e06e46ee45419cce178c75a453f86ce14e6a6a88e88a671b1c293c0030a0721544df44fda6ba57d2274c6390201139e0e58e1889c7322c27181b9038e3862271cccd037a32ca270c6c122d5137e5e4931489b715fc96e4229979208a226cc575236913562ba886a899b2a949f24099813229bc4b4415b82b628da04cc87b2b62026452444cb9f0e3dd47c244b380764aca157c0cb14a5059e56785a30b220abc0b3857f139112c67c486912025129e5f895ae88ef45fc5a1441982b2081a1afc53d06bd0e7609583b686c3525c112435f86c2056c53e43358b1e27b45f44301a2164aec6d842ff8b92173a13bc1ff04ed09fe2c79420815b256405689188497092c0d2c6490c9a29920a8c6470c9224ea07bc41912bd018e0318201071607f40ff83d702a2044417f80f70532006405583f5006e00ec44e816f034a539c1b48aee834b055458e8a73164e2c84348837e82df2c5453b81b9166d05461c583d707ea08040a887990f4a584a0a8c1550c8a018c10081fd02a2125c005910b048605bc48a88151062201c41a815715b209fa0a8c369092e07fc100806329ce0e2c0fe910b02a212cc48a81550c8a15e4439415183fe0cec180878b0669018e25884a706da11dc1ce83d706be0aec61e8063214251fc30b80ab007605440d2435f896211dc33c863906be2dc2258c477071612cc31c8a7b138905460a881e7096112ce37593c8894f0e2c8ad44978156260c1ce838b02aa191424b447787160f5c1fa80ff02aa19141008203073a0e2c0fe84a7002e019423b8291231a24544188ad9169a2afa23bc36f0402080c4f784770953157403544a782aa19141ce838b001602ac4c18497a21a0a442bc4483840216042c38203002e063c032852c8623))) (q (ReplayFast.packedGroup 6 0x26fc4dc886680eb01d44df463daab20ef41c88c168a373b2c2298eaa863f333c664843f199509ae68584351a2d077e13581df19aa077c0928ed085ef0dac29941df80d604442ac826b03be0b4cae585330cd20b841b594192bba46c421885a10cf20f3c937859683bf19a42ac826b020604441e081df2bba46c429982e106d60bdc3e3863515ea0f3a0efc5592bba0c7c0ef81d90622146c299431f8ab214cc28d96470dba1b0a135c11103c607740f3806b0ab21494135831f2bba18f4198809125f6017c87a8db101b518f608895cb0a6648dcb23431f82220c5c4628e0d1b4618f41c283c1063d18f6a04853284d70444334863d1b564bec017826a8c7b0474768462b9d6a3b0c21c8ee68c1319a475145f58b4215dc95d92e28aef168435d92d522850b36948857684d744a4768410382060b3403593d70b4642b42ac933707b209aa081c5f500d64f5c85686030dd6040a301c5c100d50b3603585f524a64f5c8568103820609ae363826b00060b2415742c582222e1c16641898312261c16289768beb42b4616435b8d7e2922169c35b05a60b544b8435b86b626a22c3c199007e21da2c0c58108ae1124671458199ca11447ac42a78c7a161c30482a70fc9107e20f80768aef2ebc1a74507a2620d5a20fc6fb0e190956823825484eb3abc13a8ed68703079c0ee83808833092ca8b43c79a5240242208ff0874705640a9437b91e60dec4df424d8fc2467210fc21f049a3e642878fac849b141c1264397998a3a740e08e10860b20ac409841910490bf6889841e85f3155c21190c085e319a466a42a988462f3a147c61b23a5054e0a986e4830b0614859426d8ab216f2065c06b01960dbc0f093c506da0d544798993107e267a0c1c183138908662ef887a83b70e441cb4183819601ac0f394408197032c10c81e103ce18ac1b580cb00d6076c30183a72a0257740cc84cd06a1032e0c1806b03b6079c0f0835505f215841ef89ef051e032c136862b06d600a42bb86032a020bf41828003099a0e8c1578193078e2cb2014c02900d50a3e0f3806b03b611842fa89bf05e21b1c1b586690551032e04580cb051e07840f385808c5719a43014581abae1602301c9b11db90be6101820113dd0aa676e82f91c41086603581e722e24ad20ccc2a91d7e3b5c21b8eae8197032c10c863900d6079c8b892b50c060662314c6290896113c76446299d5a1154755460381961bba13ac4491d9506667708eb9089e3baa065c2750306032c03581e703c2076c87f857307be09d410c818306aa2a940cc92870c520244017862b0c062072315d17114a23c5c2688d508c5317048b892b50ad203cc83886990a9a5842303c3b917f21d0440186e485530aa4221844f1d510aa675e84391d5909d61e6835520d508660c183550c0e0864065c9bf12260d5413a836b01960aa230ed40700d5181e03581db03ce11b2301c8650756323488b446d88da43fa2ffcc2321fd17d62cf84610ac214b22c2c5850bea3f0c21b8ffe8beb10f421a8fcc8b0b3fac7dc84491fc508362d0820c84fb02d41f4843d04f90f7eaf8919506e1060e03582ad03c2164410b8387245e079c05d856103050a3e0f081e703b601ac14785f4859b26a441b82cd12fd0a3e0f3806b006a02248b8858503c2079c0ed806b0bfe168c87383df005e00cc1e38391070a0a3c41983551b5d17fe2d190e7071e4b74042857f0ac205322fac5a321ce0e3c87f95c7296110ce0988e3280ef10cc03b45f1886618aa1abc43306ad0d1e2198346880710cc201441f8866107a03dc43300f51076219841c88a311444da445388a626d2227c44f1369134626889b48a9b15344da44dd89ba26d2226c44d1369112e22589b488af115c4da45438a8626d2223c4471369111622289b48887110c4da4441888226d221fc43f136910f621e89b4887710ec4da4439887226d221bc437136910d621a89b488b7116c4da445988b226d222ac4551369177e31489b4815b25640564001887e0002266c559099917661338b7a8b9f11a487242d18b4a0b422e3c44b25a111de9be847682270f0c089437f80420dfa0b3c16102cd16f61f180268b6704ac65b4587809e161a109c695042507e630b81f88a4b044415644d38a4a1aaa188c38d062109de08184d2846309dc11845b18bd2320a224c4491369153e2a789b484f309e489a42c180c20b022d7c5eb23b514165dd85070a0a38fa178c2f118dd142671c8bbb0a123d9a2d5c267077a0f5c1d141518402082a038c071136903de0a880f68aab170c2aa40ad815a27c22d4c3cf097a1a822d3c61507170574218422f845e0e2a2cdc36710c10b3e4ba82cf1345057e474815f131504b602d812c8adb07cc0d9889c867707ac19d45478a8e334a289c22320b222421d0c5130ada0e822c0caad1d0511ee2c08100838f2ec423d81bd038e32f22bcc6230c2e0f3a23dcdf71b9a07046574101820211ec4da406da49e057403644e989d226d2267c4cf136915b634986888ad72f24ad6453d918a579a186c07314ca0c347468ecd0d263b8a186c5670a7908de74682371d1d07d61868bf703ea3a322b3c68d0d1e3a1a29eceaf1d163b2c348967c8a473a7c74c8d9d1d360d6474045139d162b8476544fba49e04d2258c07f22b111e621294ad0c220f3a200d5b118ea43721b1c00b001e) (q (ReplayFast.packedGroup 6 0x1a6c5b180730526212a057c06b0b1e07bc44e80af206e0d742db839d218e3d549be92b51922153c4d18ec90926354a1cec54f1d590d76057835d00d502be81b806b0b1e07bc44e827729aa02ba1c4c40d1eaa4ad425d85f309c60d040e443839daa113466c435d8b1e0d2e75c8ed521ca4ad4775845919b108fe11f806b0b1e068416385b705773ae476a84351d8d08fe0d0851d0a3e08fc98682ba847f068403585b703de163c1a5805f248e024c0178133097a2e6c11f841886970684035858f058e16dc09a84bd17360b3e31c82bd9d723bac2258ed4834304440f7806b0b1e09dc2e082bd03420b1c13a82cf1d123b24756844d086a333475e94e9261210ac6eb8e5f00560c2419e8639140a46f473a867f1db23b6c14f84288613544c31b42cf83de153c44e42c7a6fa4ad409b42bd80d640dc2c781ef04ee15c42b9852d0a5e1af4a0382bd097a165c81b94070b82163c44e8275058e1a6c167814f09c604ac169c0730ba50b3e44e854f178a3b24756848f0ba50b1e48983ad0ed10af681b94070b82163c83881350d324ad413a41ef80d6163c2ac836b2606066c0f782bd03e215a42e080f320e246f413a42c58b023d6c7b4844d19cd0af60358559033615cc2b8836b0a5a07c48a2805f287509d6314827485772c7c1a742698ae215cc134425d84ba0aec75784351d7d0aee225843f1d510ace2b885732bde17ac983852a85133f341d38fc884ef16440354269a2ca14aa12ecebb1d5610e476540d9802a003c06c424f80ca169a11ac58f026a04dc030927d0b4212040c7c2012b110626348824e82a3099c1ed90590c5d018e2d0858f0612028ca8a86790dd648ec3d9810b00c60cd4350926f0cae555c2d3412f8e922d8488e8136824b0494348837e823f23f44d5411da15a040a08ac173058d040e08e835d0222572c164805d0f6a238c081811525462e4208ec05d05660d7408895cb00ba1ed44748103022a047408f8bf90e761eb4a27411d86ba017408895cb0f6a23a41dc85a307ba439c081811502f60e7205ac5570bfd0176097811d04460ddc02e85331d360a2405a412f823a088c1bb951a823b0174088810303be01ac08e8151025e0b14b0c85a10d8e18ec24182770972186433891090b86568434c8bac825f054408e806b03be01743638105025e06243e3412f811204bc4f741898d8e108c2cf873d15f6097401d818e82a301ac02e811d03be17fc363411d80d6077c02e8561233e14ca08ad5c3112902d605a889d022a05440358525023a3674161957682a3077c31a83b703ed045611a89aa816b06dc1118115036e55dc08e82151b3902be1d9890e80bb02d4057805d06ee530208ac125198903d674c8e9b0882331205ac05d044502be088809500bb0544012806b03be040c08880f500ba02bc05a84d1022a017c30a91a1216a0b3c4a68636822b1984088811528ba19e415d8239059d02d605780cb00ba054403580250a4a04440c491fb00be580430a943b216a18dc2f385e5129a544c05a88ff1b160e0c6fd4189815e03d40a8806b03be040c08890f528ba19e48b64115a41a4302057c1512bed01760a895f700ba054403580250a4a077c0818111022a017c0488035057a02bc13481231b6e28542278dc2815f044402f8091006a517425e90b5057602bc0c4829b89a226ea08ac15103be044408a829b25f600d41694115823a04546c28d7d0886361a169c1df03310af608e8115031101760ef811121420884065805d0b0e024207ac02501e90aee13382bd05763834565426f889e331a07ac0f5135505461a5811100d60094292810302a2532406f9161007600e41c481df0202550c2e081df020209bc2f2869b08f509be0ef89b30cf213a20a8c11106960e24012806b03be163c0a880d500760b4ca108b350d3604020a8c11106960e2403581df020605440328b35047246f411041518b1e0e2404e9179002e01f4137815109e60f2c16c84310202172438f43cb84723bfc1104389805e4bea1a5c06b004a14940888635005e024406d805f1b610a6e14d834b1b8610f46df434b88aa110c6dd429b9b8236f421f8dc4852f332421b8cc684f319a414042699a6634d42278d368487090c6c78d81086e35ea121c2431af210e46bf42438886113c6ba41899aee361c2278d84823357741404025804a077c0c4800304d209e408c82272a3a090a08cc1df020604441b780cb0cd2335408c811f0b5a356213cc1890a4d09a603581df2881062603581df288200940ef863b27e2429c0c4908307e23bea0c4c189077a0fd4065826884873a8c3688edc844f000c5a386d10d9e3b5a012c06b07ae41cc334802507ea0e2494c822703be04442998243187e356408f80af19aa0a24b1642439d460f2c73381ed03e654242d98ddf04f23562012c22700d60f5c839829b03be032c1a583bd04ce106c12185330b3e301c334864103d6009414b8dde8c830ef413383d7180e075cad9852f297a4e6439580630b550d2e065822707ae41cc334806b03be044466a811f1ab245c406f422780d6044411341df895201ac0ef86410ab226fc942864710ce044403a8d9907aa0e1c1de834b069a2ebc0ee86428c8f077c320928524a61564088807502621b1c6cc83bd2c5e190c88e909f216a172c186464382221f1c31a94e3079d19062ac81df06da) (ReplayFast.packedGroup 6 0x1ac2c883c5042e01ac0a18151078a099c02183db17ca2a42021c06b27e6010c0a883c529220b5c13382610b920f1438494bb0af1050e03593f300860adc1bc84e5028605448c382d707360e54b41834d05b62d7a0a8c06b27e6010c51e8336828701ac1e28591042e01ac9f98043147a01ac548806b05ae0adc9f98043078a07f400780132a6a13c40a181410a0e09841ed9637067e05442ab84e68a0f01ac2cf86210c4614d20a8c26100fa0542282d0ff00d5139e03593f30086070c44e409f813e01aa1b9d3f900d50b5e03593f300860b5c15b837305b6182221dd19d00d50fbe877806a866f01ac1e293f8843f26fc0d786c7043d0b9633d862485af01ac1e2859105ca085a0cfc4d1033e21d20e1c2d703850b9e1f7806a85cb01ac17280d107dd0b9603593f3008645ec03582b727e6010c1bc81fd07b60f141a4839b02a10ade03583c504ce07f49e28e3507ae0304068843b05ca0cdcabd8c3b208612e415b927f06a60b9c3dc433780d61c4c1e2870904ce10ec436929903fa2e0419b42b780d64fcc021859103fa167c53a82b70b1910ee035929927e6010c1ba44018302151471e43c387aa40e46cc4297852e333475e843b1d590efe60690d681d312c42e280f301d103163518135018a04da1d2d10100164aca03dc347268e01ea1cbc18725910df686e81dd15f1061e01a818685eb2c7cabc84c4838732cc0e18396842301ac088859105ea084444e42f58b2201c45d1853300e238d49e28037077e0fdc1ea942b0aae26fc1fa81b706d219a48bd89350302388216bc06f072e06fc27342ad8a0e1072144c58f090216841be8ba3074a49f212bcd591da2124475a42538bde454a119d377052617bc92b41a1881a0f3a0cfc4cf09a221ea0a3c06b028e00f49f2414780d615648b881470336067c0f891452c5a50ec2c882ad00860efc653419f80d615648b8819b019607ac7aa84cd02022b340cf414780d615649f2917103420b1c33481470196067e119819f0b3508ce08086270cd2166c144844d1a41051e2d2806b0ab2066c9f28233034212c41f385c103e245140428177002a050c0a3423389aa0114a0f9406828f45c416383e70ff60e141c883d5280e051c070825704e9051e1c29171058e076c0a3822d0d3609d2116cb630ba508261f48d9113e1072e31b8e330411068e8ef81e8833f115c2248cfc830f00ec09b416d8526213a0b3c1b91a89010ea22804281a7157444e40c5854616a2061c44d199902ee43985cb1ddd027e2ff95a117c5011e023806a80cf14142844047808e0fdc033809f1e5a094a04fc04700ce1c242c983f7013e1e1c65d81a3042e030c56b83772b96067a04fc0470466034c2d1838521ce0f0c0238e2b02821daa033c0cd15da08b47b28137070a19940188a80808f0fdc033806b05ea168c2c8818702ce48bc10b80c5017619bc023406780d6159404d82d70aca026c0b681650f120f0c65d889d0802027c95f94b109ca0fdc4f380670396017442e8d9d158e39b20e5c3f7033f088c740409f880218bc2b2809b02da1e241e18cbb0b2222741fb81fd0c86067c06e89991d022d6c661809f039654ba200c5650f1218a216bc2d70801191e7e586088c87572c3658b048acb22741fb866906f23f2c75144e989d21592320d0b91f5d067e2c885a3033d10661bc84188c5f18bc02d8c09291648ba317c5a325ba439c02c8385292118a61fb83768c3304ac25e830d895a1a7418644a38946291a024c049271a304a306c01f00ed1816302860d1fde10d4802460d889610e47f046059fa23edc21f8fc089a313742688a648ba701cc4f8459b8b363f0a2c0c5811d550a5e14b8451088a3aa22d6ceb519aa114476e45a79d3a33142288e968b0f007c3a68c268acb161c7e045198a3215922cdcd1708a23ffa2cbcecf0d0a08da2c3cfe1087634522c0cccb08763aea2b8c60d0c0a182c7a14569998e1104754452f889a334228dcff7086a3f5a274c4e9086a110467d44e99f6e1134684448387322eaca24924f079d113e0958db4888712f41e743cb84360f2c663844b199d0f2e22c83ca885332c421f8cac883310a420c844d089633c2214cf8f19da114c7d1441999d611647c843cb9d5e113428d43b78b222dd21ced03b29f50e269b993cc86bb26944748c511315054e4d2815f02a50d6e1ad8435088234021adcd0f089a3eea135c26b1fc6345c21d8fc286970f6c5d7943523110ace08082fb044106462b68f550201058603280f3096e058c00b816103210a8672e9605005a33d2135c26b1f72110467e426b889a09aa137c14117c109a6264823f86b629a20d2c447199505a60b481a513c5086e28d8cca82b3056447f41efa03a116480141b383663f3c801844d1a4506ce0d98fc708ae34020d9c44908a2346a01ec06b0b1e07bc11f803d0b6e02540d941cfa56a0aea0d9c383069500f6035858f03de227401e90e5071106a6667826f199902be1c290d2807b07bc11f80950ae601ac11f80af07c6170413b858f03de227413a862928da15c401e84e30a5e0a8435e87c70dde1a6c039821b075a166c2a886d8807b01ac11f80af07c6170413b858f03de09d4162946d0aea05ec0d4803d06aa09a41598639237a185434d8c55036643dc90941b381be23f45b181ce807b170444e81b30542038c3e3803d280e))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c8d69147249e04d49b840bf87620e2c34d869722fe125444e80bf051607840f3833103ce09745d79291069e210428181df1f150cc633491c52bba0cc41a8963485170e2c24a889d03c202fc8bf838103d20a2c17b8668870301d442087c701b600dc8b085f486fb1b1c146c50304c10a2e34d82878a623ad205fc3b1092a22741c581e10c8a05542788557086e01f41438baf06fa02fc258843124ea577430f8593017a0e0409b81350556029c063828d05160584b04826d06b90e062c981e703c602141a783e1070209b44d54381878214f2143c3b1092a22741c5917f0d3601f41e7862b010a01fc0f181e70c8a055427885ed24c61aa433491c52bba1acc143938507823eac1a78381091a136c1f044958a5a0e2c1d884370d3645fc295849504b9167e7ac8f5d087e3d5a24ac64502aa01f40ae842b092914c6768844b1dcd14b68bf838b0d3606dc04a83ca8a5748f41d844cf997a32e42258cbe871745fc1c544399ebe10e47ac438b871611c631c825c871730341d884370c8a01f423881550716125624a8134893f056c2678a6c871703e41c54495882e017c1a8800d012605747174471882e11c41a8800d012911c60cf863922fe086a1d8d17f076209d21f5c3eb035111465eb83f307820dc21f5ced708a23aba1c2c38503b50ec634d8b00856b1a6c30142a5a59a0b6409a427f876209fa129c611047108b615880910112003420b81950ab21584296819b013f1564272856108e2159c31d852a8123003420b81950ab2158415a852c811706541ca4083832a0662006c1950ab2094c2b0800d013e119c2958acd1d85004634c862e801b065400882530ab2022c0a380910066020c13a80ed032a13540f086610ab2022c00695610c2a13543308637129a08b2041c5610ab214ac24a81988023094c0ca805b00be020c0a380110331094e1298559032a022c24f80cb1d31094e1528559032a022c24f8ebf0da615640ca808b093e174c60a8fea84130a4c10440118a62184c1f5400d801a004404841078ab2094c3818106825305ac211812882d704a430a816b0c6d1336149822c82d704a40ca855902d6032c02f9513011650ea0b5c1950bce17a42d6412983c206542ac85610b3e14ac1768acd02d60a949bb8529030e00ec09487c703ab2d8c427416b8ab206542b0852b099a18ec2ac81950ac214ac566861302d6133436286ad0c6e11cc0658317062a0f049d3416b832a15640b585610a5a0754294858588e60a5a294c5e90aa913360ca819b0ac247f2129c2ed040641b20f0c1950c06167c176867b0b3e094c3398195020207840ea84cd24c60654841409f832a027a129c59f05da0654301867b04a6065431880cb24c6089a129c631019606540f6859f05da094c301867b0a5211c42c2467b8d360efa294c529050118c60ca859f05da18c48bf95650c62167c2f782ed22fe065430185610ab2117c34d92230a5518c60ca86030b3e0bb4080869b0bca30349a486308ce700fc585466fa6ca027409a466b992a103a331c509011509fe7568ebd086a3b2208cc61f023101ae13f806a876f0edc03542a9855201aa069c0d300d509b6136806a816b02d4035446d88da01aa158c2b100d5018e031806a81b30364035424d849a01aa2fac5f500d515de2bb806a8bff17fc03542f985f201aa106c20d00d508d611a806a86030c04035466190d201aa32bd16d00d503b6076806a8c9f450c035420b841601aa052c0a500d5122e245806a866b0cd403544cd899a01aa1f3c3e700d5136e26d806a8aab1554035464996ce01aa26cc4d900d515862b0806a89ab1354035409b813601aa14ec29d00d5190e5d6806a809b013403545258a4a01aa31fd45b00d518be5f1806a8c532bec0354625973e01aa051c0a300d5106e20d806a87fb0ff40354621a88201aa11cc23900d518266d8806a8ba7504403545c5974601aa2e1d3d900d517065b7806a8b7f2d1403545bbac8201aa2dcc75300d516de9ff806a8b6b4f1403545a5980201aa2d1cb3500d5168658b806a8b3f4f94035459ba4a601aa2c9d3f300d51646838806a8b1f48bc0354579a1fa01aa2b3c5c300d515968b1806a8abb42d403545598b3e01aa2abc5b500d514d62ab806a8a13168403545078b4601aa278c6eb00d5139e2df806a89cb16ec03544498b7201aa21bc5b700d50bb62c7806a811701ac1769411011610dc75e8ec9058e10d4756443780d60bb4a08808b058e0ec61d88ebb086e3aaa1d8c43d08923aa2176c06b0116021427292cd0c2a17040a3856105da1a6431b90710c7603cc1d842ed85da1396035941101160b1c13a44cb9c2e386c3498e0e8313132c0c4863f201912be22b901887a73a342b38e8a873756441754395a2e201aa1a6d5212272183216bc34500be0b5a144c06b09020a2419f434580d645c415b90b505ae04ac1a2402380d601f42d0858f01fe008c3dd4345a576300219fc06b0b1e2e8c85284af030e500a16dc46b08ca0b5e035858f0e9204ac6d842b780d6163c5be8db1025604ba130c261056e34642258d2a856f114c226900a84c33f4c67f84591f89054621f84471a31050e5f4806a80573ac401584f91db100ae758802b029e3a347668ee30bb606dc0a1854907a633441e7871d24ba39e20a1c44b08ca3b041ac82151b5102ee1a280ba8087) (ReplayFast.packedGroup 6 0x3dc12d81950952072c14482cd095203142ab843704d90a260c3841284db04d409b807d065a0f3c06485f902c207a20e5c0eb04b603dc0ca84a90b9a17240e58137026a031421b813104da0cb4328942084db0b1c2f785f9281e1a720e5c5c901d612a40ca835105120972075c0f704b6166c029819509520e5c1d981e303ba072c2f395130bd60bcc1368373086603aa179cded1e3a3e54179898a876712a40ca82a5072e0eca12dc4a90c7212a412d8187280608ec254828884b703dc0ca84a904b60b360ee82cd04b9096e0ca84a9026e04d41e78baf00ca10c430f834f0bf2096c606824b095d03de22784a901ee0b1c0f38135032a18e41e780650862303411dc23b1389113e25481e701ee0b1c0ca832d054a0ece0298568865b04d41e780c5097a0986145869c84ab12a41638135032a18e41e780650862303430f8189047e098207bc1e7026e029c0f2819509523d94064815306de09542528189064e03dc51b432789e20fb212ac15303ce06544dc836d0952095417bc4f10b75095631c828c82a7079c09b80cf03ca3d940ca817d0b7a24940a9417d832a0bda029c3ff00a601ac254819500a605f422584351d7e0954254843500a606540be82b703ba385419385e71d850c9e25481e703ba18dc71981cb0c2e2904196832706463d12196cf611e750956254819500a605f421a848f1d8105f61ff82a5096201ac95d869d03ea0ecc53240538952112c22683ff00fa0654088864502aa05f424482ed089e04dc09a8483054a2ebc03292bb0862493c6748cdf24fa349c2fd861f053e05243458261099e0cbc196805304aa1e82241c44f09520ffc135844f07fe0f3c0be8137019e2b942dd444f82fa12a41ff819505ad10e6095864e88374b3495d86a082fb12a4145844b089a0ffc0ca817d1a5a0a941ad417d89520a2c0ca817d08360d443858c0c8837112c21a8ff482fb12a41458195054a05f4245440384ee139a15bc44d199108ee257868d0d2207d4674844123ca3d8a0c4c189080607d409a84bd079e026420181f5031219fc09a82c7030e104c8c280f90045062615b823b16ee0264201860503ea017c95d8189086e01f425a44038cfe026431c423b84760ade04c8289a56a0a2415b437f8512158a11dc099046e07d411d86910d1a2fd47ae818917e610d421b837f1ec508ee04c823700fa08ec3478eca86ff017c25a92ba847707d421c8bed00be4aec0c48437096908de33f863881332a4c00f846f013219a411b868d0d1e3dc211bcf810d22402204cc01f08d611bc23284a9138a1a8c278866906f222440888f531f2a3e947d78f9b0b8e0d642278d72803f12a41bf8a93026e007c0b98593019a092a00fc137014e12a41bf889d152614d400f8a37013203de4788c511379007e09a837f1526007c348868d046e13a4745401f81ee04d41bf8a930b2e12f427483cf25d23b2c72e868f003d03de254837f113a2a4c07b8403083616d411d8aef195d08ee09a8691046e13a411d441b86f22244665869119c103de09a813709520dfc44e8a930a6a05cc01b8e61137e164c06680470cd203dc0c08cc08807056c654423b99563394674868d02b505a609a817302ea0514a5582770b26120a00fc5e1003e04d40888237097a3a1402580770e1e428c861823b0c96100c1e984691d05026608889bf0b6a164c7b2809902d10dfe25481110cfe0bc41bf845d08d21a8c278866925d20de44488f9b0c823c4a1bfc0d305e219fc54984a90222152c1bf841b0b36224474b441b826e0de41ba84f107aa136420d83f9215219845618aef0cd237b22a5c1370a9613c42cd86690d4613641ba863d0cc20f541fc90a915de2b0c6fd454b86f2224474d41c59baa071474d44e981fe460a257c54b095e15ec274454b895e152c6848d15087e34922a5c54b08b211047f7454ba00a111c7f0452f8b6215b2257c4af0a9614bc68a454b895e113476644af96ee152c2d686110bda050c035803b0c624b24257463180d61204176935d093d184663f8c290bd2555a2f6ceb105f616b42a5842b0bda57b47aa81bd21ca380c0dc8e4e8bdb4394257c4af200916b62a58cfb1a4a15ee2f4840d0bd249140a1454b8a9633ec2bd8d1f08aa34522bdc57b0a3e16b47aa8549037916b62bd851515362ddc105457b95362ddc24f82fa8a971164766453d8a2a082a298c195093f050c105803b082617342e489cb09e906f644e819505f500ae2e5889d02e615247668ddb1c3a06f424f8a6d1db211bc235802b00e514b623592b48a57017c1a24429885232ba26dcdf5087e37f20a8c1511a1a11647f2443988723daa24ac447087e32ba246cff702a240a2222cff508b2343a21ec3790cba0dda061c5090186174c163427584ea1114687843d1a35111622b84451fcd09d68018d2308823fb2061c2750c7209d413f8417054a0e9c061889d07d700342d640c38a9e180c34d83eb1d92030c75643eb89aa180c34c86570cc2017c30a930918aa01e41618208835306a41f5845308b63ab220cce171c2a10d470943e180de1edc22c857a8763224420c438b8a9622721c0c639051607d44e2433183ba163428b814903c10a2e1c580bf8d3602fc8bf825c83c34a2c2bf813c83bf2f545018031033b0f740ce86b8817f0ec405f926d0c8a055434d80bf076210dc03e81dd22fe)) (q (ReplayFast.packedGroup 6 0x193442740278232009c02c867f0c0605840c1829704421a6c2e087c7218a051a0b0c0270232004433f816d030605820b6c60305b246f42c841618022009c080839505f5057e0138394828f030c13e816c8233009c0af80590022051c4df854302c2040408c835082c315749668615036618dc14585eb0411051e0a3815f82be0584013801102fa2ecc297417d844200d420885f302d704c4140416182be009c0b080c3006a4bec3044161804e057c110825323f1057e013839500220bea0a3c02704fd02fe27886a080b3009c02c80bf03320e549be40bf817e00bc964814705da0ad449384e4828f02fc0178011018601d406d82c30be902fe0088059028e088405f8602828f0a5c259822080b300440618075072a030c06d8431220217247ee8101058600bc2fa40118ab206542e9805900221c448728195028e103431d81c8810b0fa442740598022065402c8101010a066202cc195002205ac334827f082e0faa008c4a900b200440f9812988460884239803f0a51004625485610c060224006841723fa066c008809e810b105c0064059895211b406584a903365594158812906e1009e02c8195004e01d425481b7010a01fc0a290e502a70bcc1474145854a182411c82f31d960694858408580fa142404281bd076616ec5b58a7708b22dc461083c6810b0f2c88082d9010a16ec05fd1bd078d02161e5850901b634c443a807305161a5426c84c680ff0a242c04059832a009c03a84a900fa01fc21b808500b2017c5be80bf0e9200bca3f4059810a01fc21b81dd032a009c03a84a9028a0ca49af8609250208e419a80590cf22cbc1184145810a12a4074c2a504b902fe02f92bb16fa18c43a485a50cb616ca042c1950952021405f80e901e30d44aee8ed081d306544df81dd01e102fe29684a9017d021629684a9010a02fe948825d032a12a421940858a5a12a40ca8085017e57748d8825c817f065425481dd010a14b428d89bf0832143c76140858a5a0d4496695dd050d01fe0f384a9032a01fc9488351259a0c3a03fc4a90b7614b415d402789520654013807f04c203a416380bf06e501fe0298145004e021407484a9058e079c03f81e3032a02fc0a9824d04b9054e18b81cb27520b8ca0640bf895206540b0408581d212a405f82c7004e079c042807f03c606540a9815f02c357741d3823a82bf0c5c462905125fa0934315415380a605163348ed081d3009c03f84a9032a0d12013c13704d6032425482ed026a01f401385090b7603a4240816109e208042c6814902a607a2013c13704d6033406484a905da01f40ca832d072e0fb424e821b064e155c25880e928fe16340a2819703d205f4013815e865b12a413583cf054b16ec8de823884d712a40ca82c7065a0a941d3826a81db03b403a440b9fce3fd42258fba85e70bcc22084591d7d0ece176849f0942500c1d9800f001613f20e9c3b903a50a3e75d81a51d950546147815087bb340422c8fd4878f12042848bb504710dce7ec8ff9086a405a153c48f1e723e4c1538db28693136421c431fa30a08e20cec3dd033a439a18ac3d9035d086611c8609018a1d7c1a440f58bca13c46068632818b0864062927b01ea147c18f421981ea065414683151139065e21482191be211046fc40f58ac60314146927b29de01f407a8197018a4dfc9be850900761274209947f0b9a2e8216fc1c519950a6e28484c0843310a424a84591bdd05465e191ad05f61efc2d2914705da1e5a0a1c151201634ac2208ff281eb031493d85330a3e0b5c14d80c5028610dc299851f032a01f414d828d018a49ec9af91a903fe011c28b83b3095e03d45cc91a50b421f1c149833510e503d61b980f50b360b7c10c43b3893645fa10cc66904320f1a16fc66905bd0dce0ff803f26be12ec18b94a308160dcc07ac22301e90dce1ec83bb1e21050e207940302850a6e062927b26fe00ec9be84eb093a104c2e495ed00fa0a6c364850309190a6e5bf8516851b031493d8137043700ec20985cd228e4df409a807d00c251fc105412d893a156409a807d00c2128a062c12d079e147c146829b0ac6031410d428d825a0f3c28f87d7051904b614d81dd236e00bc57f81dd025a147c12e429b9eee0f3c28f91ad228e2ebc3eb87dd00fa082c10d829b10810c560388840861319e4b0c42f3999e10fc66442d785e6111416b84411a590bce8068fe7088e346a16bc43f08890b367dd843f1fa90ade09a813300be2c62144c569086a0ada136c9a3136e29bc497426180be106a12dd0490bb9091e4d281811255072e18a831707824ea207bc4ad099903ae33386170611014e2548195018a014c5cb852680a7031407b8195095203ac0f1808500a64d7c163904b16fa500c88e8f65062e1b242de8189039628dc4ce89bd048e23c20e5cf650b36057c15784db1c0d014e075807f032a12a402981cb049b14ac95d82610835072e254825c80a703ac02981950952072c126812b095a096c2cf86050d2229942498d7b087e35d212dc4a9032a03ac0e58619049b12a40ca80eb00fe096c12e92bb0702093212dc19509520b5a0e5c1cb181a08ee1a8825c839714ac12e40eb818a12a40ca837d0952065406280eb030e500c11d40eb826a06dc08886c706fa4d7c0c394030d3a12bc25e93950a06054479b8f411f06161c69540c581d6) (q (ReplayFast.packedGroup 6 0xf2a042c5cf0a5a06f40a9406989fe2592033c0cd001a26e2012c5090765008e00a84a9001a0044029807d00460dbc1b680cb04aa18e409b80c91372140c1be8c670286500c29840238046005402984a9001a004431c828d004a487c36385031f4e392c7a48323133d00960f480132b3e4edc9494023812e004c00a84a9001a00440f181d9026a18e40118b1f0ebe08e41c04023812e155c431807d243e140c1be86c71eaa0ecc0a14013802a004c2da81e514b1004e0118015095201f4009802505da0f5c00680110b7641cc03383f300d20c04035826726be0a42034c64502aa082c0a585ab01b222ca033c2ed2532218c06c83011166082a011cd99002a12a4006802306da00941eb838706960862011c0150952020a009c025002a12a408d80130045009600a84a9001a00440128053008a07eca16828b0cd21b1c0c4823f2029009600a84a9001a00440cf806724aa20b40128e8680cf004400a84a9033e172c06f8ecd1aa221cc5ab8a650bbe3b4405b8eca802b00543318841072a019c284806880eb40040ab917c80cf003400a8663019626fc03a956b01be0b0c1de91a51b321b1c012889700ce4b347a7406980d2003400a86630196025c03a8011010a022401980310c720a2c14981ed015a003400a80cb0176090c1ea8d99070e50d2042c00d002a032c04b89bf010a0a2c97380a50a86354a052c00d002a198c03a80ac81230ef41c283f4810b005400680cb010a029408786c7004a0242087c0150196004481b86691b26488c88283c2817700442e58025049635b2052c00d002a198c065809700ea004405683bd25ce366433d88f90d8e0a02042c015001a198c0658075026202140128091015a0ef46248654812335bc6b586d11ac902160068015019604c42e483d5031a0f0c1d4950f227d01a60068015019600d45d984e50ace459c0b54015810a00541b69037271207cc13781f0802b005400686c6802b00541108085072a01a40f58ad3002a02941b7800d0022141417d82770ce602ec0bb4069810a02941b792e9072a003400881d70b6a01a4588857d0076180c17d809108121142034c0a503ae16d40348085002a0e540068011036a32543358505161602ee08784bd03ea08fc05d410f8c860e54042800d002230942c8956b04660242052c085001a07cc0f8803f028201a42be81b4810b040400ac011002a18e42708504802b0034008808308be0054098847a802b020c301800d002203340f88395010a172c94c962500290216041800d019a07c403481f30282180c05289bf0022043c6cc903707860ef461f81f90f8e14ec042410f801a06d48568014819b0db40068526817708144e240918176022e06f87c68107004431c400d801a004431c8011001a0244066862e801b043c0a3808b001a105c041408b811608b495a4147828e21040ca810f0185051e0a3836f06da0094ac14147832a0e540ca8191021f06541169564814b029406140158952029403a80150f22141c1ec85d307ea0ef406f80bb05ba1f1a05dc4f10175005608784a9234a00540f98141036a01a42bc410f8952029403a810f00d2051c8d281b5072a55ac7d98840828f0294254879126da09e2087c0a5095221bc2bc857d0f2100560d780a50952016c44b8015021e119c2bc412d89de158a08cd5fb008503ee698818503a9038e2b180c2819b18e488c85e90c5102e605c84a9043502e60668535266602e2066c2a3019902e629a80b8819b038c01d8563019a17cc20280fb13ce04d207dc1af0136156c07094a92199038e01d81ff0a0e04d404e806113ce15fc8ea83b701f6052490180e122ce4f3a066c1af05c23ef420a80cd01c608d407dc38d01f5002609b81b70ac63ef400490d1019e0912004c1b70ac60e640d78fbd08ba01a45ec8c81076e461c00a814900d603841428009067213ec21b826481f7175c18c40b98ac6147c1e7812d26f902a644e80a900f205cc5778dd8815304dc04c82a3079e12f405c817301523aba05cc13701320a8c757813701320a8c1e78c0b097a04440548aef017232c2054c3ff020204dc06983cf18160264322815500ca044413b80cd0b26469c07d814f0b6a085c1bc8891071a52bc0548ffc81f702e454c960d196102e60108e771dca0124745407b8022227202ed275295e1b0a014caef1c0a37ac6cb8dfb06b237ca013c59906be059c651401182be004401382b100f600a402e852502223c5c303405d80f6009c15880290a4a244c008c011126a02e41aa807b0052009c158852500ba23ca05cc07b0052009c15883cd0a4a2cb4479405d8022009c158807b005202e416488fd00ba24d41e6898920f205e44c9814f06221e3205cc011262a0f3449a40118022533c299407b802226fa014c0270952141401384a91082198c61280a500520dac07d80e50ac24d9433782b100220bb405c8119076a031c5108065002e058c1ef817b00f61fdc81d8147126901ee57b802710824d9425482ed014a00a41b580fb002202e408c83b5018e0d5461280e50cc60ac4157807b1832459c0bd81010c4e05843f586d482c340ec4ab81478b3a08a208cc4a90cc6437203dc02705622104052802906d6004425482af0cc61b1c0db867f1a5e01ec80a4029804e4d9405382b1002200a413b85bd06b900a60148026810b0a4c042405990ea) (ReplayFast.packedGroup 6 0xc845db401d80de04d403081370046438c00e803925fa553c4c1832107e24c9a00ece730c1e012c01781112c0a107a00dc0651c2d001e0328e170156001c03782210b0a006475d807700360074b0285e9005e008c088837709e21b0491181870aaa140c7678f7300923d2200ec5e9005e008c02085670aca17140d7401b800e01bc18e833906820084b02801b003a4d0c6508b2701ee4ba200cc0190c05008608880971e8e14447a440198156019475d802101d601bc09a8e17045639cc061831d01e2006404b40c38046129c1bb4021805e030c23480ab00ca3aec01180e301d603bc1bb831d0236391c71b8021012d046e0118377063a0de4017846906723d2c08d8097809600bc0888096823758140108c1d01ef0c848ae40ef80de385c2db8135046a020a075c0650156030c8718e2481c701bc09b40c3805e14d403b80ab00ca3aec025806f004604441e780c31c4a06bc004831d067a36347a5801b012d030e011850707fa16fc09a8137030e03bc0ce80e12ab60dda004c02f0546007c29a80b90bee0022055c023113a019470b806f026a04dc4f381c480cb019403b81bf1d35025e9c691e080cb019400c9605003a01bc0118dd5060e05a2049c0d3005d0196032807780462272032c1c11d9201bc09b81b91d763754053802f0a6a012c08880770e1e430c011803700ca02640ba8645054609244df813916d23aac72e850d0a160d3437e847f0add019601782ef06160c1c72e85dd047a178c80484691f850146a57869c806704d4017872d0b21004e8d58012805f024c31c805100ca0054017812b241900be049863900ca005434d8023005e2abc01980f680cb00bc03f805180fa030c0498639018e01440118615056e4cb403284bd0bca03cc25b869f086e2b8c127801701560a6401b838a8127030c0498015086e01f4063802f0046097415b85150532493a049c3cb005f00bc163405180461564071402f8186008c1bf40158c063b5400a846506920054235846f1dd6357475c80eb1d2900560098145002a0ffc76a8435005e102a00aced50026051400a8143059900560a18013028a3b5400a809302223eec6dc8051046e0cbc3d091130c72046c28085210842182c7ed401580263b540a2802309122ecc7dd85630a0214847ed8147002a025c9918f3f064a4d320a3c023002605142448bb31f76158c280805b2d1e438c79f829d269a0c748d441458046147c0714093802623ec011856309b20cfc0e7402f87fe180c23782ba802b3e7c21a8f96802704b400a889d005e04b40098e250c060aec15e805f253648b475381bb1bc500be0618145005e12f404986a10f7a1a7a049c013059d00be0968145026600bc02f8092828b0aec009c12d0026050e0a185590b724ad20a1c0c70185004e0968013012a04b60a1812d0c4e0b5c66c80250c4e01f422984591f8e31ac0a28025028d051629e8562825b0514696812d21ca0e0c680412d828a34b40a18aa91a3601f40a5835b0bd204b20a5c14305da00940a541459daa05140a6844d1d710536220814300fa17a4872814d18a604b60128239041618e40968c5e829b009487282ed029714642734145889a050c01283dd028a051e44e8f5507c105160a180250ac6321c16b807d0a79050e13a81b3028605140a3900d08ae34b20a3c45b08aa346a0a2c2750366050c0f78d228287050c2ac844905da43920a1c5a30749048e006889c809f183c02782ac81d71a4c09185c6815f56ac438409786aa00cc0188025012e0a34111889101d602bc181413f806a00fc7de84e28263031c2c2411b8022038a087c10f00f2237a087c01101f3535444e40f18a0e067206cc0d90a7103a63bb872481b31f3c83540cd82b62272065c339062a0dda064c3db0879031e012856281773da40c58f72816f0804055927d092d0296058840500f9024e0118092813b05cc042caef1bbd020e04b8083070e0e3c1fc4083887609dc1618603001a027404283bb077a2b0ca5480e1001e00ec0528083035902966f1843b04ee180c006889d02b229b432685490056019c5cd4085887609dc1618603001a027404280e1142e00ec01c83f9014a019c5cd85ca814b00341ea91a9113a15241ba960b2a02092c35183a70c52149a042c43b04ee0b0c9f494c901f2503406383f9072202141519377052102161fc83d5072210ec2b98603001a0dd404284bd173602940a68307165e0efc29986490795029628f81ae810b10ec2b9860322d60f3c10984e905224d0c2f583fb029a485c31240838c92147c03f40678426110a013c13f038e048c01340538b86037c05194c88047008c012c4a901060094254807d002a06540a983cb05f614241d98b6b08b229da012c4a9002201f400a81951d96014c0cf8b7102a600941e540238022003430e4015801a00443778013802a16ec00940158cc6014c76a40138022180c254819f1da90036033809700ce0054254800d0aae01f40428023014a004c0ee81448027004400680150952019c2ab807d010a008c0528013016e0c7c88e40b7801a005425480670aae01f40428023014a068c0a940a582a22ebc1d983930a65008e04280150aae008c00984a9001a004404481dd23ba02941a884810aba186c56a40a5802a12a40748085801a008c00a84a9002206dc0cf8085011203c423840898c72)))) (q (q (ReplayFast.packedGroup 6 0x21d434b80728033000400894130af1005e00080112a6a025402d813d011a108c17c85351451005629a9510801f09dc3fa400999020cea003c0010b12162c2c1920301ae00ec3364005812a000600080210032001400a86031daa04d42d48029003e1a548b54005800a006400082770046227400e84f1086e043c29c8023113a23cc1d58367207a0362002c021003200bc324862f0d320aa2000c02f04e2142427280190002139c231869b01320edc19584f10b8a008c44e801d126a2f241bd40018a1213940028019005e17140108023001222741388001001e021c1b182ab026e00b40158051007200dc34e84f502de47142c68b730a820112002c509005e03cc24392270269000600c850909ce1394017801700561194195800500661a5c8a080190cfe00bc0888007068e1e8488980210002369c7718eaf1cee3afc247804e800301040008d9b17fa3a12000c0011b4230bc738400186b200042478da880833aa474183591b3d001600c867f005e044428484e5002e00ac2328007068e1e84823832b0b8a008400484b902561a7402095dd238a48dc89f8273000615c40028ea91d063acc737829f17b9001608880190cfe0084003802f068e1e8c85180050f4e1f4c2ed85f0800b3abc6aa80051c4e3afa020c0190a1200bc27384f10b8a00840118009113a007412b826c805700840178135096e11d200bc02f04e2005c00c850909ce13c427280210046002444e941f005600cc14d869d08ca109409b804101c247145ba825f1f960de40548f951ea63e94679813b1e79011600c867f0046227401781110a8e17f42f887d10ef60d1c76840418402505c32c8653073500ae2848019283e00bc138801709ce13942e280210046002434b8099076e4754016802b0082038416940418d2e08042788509004645341e0858d021205242798f0b24ee317c1208b2f087900b60178135097a11d2010c019001200bc2848271030e4ddc8b384150bd251fc2f7869d004213942358099026a04dc1db80f30972005c070914d24d24f3a010c019030e00240178415079217a42ba84370042108c236820d1172027a010c019030e002420a85cd0b921b0c1e484370bd2459c0e44019804200bc29a84230c5e11b42ff856109aa0064928820d01fe021c45c91cc8053336474a8eb9024a3bc2010c021002a04d4004801d026e020c05385090806008c44e893511e61f2429c40218dde00740118021035e40dc3348029013a2272015cb1f22820a6a010c029004600240178021008200b40b980990ac201141ba919518f202f4125802a808b05cc35b889c805b00a481b80230059010601080090b9630349d881a7227e1b0c32f80330256010481b853280830ef401181db012255341ba839f06a500860148009026a04dc01080410546019c07a83a08083008c0209037005b1b1c0168002808300bc011817301320cea016c0f90325008601480210cd240dc1344029801200bc138850904ee164c1f38b750b960262010c02304d240dc0b980cd1bbd0026017850904e20bb405b85d3025e49f401081350012117423184bd084a5084014865107422712014c6dd09e6082a004c509005e174c010827105da04bc93e8481016e0a6c0148405001219d43388c5f22120baa004c02f04e214242e982ed025e120414d80cf004204d407f80290546024c234801d00121224088800706ae1ea438a8f31176e32d44e283d3005e044434986911e661834692402985da5084976847480430b6c017401f802a00bc22e84630b51007600f8575004642b4283802f21ba2be4ad880fd162602d4261846708c239940ef80cb003a11946e9961109f23a5a00fc02f004615942e290dd15f256c407e8b1308ca11bc065801d0a45006600c82210b0a17a400f81870acd007e010801f0b8a00ba00fc02f003e008c7de8a20804304d411085850bd200bc39e80b109a6018405b820a803f1614017804d030e288200dcfbd035a159c0c74007800e3b242a88076803315849284007800e332c00c802f0a6a14ca00cc02f002a155c0498087003214d40ce801b06aa007c81b83d509e2011490f907701320bfc89f401f9c2e0d9c123401b805e00540438557033a024c235846f00323aec70b8eab1d9601542ed8601003619fc2f889350f9a060417e401b802a1bbc0178015004640dc2788099003605cc2c990950b95006e2da90370126008c01081148033006474d8023005e006400d8535002a155c0ef8093005204ac2c7801f04462c440d7401f8a7e40dc00f4029804600bc00c801b0a6a00542ab81df012611bc040801d00523f2c1db853e805340dc1ea91250cd200a200ec223234a06ba00dc093075e0b7a00cc0071d760064011802f0a6a032c237801b003a04dc07b954e803b00bc23790e319ba015c307846919ea3974150813701a604d44f38caf003a1e5420e401d8bc6263200cc02f1d7600640698e5d0a6a008c065801d010e11ac0f08141162606bc18e833d00420de47558e731d960bbc016825b23c100861b485b5003f2bbc3348dfa803b001c6654019805e0e6429a80070036008c0658019026e04cc00a8081010e11ac2ab84370666083c19884b90619006e0178203040231e45474019a61e3b42003cebb005e01bc05580770032001c09a8137003600741e78009054607fc115801f0172) (q (ReplayFast.packedGroup 6 0x17ac2f2943707b60afc2ec80df01f5004e00580090cf204140858015005a007c00b80130915005e000811f0022006444e84370f8e005cafd80de803f000401680150012042c08280110016006433c837706f2007c21b95fb0115007e28484e70916118c01e82d8803714d47de401980020c6a00ac4f1001219e434f800b00460062005c009215a000430184f10016002433c8011002a099c00d8b512b4a0234a4594b905260de434d941721061a94113401b802a0074301801b003e0d0c145401f8036002400a86790e5e195c000860309e2002400e87990cf22aec0088513001647ec21186370b4e19dc1bc401d801219e42848f070cb6007a00dc603001219e4284801b0d36007400fc06b23f649ba00ec60300361a6c4df8011113a151400e8603002a13c4004801101ce0ddc0d781c2803b000430184f1001200543cc914d0022144c13386790b223a7490983788037002433c80110d3a040444e8505027e2c2a00ac3950002007400a8101001219e42848011113a007c00d878f26f9007e2a785452aca26fa00dc0092a1e004444e8015003a006c30184f1003e108c21680210226009a010c01106f23f2c7d48cef08b23e8200fc0092a1e004444e801d002a180c278801f0216009c0898fcb0041009e00080ad1aa5008600089bf00220de403a8cef1ae20484189401f801219e42c84015801219e400a80e50b2100560008011012a007400d846100be522c2ae889d0c0613c421189bf0a8a54d409e806f00121cbc02e801f2bbe047c00a80ae803f15143f880bb1eb6100424889608037000400486790022006a00ec0090cf2195c0008011003a119c04a401d80020044301869b23f601ac44e84f10016007431b854f095e0b142f5811f109e21d413d8e5d091e3c6200ec0010022180c34d91fb00d6227421189bf0a8a00840008011113a3644104887525fa16bc7de80268017180c00486790016185432b400b8002002433c80110016187c00dc221098a098c04a400b89e2002c00486790a12004400d82e5098209648f983770446087a00dc00109e2002c2e485d10a12002433c80110c461094215842f012a01f40808591096e006caf0828101920dda005d0ad001300240238011001613c41ec889d17e205cc3348aef1c15002e0048047003a002c489401d80160044538400b803a002c004810313aa002c004810300222db4447401d8012011c479400b8002004403d80150012011c0058b290e66205200ac0011109002e0008864801300241ca80010012007c32d82ed28421424240928115aa002c33a80a501aa005400e80c702a610b428a8106803b00242dd84f100f614d4015400b8cea1a648fc84690b45002600f80290012002c27883bd003a00bc2ca8037008213dc00085c300a600e42bb4041800200bc00a801f001613c400485950526014cab68840806f13c499685eb241100be000801f001613c435186590012005401783cf054610541848d31005900be00484bd001613c400a956d005b0004420401d8c42002e00f8011002a2274016802f05960f04004800b006e00bc0168011113a007c00a801d059626fc29a84bf079500de00085090d3216542739489251e004e231801280170004008800b0aa6036c3e38c4f10ea10541e7859500e500be01685370012004444e801f002a14240fe827705ce0d941f780d10182053c34c8697229a00dc1aa83792bf605942a983cf02a6105429a85cd137e13d42c6856b097218d4017403780120fbc34b8699003e0b9c060827706ca0f140168011113a005432395fb0aa60f3c9bb8c39052100b600480150c061a6400f810108ee002400a80110c061a6444e9565005700744df40098002004400a802b005a18bc28286570b2209dcb0c95a302e2002200ec001003900ce53789aa805b0004016802b0022227429a89bf003b26ac543801d14de575a00ec01d073a2c8a017c001105d00b601584f1017e1884231848a80570004016802b0052007c28486030c6e0a2c2f5829309aa2b52016c00100560bd40148011113a007c00a867f2362031c31b91f90bd61964257802d2356154c28a851d005e01f409684370f322cbc24c843d15fa3f2c31a8e9b054e21d2017c001003e13c41de948905d100b6014802b23f2005403f402b803e005401583cb018a02fc008889d1eaa12fc2af402b802a040420780012c321642014c0150b9219d40158029034210ac06382b28057000433a85c9002a52b4a929619082900a600085090c26185426084c52326160cb0c82c1256604c2011c6750ba213c405f869f0c5a49d416883c6803f007c17b8001003e210400085c301be00543e3402180f2037a00fc0012b9626ac26f801d92562a1c98a40198a1252bc2f285d5265a49e200bc6691f963d4a00ac00100220254a0985090032119435d801d002e00544df889d00de131432784870cea450400f9561233600840c08934804300041e285370042575c7074021937e004444e8bc90b3a00844df859d044a1d1c39a81cd03a2053c4488223281248dc1a74021913a0d541b0401f80020044a0980950032119428486bb08d60004262928f08761a5c0398fb310e9007600080112826025400c84650a124a3c27884e6803300040088019012a109ca4594131f66000400880950032023c213948b0aba180ca0985910002) (ReplayFast.packedGroup 5 0xe22012c5df00ce3b2a006c02d004a535444e800d237e0152003c065000e332a012c3e300660f3452f889d0c8600941f180330a9a3b82016c5bb005a00ca038c4070ab900b6a6a812280130024016406d842200b2035d4cb0059001e00384d10059019e26e802c80cb01c40164001800208ba031c0070c39017e00094e480bb001c8c2405b800206aa02cc0012ad5015e0008c0880ab52cc01640538f8e00b2028c0012b49013ea9e802c809b000494d404b80024582024c1170059011e26b802c808b001c33e4043800e172a020c00101b900f600389688073001c51b403785aa00b2019c0070ddd00ae0fe802a805f008c2c7402ba0b2010a014c509000e0bb437784e6804f009444e4023800229e2010c0070111007e1dc83a2803b001c31f401b800e460a00cc0071389005e00388f0801b003452840158d4e4d9a009c0070c71004600080ec80170f440bf4009823a0eb488f88030f0a2cec44e94cf052a0f9447340078012001c00585c300c5002e0008007003a0a0c00485092a2a19e493782ed0016004455d815c80230024003931f0022006c44e4007801219e4003801304a242ca009c0010012001c13380a300222274082810b0026005400b869b24260b2a00bc009001619e42848b9b09cd005600482770231004e00080090216041400387990146004444e800b0cf21a8439784370516196429a81190012004429980a107820b2a003c001002222740058537001219e42848013017e001c072810d002e037c00c8355003e01bc04a9535002a14d409e84c1137e11f405783050166577c5598d4f1a82049c276850d01d1007e004800b0cf2004c05f8007021a005c00080df0022007c44e401980020024003810d0cf2004c05f8011002e037c44e800b0032007e056801b1aaa354464f853508b1006e4df8033126900660008011113a002433c8013017e001c00b8019021656949148317238a1a7200cc0110595005e0008009000e042c082810d0cf2004c05f80110016006400b81130b1e48a41f7869d0002004444e8fcb051614d40fb8313137d005e000801904ee07f40048007020a043433c8013017e004444e800b042a1b2cac990db079e005c00080d7062201b4a83401984ee0024003810b020a19e400980bf002257ec1bc4007801219e4005850900221f842628015000e139a00ac00108ca0252003c0010012002c85680110cf213142a98509098e121c00980bf113a005486d80df01ba001c04d80178762006c2af40158012002c33c84c5000234c443a8059002a117403991c504ad005614584ae80270004008800b001219e400c80130fc2131423186150c6e))) (q (ReplayFast.packedGroup 4 0x1942a785df03a6005a000c00b000224d2002c4c9001601a2000c00100120fdc1034001801246940db8001000a017c10a8070800300248d283f705860f64a4a91dd036e001402b805f00a200d40068043001e33e40008d56801f00248d281b7000a477402b805f07b25254028803505721ba4856800e801b00248ee81b7001a260415c86e9001f0aa400d862e801b00241fb80391376013c472400980160024007803d06ce452c0354009805253540068008801f535400688e8801323a400b800911d9003613b801c801700640068277004a00dc02a800b0876003c9758032801f004433284810956060428081fd043a003c59c820b002a3882007d1872086109c304400b80aa1404008821d0016003c19b802e801f060404d86691c41002e02a81810a8a140413b821d029e002c007802300de00c40e68731207621c407285051c2e1194024864f1a82121c0204023843a0154280800b001e06040168e171966011c0368a50801f00447de80230282003a005c0550b3a15140a7800b005a06042808011043a0f1402681af1f7a461c5ea842700c2193c2628589090a00ac022805d082a11e2026c2770a0a385c0238a51148201b41ea83f519660134265405584ee17144df4037801a004444e400d801a23ca012c01900260092016c367006e) (q (ReplayFast.packedGroup 3 0x3c00240158002014a008c009001a16d400781b700220004271839500b6014a008c39500120f64a4a91a500020034271800f0b6a06dc0298059009600ec0d881010c52004a007c00f0cd2002400685b50109003e81b8008801b00340328001001e01f40108ccb14ee477c01f94031eaa18c4179400f801a01942a780011999003600080150012003c006903700090036004800d00da0004178400f801206dc1fb8173001247740a091a500c206dc008800f0002005629a8128801f00248ee8141234a01841fb8001036e003c63b801500260f3c28f81a8802b00240db8011a06e06c2007c00907ee00360db81728017) (ReplayFast.packedGroup 2 0x180630002009a001c1230003002400880010a6a26fc007800d0b6a1b1c001801f0325000600880c7001200148ee80110a4200342da801300060004367800a800301940008cce800b00540088001000a14d4032807d004229dc01d85290546001c3188152800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36556 : (runProg 6 (evenMask 217) (s36556,get4 s36556 0) p36556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u42 := (R (R (R (R (R Z5402 u20 20) u63 63) u84 84) u106 106) u127 127)
  have u62 := (R (R (R (R (R Z5417 u20 20) u63 63) u84 84) u126 126) u127 127)
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7801 u104 104),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5521,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u42 Z1723 42),Z6494,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2578 49),(R Z7275 u58 58),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z174,Z4907,Z174,Z174⟩,⟨Z1119,Z5980,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6658,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2841,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z340,Z5104,Z340,Z340⟩,⟨Z1344,Z6142,Z1344,Z1344⟩,⟨Z2189,(R Z6847 u64 64),Z2189,Z2189⟩,⟨Z3321,(R Z7502 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z519,(R (R Z5330 u20 20) u84 84),Z519,Z519⟩,⟨(R u29 Z1474 29),(R (R (R Z6340 u16 16) u58 58) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z7003,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3615,(R (R Z7675 u58 58) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4767 u63 63) u127 127),(R Z7826 u64 64),(R u1 Z39 1)⟩,⟨Z742,Z5587,Z742,Z742⟩,⟨(R (R Z1791 u33 33) u39 39),Z6542,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4960,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,(R Z6018 u58 58),Z1158,Z1158⟩,⟨Z1967,(R Z6723 u104 104),Z1967,Z1967⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7439 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z366,(R (R Z5189 u63 63) u127 127),Z366,Z366⟩,⟨Z1365,Z6194,Z1365,Z1365⟩,⟨Z2225,(R Z6866 u58 58),Z2225,Z2225⟩,⟨Z3385,Z7532,Z3385,Z3385⟩⟩,⟨⟨Z554,(R (R Z5363 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1498 93),Z6376,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7073 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3689,(R Z7705 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4798 u20 20) u63 63) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R (R Z5679 u63 63) u127 127),Z927,Z927⟩,⟨Z1825,Z6578,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z7344,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z5015,Z281,Z281⟩,⟨(R Z1199 u88 88),(R Z6056 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6776 u58 58),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3041,(R (R Z7456 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5221 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z6258,Z1396,Z1396⟩,⟨Z2249,(R (R Z6917 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3458,Z7599,Z3458,Z3458⟩⟩,⟨⟨Z574,(R (R Z5408 u20 20) u84 84),Z574,Z574⟩,⟨(R u93 Z1531 93),Z6412,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7145 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3758,(R Z7743 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4850,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5803,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1848,(R Z6616 u104 104),Z1848,Z1848⟩,⟨(R Z2782 u126 126),(R (R Z7405 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z298,(R (R Z5073 u20 20) u84 84),Z298,Z298⟩,⟨(R u93 Z1281 93),(R Z6090 u58 58),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2051 u39 39),(R Z6818 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z486,(R (R Z5284 u63 63) u127 127),Z486,Z486⟩,⟨Z1425,(R (R Z6310 u16 16) u80 80),Z1425,Z1425⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6951 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3531,(R Z7653 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z605,Z5458,Z605,Z605⟩,⟨(R Z1604 u127 127),(R Z6446 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2529 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3823,(R Z7771 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4736,(R (R Z7805 u58 58) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z693 u16 16) u46 46),Z5528,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1754,(R Z6504 u104 104),Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z7282 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z4926,Z182,Z182⟩,⟨Z1139,Z5992,Z1139,Z1139⟩,⟨Z1924,Z6676,Z1924,Z1924⟩,⟨Z2847,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u103 Z344 103),Z5118,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,Z6154,Z1348,Z1348⟩,⟨Z2199,Z6851,Z2199,Z2199⟩,⟨Z3337,(R (R Z7509 u58 58) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z536,(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127),Z536,Z536⟩,⟨(R u93 Z1486 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z7011 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3632,(R Z7683 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4773,(R Z7840 u58 58),(R u1 Z43 1)⟩,⟨Z750,Z5608,Z750,Z750⟩,⟨Z1799,Z6552,Z1799,Z1799⟩,⟨(R u60 Z2645 60),(R Z7308 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z255,Z4970,Z255,Z255⟩,⟨Z1169,(R Z6026 u64 64),Z1169,Z1169⟩,⟨(R Z1971 u104 104),(R (R Z6749 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z5196 u20 20) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1375,Z6206,Z1375,Z1375⟩,⟨Z2235,(R Z6871 u58 58),Z2235,Z2235⟩,⟨Z3399,Z7537,Z3399,Z3399⟩⟩,⟨⟨Z558,(R (R Z5369 u20 20) u84 84),Z558,Z558⟩,⟨(R u29 Z1502 29),Z6384,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3696,Z7712,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4803,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z934 u81 81),(R (R Z5704 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1829,Z6588,Z1829,Z1829⟩,⟨(R u62 Z2749 62),(R Z7370 u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z286,(R (R Z5028 u63 63) u127 127),Z286,Z286⟩,⟨Z1209,Z6064,Z1209,Z1209⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6784 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z3049 u124 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z5243,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z6280,Z1407,Z1407⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3467,(R Z7610 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z581,Z5421,Z581,Z581⟩,⟨(R u29 Z1554 29),(R Z6420 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3763,Z7748,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z5859 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R Z6624 u104 104),Z1858,Z1858⟩,⟨(R Z2786 u126 126),(R (R Z7409 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z314,(R (R Z5077 u20 20) u84 84),Z314,Z314⟩,⟨(R u93 Z1293 93),(R Z6098 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2055 u39 39),(R Z6823 u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7477 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z497,(R (R Z5309 u63 63) u127 127),Z497,Z497⟩,⟨Z1440,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1440,Z1440⟩,⟨(R u45 Z2302 45),(R (R Z6974 u88 88) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3546,(R (R Z7660 u88 88) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z612 u80 80),Z5469,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6458 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7233 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3854,Z7776,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4750 u63 63) u127 127),(R (R Z7811 u64 64) u104 104),(R u65 Z24 65)⟩,⟨Z715,(R (R Z5541 u63 63) u127 127),Z715,Z715⟩,⟨(R Z1761 u97 97),Z6520,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2602 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4939 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1143 u88 88),(R Z6000 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z6696,Z1937,Z1937⟩,⟨Z2856,(R (R (R (R Z7431 u16 16) u58 58) u80 80) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z353,Z5144,Z353,Z353⟩,⟨Z1354,Z6162,Z1354,Z1354⟩,⟨Z2210,(R Z6856 u104 104),Z2210,Z2210⟩,⟨Z3353,Z7516,Z3353,Z3353⟩⟩,⟨⟨Z543,(R (R Z5348 u20 20) u84 84),Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z6354 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z7017,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3641,Z7691,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4784 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z5638,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1815 u97 97),(R Z6560 u58 58),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2675 u124 124),Z7314,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z263,Z4979,Z263,Z263⟩,⟨Z1187,Z6038,Z1187,Z1187⟩,⟨Z1975,Z6758,Z1975,Z1975⟩,⟨Z2942,(R (R Z7448 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5202 u20 20) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R Z6222 u58 58),Z1388,Z1388⟩,⟨Z2239,(R (R Z6886 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3432,Z7550,Z3432,Z3432⟩⟩,⟨⟨Z562,(R (R Z5377 u20 20) u84 84),Z562,Z562⟩,⟨(R u29 Z1506 29),(R Z6392 u58 58),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7088,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3716,(R Z7724 u58 58),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4815,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5724 u63 63) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1833,Z6596,Z1833,Z1833⟩,⟨Z2763,(R Z7387 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z290,(R (R Z5053 u63 63) u127 127),Z290,Z290⟩,⟨Z1216,(R Z6072 u104 104),Z1216,Z1216⟩,⟨Z2043,(R (R Z6788 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u60 Z3062 60),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z460,Z5258,Z460,Z460⟩,⟨Z1411,(R (R Z6294 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3495,(R Z7637 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z590 u16 16),Z5432,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1565 29),Z6428,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3795,Z7754,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z159,Z4870,Z159,Z159⟩,⟨(R Z1091 u81 81),Z5958,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1865 u104 104),Z6632,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7414 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z329,(R (R Z5084 u20 20) u84 84),Z329,Z329⟩,⟨Z1309,Z6116,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6833,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5316 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z6326 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6985,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3570,(R (R (R Z7664 u58 58) u88 88) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5480 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1639,(R Z6468 u88 88),Z1639,Z1639⟩,⟨(R u113 Z2555 113),Z7259,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3864,(R Z7784 u58 58),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4754,Z7818,Z35⟩,⟨(R Z721 u80 80),Z5572,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6534,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,(R (R Z4946 u20 20) u84 84),Z194,Z194⟩,⟨(R Z1147 u88 88),Z6008,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1948 u46 46),(R Z6710 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2871,(R (R Z7435 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z359,(R (R Z5164 u63 63) u127 127),Z359,Z359⟩,⟨Z1358,Z6180,Z1358,Z1358⟩,⟨Z2220,(R Z6861 u104 104),Z2220,Z2220⟩,⟨Z3373,Z7524,Z3373,Z3373⟩⟩,⟨⟨Z547,(R (R Z5357 u20 20) u84 84),Z547,Z547⟩,⟨(R u93 Z1494 93),Z6364,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3647,Z7698,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4789 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z5654,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1821,(R Z6570 u104 104),Z1821,Z1821⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7334 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z270,Z4991,Z270,Z270⟩,⟨(R Z1195 u88 88),Z6048,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2019 103),Z6769,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z406,Z5211,Z406,Z406⟩,⟨Z1392,(R (R Z6236 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u42 Z2243 42),Z6901,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3452,Z7578,Z3452,Z3452⟩⟩,⟨⟨Z567,(R (R Z5386 u20 20) u84 84),Z567,Z567⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6402 u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2482 u104 104),(R Z7136 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3737,(R Z7738 u58 58),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5757,Z980,Z980⟩,⟨Z1837,(R Z6606 u104 104),Z1837,Z1837⟩,⟨Z2773,(R (R Z7401 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z294,Z5062,Z294,Z294⟩,⟨(R Z1226 u20 20),Z6082,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2047,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2047,Z2047⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u42 Z472 42),Z5268,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u60 Z1417 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2275,(R (R (R Z6943 u16 16) u58 58) u80 80),Z2275,Z2275⟩,⟨Z3501,(R (R Z7644 u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z595,Z5443,Z595,Z595⟩,⟨(R u93 Z1582 93),(R Z6438 u58 58),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3813,(R (R Z7767 u58 58) u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4893 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1107,(R (R Z5972 u16 16) u80 80),Z1107,Z1107⟩,⟨(R Z1869 u104 104),(R Z6644 u58 58),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z7418 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z333 103),Z5092,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1335,Z6132,Z1335,Z1335⟩,⟨(R u42 Z2151 42),Z6842,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3317,(R (R (R Z7486 u16 16) u58 58) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z511 u106 106),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6332 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3594,(R Z7668 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5505 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6478 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,(R Z7266 u104 104),Z2574,Z2574⟩,⟨Z3874,(R (R Z7795 u58 58) u64 64),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R (R Z7802 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5522,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u33 33),Z6496,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2579 49),Z7278,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,(R (R Z4920 u63 63) u127 127),Z176,Z176⟩,⟨Z1120,(R Z5984 u88 88),Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z6660,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2843,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z341 103),Z5109,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1345,Z6146,Z1345,Z1345⟩,⟨Z2191,(R Z6848 u104 104),Z2191,Z2191⟩,⟨Z3328,(R Z7503 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z522,(R (R Z5331 u20 20) u84 84),Z522,Z522⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6341 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z7004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3618,(R Z7676 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4768 u20 20) u84 84),(R Z7830 u58 58),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z5592,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1796 103),Z6544,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4962,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R Z6020 u58 58),Z1160,Z1160⟩,⟨Z1968,Z6724,Z1968,Z1968⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7441 u16 16) u58 58) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z369,(R (R Z5193 u20 20) u84 84),Z369,Z369⟩,⟨Z1368,Z6198,Z1368,Z1368⟩,⟨Z2229,(R Z6868 u64 64),Z2229,Z2229⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩,⟨⟨Z555,(R (R Z5364 u20 20) u84 84),Z555,Z555⟩,⟨(R u93 Z1499 93),Z6378,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3690,(R Z7706 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z4799,Z88,Z88⟩,⟨(R (R Z930 u81 81) u84 84),Z5693,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1826,Z6580,Z1826,Z1826⟩,⟨Z2731,Z7346,Z2731,Z2731⟩⟩,⟨⟨Z282,Z5016,Z282,Z282⟩,⟨Z1203,Z6058,Z1203,Z1203⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7458 u16 16) u58 58) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5224,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z6262 u104 104),Z1400,Z1400⟩,⟨(R u60 Z2250 60),(R Z6920 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3460,Z7601,Z3460,Z3460⟩⟩,⟨⟨Z575,(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),Z575,Z575⟩,⟨(R u93 Z1532 93),Z6414,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7146 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3759,(R (R Z7745 u58 58) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),(R (R Z5810 u63 63) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,(R (R Z6618 u58 58) u104 104),Z1852,Z1852⟩,⟨Z2783,(R (R Z7406 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z299,(R (R Z5074 u20 20) u84 84),Z299,Z299⟩,⟨(R u93 Z1286 93),(R Z6092 u58 58),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u39 39),(R Z6819 u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z488,Z5298,Z488,Z488⟩,⟨(R u60 Z1426 60),(R (R Z6312 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6952,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3536,(R Z7654 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z606,Z5460,Z606,Z606⟩,⟨Z1606,(R Z6452 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3824,(R (R Z7773 u58 58) u104 104),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4737,(R Z7806 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z5531 u63 63) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1757,Z6506,Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R (R Z7291 u58 58) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z185,Z4933,Z185,Z185⟩,⟨Z1140,Z5994,Z1140,Z1140⟩,⟨Z1925,(R Z6680 u58 58),Z1925,Z1925⟩,⟨Z2850,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z5126 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,Z6156,Z1349,Z1349⟩,⟨Z2204,(R Z6853 u58 58),Z2204,Z2204⟩,⟨Z3339,(R Z7510 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z539,(R (R Z5341 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z7013 u58 58) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3633,(R (R Z7685 u58 58) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4775,(R (R Z7841 u58 58) u64 64),(R u1 Z44 1)⟩,⟨Z767,(R (R Z5616 u63 63) u127 127),Z767,Z767⟩,⟨(R u103 Z1808 103),Z6554,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u20 20),Z7309,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z256,Z4973,Z256,Z256⟩,⟨Z1170,Z6030,Z1170,Z1170⟩,⟨(R Z1972 u104 104),(R Z6752 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,(R (R Z5197 u20 20) u84 84),Z380,Z380⟩,⟨Z1376,Z6210,Z1376,Z1376⟩,⟨Z2236,Z6872,Z2236,Z2236⟩,⟨Z3408,(R Z7538 u64 64),Z3408,Z3408⟩⟩,⟨⟨Z559,(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127),Z559,Z559⟩,⟨(R u29 Z1503 29),Z6386,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R (R (R Z7079 u16 16) u58 58) u80 80),Z2435,Z2435⟩,⟨Z3708,(R Z7715 u58 58),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4804,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z5713,Z936,Z936⟩,⟨Z1830,(R Z6590 u58 58),Z1830,Z1830⟩,⟨Z2750,(R Z7375 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z287,Z5042,Z287,Z287⟩,⟨Z1210,Z6066,Z1210,Z1210⟩,⟨(R u103 Z2029 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5246 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,(R Z6282 u58 58),Z1408,Z1408⟩,⟨(R u42 Z2255 42),(R (R Z6935 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3488,(R (R Z7611 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z585,Z5422,Z585,Z585⟩,⟨(R u29 Z1555 29),Z6422,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z7176 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3764,Z7749,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z6626 u64 64) u104 104),Z1859,Z1859⟩,⟨Z2787,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z5078 u20 20) u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1299 93),Z6106,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2056,Z6829,Z2056,Z2056⟩,⟨Z3310,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z499,(R (R Z5313 u20 20) u84 84),Z499,Z499⟩,⟨Z1442,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1442,Z1442⟩,⟨(R u45 Z2303 45),(R Z6975 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3547,(R (R Z7661 u88 88) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5472 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6460 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7235 u58 58) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3858,(R Z7779 u58 58),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4751,(R Z7813 u104 104),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z5542,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6522 u58 58),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2603 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4940 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1144 u88 88),Z6002,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,(R Z6698 u64 64),Z1940,Z1940⟩,⟨Z2859,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z354,(R (R Z5147 u63 63) u127 127),Z354,Z354⟩,⟨Z1355,Z6170,Z1355,Z1355⟩,⟨Z2212,(R Z6857 u104 104),Z2212,Z2212⟩,⟨Z3357,(R Z7519 u58 58),Z3357,Z3357⟩⟩,⟨⟨Z544,(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127),Z544,Z544⟩,⟨(R u93 Z1491 93),(R Z6356 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z7019 u58 58),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3642,Z7693,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4785 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R (R Z5642 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,Z6562,Z1818,Z1818⟩,⟨(R (R Z2676 u84 84) u124 124),Z7318,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z267,Z4980,Z267,Z267⟩,⟨Z1190,(R (R Z6041 u16 16) u80 80),Z1190,Z1190⟩,⟨(R Z1976 u104 104),(R (R Z6764 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7449 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5204 u20 20) u84 84),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1389,(R Z6224 u58 58),Z1389,Z1389⟩,⟨Z2240,Z6891,Z2240,Z2240⟩,⟨Z3433,Z7552,Z3433,Z3433⟩⟩,⟨⟨Z563,(R (R Z5378 u20 20) u84 84),Z563,Z563⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6394,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z7118,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3719,(R Z7730 u58 58),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4817,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5742 u63 63) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1834,(R Z6598 u64 64),Z1834,Z1834⟩,⟨Z2764,(R (R Z7398 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z291,(R (R Z5057 u20 20) u84 84),Z291,Z291⟩,⟨Z1217,Z6074,Z1217,Z1217⟩,⟨Z2044,(R (R Z6789 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u60 Z3072 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z465,Z5259,Z465,Z465⟩,⟨Z1412,(R (R Z6296 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3496,(R (R Z7640 u58 58) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z591 u16 16),Z5434,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),Z6432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3799,Z7757,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4872,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,Z5962,Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z6636,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2817,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,Z6118,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z6836 u58 58),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7483 u16 16) u58 58) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z5317 u20 20) u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1462 u124 124),(R (R Z6328 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),(R Z6989 u58 58),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3572,(R (R Z7665 u88 88) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z617 u80 80),Z5495,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1645,(R Z6470 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R Z7262 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3866,Z7785,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4755,(R Z7820 u58 58),(R u1 Z36 1)⟩,⟨Z722,Z5573,Z722,Z722⟩,⟨(R (R Z1787 u33 33) u39 39),Z6536,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4947 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z6012,Z1148,Z1148⟩,⟨Z1956,Z6714,Z1956,Z1956⟩,⟨Z2877,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z360,Z5178,Z360,Z360⟩,⟨Z1359,Z6182,Z1359,Z1359⟩,⟨Z2222,(R (R Z6862 u64 64) u104 104),Z2222,Z2222⟩,⟨Z3375,Z7525,Z3375,Z3375⟩⟩,⟨⟨Z548,(R (R Z5358 u20 20) u84 84),Z548,Z548⟩,⟨(R u93 Z1495 93),Z6366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3649,(R Z7702 u58 58),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4790 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5662 u63 63) u127 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1822,(R Z6572 u104 104),Z1822,Z1822⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7335 u88 88) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z275,(R (R Z5001 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1196 u88 88),Z6050,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2021 103),Z6770,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z5213,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z6238,Z1393,Z1393⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6905 u88 88),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3454,Z7579,Z3454,Z3454⟩⟩,⟨⟨Z568,(R (R (R (R Z5389 u20 20) u63 63) u84 84) u127 127),Z568,Z568⟩,⟨(R u93 Z1527 93),(R Z6404 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7137 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3738,(R Z7740 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4837 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5778 u63 63) u127 127),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1838,(R Z6608 u104 104),Z1838,Z1838⟩,⟨Z2776,(R (R Z7402 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z295,Z5064,Z295,Z295⟩,⟨(R Z1227 u20 20),Z6084,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2048,Z6809,Z2048,Z2048⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z5276 u63 63) u127 127),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1419,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1419,Z1419⟩,⟨Z2277,(R (R Z6944 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3505,(R Z7645 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z599,Z5448,Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z6440 u58 58),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3816,(R Z7768 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4900 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1108,Z5974,Z1108,Z1108⟩,⟨(R Z1870 u104 104),(R Z6650 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2832 103),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z334,Z5093,Z334,Z334⟩,⟨Z1336,Z6134,Z1336,Z1336⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6843,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3318,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z512,(R (R Z5327 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6995,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3595,(R Z7671 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5510,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6480 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7269 u58 58) u104 104),Z2575,Z2575⟩,⟨Z3875,(R Z7797 u104 104),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R Z7803 u104 104),(R u1 Z8 1)⟩,⟨Z671,Z5523,Z671,Z671⟩,⟨Z1750,Z6498,Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R Z7280 u58 58),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z178,(R (R Z4921 u20 20) u84 84),Z178,Z178⟩,⟨Z1127,Z5988,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6664 u58 58),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2844,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u103 Z342 103),Z5111,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1346,Z6148,Z1346,Z1346⟩,⟨Z2197,Z6849,Z2197,Z2197⟩,⟨Z3331,(R Z7505 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z529,(R (R Z5335 u20 20) u84 84),Z529,Z529⟩,⟨(R u93 Z1484 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z7009 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3619,(R (R Z7677 u64 64) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4769,Z7833,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R (R Z5597 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1797 103),Z6546,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2626,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z244,(R (R Z4965 u63 63) u127 127),Z244,Z244⟩,⟨Z1165,Z6022,Z1165,Z1165⟩,⟨Z1969,Z6729,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,(R (R Z5194 u20 20) u84 84),Z372,Z372⟩,⟨Z1369,Z6200,Z1369,Z1369⟩,⟨Z2231,Z6869,Z2231,Z2231⟩,⟨Z3393,Z7534,Z3393,Z3393⟩⟩,⟨⟨Z556,(R (R Z5367 u20 20) u84 84),Z556,Z556⟩,⟨Z1500,Z6380,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3691,(R (R Z7709 u58 58) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5697 u63 63) u127 127),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1827,Z6584,Z1827,Z1827⟩,⟨Z2734,Z7351,Z2734,Z2734⟩⟩,⟨⟨Z284,Z5017,Z284,Z284⟩,⟨Z1204,Z6060,Z1204,Z1204⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6782 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7459 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5231,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z6276,Z1402,Z1402⟩,⟨(R u60 Z2252 60),Z6925,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3462,Z7603,Z3462,Z3462⟩⟩,⟨⟨Z579,(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),Z579,Z579⟩,⟨(R u93 Z1534 93),Z6416,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z7152,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3760,(R Z7746 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4858 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R (R Z6620 u58 58) u104 104),Z1853,Z1853⟩,⟨(R Z2784 u126 126),(R (R Z7407 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z300,(R (R Z5075 u20 20) u84 84),Z300,Z300⟩,⟨(R u93 Z1287 93),Z6094,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u39 39),(R (R Z6821 u88 88) u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z491,(R (R Z5302 u63 63) u127 127),Z491,Z491⟩,⟨(R u60 Z1429 60),(R (R Z6314 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2293 u124 124),(R Z6971 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3540,(R Z7655 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z607,(R (R Z5463 u63 63) u127 127),Z607,Z607⟩,⟨(R Z1627 u16 16),(R Z6454 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R Z7203 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3825,(R Z7774 u104 104),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4741,(R (R Z7807 u64 64) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z5533,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6516,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2590 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4936 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1141,Z5996,Z1141,Z1141⟩,⟨Z1930,(R Z6690 u58 58),Z1930,Z1930⟩,⟨Z2852,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z5137 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,(R Z6158 u58 58),Z1350,Z1350⟩,⟨Z2207,Z6854,Z2207,Z2207⟩,⟨Z3351,Z7513,Z3351,Z3351⟩⟩,⟨⟨Z541,(R (R Z5342 u20 20) u84 84),Z541,Z541⟩,⟨(R u93 Z1488 93),Z6350,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3635,(R (R (R Z7686 u58 58) u64 64) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4780,(R (R Z7852 u58 58) u64 64),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z5621,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1809 103),Z6556,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,Z7310,Z2660,Z2660⟩⟩,⟨⟨Z261,Z4975,Z261,Z261⟩,⟨Z1172,Z6034,Z1172,Z1172⟩,⟨(R Z1973 u104 104),Z6755,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5198 u20 20) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,Z6216,Z1380,Z1380⟩,⟨Z2237,(R Z6873 u64 64),Z2237,Z2237⟩,⟨Z3422,Z7546,Z3422,Z3422⟩⟩,⟨⟨Z560,(R (R Z5373 u20 20) u84 84),Z560,Z560⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6388,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3710,Z7716,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4809,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5716 u63 63) u127 127),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1831,(R Z6592 u58 58),Z1831,Z1831⟩,⟨(R u62 Z2754 62),(R (R Z7376 u64 64) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z288,Z5043,Z288,Z288⟩,⟨Z1211,Z6068,Z1211,Z1211⟩,⟨Z2041,(R (R Z6786 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u60 Z3060 60),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z455,Z5254,Z455,Z455⟩,⟨Z1409,(R Z6284 u58 58),Z1409,Z1409⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z6936 u16 16) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z587 u16 16),Z5427,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1556 29),Z6424,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z7180 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3793,(R Z7751 u58 58),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z139,Z4864,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5954,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R Z6628 u64 64) u104 104),Z1860,Z1860⟩,⟨(R Z2809 u63 63),(R (R Z7412 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z5079 u20 20) u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1304 u81 81),(R (R Z6110 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6831 u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z7480 u16 16) u58 58) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z502,(R (R Z5314 u20 20) u84 84),Z502,Z502⟩,⟨Z1445,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1445,Z1445⟩,⟨(R u45 Z2305 45),(R Z6977 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3550,(R (R Z7662 u88 88) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z614 u80 80),Z5475,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6462 u88 88) u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7254 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3860,(R Z7781 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4752 u20 20) u84 84),(R (R Z7815 u58 58) u104 104),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z5553,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6524 u58 58),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4941 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1145 u88 88),Z6004,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R Z6704 u58 58),Z1943,Z1943⟩,⟨Z2867,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z356,Z5148,Z356,Z356⟩,⟨Z1356,(R (R Z6174 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2217,(R Z6858 u104 104),Z2217,Z2217⟩,⟨Z3359,Z7520,Z3359,Z3359⟩⟩,⟨⟨Z545,(R (R Z5352 u20 20) u84 84),Z545,Z545⟩,⟨(R u93 Z1492 93),Z6358,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z7024 u58 58),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3644,(R Z7694 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4786 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,(R (R Z5646 u63 63) u127 127),Z776,Z776⟩,⟨Z1819,Z6564,Z1819,Z1819⟩,⟨(R Z2677 u84 84),Z7323,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z268,Z4985,Z268,Z268⟩,⟨Z1192,(R (R Z6042 u16 16) u80 80),Z1192,Z1192⟩,⟨(R u103 Z2015 103),Z6766,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7450 u16 16) u58 58) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1390,(R Z6230 u64 64),Z1390,Z1390⟩,⟨Z2241,Z6894,Z2241,Z2241⟩,⟨Z3434,Z7553,Z3434,Z3434⟩⟩,⟨⟨Z564,(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127),Z564,Z564⟩,⟨(R u29 Z1508 29),Z6396,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2467,(R Z7125 u58 58),Z2467,Z2467⟩,⟨Z3733,(R (R Z7731 u58 58) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4822,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z962 u17 17),(R (R Z5746 u63 63) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1835,(R Z6602 u104 104),Z1835,Z1835⟩,⟨Z2770,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z292,Z5058,Z292,Z292⟩,⟨Z1221,Z6078,Z1221,Z1221⟩,⟨Z2045,(R (R (R Z6790 u16 16) u58 58) u80 80),Z2045,Z2045⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u42 Z466 42),Z5264,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1413,(R (R Z6298 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u60 Z2261 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3498,(R Z7641 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z593,Z5439,Z593,Z593⟩,⟨(R u93 Z1580 93),Z6434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3800,(R Z7758 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4875 u63 63) u127 127),Z163,Z163⟩,⟨Z1096,Z5966,Z1096,Z1096⟩,⟨(R Z1867 u104 104),Z6638,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z7416 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z331,Z5088,Z331,Z331⟩,⟨(R Z1330 u58 58),(R Z6122 u88 88),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6840 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7484 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z5318 u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6329 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6992,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3589,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z618,(R (R Z5498 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6472 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z7263,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3868,(R Z7786 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4757,(R Z7822 u64 64),(R u1 Z37 1)⟩,⟨Z724,(R (R Z5576 u63 63) u127 127),Z724,Z724⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6538 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4951 u20 20) u63 63) u84 84) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z6014,Z1154,Z1154⟩,⟨Z1957,Z6715,Z1957,Z1957⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7437 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z363,(R (R Z5182 u63 63) u127 127),Z363,Z363⟩,⟨Z1360,(R Z6186 u88 88),Z1360,Z1360⟩,⟨Z2223,Z6863,Z2223,Z2223⟩,⟨Z3382,(R Z7528 u58 58),Z3382,Z3382⟩⟩,⟨⟨Z550,(R (R Z5359 u20 20) u84 84),Z550,Z550⟩,⟨(R u93 Z1496 93),Z6368,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3651,Z7703,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4793 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5663,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1823,Z6574,Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R Z7336 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z5008,Z276,Z276⟩,⟨(R Z1197 u88 88),Z6052,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2022 103),(R Z6771 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2999,(R (R Z7454 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),Z5216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z6242,Z1394,Z1394⟩,⟨(R u42 Z2246 42),(R Z6909 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3455,(R Z7585 u58 58),Z3455,Z3455⟩⟩,⟨⟨Z569,(R (R Z5404 u20 20) u84 84),Z569,Z569⟩,⟨(R u93 Z1528 93),Z6408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),Z7138,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3739,(R Z7741 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4838,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5782 u63 63) u127 127),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1846,(R Z6612 u104 104),Z1846,Z1846⟩,⟨Z2779,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z296,Z5069,Z296,Z296⟩,⟨Z1254,Z6086,Z1254,Z1254⟩,⟨Z2049,(R Z6810 u104 104),Z2049,Z2049⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u42 Z477 42),Z5279,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u60 Z1420 60),(R (R Z6306 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2286,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2286,Z2286⟩,⟨Z3506,(R Z7646 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z600,(R (R Z5453 u63 63) u127 127),Z600,Z600⟩,⟨(R u93 Z1591 93),Z6442,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3818,(R Z7769 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4905 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1111,Z5976,Z1111,Z1111⟩,⟨Z1871,(R Z6652 u64 64),Z1871,Z1871⟩,⟨(R Z2835 u127 127),(R (R Z7421 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z335 103),Z5098,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1337,(R Z6138 u104 104),Z1337,Z1337⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6845 u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3319,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z513,(R (R Z5328 u20 20) u84 84),Z513,Z513⟩,⟨(R u29 Z1471 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R Z7001 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3613,(R (R Z7672 u64 64) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5515,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6484 u58 58) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z7270 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3876,(R Z7798 u104 104),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4735 u20 20) u84 84),(R Z7804 u104 104),(R u1 Z9 1)⟩,⟨(R Z692 u16 16),Z5526,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1751,Z6500,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z7281,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z180,Z4923,Z180,Z180⟩,⟨Z1128,Z5990,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2846,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z343,(R (R Z5114 u63 63) u127 127),Z343,Z343⟩,⟨Z1347,Z6152,Z1347,Z1347⟩,⟨Z2198,Z6850,Z2198,Z2198⟩,⟨Z3333,(R Z7508 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z531,(R (R Z5336 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1485 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z7010 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3620,(R (R Z7681 u64 64) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4770,(R Z7836 u64 64),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R (R Z5607 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1798 103),Z6548,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,Z7307,Z2628,Z2628⟩⟩,⟨⟨Z247,Z4968,Z247,Z247⟩,⟨Z1167,Z6024,Z1167,Z1167⟩,⟨Z1970,(R (R Z6733 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z5195 u20 20) u84 84),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1370,(R Z6202 u104 104),Z1370,Z1370⟩,⟨Z2232,Z6870,Z2232,Z2232⟩,⟨Z3395,(R Z7536 u58 58),Z3395,Z3395⟩⟩,⟨⟨Z557,(R (R Z5368 u20 20) u84 84),Z557,Z557⟩,⟨(R u29 Z1501 29),Z6382,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3694,(R Z7710 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4802,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5701 u63 63) u127 127),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1828,Z6586,Z1828,Z1828⟩,⟨(R u62 Z2748 62),(R Z7354 u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z285,(R (R Z5020 u63 63) u127 127),Z285,Z285⟩,⟨Z1205,Z6062,Z1205,Z1205⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6783 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5234 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z6278,Z1406,Z1406⟩,⟨(R u42 Z2253 42),(R (R Z6932 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3463,(R Z7605 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z580,Z5420,Z580,Z580⟩,⟨Z1553,(R Z6418 u104 104),Z1553,Z1553⟩,⟨(R u49 Z2491 49),(R Z7157 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3762,(R (R Z7747 u64 64) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z6622 u104 104),Z1854,Z1854⟩,⟨(R Z2785 u126 126),(R (R (R Z7408 u16 16) u58 58) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z308,(R (R Z5076 u20 20) u84 84),Z308,Z308⟩,⟨(R u93 Z1292 93),Z6096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2054 u39 39),(R Z6822 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z7476 u16 16) u58 58) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,(R (R Z5306 u63 63) u127 127),Z496,Z496⟩,⟨(R u60 Z1432 60),(R (R Z6316 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6973 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3545,(R Z7658 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z611,Z5464,Z611,Z611⟩,⟨(R Z1628 u64 64),(R Z6456 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),(R Z7231 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3830,(R (R Z7775 u64 64) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4747,(R Z7808 u104 104),(R u65 Z21 65)⟩,⟨Z714,Z5538,Z714,Z714⟩,⟨(R (R Z1760 u97 97) u106 106),Z6518,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2591 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z189,(R (R Z4938 u20 20) u84 84),Z189,Z189⟩,⟨(R Z1142 u88 88),(R Z5998 u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z6694,Z1936,Z1936⟩,⟨Z2853,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z347,Z5139,Z347,Z347⟩,⟨Z1353,(R Z6160 u58 58),Z1353,Z1353⟩,⟨Z2209,(R Z6855 u64 64),Z2209,Z2209⟩,⟨Z3352,Z7515,Z3352,Z3352⟩⟩,⟨⟨Z542,(R (R Z5343 u20 20) u84 84),Z542,Z542⟩,⟨(R u93 Z1489 93),Z6352,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z7016,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3639,(R Z7689 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4783 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R (R Z5624 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1810 103),(R Z6558 u58 58),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2666,Z7311,Z2666,Z2666⟩⟩,⟨⟨Z262,(R (R Z4978 u63 63) u127 127),Z262,Z262⟩,⟨Z1186,Z6036,Z1186,Z1186⟩,⟨(R Z1974 u104 104),(R Z6756 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5199 u20 20) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1383,Z6218,Z1383,Z1383⟩,⟨Z2238,(R Z6881 u58 58),Z2238,Z2238⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩,⟨⟨Z561,(R (R Z5376 u20 20) u84 84),Z561,Z561⟩,⟨(R u29 Z1505 29),(R Z6390 u58 58),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3715,(R Z7720 u58 58),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4812 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z5721,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1832,Z6594,Z1832,Z1832⟩,⟨Z2757,Z7383,Z2757,Z2757⟩⟩,⟨⟨Z289,(R (R Z5046 u63 63) u127 127),Z289,Z289⟩,⟨Z1215,(R Z6070 u104 104),Z1215,Z1215⟩,⟨Z2042,(R (R Z6787 u16 16) u80 80),Z2042,Z2042⟩,⟨(R u60 Z3061 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z459,(R (R Z5257 u63 63) u127 127),Z459,Z459⟩,⟨Z1410,Z6286,Z1410,Z1410⟩,⟨(R u42 Z2257 42),(R (R Z6937 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3491,(R Z7636 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5430 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1564 29),Z6426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3794,(R Z7753 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4867 u63 63) u127 127),Z141,Z141⟩,⟨(R u93 Z1083 93),Z5956,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z6630,Z1864,Z1864⟩,⟨(R Z2810 u39 39),(R (R Z7413 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z328,(R (R Z5083 u20 20) u84 84),Z328,Z328⟩,⟨Z1307,Z6114,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6832,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7481 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z506,(R (R Z5315 u20 20) u84 84),Z506,Z506⟩,⟨Z1451,(R (R Z6324 u16 16) u80 80),Z1451,Z1451⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6980 u88 88),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3566,(R (R Z7663 u88 88) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z615,Z5477,Z615,Z615⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6464 u88 88) u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7257 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3861,Z7782,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4753,(R (R (R Z7816 u58 58) u64 64) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z720 u80 80),(R (R Z5558 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R Z6530 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4942 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1146,Z6006,Z1146,Z1146⟩,⟨(R Z1946 u46 46),(R (R Z6706 u58 58) u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2868,(R (R Z7434 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z357,(R (R Z5156 u63 63) u127 127),Z357,Z357⟩,⟨Z1357,Z6178,Z1357,Z1357⟩,⟨Z2219,(R (R Z6860 u58 58) u104 104),Z2219,Z2219⟩,⟨Z3372,Z7522,Z3372,Z3372⟩⟩,⟨⟨Z546,(R (R Z5353 u20 20) u84 84),Z546,Z546⟩,⟨(R u93 Z1493 93),Z6362,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z7050 u58 58),Z2382,Z2382⟩,⟨Z3645,(R Z7696 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4788 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R Z5649 u63 63) u127 127),Z883,Z883⟩,⟨Z1820,(R Z6566 u64 64),Z1820,Z1820⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7324 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z269,(R (R Z4990 u63 63) u127 127),Z269,Z269⟩,⟨Z1193,Z6046,Z1193,Z1193⟩,⟨(R u103 Z2016 103),(R Z6767 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7451 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5208,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1391,(R (R Z6234 u16 16) u80 80),Z1391,Z1391⟩,⟨Z2242,Z6895,Z2242,Z2242⟩,⟨Z3451,Z7555,Z3451,Z3451⟩⟩,⟨⟨Z565,(R (R Z5384 u20 20) u84 84),Z565,Z565⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6398 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2473,(R Z7129 u104 104),Z2473,Z2473⟩,⟨Z3735,Z7736,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4825 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R (R Z5749 u63 63) u127 127),Z979,Z979⟩,⟨Z1836,(R Z6604 u104 104),Z1836,Z1836⟩,⟨Z2772,(R (R Z7400 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z293,Z5059,Z293,Z293⟩,⟨(R Z1224 u20 20),Z6080,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2046,(R (R Z6791 u16 16) u80 80),Z2046,Z2046⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z471,(R (R Z5267 u63 63) u127 127),Z471,Z471⟩,⟨Z1414,(R (R Z6300 u16 16) u80 80),Z1414,Z1414⟩,⟨Z2273,(R (R Z6941 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3500,(R Z7643 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z594,(R (R Z5442 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1581 93),Z6436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R (R Z7195 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3811,(R Z7766 u58 58),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4890,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1106,(R (R Z5970 u16 16) u80 80),Z1106,Z1106⟩,⟨Z1868,Z6640,Z1868,Z1868⟩,⟨Z2820,(R (R Z7417 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z332,Z5091,Z332,Z332⟩,⟨(R Z1333 u58 58),Z6130,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u42 Z2138 42),Z6841,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5323 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6330 u16 16) u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),(R Z6993 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3591,(R Z7667 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5502 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1654 u88 88),(R Z6476 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R Z7265 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3873,(R Z7794 u58 58),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4764,(R Z7824 u58 58),(R u1 Z38 1)⟩,⟨Z741,(R (R Z5583 u63 63) u127 127),Z741,Z741⟩,⟨(R Z1789 u33 33),(R Z6540 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2615 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4952,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,Z6016,Z1155,Z1155⟩,⟨Z1960,(R (R Z6716 u16 16) u80 80),Z1960,Z1960⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7438 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z365,(R (R Z5186 u63 63) u127 127),Z365,Z365⟩,⟨Z1362,Z6190,Z1362,Z1362⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,⟨Z3384,Z7529,Z3384,Z3384⟩⟩,⟨⟨Z551,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127),Z551,Z551⟩,⟨(R u93 Z1497 93),Z6374,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3675,(R Z7704 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4795 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5671 u63 63) u127 127),Z926,Z926⟩,⟨Z1824,Z6576,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R Z7341 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,(R (R Z5011 u63 63) u127 127),Z277,Z277⟩,⟨(R Z1198 u88 88),(R Z6054 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2023 103),Z6773,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u60 Z3009 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z429,Z5218,Z429,Z429⟩,⟨Z1395,Z6254,Z1395,Z1395⟩,⟨(R u60 Z2248 60),Z6910,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3456,(R Z7596 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z573,(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),Z573,Z573⟩,⟨(R u93 Z1529 93),Z6410,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7139,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3756,(R Z7742 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4848 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5785 u63 63) u127 127),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1847,(R Z6614 u104 104),Z1847,Z1847⟩,⟨(R Z2781 u126 126),(R (R Z7404 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z297,(R (R Z5072 u63 63) u127 127),Z297,Z297⟩,⟨(R u29 Z1255 29),Z6088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z6812,Z2050,Z2050⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u42 Z478 42),Z5281,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u60 Z1423 60),(R (R Z6308 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6950,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3527,(R (R Z7652 u88 88) u104 104),Z3527,Z3527⟩⟩,⟨⟨Z601,Z5455,Z601,Z601⟩,⟨(R u93 Z1593 93),Z6444,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3821,(R Z7770 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z172,Z4906,Z172,Z172⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨(R u45 Z1880 45),Z6656,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2840,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z5101 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1341,(R Z6140 u104 104),Z1341,Z1341⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6846,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨Z518,(R (R Z5329 u20 20) u84 84),Z518,Z518⟩,⟨(R u29 Z1473 29),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z7002,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3614,(R Z7674 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5520 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,(R Z6488 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3877,(R (R Z7800 u58 58) u104 104),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36556 ok36556)
