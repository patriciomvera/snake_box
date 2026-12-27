import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s29103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 131951060041840) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1080973870188331080) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1098992666072973332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92919001391241) (lf 878294296917508126) (lf 92919001391241) (lf 92919001391241)) (node (lf 135802102669491) (lf 1080947481909264408) (lf 135802102669491) (lf 135802102669491)) (node (lf 729171) (lf 1044957720237375526) (lf 729171) (lf 729171)) (node (lf 9224480056519836713138) (lf 1098986069003108388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 102265521160250) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 7600896320263237877800) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 8560117987306438590472) (lf 1663131) (lf 1663131)) (node (lf 3252619) (lf 140750239547440) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 86871083302942) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 140750642249740) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 1071986466303623276) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 92368640958504) (lf 1597579) (lf 1597579)) (node (lf 16040583339) (lf 7084306412609045069848) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434573) (lf 122604673695752) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 828755793682972708) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476885643) (lf 107212987940894) (lf 11476885643) (lf 11476885643)) (node (lf 3825655849) (lf 7379517371482252951582) (lf 3825655849) (lf 3825655849)) (node (lf 1777815) (lf 1004407182856798264) (lf 1777815) (lf 1777815)) (node (lf 2023607) (lf 140748628820006) (lf 2023607) (lf 2023607))) (node (node (lf 972878684850667656) (lf 109962102554696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 8855446054063609479208) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 3221389324) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 7674674294856513683506) (lf 3490073) (lf 3490073))) (node (node (lf 15503515783) (lf 954857688666898476) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 8855337977568157040698) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1153055654555844622) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 1153055658985029712) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13154451589) (lf 112159850332227) (lf 13154451589) (lf 13154451589)) (node (lf 1369155863667154988) (lf 8264961083723387158552) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085573265) (lf 134154579509260) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913457) (lf 129749620228132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113809185431687) (lf 900827139401121836) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416524441) (lf 7822284265248361283614) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 140753059438696) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913527000) (lf 103365501911082) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 34636696870927) (lf 116559172321364) (lf 34636696870927) (lf 34636696870927)) (node (lf 17248559289) (lf 7527172396562072010796) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 129749620129804) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 1098981675520393272) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 927843787484020794) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 7527172407557188288576) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 93461709930516) (lf 15638257833) (lf 15638257833)) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 878294296514854936) (lf 40133852209159) (lf 40133852209159)) (node (lf 7852154917) (lf 7527172385566955733016) (lf 7852154917) (lf 7852154917)) (node (lf 696403) (lf 122607492284452) (lf 696403) (lf 696403)) (node (lf 141303419347177) (lf 1044936275599491108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 878307492936286266) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 8855364983772758523934) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007691) (lf 1044909887320260616) (lf 1007691) (lf 1007691)) (node (lf 208915397443676) (lf 140749434142768) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10671562897) (lf 927825095786348568) (lf 10671562897) (lf 10671562897)) (node (lf 117111747322053) (lf 837769594705231926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 134148203610124) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 1153055657374416952) (lf 3424567) (lf 3424567))) (node (node (lf 10994520700901422022666) (lf 1080973871396290632) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871749) (lf 8855392024062220468288) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 140749434142740) (lf 16846282987) (lf 16846282987)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939924547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 6862900447727854010392) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 8265096220299510841420) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 140753326931988) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6198790635083801870468) (lf 878304192522305566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101717107859607) (lf 7379454321087469649950) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 140751649718314) (lf 680007) (lf 680007)) (node (lf 958549) (lf 1098992666072973348) (lf 958549) (lf 958549))) (node (node (lf 6715326495144419672198) (lf 927848738507571264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 7527136365566029725736) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 1044938476770623496) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 1098992666072973360) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 900812294115098664) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1008906380545622070) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 140753863868428) (lf 16443547845) (lf 16443547845)) (node (lf 3539273) (lf 9002947961154144174142) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1089541) (lf 107213927612460) (lf 1089541) (lf 1089541)) (node (lf 16040583311) (lf 7822176175558769311768) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395977) (lf 1044951121154342920) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 936842186350477348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1207006482449645572) (lf 878307491728326696) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772715033) (lf 819742002056183838) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 1071979319209607224) (lf 1827015) (lf 1827015)) (node (lf 16577896633) (lf 855787294433984550) (lf 16577896633) (lf 16577896633))) (node (node (lf 3959676955) (lf 954875276826345539) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 7822239236948668891180) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 129749619998732) (lf 1843423) (lf 1843423)) (node (lf 3440927) (lf 855787295239290930) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 837769595913191478) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 8265060181606887161914) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 97859890610196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 1153052362329145452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 113262785069134) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 7527109335172172431384) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724066449) (lf 14965571604) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722499121) (lf 103366038798372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113810124955787) (lf 864791194952532022) (lf 113810124955787) (lf 113810124955787)) (node (lf 11584834533905444192282) (lf 7527172388865490616350) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564368537) (lf 140753864745076) (lf 14564368537) (lf 14564368537)) (node (lf 1153056760108089528) (lf 140748897255466) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10551960982613777367054) (lf 1080987068958376032) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 876611) (lf 801734195516096524) (lf 876611) (lf 876611)) (node (lf 3244331) (lf 8707718987882426777656) (lf 3244331) (lf 3244331))) (node (node (lf 57727649128457) (lf 102264246091834) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 8855337980866691924032) (lf 13758980235) (lf 13758980235)) (node (lf 16175145129) (lf 97859890708500) (lf 16175145129) (lf 16175145129)) (lf 3228009))) (node (node (node (lf 9740205152082650513412) (lf 878304192119652376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852204053) (lf 900803496814116888) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 14966816804) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 140749836845092) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5704458261) (lf 927843783054745658) (lf 5704458261) (lf 5704458261)) (node (lf 138001260109995) (lf 954849990877544478) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827037) (lf 7674593206973476683784) (lf 1827037) (lf 1827037)) (node (lf 69826975227967) (lf 1062950674377408560) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1581209) (lf 83572548419608) (lf 1581209) (lf 1581209)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 140749434142732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 1071961177536184382) (lf 3506491) (lf 3506491))) (node (node (lf 11611234443) (lf 1008918476381487180) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1080969472141819968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1062950674377408532) (lf 15772246187) (lf 15772246187)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 107214866432035) (lf 1335429) (lf 1335429)) (node (lf 15839109290) (lf 7600770210677578252312) (lf 15839109290) (lf 15839109290)) (node (lf 8781650092566125297862) (lf 1008918475173527628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994217999302828) (lf 801731996492808228) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7379454317793767399558) (lf 918841536971112478) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7010591510958326464662) (lf 756691607272882206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 14966816816) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 1099008059235991588) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 1008913531800387648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 864783495888109608) (lf 69823216705567) (lf 69823216705567)) (node (lf 761941) (lf 8560226073697495678984) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 140753058463792) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 1008898685172187176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 7600923351756606799930) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 765690004797423630) (lf 7047274535) (lf 7047274535)) (node (lf 3490125) (lf 1153035866970128452) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 102264245608506) (lf 4630585349) (lf 4630585349)) (node (lf 130854635782286) (lf 7822194189957278826520) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858317001) (lf 14160265228) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 140748897206308) (lf 16175194319) (lf 16175194319))) (node (node (lf 1207006484530044932) (lf 1008913530189774888) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 35737953443865) (lf 7600896314765679738910) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 17181409363) (lf 2023575) (lf 2023575)) (node (lf 17248985305) (lf 1153035864956862502) (lf 17248985305) (lf 17248985305))) (node (node (lf 1532059) (lf 954876383787122766) (lf 1532059) (lf 1532059)) (node (lf 1441187619047669808) (lf 837764097147093036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 3221520396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 8560226096787239862322) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663433) (lf 927841588460765238) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 8855364999165921312826) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 107756703219732) (lf 62129453998121) (lf 62129453998121)) (lf 3440993))) (node (node (node (lf 10134610055) (lf 123158389719136) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376620322978) (lf 837753102030815256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353737) (lf 134155384815636) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 1044932977064558628) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892837519) (lf 927848737836482614) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124557991190806554) (lf 8855337962174994251806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 828737101985120264) (lf 14564270233) (lf 14564270233)) (node (lf 1007675) (lf 1062952877561839658) (lf 1007675) (lf 1007675))) (node (node (lf 10671546511) (lf 711652313672171544) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 954857687458938924) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1062942977795899404) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 8707800052675719594040) (lf 3178801) (lf 3178801))) (node (node (lf 128105521160359) (lf 954868683783176256) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 134148203610132) (lf 7449976939) (lf 7449976939)) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 918841536568459288) (lf 92919001325703) (lf 92919001325703)) (node (lf 65425170178103) (lf 918817895323631640) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632900) (lf 127558314950692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731804368) (lf 127555966140452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2080563219) (lf 954870335869190202) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150619963546) (lf 7084324435803647606824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 828737101985349640) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 107764756545584) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1843393) (lf 837756401773658142) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 7527172402059630149686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 104466221613068) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 1044942878306795588) (lf 3440961) (lf 3440961))) (node (node (lf 15772115115) (lf 1008919575893114958) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097464516) (lf 7822347338732888768584) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194605) (lf 104466221613076) (lf 7584194605) (lf 7584194605)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 86871082557470) (lf 1335431) (lf 1335431)) (node (lf 12819194023) (lf 711652312464211992) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 1080980467258097748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856897103) (lf 1098969576328445988) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2885804043) (lf 1008895937332641822) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651826838) (lf 8855211861385427648542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 950373882530496562) (lf 1777875) (lf 1777875)) (node (lf 7986798647) (lf 140753863868452) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 918844288233209928) (lf 12416393367) (lf 12416393367)) (node (lf 12953575607) (lf 900812292907139112) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1153051256106614792) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 140753461166128) (lf 3326223) (lf 3326223))) (node (node (lf 15503532199) (lf 837764098355052588) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877768) (lf 864793391492759610) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 140747018108942) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 1153049061915164752) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 107215269789760) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446957) (lf 6863008534118911098904) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 14965669900) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 104457765781540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1216014781350232070) (lf 864785690750451747) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12416639145) (lf 837756400565698590) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 140752455188542) (lf 5973385289) (lf 5973385289)) (node (lf 17248887001) (lf 1153052357631524902) (lf 17248887001) (lf 17248887001))) (node (node (lf 1548443) (lf 1008922875703066708) (lf 1548443) (lf 1548443)) (node (lf 17248559295) (lf 7822284272944942678060) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 104457765683212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326245) (lf 9003074055346641010738) (lf 3326245) (lf 3326245))) (node (node (lf 31339370061861) (lf 100065222836278) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 954865384040333370) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960348811304) (lf 130849265975316) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 9664708675) (lf 13356032135) (lf 13356032135)) (node (lf 3825623077) (lf 7822284261949826400280) (lf 3825623077) (lf 3825623077)) (node (lf 8265082710607389065360) (lf 122606955348004) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192107217) (lf 103366441500708) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14026940559) (lf 1008906378532118582) (lf 14026940559) (lf 14026940559)) (node (lf 103916399648939) (lf 8265060166213724373022) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 828737101985251336) (lf 761883) (lf 761883)) (node (lf 138004951548090) (lf 828760191729549360) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1302681) (lf 837753103238774808) (lf 1302681) (lf 1302681)) (node (lf 55531042054213) (lf 7084387493895012302902) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 101158828245004) (lf 1990887) (lf 1990887)) (node (lf 3326257) (lf 9003056044246666379320) (lf 3326257) (lf 3326257))) (node (node (lf 127554691580040) (lf 918844284810657864) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551661581) (lf 8265069192104676802624) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 855781789896425492) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 1008913529116033048) (lf 110510650499205) (lf 110510650499205)) (node (lf 93696104730988573316399126) (lf 8855392002071987912728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573217476) (lf 134155384815652) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16443662515) (lf 936853181466918948) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 1008913531397734458) (lf 10671562903) (lf 10671562903)) (node (lf 12685107373) (lf 7084369471799921393704) (lf 12685107373) (lf 12685107373)) (node (lf 1728715) (lf 140746615554056) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 130854501072944) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 927828394321231902) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 7822338321638029361206) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 129754989428748) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1071971073140834384) (lf 3547567) (lf 3547567))) (node (node (lf 26941055131661) (lf 1080980468466057300) (lf 26941055131661) (lf 26941055131661)) (node (lf 43435743043599) (lf 8265096218100487585864) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 936853181466918932) (lf 132507057873101) (lf 132507057873101)) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 6198817661073102192664) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 7822347340931912024140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 140751447654420) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110511187435657) (lf 878296495940796446) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015777091751) (lf 6346436652957855711262) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 122606955397162) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 140750642249764) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 107214866989114) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 7822257249148155150376) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 1153022668803866632) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 1044949469739221040) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 774711504548495400) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 8855392018564662329398) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 140751447654412) (lf 15638241477) (lf 15638241477)) (node (lf 3408201) (lf 140753327587436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 107213659177000) (lf 1335443) (lf 1335443)) (node (lf 16040419471) (lf 7379454317788934766616) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 1004403881100640264) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 103365501861924) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624500363) (lf 837761893560287267) (lf 13624500363) (lf 13624500363)) (node (lf 3825655833) (lf 7822239229252087496734) (lf 3825655833) (lf 3825655833)) (node (lf 1728711) (lf 1004417078461595704) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 8560090982201348735014) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 109964250038344) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 1008898683964227624) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778319) (lf 101158828015628) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 8707691962986127622194) (lf 3522841) (lf 3522841))) (node (node (lf 8486322021408760414342) (lf 1008900884195442732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 900822188511789114) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 91262015537172) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 8781713156148537688168) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 112163273441356) (lf 1006706695) (lf 1006706695)) (node (lf 1369155863667154984) (lf 8855256894083166552088) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595473) (lf 134155384815628) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 134148203610148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671497359) (lf 918841537910636588) (lf 10671497359) (lf 10671497359)) (node (lf 864792845495894168) (lf 8265006123018195828766) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272277) (lf 140753327874156) (lf 15101272277) (lf 15101272277)) (node (lf 1153056760913526968) (lf 855777391849898026) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10551960965571011592206) (lf 116561319805012) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 7600959372857044434988) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 134148203511820) (lf 876645) (lf 876645)) (node (lf 3424553) (lf 140750106329144) (lf 3424553) (lf 3424553))) (node (node (lf 57727112224777) (lf 954865385248292922) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 7600959383852160712768) (lf 7181295691) (lf 7181295691)) (node (lf 16175145189) (lf 828755793682972692) (lf 16175145189) (lf 16175145189)) (lf 3342691))) (node (node (node (lf 40133852209157) (lf 878296495538143256) (lf 40133852209157) (lf 40133852209157)) (node (lf 7852154901) (lf 7600959361861928157208) (lf 7852154901) (lf 7852154901)) (node (lf 680003) (lf 116010825220132) (lf 680003) (lf 680003)) (node (lf 132507057856721) (lf 1062950674377408548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 945853788618670227) (lf 900827140340645946) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911276715) (lf 927828393113272350) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 140746615455752) (lf 614427) (lf 614427)) (node (lf 1711434936395595868) (lf 103366441500720) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12953313433) (lf 954846693550620696) (lf 12953313433) (lf 12953313433)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 17180262412) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 882809993186279486) (lf 3506487) (lf 3506487))) (node (node (lf 10994736881380184383522) (lf 109960827486280) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323589) (lf 954868682575216704) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 103366441500692) (lf 16040943819) (lf 16040943819)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 107212987195422) (lf 1106053) (lf 1106053)) (node (lf 11068532857727317475340) (lf 7084261376612771282968) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131405666967695) (lf 8855392030659290234956) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 140753461166100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379382255801213173892) (lf 864780749256523806) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135802102669479) (lf 7527028273677414498334) (lf 135802102669479) (lf 135802102669479)) (node (lf 974931) (lf 140752455024682) (lf 974931) (lf 974931)) (node (lf 16443662549) (lf 140751447654436) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 954868685058244672) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 7600923341861002149928) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 140750105935880) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 140751447654448) (lf 3293449) (lf 3293449))) (node (node (lf 10846928731713944436742) (lf 918826692624613416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 40136939708425) (lf 1080963974583681078) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 78067741655054) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 1153049060707205182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 100065222246435) (lf 872488965) (lf 872488965)) (node (lf 104465014505614) (lf 8264898033328603856920) (lf 104465014505614) (lf 104465014505614)) (node (lf 62127843418185) (lf 1044957718224109576) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1044928579017981988) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797121270128132100) (lf 900827139132686376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543145) (lf 7084387480700872769566) (lf 4362543145) (lf 4362543145)) (node (lf 2023647) (lf 1098994319904112696) (lf 2023647) (lf 2023647)) (node (lf 17249001705) (lf 140750106181670) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302683) (lf 1008918479804039244) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 8264961094718503436332) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 134148203380748) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 1098981675117740082) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 864791193677463606) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 8855355991966666555450) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 101158828146708) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 116557896908835) (lf 10134560903) (lf 10134560903)) (node (lf 133603213631667) (lf 7822257240352062128152) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 116009885581332) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 855781789896425508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957909034) (lf 7600959365160463040542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272265) (lf 936823494652559368) (lf 15101272265) (lf 15101272265)) (node (lf 1153055660596461752) (lf 8707664936990316838954) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 86441664369572064459407374) (lf 123156242088032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 8855355984270085161004) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 828755793682972684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 9002866893062316474424) (lf 3309867) (lf 3309867))) (node (node (lf 57728185999369) (lf 900825488254632000) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 900825487046672448) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 101158828245012) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 864780748853870616) (lf 84122371432583) (lf 84122371432583)) (node (lf 7852040213) (lf 7822338305145354944536) (lf 7852040213) (lf 7852040213)) (node (lf 1728659) (lf 116012436029476) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 104466221613092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 954865381221548067) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 8855446048566051340318) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 1098979471933243440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1843353) (lf 756691608480841758) (lf 1843353) (lf 1843353)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 855785088431357964) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1098982775300456510) (lf 3350935) (lf 3350935))) (node (node (lf 15772000427) (lf 1080976070419546188) (lf 15772000427) (lf 15772000427)) (node (lf 990906280989769924) (lf 7600977402648716738632) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224444023324234301610) (lf 1071957873766367252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 13087260707) (lf 1597573) (lf 1597573)) (node (lf 129754989961386) (lf 7822131139562495524888) (lf 129754989961386) (lf 129754989961386)) (node (lf 8191291231262545068174) (lf 1080976069211586636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 828753594659684388) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399556) (lf 927848736225869854) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 9076653869361651925158) (lf 7084324430306089467934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 127558314950704) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 140753326932004) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560988180) (lf 1080971125838446656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216672799) (lf 7527172394363048755240) (lf 69823216672799) (lf 69823216672799)) (node (lf 761933) (lf 8781587002582412951560) (lf 761933) (lf 761933)) (node (lf 3293453) (lf 1071986461069115440) (lf 3293453) (lf 3293453))) (node (node (lf 10847144912192639614982) (lf 1080956279210246184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 801718802353258510) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 1153051260133146692) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409392645) (lf 107214867136570) (lf 1409392645) (lf 1409392645)) (node (lf 130854635749518) (lf 8264916047727113371672) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085573325) (lf 14965571596) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 97859890708516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 1080971124227833896) (lf 1171471) (lf 1171471)) (node (lf 106115288719529) (lf 7822257243650597011486) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002143725928598) (lf 17181597884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985273) (lf 9003056034351061729318) (lf 17248985273) (lf 17248985273))) (node (node (lf 10671579283) (lf 1008919579315667022) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 7379562415175108132908) (lf 175926222979120) (lf 175926222979120)) (node (lf 12986944728738600517712) (lf 97859890610188) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 9002947954557074407474) (lf 3195173) (lf 3195173))) (node (node (lf 57727649128487) (lf 954863186225037366) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 927843786276061242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 114354578292756) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 131951059927075) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 7379562404179991855128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178546321) (lf 17181696020) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312604388730732592) (lf 1062947375842476068) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 954870335600754742) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105016045559987) (lf 900806795349000222) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777817) (lf 936823494652624904) (lf 1777817) (lf 1777817)) (node (lf 8523833403) (lf 140750106214442) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095703) (lf 756688309945958424) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1098971775351734284) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 9002947957855609290808) (lf 3211569) (lf 3211569))) (node (node (lf 128104447402121) (lf 1008911879311720512) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 8855355995265201438784) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 17180262420) (lf 7315742763) (lf 7315742763)) (lf 3342701))) (node (node (node (lf 110512261111943) (lf 927848735823216664) (lf 110512261111943) (lf 110512261111943)) (node (lf 93694038668630720082395158) (lf 7822347312344609701912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 129756532932644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011597586640) (lf 129754989428772) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 2080563207) (lf 1008908577555300387) (lf 2080563207) (lf 2080563207)) (node (lf 9224227823600260169882) (lf 7822194198753371848744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 103363220209672) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 114361826410544) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953264273) (lf 864777999537930270) (lf 12953264273) (lf 12953264273)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 107764756545548) (lf 7852630117) (lf 7852630117)) (node (lf 3473729) (lf 140750643232836) (lf 3473729) (lf 3473729))) (node (node (lf 8633913990596238000266) (lf 1080977169931173966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472298815684) (lf 8265069196502723313736) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722466349) (lf 127555966140436) (lf 62129722466349) (lf 62129722466349)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 89620802043934) (lf 1597575) (lf 1597575)) (node (lf 11476983951) (lf 6346436649659320827928) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 1080987064327864416) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 140748628738084) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5033517067) (lf 1008913529518686238) (lf 5033517067) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 774706005782396958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 1098994319501459506) (lf 1827033) (lf 1827033)) (node (lf 13798732086116386390070) (lf 828753594659766310) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101715094462601) (lf 927851487487967304) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 7822338313941447966760) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1153052355618258952) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 140753863868464) (lf 3375385) (lf 3375385))) (node (node (lf 127005875314855) (lf 864785696119324716) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 7527172404258653405242) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153019370671587342) (lf 15638257863) (lf 15638257863)) (node (lf 3473749) (lf 8781713142954398154832) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 109960827043875) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446953) (lf 7084369463003828371480) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 122607894986764) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 107756703318052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1216014782356905994) (lf 864785697394393132) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 12416639129) (lf 7379562407478526738462) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1098994321514725456) (lf 5973385241) (lf 5973385241)) (node (lf 17248886969) (lf 1153055656166457382) (lf 17248886969) (lf 17248886969))) (node (node (lf 1810621) (lf 1008922871206674499) (lf 1810621) (lf 1810621)) (node (lf 12953559225) (lf 8265006130714777223212) (lf 12953559225) (lf 12953559225)) (node (lf 17248821465) (lf 107756703219724) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 1153055656971763762) (lf 3162407) (lf 3162407))) (node (node (lf 26940786647049) (lf 864793392700719162) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 8855446063959214129210) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960214593576) (lf 134148203511828) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 13087408254) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825623061) (lf 8265006119719660945432) (lf 3825623061) (lf 3825623061)) (node (lf 8855446076609906966672) (lf 14160363556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419363561) (lf 855785088431357988) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940553) (lf 1008913531129298998) (lf 14026940553) (lf 14026940553)) (node (lf 103916399648923) (lf 918821193858514974) (lf 103916399648923) (lf 103916399648923)) (node (lf 680011) (lf 103363220111368) (lf 680011) (lf 680011)) (node (lf 1711434936395595868) (lf 936846584397054000) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302673) (lf 864774701003046936) (lf 1302673) (lf 1302673)) (node (lf 55531042086981) (lf 7822257256844736544822) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 12616859660) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 9003074058645175894072) (lf 3506485) (lf 3506485))) (node (node (lf 1044936279962468488) (lf 927851484065415240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 8855365002464456196160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 936846584397053972) (lf 16846266603) (lf 16846266603)) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 1080971123154092056) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015777091763) (lf 954846692342661144) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269854716114) (lf 17181597732) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16846348531) (lf 1044939574134423588) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893319) (lf 1080966172666970147) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 8264961092519480180776) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 7674647250169005228040) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 17181409328) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 352291) (lf 954849992085504030) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 8265060179407863906358) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 17181409292) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 140751448539216) (lf 3195205) (lf 3195205))) (node (node (lf 59926672416811) (lf 116557897252948) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556239) (lf 8855392028460266979400) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873069) (lf 140750239547412) (lf 132507057873069) (lf 132507057873069)) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 59926672416805) (lf 6346391613663047041048) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 8855365009061525962828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 140753058463764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110512261177481) (lf 819744752982736926) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015777091735) (lf 6862945487022662680606) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 950360687853895722) (lf 974937) (lf 974937)) (node (lf 958579) (lf 1044949469739221028) (lf 958579) (lf 958579))) (node (node (lf 12282224791) (lf 900827140743299136) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 8264979106917989695528) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 882808890184990728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 1062963868517138480) (lf 3350935) (lf 3350935))) (node (node (lf 3020234789) (lf 837761899331797032) (lf 3020234789) (lf 3020234789)) (node (lf 15503777927) (lf 954863185017077814) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 1099008059235991564) (lf 16443613413) (lf 16443613413)) (node (lf 3424585) (lf 140753461805166) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 94567664025635) (lf 1597587) (lf 1597587)) (node (lf 16040583335) (lf 7527028270378879615000) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434569) (lf 950373879711924232) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573198) (lf 855777391849848868) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 909820593553129611) (lf 837761894164414504) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737953558569) (lf 8264961087021922041886) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 1044957721445335096) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 8560118003799113007142) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595987) (lf 927853686511222860) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 1080956278002286632) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 107756703088652) (lf 1040479) (lf 1040479)) (node (lf 3359007) (lf 9002839868166017318962) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 1080958478233501740) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 7600977394952135344186) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 93461307228180) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 1153051262549065832) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617319431) (lf 113259361976355) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 819738703521300504) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 17181696012) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 17180262436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892722831) (lf 1080971124496269356) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 8855301933377975222302) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 140753462091886) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913395896) (lf 1062942977795948586) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10551960982613777399830) (lf 1080987063388209187) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 8265042159511796252716) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 17180164108) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 7674701319752812838968) (lf 3162411) (lf 3162411))) (node (node (lf 31339370061833) (lf 1008908580776837178) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 7822320312737077985344) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 1062942977795899412) (lf 15638241449) (lf 15638241449)) (lf 3178857))) (node (node (node (lf 40134926082057) (lf 819744752580083736) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825508373) (lf 7822320290746845429784) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 122607894986788) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 1071957873766367268) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 918841538850160698) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001528610987) (lf 8265096195010743402526) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 747672308155727880) (lf 1007643) (lf 1007643)) (node (lf 208914994790492) (lf 936849882931986480) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 15100797073) (lf 1008889889079164952) (lf 15100797073) (lf 15100797073)) (node (lf 112713432342661) (lf 7527136373262611120182) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 936846584397053964) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 936853188714823742) (lf 3359035) (lf 3359035))) (node (node (lf 10994736873683535806474) (lf 927853683088670796) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960662733) (lf 8855446067257749012544) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 855785088431357972) (lf 16040943787) (lf 16040943787)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 107213658325027) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 7379409281792660979736) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717199) (lf 954875279644983372) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218401956012) (lf 140753863868436) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7379454313395251101828) (lf 878307491057238046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015642841239) (lf 7822176178857304195102) (lf 105015642841239) (lf 105015642841239)) (node (lf 679959) (lf 122607894986800) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 1099005860212703268) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 954870336271843392) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576148511) (lf 7822284270745919422504) (lf 34638576148511) (lf 34638576148511)) (node (lf 794717) (lf 8560145008904202862600) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 1062977062656868400) (lf 3178765) (lf 3178765))) (node (node (lf 10847144912192706764834) (lf 927833891879370792) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874309) (lf 7379562422871689527354) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1098956382188765198) (lf 7449944167) (lf 7449944167)) (node (lf 3391821) (lf 1153051259730493502) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 100065222352950) (lf 1409359877) (lf 1409359877)) (node (lf 130854635782310) (lf 756688308737998872) (lf 130854635782310) (lf 130854635782310)) (node (lf 62128917192781) (lf 140752454746120) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 1062942977795899428) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006484530044938) (lf 918841537642201128) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4362543129) (lf 7379535385880762466334) (lf 4362543129) (lf 4362543129)) (node (lf 2023623) (lf 140752455139384) (lf 2023623) (lf 2023623)) (node (lf 17249001657) (lf 1153025969352065062) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269907) (lf 1080976073842098252) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 8855256905078282829868) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 17180033036) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 140750106279986) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 900819990696493110) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 918836587021303866) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243913) (lf 12616761364) (lf 62129454243913) (lf 62129454243913)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 116557896908867) (lf 11208302727) (lf 11208302727)) (node (lf 133602945163411) (lf 8264979098121896673304) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556881) (lf 122607492284436) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 882803388063301668) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671480967) (lf 900827140072210486) (lf 10671480967) (lf 10671480967)) (node (lf 11585104751532957909018) (lf 7822320294045380313118) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843417) (lf 140746615259144) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 1153019372550635562) (lf 2056315) (lf 2056315))) (node (node (lf 10671579279) (lf 123158389571680) (lf 10671579279) (lf 10671579279)) (node (lf 1614019) (lf 8265069181109560524844) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 103365501861900) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1153025970560024632) (lf 3391789) (lf 3391789))) (node (node (lf 89464347826474012186542088) (lf 918839886764146752) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13893197963) (lf 7600977398250670227520) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 114354578391060) (lf 15638012073) (lf 15638012073)) (lf 3342697))) (node (node (node (lf 92918464454791) (lf 878307490654584856) (lf 92918464454791) (lf 92918464454791)) (node (lf 1387172460663029780) (lf 8265060162915189489688) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1744981) (lf 122609505796132) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 107764756545572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080579607) (lf 954865386523361338) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150620029098) (lf 1008893186406088734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 1153012773199069192) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 140749836845104) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1581201) (lf 774706006990356510) (lf 1581201) (lf 1581201)) (node (lf 8412670172896167502018) (lf 8855301946572114755638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1062950674377408524) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 140750240579646) (lf 3375425) (lf 3375425))) (node (node (lf 129205167038635) (lf 112159850741836) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697860) (lf 8855355999663247949896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 1098979471933243412) (lf 1941613) (lf 1941613)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 83572547936280) (lf 1138823) (lf 1138823)) (node (lf 129754989961386) (lf 8264852997332330070040) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092566125297806) (lf 1008919574685155406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 936839987327189028) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 954852741804097566) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 7822194193255813709854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 17181696048) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 1099009158747635748) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 105564056043584) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405495) (lf 7822320299542938452008) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 9002947931467330224136) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 1099008059235991600) (lf 3326221) (lf 3326221))) (node (node (lf 12282306727) (lf 92368641441832) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485877828) (lf 8265006138411358617658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798631) (lf 936826793187639310) (lf 7986798631) (lf 7986798631)) (node (lf 3457359) (lf 8707908152260916215888) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 105564056191040) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 8855211858086892765208) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595533) (lf 122606955347980) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796814) (lf 101158828245028) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43432789794827) (lf 92369916510248) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953526455) (lf 8264979101420431556638) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 17181409375) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 1153049059096592422) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671579275) (lf 113262784921678) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744829) (lf 7527136367765052981292) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457348696) (lf 101158828146700) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 1153035865762168882) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999399) (lf 1008906381753581622) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 8265096210403906191418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040680) (lf 127550328438804) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 131951059927107) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 7527136356769936703512) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353681) (lf 122606686879780) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 1098976173398310948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956873) (lf 1008906378532012067) (lf 9731956873) (lf 9731956873)) (node (lf 105016045559979) (lf 7600977379558972555294) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 747672307484622856) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 8560226092389193351210) (lf 16846315707) (lf 16846315707))) (node (node (lf 12819095695) (lf 774702708455473176) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 1008900882987483180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 140748897206284) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 1153035866164822072) (lf 3244337) (lf 3244337))) (node (node (lf 101166412513416) (lf 1080969473349779520) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388872717) (lf 918839885556187200) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 828760191729549332) (lf 7449960491) (lf 7449960491)) (lf 3162479))) (node (node (node (lf 84122371432581) (lf 954870333587488792) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123407855654) (lf 927825094578389016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 129757338239012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 134153036005412) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 1008908582051905594) (lf 3691241495) (lf 3691241495)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056415) (lf 936823494652854280) (lf 2056415) (lf 2056415)) (node (lf 17248952545) (lf 127555966140464) (lf 17248952545) (lf 17248952545))) (node (node (lf 1008911880251703440) (lf 900806796556959774) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 114361826410508) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 1044949475376562256) (lf 3506497) (lf 3506497))) (node (node (lf 1417261) (lf 113259362369614) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8855365006862502707272) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 134153036005396) (lf 7315497005) (lf 7315497005)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 86871082819614) (lf 1204363) (lf 1204363)) (node (lf 16040419495) (lf 6715371531134182948888) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 116007603830792) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 93461709930532) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 6863008537417445982238) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 140751649783858) (lf 1777863) (lf 1777863)) (node (lf 2023667) (lf 936839987327270950) (lf 2023667) (lf 2023667))) (node (node (lf 12416393353) (lf 954873085252239432) (lf 12416393353) (lf 12416393353)) (node (lf 105015911309471) (lf 7822347321140702724136) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 2416082956) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 846777896961245234) (lf 3408153) (lf 3408153))) (node (node (lf 12282290311) (lf 900814493138354220) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147973) (lf 7600959380553625829434) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 140750105985038) (lf 15638257831) (lf 15638257831)) (node (lf 3490133) (lf 1153051260938453072) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 109960827043907) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381414440) (lf 7379517368183718068248) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912858284177) (lf 14161510412) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946225) (lf 114354578391076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731956875) (lf 864785690951942188) (lf 9731956875) (lf 9731956875)) (node (lf 12953526441) (lf 7527136360068471586846) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 1099000918584492112) (lf 6510288969) (lf 6510288969)) (node (lf 17248755897) (lf 801734195516145706) (lf 17248755897) (lf 17248755897))) (node (node (lf 14765490330) (lf 1008922877850550356) (lf 14765490330) (lf 14765490330)) (node (lf 141300197728441) (lf 8855301941074556616748) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821457) (lf 114354578292748) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 855787295641944120) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128485) (lf 900822189719748666) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 1008908579568877626) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145191) (lf 17180164116) (lf 16175145191) (lf 16175145191)) (lf 3228003))) (node (node (node (lf 1122313) (lf 734173610880778264) (lf 1122313) (lf 1122313)) (node (lf 7852204083) (lf 8855301930079440338968) (lf 7852204083) (lf 7852204083)) (node (lf 8855446076609906933904) (lf 14965669924) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074449) (lf 882806686598234148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114358941237384) (lf 100066497904694) (lf 114358941237384) (lf 114358941237384)) (node (lf 138001394393267) (lf 7822347315643144585246) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007699) (lf 855758700152127496) (lf 1007699) (lf 1007699)) (node (lf 208915397509228) (lf 1062947375842476080) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1581215) (lf 900803498022076440) (lf 1581215) (lf 1581215)) (node (lf 46734412128261) (lf 8264979114614571089974) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 104457765781516) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1153051259327840312) (lf 3359031) (lf 3359031))) (node (node (lf 127555698237576) (lf 954873081829687368) (lf 127555698237576) (lf 127555698237576)) (node (lf 114912724082885) (lf 927847084810944576) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1062947375842476052) (lf 15906726091) (lf 15906726091)) (lf 3375473))) (node (node (node (lf 110511187370117) (lf 89620399243288) (lf 110511187370117) (lf 110511187370117)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 17181696036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880243) (lf 1062953972912341028) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 1080966172667043898) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365676) (lf 819747499614322728) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728667) (lf 846777894142672904) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 936853181466918960) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1008893187614048286) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 8855355989767643299894) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1062953972912341004) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 1071984267280367720) (lf 3227973) (lf 3227973))) (node (node (lf 24741897609229) (lf 1080987065535823968) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 954873080621727816) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1044949469739221012) (lf 130307900154029) (lf 130307900154029)) (lf 3383707))))) (node (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 59926672416781) (lf 6715326495137909162008) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 927853681880711244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152652) (lf 1099008059235991572) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 110512261243017) (lf 878301993499017246) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505339063) (lf 7084306415907579953182) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 1098994318964588586) (lf 729111) (lf 729111)) (node (lf 958565) (lf 1062963868517138468) (lf 958565) (lf 958565))) (node (node (lf 12282159239) (lf 918841539252813888) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 837761898123837480) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 936852085713534984) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1071971067906097200) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 864783497096069160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 8855446061760190873654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 140753326931980) (lf 15906676933) (lf 15906676933)) (node (lf 3490121) (lf 140753864458356) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 94567664214060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040386703) (lf 7600815246673852039192) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 1004417075240370184) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541540430) (lf 882798990016725028) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1206988890263601156) (lf 878304193193394216) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737953558553) (lf 8855256897381701435422) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 1062972119954849848) (lf 1728663) (lf 1728663)) (node (lf 17249001717) (lf 1153022670817132582) (lf 17249001717) (lf 17249001717))) (node (node (lf 2080595979) (lf 954875276826345507) (lf 2080595979) (lf 2080595979)) (node (lf 35738356228145) (lf 7084369473998944649260) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 114354578161676) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 1153022671622438962) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 94567664697388) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 7822338323837052616762) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 3221520404) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 1153052362060709992) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617368583) (lf 113259361976387) (lf 2617368583) (lf 2617368583)) (node (lf 3959873587) (lf 7084387477402337886232) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 14160265236) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 828760191729549348) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480971) (lf 878304194132918326) (lf 10671480971) (lf 10671480971)) (node (lf 34638576115755) (lf 864777998329970718) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 140753864646772) (lf 1777877) (lf 1777877)) (node (lf 1108019664322756792) (lf 1098971775351783466) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10551960982613777399822) (lf 1080987063388209219) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 7600977387255553949740) (lf 565315) (lf 565315)) (node (lf 843843) (lf 93461709930508) (lf 843843) (lf 843843)) (node (lf 3195179) (lf 8560145035292481929272) (lf 3195179) (lf 3195179))) (node (node (lf 57728186064937) (lf 1080966174814896186) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 140748897206292) (lf 16175145161) (lf 16175145161)) (lf 3211625))) (node (node (node (lf 9740061028098481635332) (lf 878301993096364056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852204069) (lf 8265042148516679974936) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 14161510436) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 1098979471933243428) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677893637) (lf 927843783054671907) (lf 1677893637) (lf 1677893637)) (node (lf 102816351084699) (lf 8855392005370522796062) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 6789149491433807593480) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827243728959) (lf 1044936275599491120) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1253521) (lf 1080947483117223960) (lf 1253521) (lf 1253521)) (node (lf 117111478853765) (lf 7600923349557583544374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1062947375842476044) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 1044939579771912254) (lf 3391803) (lf 3391803))) (node (node (lf 12550774955) (lf 954875280852942924) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 1008911878103760960) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 936849882931986452) (lf 16846250155) (lf 16846250155)) (lf 3277175)))) (node (node (node (node (lf 1204357) (lf 107214597963811) (lf 1204357) (lf 1204357)) (node (lf 12617883818) (lf 7526983234382605828120) (lf 12617883818) (lf 12617883818)) (node (lf 131405532684431) (lf 8855446073854818779212) (lf 131405532684431) (lf 131405532684431)) (node (lf 1067481769849749676) (lf 91262686642212) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379454317793297612932) (lf 900827138461597726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 135802505322675) (lf 8264898036627138740254) (lf 135802505322675) (lf 135802505322675)) (node (lf 778263) (lf 14161510448) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 140753058463780) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330428896601853558792) (lf 1008911880586788928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705591) (lf 8265006128515753967656) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1153025967338799112) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 1071984262045827120) (lf 3195149) (lf 3195149))) (node (node (lf 10847144904496058220550) (lf 954855489643642920) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 7527136375461634375738) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 140747017977870) (lf 7047274567) (lf 7047274567)) (node (lf 3457357) (lf 1153055657777070142) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 107214598701110) (lf 2483101701) (lf 2483101701)) (node (lf 130853293572238) (lf 7084324427007554584600) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192777) (lf 14965440524) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1098971775351734308) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797121270128132100) (lf 1008898686447255592) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825541145) (lf 7527109338470707314718) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 116011228954686) (lf 1630359) (lf 1630359)) (node (lf 17248985321) (lf 8560226090190170095654) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269899) (lf 112163273293900) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 819749698637578284) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 93461307228172) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 1153025970157371442) (lf 3522847) (lf 3522847))) (node (node (lf 31339370061863) (lf 918834389206007862) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668971721) (lf 8265069188806141919290) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454227529) (lf 104457765683220) (lf 62129454227529) (lf 62129454227529)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 123154966773827) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 8855274908481676066840) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178579089) (lf 122609505796116) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 936846584397053988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706439) (lf 918841538581725238) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957843482) (lf 8265042151815214858270) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777865) (lf 7674485120582419595272) (lf 1777865) (lf 1777865)) (node (lf 1040507) (lf 8707691958588081111082) (lf 1040507) (lf 1040507))) (node (node (lf 12819095707) (lf 131954482593904) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 855777391849848844) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 8560226100085774745656) (lf 3457325) (lf 3457325))) (node (node (lf 101716168335497) (lf 927847086018904128) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 7822338327135587500096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 129749620228116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397))) (node (node (node (lf 110510650499207) (lf 900827138058944536) (lf 110510650499207) (lf 110510650499207)) (node (lf 1499191) (lf 8855355973274968883224) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 127557509644324) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837136) (lf 114361826410532) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3691192343) (lf 954865381221621818) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1080950780444147742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 7674611221371986198536) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 104466221613104) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1843345) (lf 819742003264143390) (lf 1843345) (lf 1843345)) (node (lf 7822338331541218279556) (lf 864791192469504054) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1098979471933243404) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 936856487249707076) (lf 3408193) (lf 3408193))) (node (node (lf 12550758539) (lf 954876380364570702) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472298815690) (lf 918844283602698312) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584194637) (lf 140749836845076) (lf 7584194637) (lf 7584194637)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 107212585435160) (lf 1204359) (lf 1204359)) (node (lf 15839232173) (lf 8855148807692109463576) (lf 15839232173) (lf 15839232173)) (node (lf 8781650092566125265038) (lf 1008922873220038740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929871) (lf 1044926379994693668) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2885787659) (lf 954870333990141982) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 8264916051025648255006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 950360688390766642) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 140753461166116) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560971784) (lf 107215269642304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575611) (lf 8265042157312772997160) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1153049057083326472) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 140753326932016) (lf 3162383) (lf 3162383))) (node (node (lf 11342766215) (lf 819749699845537836) (lf 11342766215) (lf 11342766215)) (node (lf 99135164195684672269221896) (lf 8855301948771138011194) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1098956382188896270) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 8781695128555888640080) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 105562780491840) (lf 4630618117) (lf 4630618117)) (node (lf 62125695672361) (lf 774702707247513624) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 14160363532) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 12616859684) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794823) (lf 107213659029544) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107875993) (lf 8855274911780210950174) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288981) (lf 17181696188) (lf 6510288981) (lf 6510288981)) (node (lf 16443449529) (lf 1153051258119880742) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550660251) (lf 1008922871206674467) (lf 12550660251) (lf 12550660251)) (node (lf 12953575609) (lf 7600923344060025405484) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 12616761356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 1153049059901898802) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 1080963975791640630) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 8855392020763685584954) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 129749620129812) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 131954482741360) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 7600923333064909127704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906966728) (lf 116009885581348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363565) (lf 140749434142756) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114908697059465) (lf 1008906383028650038) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001528627387) (lf 7822338308443889827870) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007709) (lf 74770012209160) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 9003074050948594499626) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 819738704729260056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505183301) (lf 1080958477025542188) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 97859890708492) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 8707908139066776682552) (lf 3309873) (lf 3309873))) (node (node (lf 127555698237606) (lf 105562780975168) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928820162573) (lf 7822347334334842257472) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 103366038798356) (lf 7181262891) (lf 7181262891)) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 1008895936929988632) (lf 92918464454789) (lf 92918464454789)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 134154579509284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 17181409316) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 1008908577555374138) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 774711503340535848) (lf 12953559227) (lf 12953559227)) (node (lf 1826971) (lf 1044909887320358920) (lf 1826971) (lf 1826971)) (node (lf 17248952513) (lf 129754989428784) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 918821195066474526) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 900819989488533558) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 127555966140428) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 1062963873886077008) (lf 3522881) (lf 3522881))) (node (node (lf 26941055131685) (lf 1008922874427998292) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 927851482857455688) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 17181409300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 107212988088350) (lf 1335435) (lf 1335435)) (node (lf 12819193999) (lf 6862945483724127797272) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 122604673597448) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 801734195516096548) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624270987) (lf 89620801896478) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 7084369466302363254814) (lf 4362543159) (lf 4362543159)) (node (lf 2023641) (lf 140752455090226) (lf 2023641) (lf 2023641)) (node (lf 2023655) (lf 1044926379994775590) (lf 2023655) (lf 2023655))) (node (node (lf 14564139161) (lf 1008916280780783688) (lf 14564139161) (lf 14564139161)) (node (lf 12819325087) (lf 954855488435683368) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 93461307097100) (lf 1810637) (lf 1810637)) (node (lf 3424537) (lf 7010591508201761865778) (lf 3424537) (lf 3424537))) (node (node (lf 15503646887) (lf 918828891647868972) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 8265042167208377647162) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1153035863346249742) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 1153052360450097232) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 109964250185800) (lf 13221568645) (lf 13221568645)) (node (lf 1369155862660481064) (lf 7822239225953552613400) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 132506252353743) (lf 14966816780) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 127550328537124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956871) (lf 878307491996762156) (lf 9731956871) (lf 9731956871)) (node (lf 12953526425) (lf 7600923336363444011038) (lf 12953526425) (lf 12953526425)) (node (lf 6510288921) (lf 140752455336016) (lf 6510288921) (lf 6510288921)) (node (lf 15638143161) (lf 828755793683021866) (lf 15638143161) (lf 15638143161))) (node (node (lf 1302559) (lf 1080980471888609364) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 864785694911365164) (lf 17248559293) (lf 17248559293)) (node (lf 9445746397716005191888) (lf 127550328438796) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 1044938479991849016) (lf 3227943) (lf 3227943))) (node (node (lf 31338833158153) (lf 918836588229263418) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1080966173606936634) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1044926379994693652) (lf 15638257865) (lf 15638257865)) (lf 3260771))) (node (node (node (lf 22541666164743) (lf 878288798956634136) (lf 22541666164743) (lf 22541666164743)) (node (lf 3422855189) (lf 864774699795087384) (lf 3422855189) (lf 3422855189)) (node (lf 8855446076609772716176) (lf 116010422517796) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363537) (lf 936849882931986468) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013723795) (lf 107214598553654) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 8265069173412979130398) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 936823494652755976) (lf 679963) (lf 679963)) (node (lf 208915397509212) (lf 1098976173398310960) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1843359) (lf 918817896531591192) (lf 1843359) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 8855274924974350483510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 129749620228108) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 9003083065844430651448) (lf 3408183) (lf 3408183))) (node (node (lf 1400875) (lf 1008916277358231624) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8265096213702441074752) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 1098976173398310932) (lf 15906726059) (lf 15906726059)) (lf 3457393))) (node (node (node (lf 110512261111941) (lf 107212585287704) (lf 110512261111941) (lf 110512261111941)) (node (lf 101717107957911) (lf 1008889887871205400) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 122606686961702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315699) (lf 140750239547428) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7674674271766769500168) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 1062953972912341040) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1080950781652107294) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 927841587252805686) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 140750239547404) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 140753059151976) (lf 3293509) (lf 3293509))) (node (node (lf 59926403964965) (lf 123154967019616) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1008916276150272072) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 1062963868517138452) (lf 132507057823949) (lf 132507057823949)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p29103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3147e447b58eda1dd43fe87b70e4a1ed48318144a087410c07687b9028a1cbe3bc872ea10b0c6c14a508384ee1d863f48760a1031ec483fc7e90e3d41f634f869d0ad141ce266851920e9407619686d302521db457bc7fd20392bce7dc8af094372bdc50d86cf0a1a41cc3d787f30fe21b7c3448af31fd311942638fe89f8b3f140a2507b8fe61fc437050798eda1dd43fe87b70e4a1ed40a284d90a69416e184905a9a27344c3fd505ba07e4112828d05b0e4911f6232847c8e5b1cb4828832ea0ef119428d847aa0eb119423d447786c211da839c5211f6214d457984b520e311947f4506f8a3e10dc1e283eaa0db1434290876d0f5a1fbc19785370c921b82835c57f0c1141a61df83f0a0cf119423b50658f6e1ed27decfbd0225024e076902e812302440058092a017165c2bf900aa0c7121c29a498382de260a830c1310279417e36886dea0bb0a8c13b50598a4a416282dc7fd0f594076292901ca0b314d43d687fd203b1c943fd901ca077149481d501f8976118480f50579f62415619690538f6a41463db8774a09f067c1de504d899e171c364504b8d9e3ec457890498f5a411e3fe87faa08b149434b83090dd93ffe3d68fb095e3149434b83130dd92a0e0f8856894371a0c7ff8af502e205ac0af8af114362a0c156852701da2bdc367830b065a1db43b787fd0fe61c943f881452033136436f4fffa032286c25f850d0a421a0c29a87af0fe61fc47ff5043897e14d2820c6ed207f1fec3fe876d065940f618585272077143467f90230fe212143f987af0a6940e609486d10a4e03d4123830d059a1d9c3f98727028940de34b8309204540d61bd83baa0673f2c36f50318fe61fc2812c4bb08c21424812502f8a4e0c0c0948144a04b03a4812426d848e09b2816c79d0f6e1fdc36f47838f321fcc3c1502b8dbe3f2c7d85029848e0b32813c461096e409623a8fcd1f61408e29286cf19fe1bb4810c7f10fe61ffa80fc47502261c763cc87f30e3940760a284950dd93f2e7e587f0a037119434685e10ad140660b38982a02f0c1c80b829f0659405e293876d0ede1ff43f987250fe23ecc27286dea02b119428e847b20271a0c36f500f8f6e1cb27ffccff15ed3f161968d158e4a344e3fe876c99ff1b3c36f4cf5898e1b120c3c03d030d33be262851d08f133a628d836108f1334e1e68fc4999f169c2d284b28d9705fc2d386ca9997157c2b180e104a91c863db8720984f015c67d8cdf04be334a612c20d05f91f962c2860e81430284282405780ae33fc66f826519a51ef62af86088eff12c4090405180a212ca3a2c6a1099e173436347138f561c4c053473f830619e41294735830619fc12941e38f561dfa0c6d0030e6101661bf802680af33d466f818d034e33a40d2827d030606f4688859d0346015c02c8017184a309c8078252831b33d40c68ccb058a1cd4677873f19be07dc0bb81e319a6344c01c8227030e333c39880990fd61d140f047358f7a332a0f1ccdf02ee07dc2ea81e30e921f9439a8ffe9997063413e9014831b33d466f8177031a1fac3988ccb1ffe1cfe66f857b0e7e3452665ccdf0406332a39fccdf0ae21cfa7ffc187006a332a0c6cce919ea06347ff473b812a029a0c6c7450e76337c0bb826f031a062c2a285930006011c6898ccf202e0794809501799be07dc809c22319dd3ffe3a28cf50306337c66990172026337c80c81f71ffd40661628cdf02ee078c7ff501799be1d1439d8ce919ea05dc2a2818f000640541628fff02ee07dc0f0501599be334c0c1901384a219e41358d14831b337c0bb826f04fa33a40d3818ca0231314259500f8cfa1afc259500d873a173a805c6550b9d1b2e02c81a28d871b0c24f86ca8f931f943e45009862e0baa803c6570c111c3e3f6870e8dff1bfc00447238b1a19042da43e787ce0f842824707822a1c1c3914375869a0dd2802c05909651f4e38787ed0ea51c1638287d2a0071fac39d473f8d6a344237ec6fd0e751c06380873e8f87152c38287c2a0031acc338440f869e015420785a1070d3ffe3de8cee9ffb181c7fdc5db0bba14123e2c73b0fd61d4237ec6fd0f8a16d27fcc09703f207823a3c7ed0e8d3fde7f9870c88fb131c23e4ff582f206327f9c7eb0e890fce250829887db0fcc27683ec9fe30f241f74fef9f9e04f23e8c7d11fdb1eac3894feb898a3fa628e847a9fcf1c443bec7e50ef93f9633c82548f9f1f3c7f1c7e50e693f862f480a303e51ef616c8d068c231c043de854a8c1b18342a786109fbf1ff43924fdd830604b409882549be739c41358df29fb704bc05185049fb315a4316860a9faf14a423284c3096533860d981a719c13f562948433078a104a1d4c52b1f8d0e761d4839d09653d5e7ea864b0c923d5a7eacee70c8a3ba27e9c5e10c690ef636b86d50ad10ede1de849d076d17862f185e10a093f4626881209f9f04b409780269f9b1ebc2ddc7f30f3116e62dd85410b7104d609a80a49f971fcc3d7448f892a123c3764fc98a560dec1e2843108253f1e1bd84169f8b0dec294843908253f0e29484450a2e14fa7e0c3c507d13efe08a8fbd8e4a1ff438d4fbb8dda3ee639687b710093ede2f4850485db0b7c05081f285d70bb428182ea9f6b03fc09981569f670c1c7d74fb18a4212dc28485349f5f03d40a24fad897e14c27d5c177030d) (ReplayFast.packedGroup 6 0x12b41d947f38a2a14fa3f6c3bb076e43dc1bb835306c22cdc59a83c1083e0f6c1ff85ed0c2619b23f5c101004d1fa61db90f706a60d8487947e78bde0f6a3f0c52320d11f6e345901a8fb3148c87c47d58bb23f623e6c50d20551f0629090788f6b14843da4117846a045a3dfc52b2111061e2be81868f6f06c4670418b82f63fe20a3c527028d05e60bc818a8a73148429c418f82f2063a0c9c179032507960bd81e483c305ec0f0435f868e0d7a200c523080111d6230847488e3118423845378a4214da376c5250dd9052e293814a8287149c0a141498a4e0522377c5250ddd1bae29286ea8de7149437944078a46101a202c52308090ffe29183fe8807148c20144e78f6e139a3d1c7b70f451e1e3db87868f4f1fb43d346ff8fda1bfa3bdc7ed0ef51cce3f687328f1f1f843c7474f8fc21d3a24bc7e9092d1d0e3f487428f431fcc3d0478d8fe61e323a6c7f30e991e963fe87a48ecb1ff43b2476b8ed61f6a3d5c76b0f991e063b587808e171eac385469b8fb21a6a3ddc7eb0fa91c5e3f587168d371f9c34d454b8f7e152a3d4c7c10a951e9e3dd854a89cf1ea427347a58f4a139a3d0c7a709cd125e3d084968f471e8c24b509f8da604a484f419182f20642298c5210a6142ce07a81458a4e051284ec4bf0a6714842994fe5803a09527f0c67901be09fc1294477898a146c23b46f18a4a1bc27d9c5271f653f0e26990b29f6b10ec85c4cef88ca33ba3a2c2b90e8933ee0c18fe486db0d341b64373869a0dca340c4690d010bb60c082ec81c711ac07141a382fe068a29fc5290a7d11fe232847e88f3119423c43cf86a20f3a1b7c34d06dd0dc61a68370882714ac2094387869e0e1a0f9c18103e510562958414882314ac20844178a56105a20cc52b0831015e02b8cfa84ab060c12a42578306095a129c18304a5093e0c1824e84a3060c1284f5d863a4272674c1811fc11fc62658fc28f3314b47da4293852605bc4cd4779807e0faa23dc4cf0b8e1b1a149c47b145e0a4c4cd4535820a0c840abc52d02ad0a4e59d898305262ccc03282af097e1484286877901da1e62149cce908a6171c2678b3b097e148459f850d0d9e14d43d787f30fe20a4c80a8b3885272cec4c182af0a1a0a4c3ccc15b15250a4e23084bf0a4214d43d787f30f321eb43fe84cf01da0a4c8758b2700ba1a841db86c706a61a0c2384ce9899e2cec4c186fb21c22ce41578465167a33a459a860d0bde3d72870c983055e438a86dc0ed0e3d0a4e34b831305251c7e07481128cd30df4259447b9676143414e8a2f097e14844c185350f621fa438f82c30d42438c59c847b16660194870811488f72cec51784bf0a1a148429a87b10fd21c7c3d787f30f1a439c878899b0a3a119414e84bf08f633a467786b3166a0d4c1b3866900ba0e7c08a80eb01da436c25946698d16114c2e3851d117622fc87b83bb166e12a41bf837d0782107c7e7901b07b617b433450f19676266c59e851d08ca12fc28685210a6a1ebc3f9878d08f633a467790f10d662cd430683a7085a17bc7ce50f18a3a1194286847b19d233bc35a8b3506a643dc21690f0a1f3050c2718400a1df43dc59b83bb077211241a990ef166943de1bd843d077543d60628b36a1e72cd4878cb3721df17bc1e083daa1db03bc7d6c4bf0a4204548408faca1d712fc8728fb0a1d30f141f750e7898e2ce4517829d21c5439638387b8a1c712fc7d880e90f621fa438f811321c303b4549815b1335437e0cf85a899a309ac66850dd81b6024286dc52d15251de608a87790e3d4366295837b0965435e36786fb0dbe171c34186c6a1ab09a41358e58a1a71d9c39350d186a617b41f647918fee1edc3c850cf8f3a1fda225c52908951e0e3c18394a19b148429a50cb8a4e03b40a250c988460e62863d07f022943163b6832e8f0b1fa43c250c3a102043a860c2c31e8542fe2608114a17b1c7c3f48771065942ee2429040a17318c47e350b7883a2d223fdc7fd0a4a1fec37650b58da6149418786970dd9416682c8487090a3eea859c6a105761b22834c64d07fe17b48344fc78a5a03447e3447388c211ca1ccc37907311c0e216842f084e2cd45998fc9166d002600487ab0e05410e2939042a16303b40894faf8a4e0c4c7d7479d8f6e1e723c9c7fd0f25045e11d89a4821f045c243810e88ef119423b50af88ca33a2856c7b921571ddc19947df8fc21f7a854c4a109621b12853c69f0b7a1b02852c4b30d82171c1c34fc58a4e3f12851c30301da34561968d15205d4286818876ea13f0c447ddc5251f7541062929040a13b14b4082813702ad426e25784ad0529286e1e285048e4b148428686cf14350a4e39287fb028a13943764291852212c41494fbb9f76051284cc4ef09e20bba689cd15066101d6689832e80d701d403580269fd71b44816475f88ca3faa13bc277059a1d7c3b3c7f30ecd1d763fe875c8f3f1ff43cf8496a12f139457847798fd21de2824c52908a2132c29f47798f6214d23bbc7790eed2bd640187958fc21e52579c52706262bca50dc6ed209214d24c1ca1b13062bd284ac0e9022142361de908ca12709a40884531897a10bc2985091855a0cb2847c4690a09423618d82ef05e2092c541508b8b3a173a813c5090d12409a844c443082d421e3678af08897145c225853e95e71b3c5798faea0c7)) (q (ReplayFast.packedGroup 6 0x33c7ea51278b120db2892d065219903ee1bd841080e301c407d910ea2470f043d25121889e0fba340c69d0d01447e1bc8674a23b134c2e482c10d91438e28484b708520d54871511b8a3e41bc1e283730b0e0fba88cc157222f031c0668026852710d41e282929f8310d47e047bf8c621efa02dc19700b544561258680a2271a5c84a51118b8a15a2887c4d305820482886c7950f65442e24984009337107c33a406180c2059c4cd510986f6116a883c04d03ad441618890caa207433c36d51018a4a03bc34b87a3100a1baa87fc631082143f61ff8af50dd543ee80d81dca1f31e141cb50f38a2203a487950f78d421b2287ac03f011543ce3448474a1df02cc0ab4cdf8252337a876c049011543ae40080ef092d439e074901ea17312b436450978b560ee2800c03f07d91c7638e810e8fdb0c843f64faf89c21baa59fc4e50dd92cf67ef90471677425c7d747f389861fca1e5c569079618a420845e1826e055a2a5c3130a962bc2206c5e1081a0f3a59cc37b08250186030899a966f03bc1518114966b0f241f54b338b6a1e9c3e34a2f807e0dba45fc5850c1122ee1e385048fd7041c3f547038bda19b22a5c805201e0522030c16f00c10d7626686f50a7d0a4e31884148183021445d40619676143451784bf00c2106c14980c1166e0d743818b3d0b92152c5998429166a0f1445f805d01aa10543098b3f0d9e43343d687b1208e41fc3758495022122fe59d850d01822cdc030841b018a0372381c703085e035459988bb899e173487b435d8a56018420d8293117622fc1ae8b3d0b92152c5998429166a0f1428f906f16720fbc06a806d00ee17fc20984151f9e0dcc24e83810fb641da59cc3c505261724030841b117622fc28f83ef0bfe17e485c8b39098e41dc345856903ba18b4800454b810a133c87b435d80c210bc2168b330a962cd2060ca2f097e018420d82930846107c5998b35010a03041ae83531672152c23985bb0f5e43322a5c293010a018420d835d0a951a6e34d823c8f370d5423983db0f1e1e6a871c4730b761ebc29947838a1e0d543c1847281ff03fc01350958d9e1bb2844c58906e141a61e2841099bf1b4c1868fba964f0f042004a938ae23eaa45ec0ff01c51ea600487a89173065411947ed832a0a623eac19503b51a6e3e187588ceb0f041ff454ba1722ce21bbc0c31eb90d761b080c086b70654148427187be1412072c61b07fd03062e683b680c328bc0ad816f15262cec07684bf0182036c0728b3900c21f52072c0c101b605bc59d851d098e039423c8a2f166a142c84e87af0f1a1eb43c984c70a3a0a4c1a9827116660d6c59e85c90886077459b837907820ffc1ed90750c2617b4359866a86b7142c84e87af20621e348764271898e0a4c22985cd073643bc59e40e5898e147406080db145e05bc59d84bf02b62a4c224843716662cdc1bc85390f5a1ec4823878508f228bc25f829306a60e542d581d9032a2c9c8438b3e80c328bc25f8b390a1242743d687af0f6216ec83f8061166a152c07290eb166503963c98fdf08c228bc07685270526069445e88b90712114c21e84cf0b9a0ee459e8b3706ee0f043ec879f07fe010c05a80e508e611d4089835b06ba19d4138454b967228bc1a990e686b3160c1b64061945e142484e87b30fbe1ec483f87af0b761eb43c98fdf08c212fc0768527117a22e428f8449086e113c5998b37167a018403183790fb21e7c05a90b908e611d4089835306b20e4433a87e104e3186430d86170a961a6c3d482710012049486540c1945e05bc59d84bf02b62a4c076829301821fb428e84c720d22cd4285909d1f5a1ec483f811104ca41d423c8cdf0d1a00fc0428370a0d328bc0b78b3b098e425428e84bf0526422406a808520d211e284ac4bf0f0a1ec429c506986a62ccc834839707de0de41e28b36a11305bc59d815b21122a4a3f6ca2f02de2cec25f815b152603b459c87d58a1242743d8907f21290e2e39b8fed01610306517816f1676056c549829300ba03042e4838b167214742639089166a142c84e87ad0f5e1e4c3c687ed08f22ccc263851d0526172451780ed117622fc87181dd166e41d42c4868b0d6619cc3ea86708fdb131c3f65089898e147423c80dd145e12fc0768361166642243d68538a113438c87a438b945e12fc1c540c180ba28bc0b78b3b097e056c54990890a3a131c29c87af0f1a40c40608479166a142c59e835321d943c635086c6a1db17bc3f4c3db09c21b82060c16f167628bc25f8b3d0a721eb43f48b3302b62a4c07680c121c641bc59b40c182de2cec59e87e9166628bc0ad8a9301da22ec45f87ad21c62cdc28e83c507de14ac1b4836b08ca18242ed80dd07ce03047e750e38f263f7c1bc90e28fd3131c1498a2f0b9a0edc1b08b350a1642743d7878d0fd1422651784bf16720e2e284909d0f5a1ebc7ef87930b764224599838b166a43ae1aa90e781d211ca1c5ca2f21122ccc02e80ed217211cc1a9838b20de2cdc871c7d921c302cc06e50b981d228ba844c05d145e03b414981a5117a22e41c484cf0b9a43dc1dd83b7166e0ddc1a987d908e602d405b80e5805a039403486ff0e1141e615490eca0d32ccc1a9803f0b0e0e5c1b8837706f20f842098b36a057023c80dc03f08f13fe60838fd9809e12ca670c36920cd1ff62c285870d82) (ReplayFast.packedGroup 6 0x410a90dc8070ddd18ae317862b0ad148660ca8296a42f272418689b884f31a5c13c51d38bd615a2649c04723a530ae6158c92a15b46a42da4ca7830207cc2b08026992342b47d84c8d991607f46224c69991a081c6534c3f987e32446345215837a080c4c14c9184063242909c129219548462e486faa403074c900520f992a0c9c656520d8616482e1828aaea3bb1c2c39b4c8183f24772638c4f709ea45f2615cc81185606ec6384c81837a3202611c22b0b4618d2610c3c10d9e3b4260fcc23183e31740df8c20983f07140dc8c1e9847323463281bb1845324e62e8c210386324a8a3c1e9228d48264c09205860627228fac52d23ea48148f79207a3da2b1a902d1f50a5a2a7c5b7920386222d62900c59d23ff01340d14c818392307a63fc5d10bed315663f91ff18aa06f464051ff8366069c6384c7f98ba324c0d68c7e99bf1a5c66f51fd8332075a8fdc4bd178947e62869144a3eb14b48fa91f786160c241828a9ca3eb14b48fa8b6106062aa28fac52d06020c1c55c51f39fda1cea8f8c31116212a461828a90a3df0c4c1878aaaa3db0c345cc51eb8e661d4c11f4099813207928f4c045032117562ea81e4a3cf19042c685b6a3cb0b8c19151e386162c1a8ebc047031d453e2c9818e9eb302648eb4d0d8bfa15a2652c4b7229d2c2e82386ee96132c3c585841f16111d1e3a3823c8ec734346528c8d037a319213cc0f506261d8c13c4e7b84ca39d2686cd0d1926070462e4d0d8372071c6384cdd9cce3d640de8eea84eb09d40e081bf1a1909d673d81cb19b909ce13a849504e547860de81c319e13f9e01b835f1fce02a28efc02f1f551f3e2bb91db0f9e17da8eec09723ad476e01a8faaa3b30dc401f81dca3af175411f87478e8e07928eac0470b22474e11f87c5031d47462a085450bed473604b81e49e430de42118400980b03447ae4bf5a39a379c72f825f1e412fb65fa8bed084630128e7c26504b638ca8e6d1cd1bb6099472751cd84b2096c6d94f239e46099412d8e529e47398c12f8f22a39710b4213842f17d52fd620f842917e947262ec86069ea3035c22f4e879c063a2c1328f549bff37fc74382651ea118b63168381082104d628d83c5086a17fc1b483e88193032409a4dfd875a160c01f8372952737346fe8db31a4e00d40de8a92a38f15fc2c286c09e9f12f421185329e4b12f429c4ef7888619b2768c4270c363b443758485092214cc88683fe9da3200c402879520ca0ffc24185329d9741548664e23897a10bc3fd4ddf9ab638dc1048ef69aef00fc2c183ad06e133967a88ee50c8e3d3a66acce5037a06cc0e48cd499cb35dc0e181ad19c935366a68efa9aef377c66b4d4d9cee080c6bd4d259ce235dc1018ef4807b00f46928d4d03fe34da692c2011c4500f66bc8e7303fa3b4201cc039007a00d46924d759cde35d41018ef29c4708247114ebd9c5e3a440fd8e429cab350c74882071c85391e1308e0c9c3f39146a282071d25377e0db8e0e9bab37546ef8edd03ee394a6efc1fb03fe38ca6eacecb1d7a081470f4da99baa377c72a82691b51377e13382651bbd37567928dd504d6391a8e2d1c51a6607dc6ab51c583fa07e47194d499a923af41018e1ea38746447d551c192ce10b44af51bf89aa14ca8bcc5cb22f146f62858532a377142c2168532a2b7456c86651b989c20ffa8dbc4ef09e20bc28dac1990b5146ce22e90af08b546c620b8415095e14040ab50af898a42ba8d7c5dd079d46b605e80bf004d46ae25f90cca3531eac39c50d38d2e1c9245ed0d3059904ce09988bca34f079c10951a5840608246e751a38b6e01a48d0c70b0f95467e205845aa33b0f04201501f81d2407a081c1e705d503fe08180fe81cb0de4072517f85ea45fa8cdc5ef0da21b828b1c0e922c5466609683cf0a09465e096824e89cf139c3fb501f8a22407a816d02d08e946566b081fd1d8d464e7d08f3504c23a2a8c8cfe30e21463e25d918d8a221a247f590f28eb717d4370426d8eb609b2760d18d2322463c760519183ee080c6a6518f83fa356a8c6ce371c4607e469b4d5383ee080c6a94fbd81da3ef4865518b89ae43321d7c50f08e90e861d783a1096546262cd85990965461e21883eaa30b3e1c79682611ced460e34b87fb8ff614ca8c0c0ef022511ce1aa8472a19f433c67f51638a22458a0f0c09903c145fe18b917d83ce0bc28bdc1e7041d07b60f685688eb71e743ad5083a16a1a5c187908310011d1e3a38752a2f30dec21d83baa2ef0c1c07a91758f820cb28b9c36719dd45c615a86a122a51fee3fd87aca2df03447e4516d899e171c1d9516381de1a248b1516ba0621c9a125c24b0d1d1e6e25c879aa2d340c436f5167813a009a8b2c0d10831458e151901ea2c3044408a825b0599457e074915d8546044a8adcb3d0f5945661a8850485670acc1a151578dee44de15a9136a2ab0bdc8a851538dee41328a8c3170685453e2848532a29b0abc681514b8d12417a8a4c4b102ad451e0ce80268ec71d8c3b0900f1677200459d514582520c443699058a28706540eb51418a3e04f289fc00d0a3e3fba89ecfe706bd44ee2e686c8a27307c417851058252441289bc319068544d60dd8eeca267172436151318b0e0dc2897c3870965337e07a8cdea25b1b443d2512ba10e1a5c24b8800a217442c0a151298706))) (q (q (ReplayFast.packedGroup 6 0x7560ca81d4a67b10bc2168bc097b7108c5ed533b8b0e0dd28f6d20323da2dba99cc05d03b54cde11c832ea66b1dd48328f24a66710bc29c53318f5a3c923e2c23f0f8a05e28f1c30323c54cbe23c908920e9266e1bc8f250f5a1e4c4cd532d8c264cae18d9284a65344943ba511b886e446a993c18302fe0a6a5b0c30b16c14c96181830b17454c8e3419072a643496411a8b20a63f060c0c082ea8f7f03143df531d84fa08ca98dc379083a0e5a98cc05303454c5e2c3858520cd4c562c38608a62745ac370531188a60eea5d8c5570c112e865d0842f08462ec25d0cb9d084e2e82987c5df05d91de628f85010ef23f3a969c51125a54c361b083ea80a30154028530b8fee419429850438a1a410a868d0d10db94b761e2843707dd264e96e87ae822f045c92c8992965b17d42f78b2ca60b0dac98253098be21b72983c3db25ae1b6a1b3c367260b406c020472d8e5a051288fc41d223d4c0e1b09230a603128c28252ff8cda37f41f650f9a0a64bea2f5d0f90f610f1e2b485f9078e07c42f552fd8c060fba97dc50d21994be64ae842512c14bde076901ea43f08e490f47e98a261fa297ac1e704214bce11d8332964f107c59352038626480a978c35517014bbe28e813c91730c6c45c5179810e45e2976d01b02414bae17c813ca5d3161c1b6432b846a0caa973c31b249d4b9611a89908eb7144c3ad52e38a26417a265cf2f1bf6097c73f4439899610e429f52e1a1420cb296fc5e9079d1c261de850480cf1c240334059869e016296ed0310db94b6e11c83328e1f17b436e47098e1e1c2296cc7a10e4d4b5e1a986831f2d4b562e5866ca5a703a47f552d183ee39da967c6cf0da22e62966c0f5258d49de2899276a5970c2c1838b88a57b13bc95e52c9846a0cca963c5130bea4b161968fc525871dbc272907aa583140409e443d887a0ea295fd2bf172a0c2c5de52bf86060c445f352bd8a0604f295dc60104214ae672c8f1d04be378a95bcccf03454a8e2a692a29bdb15942b083511bd94ad663e8c5304be327a168c36f06da00fc2c181dc82fb048c865417b82f605f416852b38a9e154436c5107a20e01cc0ee52b1874e406c1b852af99d21412956c5df03e54aae0c0820ea5530bec30652a7a54e0c441868b88a54f2ef41898b5c9e473c8c6f445dd8b0e17743034747812e1d1a952c5df0c0d4a8e2ab8606a54319dc36c5217a42e0c4418989a880930124044529f8da21b3c583529d832a4a6e14882990202095294cc19d05314a5e36886cf177d0a3e7918de91b6e09646ee428d851e0a3425952958da21b3c5de529389361412948c19504554a3e2c2858708fd4a362a8855f0c0d221e2938886a517107c8de5289818a0ea259dc5f50db91ca63948b3a87070e0c20c52878a3a1412942c1e704614a0e295837b20214a060f3822ca4ff033c013527d8c5619b2883d10703b949ee7e5905ea3df10ec8f7527986fa16a293bc6d10eb549d62fd8568a20f441c0455273887619b28a3c233228e08c2938c41f17b544261dc9109076d49be026808ca4db10a44f0526b8d0649a62649070a4cf487437652658a1646aa931d0812355498624f84a10595497e076909e96c30c1c1818b60a3ef47dc8ea8ab8a06b132c21c9034a4bb14f47b24f458a7a3d1292dc23b12a5495692a8f16a4b308ec11c8982a4af0c2c7e284e52081495629e8f04a4a7095414d52518bde1b727bbcf830a7a3dda927c13105f245f28ccc34f08ce12ca76bc01d08d64662763d231099242248384ebd9d7a3b1c10281f71dad3b1e78a81ff1d8d0f3607b80e280b70dfc02d412f825e0f340524d299a5234741028d20a49b060c0bf8296a3ab0c0c8ea524b825a060c12b85651f9d48ee216842113e144b63ff87670599221e094912c910b221444380269673031421e8b38a3df18c41d444738a1e11ca8eac301060a2aa23e7c2090f9d3d5e0d991d499cb3d5c672501f8d12407a8cdc5132335152e07a854a8f0712e43c147fd8afe1ff23e6c6890f99478618491eea39707e48e64beda3962fb2890c1c123c139ee1348e7aa1e7147c89050458d9e4112064c3cd01912cd628f8b34830f12ec879417782ee061a888c4c3222146e630d91b90ddd4166367830b20b11da616687690ece403c3ff923aa0231194808524988460de41ff448d9fbe149c368902f025212343d2440d8a0a027c2065247809e0e7c1c3524587823c82921c4bf097624f2920c5610aa648fc304902d869a0d4428f844f07d53fae344902c88eb142425b86891fd611d2461c8c30bde17d446248c3925a17c4461523f8a3e36ea918c51d246148f68188cfe9f2f130c28a906688830d441a78441018a104a7cac449076937b636c85049b770d341a883f099ef3e54781863d1f2d33ae22483ea99ab36a46f682591b751ede66a8cf70f6e385c0dd8ceaa47704a491cc311246f1bb491ac495028948ce0748dec923748cc20f8429123548ce4928423123148c62648478a45f04ac28243b5869a0d3c04184d1076933de66a8cf71c7e06ac74f516d869a0d3c8b6522d898e48ae28e8478a453131c23c522789a6119c1a786a101fa12ca912c1090965488e288910308e9488630985ab0cd5444628a84788597065418d829885930b2c27282c88dcb170488846dd8dba135c372521f8be2194290ec4d709ca) (ReplayFast.packedGroup 6 0x147c934923126061a0c1a692610e0640f480b88dd026a2dfa381c1310a3e2d9c381850d0262147c59e87ef21e52d9e464813516cd49862368708a2ef485493089fb22ee3ec2930c6cf269e1f344d95215a41e1eb490a91778d1245da90acbe3167a2da2907cfb113a146fe30192f48e1314348bb92fb0a6e3d3c2438485268e1c244e5829f24ad45de28687af206233fc4eb9169a02e26e2885c631260143862df90d186fa0eca53ac7ad237e1e4c3ec4a73853e45da298c4c7096510de7e2832d06d313948b4876e815317243644067a1a20da409f852f064a05d49078a731502147c0338a7b1f621a243d7903125d64d2a033c50d21a20da409f852f064a05d49078a731502019c3fb90650a6214dc5348427261a29d2033c52f21a20da419286fb027e05d49078a7315024dd4534842f00ce0be49c593a7146d019e1e88f7b1af610dc06d80d914ea342c77d8d9d005608ec05a80b700ce02a2378cfdf208e1bbc37884e5246929ce1b4830b21a204fc297832502ea483c28690590d9e138c3e6926114f23b448368a73208e1bbc309935ea1a3485409f852f06d20c940ba844f241e438453d84b71f621a243d785bb206243449aa50e186d204fc297832502ea483c90a902d0262147c9b9850d089e42bc9c5922914d21a0c1a984bd08460de47a787ad0f5e1ec481887850dbe0e5c870910aa3170c2c3b687750f82411c832918b091d48561b4813f0a5e0c940ba920f0d9e40f43e6868324c24d3c51f86a125fe12d42438485242a495c2e3829d0d8d4bfe286830b25f61c943d687af092a3f7c823903125fd4d3e367930b853e416a930c36926fe40f290ad03d0d06121c24284bd24ae0a7415586c70b92288a907d2610a3e04c4156930b06164e5425f80ed25f6407c3d887b920fe1ddc9758115066601749078c1904722d42907d2fb0f5e40c43d68fdf0a5e0c9437d850d06161194914938b0d064d3c36f84e50d9a050c05980dd07ba14149078c4518fa1ad415c921519814c2e25f80ed22e94986227851f272a0ab425f80ed0a1a4bec80f87ad0f5e1ec43dc8fdf206241fc3bb92eb022a0ccc196805d06160374059814309ca1b7c341938b170a2d4411a8b1f21030ae4930436986d24d8c52f908114ba147c28686cf261629647d887af20624e32985c6cf21022974286851f215e4e349858a52a10314349d88a591f621a2484053b190d621b4098851f026a295c28690af2716294c34190811e9d4ebe1a9847c9a6f081c69b53ad8d3e1b229d5c68926114ea63d68536a0a3414429b5081a47a1eba088d08102214e8e1698298a7431614347436986d212fc28f850d25f61ebc2dd9031030e4e840b693a317c22f8c367938ca74705b425f92fb0f5e40c4286851f25d601849d18be927164e9e3419308a74733fc9bfc68327154d8e17b8131228149f636786e086d30da49d050f3a7161a0c67f8703922a04d45ee4369897e4bec3d785bb030e40c4286816d0262147c1b4870327161a0c67f891526fe2f72381c90b26fe2f5a1b4c4bf25f61ebc818850d205a113c0b6851f21e648a49c5870306d21a0c3458cff0dba24542f6862b0cdd43ce28684bf25f61ebc8189363089e40b42dd81870f6241fc3d6879301da2f8c48593a30d9e33fc35093610d06445487983ed077e424c02e80dd01663c8493e8bc4a127424c08a4703a7161c0c9d2c68319fe24529d1cb691f762f8a381d22927160da434186af0d161b7431587028e13108c38489faa743147c098813f0a5e05d417b813ca68f108c9a389b2a73f11ac2348252a73b1724161539ba0ca4bea9ccc68320794e5e2e49142a5ff113c18586cf0dde05243708613016617b497f80dc8fab17243ea5395897e0a9c8bb53918d9e1bba9a0c71b20fe3f7c3d8939087070f141c14bdba6822f6c5e45341885e4d029c9d065201e4e468d584d921953eee25f80ed06261a5c8ad921d09b23eea9c7c6971f754e36975935100c149f62e3836324f9435e82684cf21ad498635085c924c21b1a9c5c4c720ed4e268d680dca0f3019483c53878b120fa28a8c6f7056a45429c2c50d0a6d18a636b862926014e0e0768148a6ff18c49bf9300a70312fc97d537f89fe10d4834862d069e0ef42ff83e90b0619b2980c52b078a10d49809068a0a7414c29c537d816a187c3d4537b89420a6a9bcc42713dd0f261e480a4a2b3119c8ac53778a1a1b829bac44906c211dc1f6870f8d061c3a9b9c87d026a29d29b6d36d13954dc67188e93040235129b7c0fd056e48629b6c42f13a94dae2868cfea6d30adc16553678b120fc29b2c24907994d8e36684ff21e64d862f686e0a6bf031421b935d878a1052870c05d21c14bae09892eaa6b71b449acc50d25f64d5e7e586e0a6ab142423853538da24d462f886e0a69f2e2c59792fb0be2264a9a6c19f045904d6232852b078a10d43168134943714ac50d510b8f263f7c27284e122154c361e2843126194d2e9848a36a4ff032c93f534992d245144ac47c7833e08ca3bdc77b0f8d4d1e85789ac8ef31de409e5345878a10c407d51bf8e563f7c3ca87ad237e1002384d0af13c504d609a8708a11f15a41de908ea61b147c98652c1a5820faa3dfc37b0f7d4d0e12480e28bd7108c2f58f4e97b710bc5ed4d119a223a140d58eaea683109c5e1533f870212ca938c42d24e1)) (q (ReplayFast.packedGroup 6 0x1e843ca8489080d017e4fd805f27721a84368815f12f60c0c094876916fe09143b6832d249a0aac4b1936f131d212e21f835c80bf27ec9e189c313f61b3c0af897b06160c6c02f82b9059603f44b182ad249a4ef47a68f3d0ede136437a82f9206227e49a889a080bf263c4fd86cf02be25ec185884b109a0aac19690410eda1dbc3b88495090a1a5434986f1206241fc7e284d9024e049493e8cff0ba215cc0b5896302260454073805f0f514ef616580eb01fa3f141568962917722ec2b453b993660c044fd9113100e1ddc4d9829f24c14e3e28684bf26524e3a979d34f13f527be15592f280fb4f0c03e89c3060a4ee203ec9f70a1a0c9403e93bd277d01f6185897b1eba301405989ef00fa186c21384030f594ef69de93c0a7874d3c4d953c18d420c9431b86fb13ee4ee44e193bf02b20aec706939912f54efe36789f712c612fc97d87ad208e1bbc30d89ef180a05d29dcc9f70a1a1b3c8a2897b277241b28c5c76d23161ed48238b3f890a2cfa9dec30b0e954ee682393b90ddd4de61909378a77705744bd505b854e416a9dcc61b06424de44f75053855a12fc829832c8e9705644bd400980121d2a689c29f1a2642ca9dbc5ff0ad117ae25e83790bd54ed680d932ea76715fc36151d388ce11a427c84fb23a54ec64b189dd931e01944ee40998ba60262795c60307d9324e2c981a7192539d67958dad1cea098c7244f2b9e56375c1308df49e5709ac12f8f2a98ff18f463f53a78c7631fa8eec03123ba01a29c7c2a724c146061539180a71b1b4c9c3c3050ddd4de608280d126eb04ac0ab471d81d21c740c3436989b20da29b9d37304ca097c79353739bde09646f04ea1835606ec75053659cee37dc12f8f2ca6c7133c266845ea6c319043238fa8a6ab02741074ad5884e10b456a51dda3ba05da809d01320e54d4e7808ead034e39fa9a5d34b1e2218fc785534b8c8619047cc53478cf2094298ac12901ea0c340a552fd8a3e0f1421a92fc9ab7010c01580689a6f356c69b5149881a45221b3c4c506cd4c362f381f2a60714b4095915885971a8415c82ca88071e4c8238402a6030c2c36786ef1f72432a739c2ad203d14fe26685190a7d383626986c49bbf48a4347403b837a476a01cc0391bbe347401d8d3a9bbf00cc01b8db09b5738d473081b31c2535e66d582631ccd356e6ad8ddf040635e26adc209040a356a69bce731a6e377a3f1cccf225d1f76315866a89071f743f1879320ca14dc29c84d509060ffa57ace0d1ec2099474c440588ca11a43474403880a100c2488fae892718c49af41478292051c249849509c613942038af50de54bfe007800b04a615640d1527b87220d7a930c30106593fae7f58485204549361859090a4970c2c1b14383819e0e0a91cc0fd0d4248e2194c29f065148e615d924ca10b4214652521596fe2f721b1d0471fbe0d8a5d9cbb306220c0c5ee4bb397220c2c5d9520f9f861b142c0901699c314349a940738d1a131c670405b80e6016a8fbc2ad214545de098924a96c32d848fb47fd899e1ff288ac4b726a91776351911487c30f842ee4473897211ca852d0a721494166286905887e70fcc3645169a62a0faa885c67107c619aa85ccfb10a1242163d790312295412e286927b25f5405e33c868e9f8314349ab4fb3893a42e2711c4d919fd2dfe09490471fbe1b4c91c4af78f5e16ec0c3424b8616186c378413581ea4e3a03ec5371f624de2033c06702ce05a403e84d3026a14bc37d824b00ce059c0b489d715ee26e44fd8fb10f5a3f7c7d984e50f992bde28692690d0645a209ac13509a614bc37d824b0d9e2bdc18587090f9a1b3c28689b313f227bc34b854b1c4602cc7e489dc95ef2bdc4d5904b13a12bde367850d26061c0c9b680610a6e1eb43d78b3d20624d445b64709a73249a2316cb3d2751092e07e86a105763f0c36285810c5a092a09ac1350a5e1bec7e182bb09a61a84362858101fa405c125462d81fa2dfa09ac6cf0a1a18b409a905909c63b444db904b13f104d6316921480fb019c09a80fd00fa059c26986a105763f0c80b86c50b86092e12590848c5b11b493493030d061c22314c5c30d8d13ce6fe803f06e6162436343f186162bda1b1c14702921394247407d80ce059c09a84f300fa0aec07e86a10262147c18d8295027a0b7488589f480fb01f40339177026901f60338169026a13cc0b3901705761a8407e924d0a1a134c098851f0c5212dc7d887af0b7640c403e8bdd0d1211c436e83530bda3f0203ec6cf09a603f415d812102624d94350851f06c601f401f93611f820fc2314c90d17ae14ac1e284350c5218b484785c30bfe4e1c36344f380ce059c80b84f3241e0aec35080fd0e0627ec7d887b90eee0b2c4d3899516cf08d4155833286c71a8418d8299009a0a549268b67088e171c8b686c7004e092c1b18b34a41f019c8bbc16705761a8407e84d3024245dc5b385c727321b1a8bbd03d0d061b1c3338661200113ce033816702d2405c4eb806702ce05a490787af206213ca879c6670cc20fb2279c6cf05761a8407e850d09a614bc09090d707ea14341f8c51f06362d9c14c800b007e067c1c3936107e213e427984b2a02f0aec35080fd09a62dfe918930306d604845b3c31b05960a640ce808c826b019c0b38169026a45da381c13105f2450209ac50d0262) (ReplayFast.packedGroup 6 0xcb414e87ed02b6208a200c401020a43ba3eac2b90fa90e5e1bc84231a9604541cb856f05622cca498c15b10b5249615c87ec92131b4c30d86ee91a3133436248938d221a8446f83050dd904260858013004a008400d810927ca224c442938f1135224e18181292146410c15388da90e747dc44d4849926a4f9c43986cf10924b4c49848498d9e24cc1a685151f2e1a0c42486df0dba144c2f68dbb1249212649984c327ce21cc42489090fde1fe48238777208a23443508ec3249a224a9f4c4c70d424662499c935109224249f38873126612fc97d87ad208e411446887b90eee1ebc2dd8187249a24c444984c727c14f9e9f388d1126a21249a78908a7cf4f9c4998529244d4f9e49a834d246224c4733c6cf0f9933566d48cd504b6097c73353e58a5213348cc484982da21229f1c34d24614f863508ec2a1930d349164ec38a5a04148cc4d4f89f613d42594d4b897a4322313c627040607f476146279aba07dc6a746259a6a352c0ff8d6c8a8b18942a28626a7bf082471a53dd86062efa9edc5530ac2181a9ecc4ab094a04ec09c8ffaa4eb180493a53d79ff641aa9eac5d3239542162869084a2bb03bc8ae53d39ab234d40fb8d4aa7a341949c253cfa5f6121484a505da68e41c2400c4bf21a51d8685a88010ec20c3c34b905ca79b0eec1db836500b13fe67fc901b011106a60d48ee681531a8415c80a8a7731a842e482b90d91436e28e9060a0bb03bc123905c9fff4cd47ff40a9899a1bd405450bf82e20182802c513084217bc367927d0c3619d43f74fd18fde49f203ac0750ddd1fb608286a10fd93ede15690da8fc740143f1499d933e10a44ce41e59f6e0bca004c00903c909de07a82769d4b1a7c2de86c899e312c40438fd099cf33c467381a719b12a0e54182309a2300c4688426d8d1203a40c382a304d93a6e75281bd1d3542de156871c968b019485f4277848e04a413b428b85120a2c9dc4a438976290a5a0cb41084642da5a0cb45083e2d029e5c57f0caa18228d0c043072201a48d085b8a7930b4c12845b38ade0e3431f85b306bd095e16282568b67078c3e585b2832301142c881b703214f1e16e82fca78b16440c753c3807e44c29e0c55f0b0a0bf4347851d02623fea9dfc02b07aa34429dec3d513b11dee3bd85b8a777157c30753b9833a1f8a92ed25d1ed94b4e25d92d2a6d303f49b44a43860604a4521533586161bc21b7cec706dd123e3ff87270da6123c817513b899e1a8415c913a8f2f1e5c239527b81fe12ca862c30b16fe43127dec6e120421bba7d7d33506612e1e7d792488f2f1e5c3c9911e97071e443704b7d83ba02148ec4b6d86c20eca5afc6130ddd2cb624a9094954f46242e74a43855a03a47de49b7936e290c0b78b869487059c52184bf25f61ebc81885bb16da2d7c0c38b830a3a056c553806716fa4bac2638b2d20e22e2e34186dc8bc7178c1e744e78da21184273914a96db2e2c5c386d10f9a2e0c263850d16da2a9c93d905f27631a0c838527b8fee419497d84bf02b2290a5c5cb6d02be2a9a5b6d27b16da47dc5218b8b02d62e1a979d05f0fde1fdc7ef9065205e121c97d527b82da26da5c5c50d228a2e2a907d34504523f228f4c129208546f62a685970d1e1b02896c4cf21b144960c1817f052134462b7927a8dfb1bf470a81b71a211bf60e18d10831f1bf40c750d78afe181a1f4c51b06c20fa286accf524221b1a861c6a10576134c9075083a18643325d8cce90bbe02840f949fb8ba6025c0578ff703c927e62348254846f18f436e4117822e01844c3823713a927de1008e1c93cf15345d843a38746013c1c349d182fe060411745998b3246241ce89b3898e0dca08fcde321aa3d0208cc11f023212ca0c6c02f23d206347d5498f85b209524bdc5770412476a33ac793208e19d424886ea92c703f414a42b380be2744159816912c51d2e34786c685670acc4d9908313ee017c4e889fb02ba3eec4bd42b380be27449dd90d70f6241fc076908313ee1a8402f89d1056a12fc085874b13f61b3c7e082b300ce263c4f382af0bde04544fc915327610ace02f89d10e960c5484189f705ee019c4f385ef13f21bdc15950d7a1064e044fb508380be05c44e84fcb8f221b8a4e1cfcb23791d2e4e1874b2106017c4e889fb01fa1a8415a8319052a09143b4816312f51da6369812906221da2841c9c300be27444b1815d02e225ec4fb812913f60c4482149dd8da60c3c4ee474ba1061d2c4d989c3061a04a44e189fb0da62772841c9b312c603bc15189c3048e420c4fd49dd848e44b485a49a1a6520cba03ec4852249017e4d0896300fa25ec4fd805f13ee1434185918b228a270c979832d136603f416582ab131d268603e897b13f6017c4fb850d0616462c926407d93f6017c4fb850d02b2258c25f90cd0f721ddc03e829d13ba01f414e89fb00be27dc286815912c612fc86687ad208e41144d987b90eee1ebc81886cf0dc20ccc2f682b9131e08d497a89a080fb27ec02f89f70a1a05644b184bf219a1eb482390451366041419087b90eee1a8414c8195131e0ac403e89dd93862136182832c80fb05644b189fb00be27dc28684bf219a1eb4823904513660c8408286a1053206544c782b10f721ddc3d7903100fa27e419290d706662774048823519fa0be44d0472b855a0cca244c7270e56)))) (q (q (q (ReplayFast.packedGroup 6 0xde4285928b0f5a1ec47ef87930f0a1f6405988b91152023c03283991f5a071c0e08cd684eb1f0c13a8905120e21b425e922701fa0aec94582cb0f6222a43c28c1f0ec601742d5839884eb1f0c009801b02ce21bc43f8f2506161eb41b1831b016622e49958861011e218c11a8faf1e023bf43338274876b1f0c47288e311c2142c25e928b0f5a1ec4823878520fe240c30f861d22b6231c1da816710d10ed618584bd102218dc1a280ed24ce1a4c1cb805d00ca1f5445341738f860ed4414871f10ea0de425e899b02e621c497d80ed062e1eb47ef879310e61f6243ac7c31232142c18b817310de42743d68793233a21ce05982bc8e3f21cc48c8923120a142c38f853690e7266c49787e1120d20a63e1882882131f0c48d88490c260424414c8911336223a084c7c302122464309891b125e1f843f6c16d120d1f86792871fa66a1eb2084c7c3123621240b690c90c261f0c31b871f0fc21e4c3d6928b194a12f408447e18c261f0c31b911f02123ffc491471f920a243488f910d19490ed647288e3097a447c3c983b4847b017c11e46f382c6228230ccb330ade15b41ed423d908618640ae88431092107c2859051108608f442b86191092107c07c883310b6207c37b850b0e3e184c3f0882f0d2e0c4c85984e522aa1bcc15f8805102e419484e47e1883e45c44cd883e8e3f03e441983170036008406982bd84661bdc2ad801b05ee45548a882bd03451866424841f01f220cc010801b1072186440f80d3270a1eb43d790310e3e13943ad882910b62cf499a932d105d1c7e82c885a8c33212442d8839083e142c29b87ad208e186434dce670565186626393e1208a20ba11ec8491086216c0b1c50b1841017e11e805f103e019c30c405f847a017c0ae883880bf058c40b84bf25f61eb43d790470b76017c417904510b5017e296810527d2061c02f41638a5a058c328d22710b620e49a7882e821f0ab40874619847a03e441945af8c361a5c375423da05a1a6c07c823d0fda238a11ec84901f21a6c47f84270c32059c4348903047a1e4c998423da47e17b428f837910e6109c19284bf10220d341a2924909aa14cc3d687b10f66411c3c287df0e3e1f8432892410d2616bc0fa823c90e7186c48146198d3603e430c88e08e3f186c5c346198d3603e40b38869097e40b43f688e317423c943d8907f0c3203b40ad88888c3303e41a682ad0e3e1864478469b82b61a6a2d8c5b107311a6e424834d06a215842ad816d205a48fc3f6851f0c6a17b41f5806701b2106c450888d113a223c30d83791e4a120c3d686510f26411c11c91b911060bfc94246198a3648a230bc10526e918462278f2a821324fc3e1891c81f3042407c885a8b5b109c29c87af2062338207cc16d01f10f0e66a8da904ba09846bc40f9821203e448b423d8786185c30c86410c22352c3aa806504790f0e211837924921f841e185b10b5a1a6a3f6c34d06a2147c675410981f21fb441c810902b622321dac7ad251504261da80f90fda21b408487fb12211fb63f6816d02ba207a3f6c7ed02121fec405c16d10a11fee18891e88fdb0ed40b688168c4f189c71c8e2503f234e21dac1690769139e3579364876b0ed407c883888cf109c4f043b5821203e4424816d12220d341da89071f2a24142119231210a24321dac911069a48c4486841f2109042607c817102de20e207cc0f902120ed40b78816876b05ac07cc467076a03e408488490a4621e43f683c10a2604a41a6923109ce24f23f6c0f912561fb44a4902d10a11fb607c810910f2119c1da812906060b143f688db01ea0a7c7e247ed8c6e21242b08565004a156c91382bb0d42253431a861b04aa32a49b78479855622c2233c0f90212056416288790a5a119c28c812b1bd90ed607c889b021205ac42f40f9909203e41da84788eb30c1448443b58da214341da830302521c963da8759065a121c97d87ad0f5e1d9439243b58da2134c1a68013004a008400d83b511421eb4182903b208e1a0c85a8885244e13a483387cd112d0ed62868f4f0a6e223c20d83b5103d1d6628686d1060604a47e2902f0e4e1d9c392d031059a097482f447981f2042442f812920b221fa200c7ad270903e608482c5109215842b286d10a1a1b6407c887f060a04ac981851d0a3e21d443884b7083e0f0494591830ff61eb4433849106421e4c20040f98a1a1b4429684d301f2466423c87ad0f5e411c8188893216a4f8c8a5894288f33ec42969227069a48c4469934f12851146228916c821321243ac87ed060a11e40848129208621ca084c91f05620a74368905b02120c141a2880b1136220425f92fb0e4a40ec3d687b1092a1a543498683208e1e1483f87450dde2424447861d113a0e5c0ca85c92671247e18286d121460cb4820889b0eea12149cd44798a3213343ac834d231e47dc23c88968213004c012802100360424442869124bd112e26686f508951fb68fb88a08eb324c44248565058a158436c93030a3a146428f86d1069a0c143ac893d1256416c46d93e1099e247c1aa832102763d8a3e1c45322d91d661828565058a158436c93030a3a1464921851f0a0e1b441a292fb271e1c9481d87ad0f5e1ee434a8693208e40c43bb86ef12121b84196832f0c3a15cc15887ed101e233c3e192770eb208fa3f6c7b90eee0cb415887b90eee) (ReplayFast.packedGroup 6 0x7a410848ff867e3c5a478c27d05d51cd6175873505e1239679e8e6b04ca37c2471c8e3037e071471f48e39dce06ec73048df8f0a390476281fd1abd236e8239065279d234e6b48e5703fa3b32467c25904ba3a62176c2ed255d02ae10480aa8403189410082091c4123362529148919710340ab48c7918e232c76f82591c85232e133825d1c65231e7758e3504c23b62462c12906061ed419648c1820a0c8488c48b78aea00dc1af48b38ae2070c7d548b1880a1b02456c51b143522ae28d90e891530a1425948a79cfe0964797489d82fe06041164897a472235a449ce6904b6395a447c42d1386466a0c7c5910ae2063a441c4c710f61a343604881a6ae14ca414c2a3105121ee2c1858120cd21d61328e4a90e7003c04648698ad2067c94d48678d1a41ca431d1690c19218608280c302ad212623589f8906748d484a4829848e3c7203ec6d3060a0cb4820807d0ee9208e08e809090270e9c51747d38fa608fa2fbc63d0ba20f642fb4811902206f40dd8c28902330740e48c6e901f176445f45938b263fd23e1c7c318ad1e063c087150161203606a8048901700fc99d45b78ae206b42c885b68fdb190c11f47d98afe198c2e747c38f8609ac62547c3990e1f0c64286b319111f5e8e885b48f870994625479b89324a4a3c2c7850406081c0fc8e2c8f0b1c7c6a081f71aa11c7e0fd82051a5d1bfe101820718e51bce25d92228d331614202464d88ca4a1a310d24b0f590f4e1e98d811f220f5c7c9461f871e4ef21e9c3d31f3a0f546c343d387a60f646c1411f823e39ec6d682671be918762c9818c8c334f4c30c8e3503f2388230cc20303fa3afa2f9c30b231500ee101803a88030084200409983f602622eec5d92795156e13d93c88883110402f450f841a4c3a051c0a325bd01ce28d80728907017c852447993a2451a22ac00b220d114697c89668807143c3cd4401803e44fa1fec51122950fee25e933287e312fc85843b58616480a1ccc19f05310e5e36a85dc86c737040fe8d20868b147c28e8374857b15dc7d540ab815646444bd40ab806a0f5c05540e185b6038467d41af836206bc673427584be098c74c423d8a364c120e0c1c1047a38f40d98e84847b06b40d38f0283833abc74e81bd1c2906d673182071a6906a60e081a91b5606bc0da8e3e838308f474d81b903823a7a11ece131c1e071c70b41a9834e06b40d441738bbe1f9208ace471b79042620f89f281f347044b240b78aee477a05acfab0a82475a02fc05f02de02dc05a881e816f017c0b780f9016e20e207cc17100bd02de08480b700be0454294922701f22124009801b02e621a447f844b08a202a447288e3114e023c20e806510661154613417380be05bc05b805f022a0c2c29492270026006c42b88170dea1144054808b107e208c032831b1a1d02de02f81150a52489c42480b7102e092c3b6924c822b017c08a816f105d04569a7810980be05bc42d40b782de017e02f894d00be02dc4058910816f017c05a889b01f223e4084830b069a02dc916893c816f1b3c96980b710f104269a788da816f1a8418d922726d20aec23c8ca0816b017c0af815b10a1017e11e815b00bd018e20193a880bf08f402f884900c602d405b892d125e1fb4213824b080102de02f823d00c6212405a80f90ac2156c31a80b711fe253c084816d1225042620f850b061614dc8c587ad24962cf405989b7021221ec08a88b9116504561588331046a4cac462410986361a8491382bb26d2328415588b2816f15842ad8635109202d407c816d022a4f6c20f850b069a0d3c29b899b0f5a02dc1258108816f107c28585370f5a1e4c8ce80b313360d341a788e1122e241459e84cf119602dc2f9932b00c104562a985610c0e212430d89170a5e107c1a6834f0df617bc7ce845701b6133c78b83b90476173445b4109924617bc26780b79f36120c32680db212d02d6448889d0de62122031c23d00be03e44248013004a008400d87c30212018c4488889111e12f4450928b0f5a1ebc3c990472062491405980b5110a4cac44186cf0eb502d645080b5208a223205ac3170579018e42480f900be08f43e1891b021205cc291816d076a09d40318905120e245c4658379097a03d4189869725161eb47ef879f09be42ca031c05f047a1f0c48d86371092148c1a28063125e204c49188df0a160de425e80f5060e14cc3d687af0f623f7c3ae8793206241fc3ec90b3016e02d426f84e5024a1e7c34c816710fe41e41539181022a00b437f873d0fae453c31082730ba2098c371406380be08f43e1891b0c6e2124031836312322334285862c86c71f0c48d8f250f5a2cf40b3886680c70c2c30e861f068a12fc0768fbb243a4e4c9a08539119e203c46688050f5a1ebc3d883c10a160de4933924b07e21e343c28693016e04941cb806500c509d63e1863704ea12fc076836307320ff429c87ad07f6492a031c61900c60e541ab937c87fb24bc491928b06f21eb47ef87930fb20fee05988b8873303b41cc892f124622dc285806505623eb21ccc0ed097e0d1430f861d0616487429c87c127264d043d687af0f62201492583f10f1a1e1493380b3016e02d41fe83fb09b204943498399115a22ac4068619072e018c3d4835707290e6615881150662019411a932b11810d8e07684bf0216004c00d8905120e)) (q (ReplayFast.packedGroup 6 0x9846b34edfa0722ef219cc339066f0cdc76f43399e860ce479e4135862604d2773c98700ca272a1f4c3c507d13b7e1a08f6c83db0ef40f64ed98dee4ee226dc42509821a5c26d4675884219d226dc61b06f2136a1e5c43b07964a0a767c635081608aa764c6f706853b163f59282919714b44654ec39dc2097c722408381064c42186d131042d0bc60cc8c5683db07b41784277861a09da0c6c1ab031938862508e2095f3034457c41ff83fe1c7e103871e815702540554565869e1592459c02f116522de1ec88b690c30c84430480f8cae203a0b9c20d02e500ee2b8803a8803005420045998a9a166213bc6d104ed123e188848e95070bfc11847c78d4a0f2a315cc290f8e2a0a1e3c3bd0c560f1a74fca5106062862256cccf18ad0f2e25686a307951bf637e8c2699c33ee46704dd99d3e376275fc44f1fe136ee29586a5267d15962a985651b7524a61a7835112513abe181872c9d4f0d841f64e9f89161bb274ed2d724a107961de81e50ad13a6e90c8a2a9a4316f42e3837100160e1a314c4c70d1a18a2541cc2915051a1e076868695f72bec6904e99a69e26da73dc32316c23db272dc24526dd1fc62328ff8888b13343f8844506c211dc34586af21a2391a725d05b1369391e23280730a3622ee1de88ba9c63286c36b83bd20fa4cfa717c6a1098e0ae486a4e2d85624b22712c465262e3ff2710c4b1215207443604e178826017a57dc2a705622bea2f5c0650bd5383e0bf8181045537d622490e09bdf3fec3044ded80be46b26ecc5232245373e155832a9b9713448bc47dda4ea1f726e2c2d505b20a526e1c69f0d3a49d258bc2ab162d36ee614835122ca017a6d7c42913c536ae25084b10d8136a615c91329b0f2d546c0c2351645258e35089629afb16847e94d7985560cb26b1c309060a26a20b2c2a702c9357e35093689abb03449ae4137826e0c7c8be4d559fbe411c419419b8336075a686c6051a191e0e1bc841d0f0535467b683271e85352e28b8d49886643a2164c7650591351e00b80f7225d16ce2c685b29a730a7c5204d219a422902697d03325f534861528a2a9a2708ec4c84c0d81060372553c3071a250e762c1839d154d2e865d08bbb17422e7c5d08425175d302e2d085a309661af414c4c09854e42f48c047898c0619b203ac6d300e91c1e3b88495218d16c62d880650e0e1e22601c42d27092f3e31f8ef4974f3bec19c8eee96f333ec7c348818a1a1b444404b1b860a33aa578c2bb0d42383256bc22301b9250e4a18941004d29ae22786030c2237f433945f98bf24eda494c41900bd249e22392d48f534f443fb46858bfa07ac109454b8c0619aa1bbc0d10461059618484bf065a059482d4125824a09e60b682b282cb135c99441618a9609e40598189045504960928bce824f1eb497d4125981a04949a78b78824b04945d3830502ca1a12092c12502c23022092c15f15ae0c2c1bb8a6b024e03b409284d90d0f0ab47e2468594d60dde0b0816b1811049e159837715ae40f46904125924e24a40b58a6b005b03b418586cf249a1a1434382ad0eda1dbc3b890411f8a3f7c99a903120fe121434a8125024e4e0c93e909321621744021802d0f510586286816115ae0c2c8a285f3174e1a84675832d14d64da4578416182c22e9c1bb82b282c30c140b28a6b02c20aca0b2c2b319d63024369816515ae428c247812905621d9c98082cf1636184c0ef80a9032a08bc60580c50c36300a690c16f1811340e094930099d712fc97d87b919cf1ddc8484af185562c6a3c5c6cf15e241ec3ff44dba1fa136c88046758c361b3c28985ef078219d43c587ef260d338618889088b63130403285b085bf0b8416f80a30a09335e0c08183201132a62b18555200d2be618f8ca8943b2be4156829f14392be657c82a3144133566f28e5b04be3c7a654c6312361189625f908284030804767862503fa398a652c05f0a564562650c4c92769233e4678f271cae099c79d4c5f84d63b7a49fcd1d127e369a623cc4718be098c63b4c7998c231241318c78991334cc71982071ca5233e4678e6904c23d82643d1c51a91321630c88c704b2097460e4c75808a16448d14c73893a127c2d44c6f8062468262bcc290459312e0d38ea6837f06fc7348e45038a338a0dfc1bf1a0606e467c41bf837e44d25a6ced325a23bea208c34f06a2104402f4b47869e0d4402f844321fd2d0e614866a96832d045a68b4708522d0a614c63100be18aa5c3cb871b4d3086126829a91bf156435292528f0b1e1446f4c1f8d4242a414c49f783ee080c6aa49f393e6391246fc8df03ff07fc10489f683ff34c40ff8d46983b350c0fc8e2e970f24740fd8db691274dcc4498dbc966731d41038c5c95eb021c2e681dc917b1b4c0948311117a44124fcc9f915ea372c12f8ed895eb099412c8dc893f338d48e78da693e73b240fe8d6293c33c5c4e8c2091ac5246e48d8d5c9387097462f499b9a8a39140fc8e30929f0994619494986760cfc49a41b5836a38d249fc1f91b4924f61358dcb03ee370a49acaf5126a099c1348dbc926b37bc1358e689267153c2a88fe503e524c607490e2925b3d2c6f2826b1cb521d649688751bb124b612c825b1b5d248e128824f0abe00740f9491f83fe373a48ecdc51b8208146d2491b9afa081469c49199c3e08141018d86920b) (ReplayFast.packedGroup 6 0x3aac3858d5b043636722dbcd7b0c3e3dcc97491311cee353428e800f133a4bac6fb859584d62de49b242a9855210b493642d19af6342c77d80991f06081c16886371cee06ec8f580b685df0e34177449781621f449d342ef87aa15bc7f342eb83ea1832168c52f08be3dec1eb82a993d610bc4ec42a587ae0f547c193c31ee5090e1eb83d91ef60e9c7b9418b8446367204cc18b0132146483042138bda084a0c5c18b02b62d240c58099048605744e982a505523bec97289a285530c7498f813703ce1b5477d82eb1aa209f495d8c56854b30141378637034a065475582a50712172c7bf85911fea1d043d585b71ced0a9622c85951ef5090e0c5809902ba274c18f8f6d13fe0c244da418b81322d241688efb0486062c18d8f6d263e354415c82a5061625345918d871032079c92782130c02413c75542a586363544547823510322a5c75581e711e1062e12182a50552059c0c58f4303f70ab469c418b8c6e3bec17781a50316059c0fd829d065a1db424b8729167a2dec520875181da4b1a394cc11259a2e222c7c4bb1f6d125e5958b3d16a9062e16281f503ce08fc6bd8ed30ea23fcc0c542ef82ce1e9a154caed269e2a92121c2a51586090c1548b0f2772128416542a98d420c6c098816714b624444878efb15f62064755819f04fa4234177909911061b349698bde8487059c52d8be71df618dc6588cb516d603d434b82a9034a17241218f7f0eaa1f242dc84c10e52125c73b858f0ae216d2154cb6b14b62c3c15490c0960b00b467f90a124992bee7a18167055e296a168c099169205b4152c131196e2c140ba82a506364c7c15d84d31f86489c75285c321190a96582817502620a94160911d1e8633c497782d11ee62bec14f8b7b25e22dd2152cb0512fa26d44ff89d3132203d434b82a524ad2c1618b8f6d12fa45444da831313fd2bee5e88bdf06aa2f1a562c9fd1a26274a468c1e7062e0cde09891b7027907ee9658be706262daa04cc09902be02640ad809902ba07ec1908f6d13a6271418289fe83f70264468833702ba07ea468c15901311e9e57d90c08d23088c335459593d227c420e89de8b2710ac4f4433792ca27144ff86d31c9507ee5ca8b6b14b61d845f3409981320cdc0fd4491854e428a0fdc4910a3205ac0b790490b2616540fd80a90122342c7cb8f6d0d2247dc349c9bd00ca2612348c95912d2254c19c90c483f71464824816f02d602a40fd45958a3241240b7816b01520244685895112ea01944b545939cf61e9c34944918b2a059c3488491257e3db477d8593067229bc4688b0494df17244c6c2b9228523468fb8a2a86730ce47a181b91ced164e52d88d10572164c89948d1a57e3db45878339055e3d0a348cac3156a28542488aed060a3bec7b6869105620ce47a1459582ea134c4be849115e24ee42c9899105760aac7a145938d062f445ca8be716fe1fbc2898cfe892339ec3d38ac286730a0c40c8eaa866f0cdc0b4816d226e05c495383390b2a164c66f89b4866f05c455a8aed02d2285419b83430632124219bc2b5066e0c3c5524819834e39da3d3c32323da3db239ec1291d5d1a4e5638323153e47847b643af81d212ec1d74691951e0ae41568f428b2b29341518b5c8b2729fc1518b8889231d8455243959996141204cc09902d6059c79589fc81332d240b78f4b169202641ca8f931f5d10e61828970872b02641abc97313ae05f618889ba813302647b6832306ae0e544bf817d18262a045df9213252e144c989417d9f0614646598cb708723c9c5278749099a1a843f791c71fbe05f47fe443994de47dc5d5439597a62fa45cb8f2715890d5e7b6832304de026477d859512e608ec21c89771302207440c897512a225ac3a486cf085613040ca87ef0fee3aac82387870dda1bbc24886930d2a190430a8593072a1cf41ab87a68b2b165434889ed139223444b446919f0614646598cb7131a1b3c3a487ef1fbe411c41986ed02461a4426691c71ff926364af91f7137d10e611d8519087244ec4ca823b131a40144c545958b2a2f545cc8a5f11a33cbc9094595939a16543f787498a2649f22cacb7f137507ee0488d0b03273b9c4ad409981323d8c0bc81930bde3e520c9c5ef157905e62f78f6081333bec7b68323013225fc4ea817918262a045df90a324260a7439384cd0d421b14818868325c505e64e385ed1df604a45bf86d3091e1db43f78767065a0b3c14e81df03f6084c51a8b4b24be4b8c348868311a10266191826f0c7a3e141148225044236747558ed3008e02643a4870102f2064c11d859512e6275c4dd925f12b53e5e7cb8fad1f5f25c418289809f5b3b9c5054f979f2e478c992830b00ca3a7a7cbcee714be0c445234f95a4162b6a7c9c30b24093d8e7c98f6327ba2fa27b0cf6117aa0c0c5d64f93958a2bbc1828ab69ec70c2c1888b969ec30c2c1888b8e9e9705c45a44f2fa2d6466a795c9c513fe25f478f89e89e4f144c5bf8fd0970f04a496c4b49970e2d22607c0c50e6e47cc6ce4b878c1a37dc1078e770bbe181c2c2826b1f0d17567fb85d496933e0c10b8b4896a715b49e24b49981e2d4c2f78b488f7b15443de491f8bce1b6248ecb87123a07dc48f4f1fa3363c765bf87ee981f17c42fa8c0e9dfb4c5c6f74eef8d9e4b4a0d8c1b11c353bae2a893ba87331a941cc4d419a82))) (q (q (ReplayFast.packedGroup 6 0x388a2fbc5250d2e43ac82245dd86161b3c343924d09b217443b745d5a5a60aca2e9c513024917468189012892f0f5c24b4595885a27321c7c38f0b2916de2a685b68b97115c83e904c8087010c4fe45b78aae183a2a0c5410852107c5e145b581be093a2cacf751a0e0e447b745918a3e4b022c6c4c70d161b022bec34f06a2385a0c7c047031d151628f87788a87319c6478203187902362e485c7011915065e3841d17b114c6162825488af16149d943b1827a04ac0ba41cb87624372034c0691dea3b8c0e58cf2805f00bc71b8cf303863bd2205c04b1fb101160228b5287b3147c96e438f871e3dc41c98d04871f0e341c78d0887170e2c724825b1b590e2e12c82651bad0ce626982c285df16442b885b52352476a172c64d0d1d0b462b881c3215a22ca15ec4650a61090e3458cf48483006c1a68cef0115074e2ac91bc838f2dac8b18bde838b03b473941bb9356458c4ad418b97662afa084c52d24f502de14d86a3185102d633b82e5123d02c615c90f6815b1fac14b4001815a000405840af8d420b0a04ccbe122c6297204ac15502e901a60348d09038a3cfa034c1c9038e33f2017c02f19b60724738402f837a06ec684402b87120dc2001cd4d1cee3bec0018f7f00560f4408440039cee02dc001802f03ea1772017cefb005600bc05b8003012a3aac0d383d100d23b4c6bd803501621c443868fe31fe63eac2a191ca812b19542cb85d903a6402c113809880d3000c77d802b07a235ec01a80b10e223f8c38082231b3a087475581a70169000e6a68efb00560f4473b818b1cee000c7bd8efb1f0a190c0578d9d00d2324c755406980063dec77d8e77015e36747c28643005e480404a8069046206e41418f42812b3e1477d8d9d00063dec1fb864300560f4410c8f6d1af60254056870d1fda1c5c3dd8757017615141858240815f000c7bd8efb1f0a190c01583d1015e3aac0d38d7b006a1f4c05840af9f0a00ac1e8821b1da635ec01a8037812e17540574003816e00ac6bd83e31ee600bc77d8d4d00061c447f183d88007000c7c280b7005635346bd83e31ee600dc1e8873b015e367404b8242800702dc0158d4d1cee35ec1f18f73006e00bc77d83d107b21cc439b90031fda1cec0578d9d0006025c769821b1d56069c8a7424384463b4a0c5cf7f021335ec01a838b007502de7c18efb1cee00ac1e88d7b042e02dc75581091efe191c0de87cf0ba2174c7c2821d1da502de01a8efb040a15dc01583d1034e0af439887370e723fcc7f6870527aa02da084c02f1cee3bec102920103a6260c0dc8f4304fa4d9205bc73b18fe062a04ccfc90c6900be6858efb00560f4473b802f037602646bd8d4d08163dcc05883e30e221c347f68f7b1fc61c047f9875723be15042a187ed1f0a0b44111821d1b3a475c75540999a163bec73b81bb005e00ac1e88f83040a0af439b8fed016235ea034cefb1da62d347ac4043821227aa015ce771a9a02647b9802b1aee3dfc6bd8043074e3dec77d81bd0c96187a015cd7b1a1600ac04c8f73016e161c02183891cee3bec6a681bb00d239dc7d5857b1f0e4d9433c8fdd027a147434740b781323dcc0218d7b1f0602dc1d38d7704863dfc7c18f7b0c8a35ec73b8209042e19cc5a540b79f06010c6bd8d0b00560e2473b82091df606ec05b80698e6e3fb438580a7000601a2168d1cd1da50a9604a82ee83173e140c58ed281330a946bd803700860e2404c852f1cee15f41688f831df6353419c8f7b07623dfc01d81bd0e6e1ce47f687ab0e76479c6ce8f8501ae19648cf4339806e0f5489e80b085a339dc01b8389048622dc1048780854b010c1c48d0b1af63bec01b8e771a9a06ec0bb91dd0e6e000c38940439af63bec02182d11ee628bc01f8d771cee35347638f7f006a00ec39b8fed0e760a946ce8f7b01ae43b2168c3390c6e0b446bd803700863bec73b8d4d0afa0f6439b87391fda1eac1528f7b0cc619647bf8f85037a16342da43d99cee05dc01d81b9034e3dfc7a18eab240209f435a918486730b440218d7b006e3bec04c852f1cee353419c87371fda1cec6ce82a51ea23dea152c2a501610ce60bb803b034a069c7bf8eab0afe422a168c2d11ef635ec021821701b63e0c1ec8efb040e267a168cd7b1f060f642ba8efb040e00dc04c852f0c92125c7c282d11af63bec7c18207042e18c45a042d1842e2d2a021c0431ee616546858efb1cee06ec6a683391ef60b446bd802b1f0602dc39b8fed0e7603646ce404386723dec6858efb1af6010c7c184570c6e198c32c8f7f0b963e1222bc3391ef60b4404c852f08ae35ec685802b1df639dc6a681bb0afa303c7d5440b9af600ac77d8e771a9a06ec2be91c30161010e7bd802b013214bc103857507b202c4388870d0e2a1df438b87051a2217dc7bf8f850cba115c1fa840b1b3a010c04a80b886730b446bd8d0b1df6026420d80dd02da056c0b385b706723dcc73b81bb0e52165697491310a3a003c09e81311bee165473b47299cee18dc20d8d7b1f0619bc1eb87cf0446174c76943398c6e3bec1c783d517822b24530939516e20ce47bf81c90ef64efa19cc5c916262fbc19c830b1ed916de0628bec85a33bec6bd8d0b013214bc16885b71ef6117c33186371efe072473b8d4d0c3f47ac01d45cb83923204769802b072215bc8f38c750f96) (ReplayFast.packedGroup 6 0x14fc22584330496057c4a8896705ae256481c870f12d10b5e4b3815f076a25a2125c20102be14fc219844b05ae0f748fb8773049627221eec98112e225fc4bc84390eb20ab481f42d78402112c17c83dd01da0ab473982b306ae41cc16b82dd0d06132c1858a010f02269a1eec15f10ce26021dac63707250d5e10085290fe6130c09c864d07ba48aa17ecb61076901d61828074840305bc0b586f905fa08044ad42fd82de2674484810b0402146437c82fd099a23f4232901b06ae20d441c89cd13ae144c2f7878b0cea26ac3bd89ce86af08041ab499d84021be40af89728ef71a84478808b21b21dec3f5470b8e1626ea2e9c5110ba52426085851905fa133447e901b215e022c47886a720e523f608582010df220923bdc0cb19a508060b782008483130c80d88f1011508060b5824102be08043dd8968840309044b482010a7a057c120877a84030be409886f5099a090428c82fd00ba14a45408b57055a42dc60c8827040109060b7824091571b4c16747559dd24f7c6ac412f83d204ba3a2c2091c711c1e6118230848305ac1204291986e07f462d42418dea057c383851905fa09044ac830512a243145bf876919be1db4122832d053a259c92d848f0e1e255c1ad9129241e10cc148424182be1c1c36782fd00ba1d541204291878a22aa120c6cf0a320bf402e829106160902148c6cf20b6133402e8529153a3bbc12086a115660bfc3f888f12036065415c808b05224a6c33c87448eab0c14120470785fa017417c815f0dea1b3c3aa870705f20e4c54c47558dea0bf402e88fd12121d544b3490986161b3c12048fd8dea057c433c39312fd1c1e1858241072628d2120c2ad0e0d080628c84cd05fa406c23281310a52219c915907304821abc35986a70d160804478818105aa0b8416c81ef03e2022c0448027088a07941cf8ed70c6646d247dc2d9045523c6025804f1fad23be36682f28e0f42ec1968707208122ae87a83ea91530e7c808481b848a1da2385c9731e3e27322eecbd51dde049217ec16f05fa17741abc6f502e2275217ec2fd02e205ac29d881b053a17744eb89cd12b6209433a922b20e6219c15789cf0d5e261c81a91d885fb05c437a813902be05ac29d853d0a32177429482fd05f225cc4eb895b104a26ec1ab922b20e64414345872f1152201c4558909139d0bf60b886f5027205ac29d853d0a32206c14e85dd0a520184385805f05fa20d441289cf088a17c441389cb084a37fa475ca5f11d30a8c5b7481b82de17740b886f513aa057c40d81710bba1acc0b5816f20e6214a473c72f100e4e42412c82513ad22ee54391f115fd2256289878a9037057c44a81710a32177437a8529103604c417c82d300c213340b5816f10a6209c2f88f22903705c437a816b099a14642ee85290a7a05bc09c82fd103641cc91586af0d1622a4672489582be225245bc76116d10c3e523830f1475225609c853b0a7a146437a8529112a41cc35788b705f2209c67248b782e21bd444a90730d161abc29d922b027205bc28c85dd0a520bf445483571e8a3d1c3228f489153119471285fd0db20f9a44ac16f02d605c42ee885392e60acc97b895a876b0ed49038b6e904b1b3c412482788ca3bf2412c2b325a6256a0bec17d12e5206e4ad82b30fa34b3c96943b5876a1f4240cca470622282a3f6cd2704be35923f4c25f1e611f4e67091048fa3478454f472d8be208e499b872d09b24b0a3e7c5ef20623a743de470b8a520f146a488630bb21c2c7fd4439861610e23c8c79107b517760af85dc8f7b1e3481887e88bbb05ac0b785dc8f034b6c85093088e27061c15945dd8e2617743e7477b855a1ef43c0876f0b7640c40c3877b20e61a0c35786b30dba17b467247bd855a0be43de47cf92d21f3c17c87ba8f9f0ab43dec9a713024b6c076876f203e40c4159932326111eee4c091f713911e9e34193ae8f034824196477b95d247dc5dc4773a3ee271a389c16f0bba1bd450045dd82de1772327c30b0e8117760af85dd0dea05ac3bd839385f204c436785290efa254440f881b12da4b4c15682390be21c4c4bc82b30666401430d876d0ede1dc43b98977208e40c483f87df088a1bac984921f0c9e25d424a84850726424a3bec30b0eaa255441388250e811d5618586cf266e1db43b78fdf208e40c43aa88328eb717bc3a4471385f204c428c852925a60ab4199876f20624c243ad868312ee10cc1e283eb20e60d3444a87128ef71bd43abc757061625fa3abc96710aa214c3a0897e8eab13649a845dd82be05ac2ee473da0420ff22eec75502de1772247c48f2062466c4af470fa18a1da492d824512c2255c15c81950eb21a8414b880501d6403c817424b8d9e0c2c92686870eda1dbc26c824b20621b7c47488e70059177636785190eae1774182873d12a24b4c156832d0ede40c48cd89770566352438790728eaf1774182873d12a20ab4196876d208e24244bc473da69e47dc24790c52062496c1fe82b30ef6255a2eec95912e21b3c969830b0bba1a1c47588ef0e791d560b5816f02be1bd43aa875712fd1dee15c819520e61de635781da8eaf47dc4b34755864a3d8c5278ab711f623f43a0cb0509b21a1a39ec4d916091ca60fa82fc8e270f1487483eb0f7a279c431858711761764385c4a320d10a1e14388a88e0303b439e461f8fde)) (q (ReplayFast.packedGroup 6 0x3b244fe8b7f0fde07b48cd89e883db05840f689ff150e0bec08183191d9227f410989c506221b3c882872f100e1bbc30a86130e4e1d9c076909f090a1f4c4f88b7f0e3604a40fa934513be0c948b082cf174e35c403287468427040c17d8315066d07b60b0816912c90586286810305f62a1c0b084bf235607b418c8ec904260bd4367914515f63f02109c50d23561ebc2dd81870566131c10986cf1f8217b410b42138a1a46ac3d785bb030e0acc25f89c920961a0c83b41ed82c2040c17d831503ce493c366850d2356084c7e041618a1a05840f642f5940227b444789c883db05a49a441618a1a040c543831500ce1e5c92781690d9a257c4b391c10bde4e143d790310db61a240f682b2820705c40ae810302c226d213bc68901d21bca0f6c51d25d50586081850d02c207b437b834312de45144d441ed83da26dc25f92fb0d9e14344b791451352019c4f989ae83db05a44ab41619372040e0ae81ed02061bdc1a18b40820709dc0f682fb05ea13bc081876111a22ad2081c6cf05f618b418b81e7020609140b044ef83da27fa17ac1ed0e062caa13bc15d03da09dc37b816914fe28541a18cdf149909de0f6827705ea13bc367816915e62cf45368a7d09b21fbc3a5462d946a337c44a8ba885eb0bd4277c16914290bd63818169100109de0f6816914fd07b60f682f504ee13bc0ae8a9f12e113be13b82f503da0bec543815d1572458c5748829098e417213bc15d05ea05a44fb41ed8c5a07b40859217054609da0f6c2fb0262019c66b8343062e45fc0f381030dee31c427784fb0d9a1b5439a8fbb001e009406f91631696131c83a932f0cd207b25a5c50d2356049460c89f38bde3f02316c62d027e05a44f9462d8262019c1a1917f02d21bdc36680f900ce14349c2862d0f5e29c454090310e9717bc370469f8ab2170434f874a8a4f149c5c392128d8b09449a3867d0d892d262e093ac8fbb090c34687dc968326d4595c97d207227123abc7570fdd2c4e2238ea686872a1c1a14b05899e19a21b3c09106ce203257dc9c70bde26fa57ac50b0a120492312c0e90c492a7e3b0896e9533463c5c04801949a29fc66f8a4084ef20044ff89c504ee26d2400d1e912b2272440089a8950f0d0417d8002946b2bac5dd8cdf183528be3b0898093ef255c4f9c95112b2337c4b449eba2c62ed213bc69704ed06c64f989eb1d4206c24f9c9eb19c6069c67649eb99f23a8472249e187c6085a17ac31705ea0cde0f3833687e3498c1f849d19cd6097c79448958bde22524cec4bf01da43948d54111897e03b408891aa85df0bbc3ad499b99f621ce439812092c712f421f493d897e10fa439c01710e51e5e17a8ec886870c5c1a147838f2e48843c149198d06047a484c6bb0f6d23fe31c8f068cd31a7c33447998f3209521a1c2f5068507b634681ec915b119445642ef885a1ea20bec43902f906b60d682ee806f07e401b48fd83ea4c823f9c4a50fe5204e958881291b708047bb44d185822bd2041c4d10105234e2678df48b1b1a742c648cd8576258a121c69d048515962b38564916314ac718462b9c1e18aa222c5290889219e34f8c0a8b6313042d84479925211e2235c46b1a8d20960db8c748fe7126445847cf8a5a23323ddc26712791e4634c93c08f0f160c690477d8402497230ecd53183906ae0d5861c835f06240d7477b81a2017c88b46d78dae44e225cc30b09711dce21489ca891f0c2c2474759923e14123abd04716bd1d16614866c8e1f387c48c89d111fd1c2e10387448df324644f08e1e8c1b27cc4fb899a8be71fbc46d87f68bbb28343df8a108987080c68f44b9865e123e3b685f31fbe411c26c84d7246d11c6166848704ba412a236c4b723f510fe2868d2e87bb131c36043b59b1e366c12f8d9886b339cc1594357942e2adc8c78ae6840305c4100424b86b24ba4339420182de0d5c1da824b02d6057c100896912ce256c4a8848f12b20be43be4201840214640af816b209225a44ae895b12a2144c185934f06aa255c15980a920e6254c34182ab25c233fa1aac51306a90e4e2898fcb07b50d5e1da824b02be10fc1ab839307ba275a1c9c7bb021610e43ab84710eb50d5e21f82010a7e106c12582f906ae0be4100853f0836057c1c989811402269c15680ed25b6407c3b787cf05650e4e0af810b07261d5a21fc2010a7e106c0af843f08da275c4c089f50a260ab48fb80ed0782272480f82f90566269c83991110bea1a0c1a987910db911b6100853f087e1464824815f021611b44b988251396273c289907322221304341835319fe1fbc3fb8b3d0f0e26ac98d80a9032511b6100815f08da0be421c85131dde0acc839868319fe11c667387f888db133477782b320e61a0c2898cff206e1fe43bb846d277225bc415882d0c9d11b6395846d12da08d44b543dd8e1627521dac24b07ba092c1da8125097211c44f644b984962732238c24b20e61a0c0af897708db0c2c92686870ede136491e43b584960ed41eec16b12bd0ed6125846d0bba057c77781c515b50d5e030860d0bea246492a435586aa12e434490cf08e10b5e3508e5a849705ac0b781710496256c100815f12e614fc21989cf0896275416b89bb0fa6275a16bc44b049608044ea82f900c217c428b84cd027214a44128357104e0b8416e88d31d26097c704424b8402) (ReplayFast.packedGroup 6 0x2d3217ad24f00c1017e3b8907f0eda411c7ef90cb167e42c2012c0130302459a00dc2f900c1004e00d834d002600940b3886c804b11042b2801b0026244c1a682f5120e244425f8025111e2382012c4410aca006c0098913069a0bd44838911097e46ec3d790310b761c3c17c88c3030e220c48640138ace004c1a6802505f615f420d805f069e0d4420c861316721c3c17a85650ac2154c0ad8167027204ec2088ca525d60b84305470f869a0bd42b285610aa6181c00d8441069a017c0098351004a159c1a7815b02ce1c3c59c82fb083215f4309841b1002144c2088911111a23848a28916882311044008513082221e442f886f0fc221fa208c4410822226c47c8d031299104684e87ad1fbe411c2088889271a2282208c4110126240a400c01b069a0bd42208907125621c4497841111211c3e8d3801b069a0bd4220856511861bec7c14651923a37541318ebc8c4301cc3878060888311041a64565968e0d362b2834d00be1d2c4284565869a194400d885b107210442b2881e882312fc1859393243a20143778613082224a420d80b30c4214e23a5c51910950d361a686518ca2205a1a6c34d02be006c41c885b103e017c1a68857061603b43a584331086106c2b085530c0e23123a5c57d082202cc30988e70291043e074810e88e71ee415690aa869b1d2c42b8851097e11cc1a68843100246ec15987af206217bc4414801897e006c41c8fb10f6241fc2c78801103e4f84417434d80be0d341a8851f230d11ce4288857107e0fec3d785bb206211cc91f85ed0e26220e1a68b8b08f911ce4288857107e0fec3d790310b760d344218473056611f4341925088e703a4239474b899e20fc42b885107f61ebc2dd84c70e250c56111821480434de40ba401b80e6004c012802100360c544418ca705ee1d2a441c0730f0a018218ac0730ac2154c30783150c1119460b486508e1f0cfc387465180be14ac328460b80c2182c3c2474b9a6e01822e8ce331c86098c6d3443595ea14da18ac05f086a18c42084215842a00f4030c061062a059c4d34437860e10da13cc301048e0cb43b687750eca41943a590cc80c3018418a88ff146d01864688955062a174428e8279146e260c17b81c500c117462e88315146e260c07682f700c239cc48445d182621a0c4cc8ca511061a0c4c182f70ba2143403083150a5e28dc37d84bf272a46ac076843f165e1eb473984e5243a3f7c13c82ff02861a3434580b30c55266618a85d10d9a10fc25f8a3691071a0c4c182f70ba214340308131062a329451b84bf272a46ac07682ad087e2cbc3d687b91ce62674272921d0d423f7c3bb827900ba0bfc0a1833311061a2c059862b16ae075492c49978a1a4bca4c1c315134e260c0b38a369307174425f89830a0e14748668af704f1260e83088ff91fe018418a816d134d23fe47f8ceb0ba125b682a92fa91ff25b418188fe83ab0ae40ea496d91a225560ad8315153523fe18a8b3090d3147443448d1862a269a400c0ef22bd1856247830b06590c564d18315100225b218ac8d100c205a42e8850d228a1b3c400899912aa019c17b8fbb2356267c4cb8fc1062a17bc30a89a491a3174428688011346234413c852f064a0c2c0ba85f311fd20062e88983134620040b38a049003234413c851d0ba205b4030830b0a1a17cc263880120e9268e0ad89a302b225524d1c5d1130712fc28692fb0f5e40c440088d112133fa413c48ff900249a2469c31b07324232468ce670ba11ea625b8509219a1ec483f858e8ba31ea485f87a902de1742462c5ef11b517462e887a902d625522e8c8d10f52231418586cf249a4b4c343876f04f213642e848d18f52057c0b7896c918b1ea40b789a68f5323143d4815b134523160b389a2912b24240d8473d8e7a42d2434c7db20e91ea65aa86cf152e28cc9698279098e28cc07687a900c20c2c1568fc5065a13643b79031105341c4400c68319fd1ea60b689a281cb109407247978c864c023c4c50d11891d2e26c84d705991d1e80093cc80b345cc02c901084f30acc13c816f169d09e613c8a9502b60aca13ccb5104f22ca47dd8a310e8e05a4030474796a209e49a78b2884f31d1c13c80608e8f1d1c51884bf25f61ee43bb924d16a11d1e5a8852f0a1a09e4030848f061617cc03082bb09a61a8467f832d0d060aac57886c72422260a39ac379084612f40768a751e491bce3798702835715dc0d54645a6963c647d3864b1f3d18ee3228f031e1a18ec78746458e6a191431f8f128e6b23fc782470399ee190c3248fa28de719043258f9a8d0b155c6dd83ce8cd3323463e462d89924bb230ac2b51d91164e17d823089df1ea49b54431a15e266a1f4c44f0f11044625f850d02222674134843e80e705b4039434394fe2ef45c4826d182d0cde0c3812486331a2c1cb431786c2234a17dc0c51bd90bd61a6906f00bd0aa615489df0b2627f20b0c5c103b5040e21883e880e705c40818073150e0bec18c8ec880e705840ae897d02c205744bf807305ea12fc28690cd0f5e40c40b0815d12ee1d6c4c0407385ea040c17d8685097e143454390cd0f5e16ec18c8703030e01cc15942f582c205740b4895084274a0c080917303da49fc09741eda2e63b12039d0c900e61a840f6868b271507b6892886882c3058408182fb150e27fc10989c50632))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a60f480608bf717ec03046038c060182307c1f50c1d07ce0fa81f2842f085c03046058c0a0182300c60100c1083e10780608c1307d430448a991520adc0b788289163411c6ec48af805a33fa414c16b140227544b382ad099a057c4bf830b01da22bc3b6876f00be3f7c81880e9028a0acc26c8828915f27540af924d12fd22a60b882b793fa05b415b44bb897603a460442b78df60adc00142f9a5ce018215bc9fd056e059c53e42b7856e018417c8bbb17ca47dc45742b791520adc4588aea856f22d460d8be5128a251c18582b714fa1a1c19684d909ca1dbc818881b805a1b7a15bcbe518360c2c45a88a9056e23f415d881b06361bec7a6481ba18a2eea15bc8a9056e03f460d86a11abe206c90c48b5983622a45f2829d055a0aac53e8b210d42056407e936924322bac40dc81b177522c6095886113f922a645488af95d6056c4fe48a9936e22a45f28a7d054e03d460d869724ad22a60b389fc91430c6c94c489f8a221a2418586cf1fd51dd618d877c8e17246c38587748a37146c83a90af0d06258c568489b9e1237341358e3c913308740e8866a90d301cc43480608bcb17942b448698c1636f239ec86914ee1cf45264869a52a1d849698bb48027004c43448978026234a109c013042507b600981ec8fbb004c3ee45cb8026172a2a2c0130a8902b600980ac8213004c08443cb80260f2a3e3c0130f8d18ae009862a83cb004c0f243c780260f1a448c0131b85223e0098d0c888b004c222488d8026391a445c013116117e600985f89113004c83e488580262302441c01324e903fe00980fe90ff004c9c4487d8026423a3f5c0130fd51b9600986e480d7004c03547db80261f6a43cc0131fdd21de0098fce877b004c1de4569802615a2013c013004d08261048e54902f080437d41e783ce0182150ca1d05420aac1578a3a8b9f0e242e743e190ae080437d83e089eb2f6c5e38bd9084a2f921f0c8930d163f7491683e10a3a006443b82f9268e33ec35081010d9213d44378e2489eb004c2328d0d0b2e462427a881690ef19a403048718df6224a437ccad18fa0994629486d8b0a405a435d36d13a521967228eed04b23b8242fc85f18c632ac1308c9690bf217c4e18c7690bf09641338c9a90bb3a2c1338fa090af0cfc42b44c38986370241fc83f1865216e26986c690af01cc0308935117e21462ef860c9097286c31a484398fa31141018c94904f04e42824669a62e209c30485df0cd120fe0fc8c5c9073253c617482f990e27e430c825904b61ed21cac8490729207e19e82c2902f0f44326914118fa3114662820d006a322c01b8c949003004c75292748fc330d462c820319051eee01187bb04d224fa3dacda503f234723c8c55f245a1a3a3bace7d1236080c77f470f99123b741018d668dff131c91688a9265d19466518265189d182e8d28d28866b31a461d4209866a082478a8203066915f6133826b1bd1159e95486208acb31ac63685048ac736dc1038d2888833194630825b1891104662d86ff18610d461a8820304123c541308edc86a30cd46a08261040a355a19acd85040a3582089cc85190d010e021923b0226109c4f44113a4762792044c7910fc900f600c81330ef5008e30e91951c85006601e8019066a222c044802310d612fc28692fb02261ebc07490311216131c9d29070822712fc97d87ad0f62411c83f811322ba2322089c17f03061a840828915052e4c9c14e82ff165a044a19ac019007a008c4358089066a03b480f890b098e41c428691ab0f5e40c4341936b12290cd625f8183053a0a8c1e188c90d06449417f921d087d008e01e801902ce20d200fc29d19e9006604480230022007c00c841108820bfc2b1934f066a0d44442815910c90d4691c835110b90cd6367850d030212fc866843f0f5e1a0c818927d0bda0cd4108c21100c1158e286889f0256056443e84bf219a1ebc2dd818712820d340c08183209610fc47789008883022428681830832158c24285650d9e40ec22090408acb104444f815910f9158e286817f030643343dc8777065a0a7415583c311261a0c357903b03ae22d220cc4bf055a3b2a208c089030610642b18183082206040c182ff0616250448087cd026223ba2b1c183011210640c0856305fe0c2c183890111ba04c417986cd098e48e4838887d0d0624f22b1c18301121046208848f207a0cb4220c683053a0f0a208c441055a0a7c208887c8ac30c8414d4555a4d20aca2a9c50d0e5a08e424389a0888314340118011003e006419690570ede1dd43da894320624e4c27286df24d621f220cc789053a265c34183c2882348e446e439b87360e1a1a8c1050d424c9a1a6c6831fd1045613a8114866b06040c1865081130d344a586cf007a243c9a7833503060d3c09d8089112e21dc9698fe91271022646b803d121e0a740c0801102fe006435988970572183443b88af00c206c4975808911ea056c8518898869f4d943598e74866b0cd41a6c201069d0cd601e890f06a201841a683350556061411a8e3486a300f40c18893030205fc19a86fb03521984108434f83024aac7608060866b05fc45783510df500f601e834f066a01cc0c0817f082232a4116441180e601840c0878486a317240eb434f80e601841a6c1810c1900f603980610ac606042aa803d0c121bdc03980610302) (ReplayFast.packedGroup 6 0xc2c247903d0aa6373c34184c9210228a211bc05f078e1ea47338a4500be006c7d887b90eee2d9c73387af20621ea49d584c914de28b202fc201047229dc11b830b00bd08e600d823904020c643448511046e0c2c2708cfe86330ab42c7907f0ee20cb4185823684730f1c1008a41038a2e0202fc201055a1a1c19684d909ca1dbc02f903101d224ec49b881a846f080453f81c5182d022600f843705fe0c2c1ec8239046e04fc192820102ea080428e801b064a00642638319245a41d42c4862b01aa1e9c3ea836b164636040c28088886f007c21b86688f4f04c405e82fb0fd64d0a334c201046e08e41ec8a7f003619a426c87a71aaa1db23d3c201065a2d9c14e9397145519a6100823707b229fc367801b1fd21a0c36f84e1a0461fbc3fc84951fbe1bc43bb81490c262d9c05988b9145510de26382ad065a1dbc818868709ca136480a43d9846e07ee1e382011482236446a81fb07b21a1c19684d90ede40c44578b8887b3080496542398036080428e8131064a131c37d86690df108de1e38237055a18542869381133a1ee402e87770e560f6411c82ad003638b496d81d516490f6611b93810f721ddc39587af20620ab4286899d00ba18541e383d9098e006c8388e2d0d062bf436e85c903ba17b410281d90d6622649b843d9846e4e043d790310f5a3f7c286894505fe03b4263922d20e21624341868b0dbe13944898142847326dc11c801a846f131c1e3801b1fd21a0c81e8a450d4208dc1ec8b3b00ce29c21ecc3c70d0640f452287f70ff241943bb92fb097a29a42e38b67131a28b211bc3250402132437d93090f021fdc14e82ab20ca1b2451683fb0b9a29a20bccffb0b0e183a00fc94b086e007c11b8179099229242f7842d270a1ebc81887bd0f4e49420bcc945064a04fc1ec8f63064a05e21ecd3810f5e40c41a686dc846f007c21b83251296243c11b82ad0f5218545dc42379492292c2f78910803f10dc11b801f1496399c528401f846e0f1c51c8325086e1a844a582010df6007c5284237886e0c944a5813f128a3d8c15684bf128a18543d4832527021ee43bb872b17721ebc81890af27161a0c11b843f0dba13842f68ba30f5a1e4c9248bb307b2272221bc94b0402293415b80ed055a39cc5da894d0d0e0cb426c84e50ede4b1481885ef086e1b7a4a6c32504024afa4a5c3250402253495f894a929b253c1928729027e00644a6830b1d3e2d8425f80ed0f524e045dc87ad098e3f7c91690710d061624345843f185213940a180b3046608c40cf81eb0ad125361e38325040225144a68a38929f04fc192820105fe0c8c4a58945129b294430a903d1cce0aac3418a4b1c5e287a4a5c201177a23cc47b87411499251625f80ed055a45d2268c55512b110de341938b17510f1e9a783c70036080476f83c700360a7c07a83071a2a4e5452883c700360a7c07a83071a2a415c7e28bb909b210da1e3c4d102ce0f1c9ca829f078e185407a830714e6415c286872d258e4b1425e8a7b099229c42f68b1314d110de9348683086d13464a283c709a22a9c27284d901ea0a7c21b87cd125125164a283c689a30f1c2688945853e4e5430a896889a308d41e3829f14e6185425e899509a2278a1e3c3c704024d3c4ff43c7928a059c1928729053e03d400c8201269e29fc80f8c170a3a131c4a58d810b9241c4914868b0d1a30a44a6910b078e1acc8fe494d84020c1c07a829f269e4b1c608494b84024d3c14f80f502ce29fc80f8c17098e0c1c1948aa70ede136427290312029251e26387db20e1251607a830704021cb415b408998ba080460880890bea39024a1c943064608ca4a1c22f05aa08ca4a0c5df0c1d04862698120927f0c0c80e4939803208349a688829267144467f478383d20f22201c3c1080617b43c1492f81c6009a495c4bf276210fa494d26b05651c0e1248026838f071c52d46f3802e2214127463b8c761bcc3238702904b222415e456f8b5215a21c8c56f07222092491c20117a22f7c5f38355178d24766b48d2d04c6362248dcdd31dc2098c78d4917a62e183a48ace291a7a07e471e4913816618aa264c4c9150124467d88689132513264888a5d1d32132473388a88a371a24264c8a9099229e428d815915cd146e0b4852f17c21bec9cc8af08993244c29781690df649a434184c902d248c407e8fc3057605640908d770d9e4dac28d85f300ce3d8a489c52f12ce244452e86fb0d42007c0ad8a16803f40f4247830b0d06007c196491182da259a487cb97176e1ea4527480181fa0aec44b41f583ea3baa030c80100c102260fa80888cd307d4334421384260182097c12f00c10fa61f480608fbb1f74030490d93c20182039c07300c10c3618680608b6f07d42db490b83ea279a2a5c54b00c1242697a806091232244030488f911e0182483c1f51bdd04de09b8060920b29ac030490383ea24ca480c90500c123fe0fa892285db07d417648fd83ea2ec247cc1f520d5203e0fa880e90c707d4431411783ea045a47ac1f5255923be0fa93d69107220c03046118c220182473c1f5278d1f960fa87e491c307d498648dda5fa018246bd35500c1234e9408060917f07d445f48d1a37e0182464d2eb00c123168bd806091874cac03048c1a576018223cc47900c122d60fa8ce88bfb17f4030420d841a01820f5c1eb00c1)) (q (ReplayFast.packedGroup 6 0x8c40b382ff019e03e40048ceb142103e65c88a57097e4d6a067d35d0752298456491e917350236084863100e603e40a388170c66106c00c801b03160f14447851f07d608a4067808c817725d4217897e811b01cc084863101f2106c00c8633111e0f1428f83eb04524db40048469028e205c1fa820d040204e450d867b0cfe19dc467891d011a025c000870d0e2e02ec1da852b081e034408c40cf88d2147c295801904023f241bd8365019e21dc50d867b0cfe19dc467916f023304640ba422988d2147c1e280c520c603742098139007e127450d911b0cee41da0c5c631102e184c20d91c903162f4c3fe933c831717b4004818b09022b6a0c5c201102e106c0ad87fd055103e60a38073021218c4100818b022630445e8815b02b21b3c07c937920b62dea0c5c0730836042410086310036205c31986130bda0064447818b17ce2e54967822915864afc66f86ef16d61ffc81886dd07fa1a0c5ef858d08ee38bc805422982b6274a0c5c4690a3e0f141008631102e00240c5815b01a204ac0ac841314364de424e867720ee0f2439e89b48317002430985ed04022ad45769295060a1bbc3ff90310dc21b741fe84d90d062b944ee82430b1a11dc55282b92015051e0848631083608040a382b708560f440398631102e184c8e4820100e608a43fe8bc6828f042431886130bda01cc216850b00364a5c9bb87ef0fee411c832831702ce433425f84c88213184c2f680730212006c0a38431096a107c4e78bdd259e1d240ad87ef03162c2a25ac431171e2f5436989cd26ee056c3f78abd208e3d843774431801210c420f848113da056c56d44818d9e4ddc3f790470dde4834182815b137d10c62188c07174a143424044318012142c218848909031b3c24044899562056c4e0443193ea056c57141478036042430985ed040201cc218814717b22ebc60a8513252a12061828fbc88630804089815b13d1051e100801b0c26106c03983c1045215045f38b9513a64b3c289815b158604a495f84310166051c29184888863080456180dd181a01740428a5b07b2149c90980ed055e12047df4229803617b400483c90d9e08a21e4c20115da056c4ff4229801208043a487ef208e1bbc18289c502b62ad2084c5d90c0618d410080730df6184c2f68109056e006c11492970a1a1b843f79047062f27544e39387140104262ec86030c6a080403986fb0c0a0834218810904530c5c0ad81fa821308a417f85a30b42165c2cf85590032080417d84370642056409583c90212074c34784cf0d86114414e82c3065a07643b8805d20fe043c15944318bb2180c31a820100e61bec10685ed0e0e10c421b80c70972006c5d08073086e16842cf80190212074c1b584b526b5042623284c7047a042225cc5d90c0618d42d085970b3e01cc10086fb0836133c5b681d2886f080417d80090202109c4bc44318c0608342ec87070c6a080403986fb018607ec18bc59f062e133c0e943d984022a3c0048b0e86d7006c100807302020564159831992ca463c4e242fb93a6109c4e7423995aa09d211bc201046e08e413ac113084205ea11cd271084e2f3211bc2b724e22f4a0fdc20109ea00240fd82b715a2108c57041fb840207ec0bd8425159d07ee2178427159505ee1008adf00122f62089c20115b200245e84101840225f400489d281e70b6447f40f19c32368c1318e10811b3b3413a8dc6803f048415d80fd15e23f0c04688928013002400f812906061b4428687248013007c8fb8201001225941008009003e03c453b83fd0fde002400f8201022503c6192801f058a1ca410080f3056e002407886a10032131c09c817b14da08f40808a7f218a24fc3b4823b053a091474d410182021fac17d878282f7007c004820123361fbc089cb7f14fd03ce004801f040203cc0898a4314fe227c49f825b0ed1044e004801f040247dc53b40f3846e007c1008009098e147407886a1003229fc49f876916fe0a74155824504ba1fbc51592e30dba172490c90fb14da17b43f58ebf12c903c60fd80098472007c1008009048a0c62046ccfb001e005c04685810cf2134c00c90171bbe0f846bb8211086207ac372409b8cc2205a004c36b057603f4350832504020a5c10c80091c1a216c08982110cc21bea004c36b05760c9407e801f0d4248640908683052e067c10c812906060064100882f13f2059c1088ac50bda180c36888830d16174c40586e300721fbc7ef8765091a40bc0bd82cf0696175c04d80f301e20022090c2bb01fa04821b5c8cd048a007c100831982ce1da44ff4237a3ee007a02fc283045d007e00f823700be006c15d80fd0d42371418c82bb0c310c6618c801f06d60804155816713210dae11b805f003e0dac00d80fd0d420aec6e2882f0c320b4c1938626878f4e8c14b436b80be08dc00f86a101fa0aec6e284b90036059c30c82ab0596265218cc23700be357c00f4237803e08dc11cc3c70402059c4da4237878e007c11b8167137108de733903d0d0649a40b382b280bf017c00f81671391017e02f801f046e1c2434d423782ce007a044c76d0ede3f7c8239031203220ca02fc201003e059c4e2401f878e007c044805f046e08e41568615170a017c11c82ad0c2a08dc00d850d270226743dc805d0eee38b496d8b1f0faa306211cc2370036017c1e38a3f14f6) (ReplayFast.packedGroup 6 0xd545b141a38a5a0834039822900364d1c127825102b2056c09d8017001e15642af928d0cfe3b5c31880d123de08bc04581a303ba026c49a422980360c84082852d109204ac09d93751ff64de406383cf0a0a084e33f86d8831708b4115814d1195051e7458fa104d6380a04acf3b1cae09ac6f0408d9c7a3c241338ee48027056404a80c300260c840a340138026025400d812b0186080406880c70a5a17b4046884902763fec1e785050d9a27a44b2818b05650236109808d0026025400d80c30402034422c92e900fa083409d815117ea00f40208091039e08b42ec8228847309841358dda846f14142b28c9904c232ea114c12b028e1b643e7829a84270234009809501864ba40a381050d4600f414a8041124a208a04ac0130bda01cc00d812b0a6a02520a3c01b042502562e981468027083400d8159012a004c190815b042708044e28965136a1d844ff4013825614b400c823102ae08ac25085a300250256232852d00e604ac28e8ffb0032056410682010186034406383cf251e193404a81510c0e131c23290710cee18042568882819f13ec9cf82f2811b033c03e80730036023428981590a5a04ac0bd928d27420804109886126f2116c4928ac51135084e296812b02f617b40a3417b8a3a1314712408d819e023403985ed0036144c0bd80c302b2080494a821314b6062c5ef42138402259410092950a260ab40c58c170dc21fe43bb884d1769062e289868922060eba0bdc12b02b214d40a3c201068603e493e87ef208e4114092cb5d1532290207cc201172a296c5b5826d17bd02367da85fb0256006c067807d041a131404680f9014a0efc00d8201252a13142f681250d060e4c1a98cee824b144c28e85ed20ce0d4c5c183da819f14b42f68019040201cc5e8801b02562ea436880cf08ca147426291731ff638947da80f9003a22145bd934f182103e628e812b0a5a0f3c32692a120e90236296812b0a3a131471284651ff6034406383cf0119033e10081250ba61a2437187f70f3a0cdc0ac8a6c811b14b4095801908ca45cc3af864d01fe19dc582888280fb01f407c80cf011a106c100807313d2040430182b71aba08044f8842513be42bc1b540f980fa03e400480cf00e6051c0bd843712ee180c4bf417b80fa033c2f6817b003626fc36893770fee41949c0815912bd05ee0a380f90012033c2f6817b084e062a0bdc0cf0c0617b400d89c70da24ddc3fb906527020564264414780fa03e4067808d083608340a380d104624d7418f815913da26fc58d895e828f01f407c8009019e02340a380bb268a25da0a3c07d01f20024067860312ed01f607c8009019e023420d85ed028e05ec216850b04263f1c4bf801b12e21b449bb87f720ca4e044a88dcb12d60aac03e8980842705ec20f80f90012033c2f689790317006c24486d126ee1fdc832938102b225820bdc0f90012033c2f6820100e60404289801b138a1b4437087ef0ff2411c3bb83c9060a41144da89251af226420a3c0cf01f208040a38009011a0834039810113be107400d89f1138a03441e4823102b20c844b287611369051e004842912ea006c4de89e302b22c6c4ae40f9819e0804039814701f203ee3b989d281f3051c0398201011a033c07c86010bda274c039820101f2106c20f850b139e0ea407d80b3077e01cc7da89730032006c4dd86d126ee1fbc7ef8887262a11844d582b30f8e084a0a3c0730402023406780f90c06273207cc10901f221aa084c9d3085a275207cc0f902124d142ca8bd282130bec4ea40f9856e2f449a282fa819f02341008073019e03e40848bd10c064d7c27a80730402006c8578167172a2f7c8c78a5a8213033c07c808d040201cc004801b02b62b6455a860326be1b440fd90af02ce2b949698a1481f3033c046820100e60f4407c800902120adc215815b0836080413a9289159d042607c8009019e023420d820d0bda0064100801b02b62ad428986d102121b843fc8777028e037405e813902ce2854156918f065a498457282ff154a45cc3af859312721fac33c80e2828f056c0048201010a2a3c15580d515060cb2084c41b00e6023406780f90012056c1e88201159e10740bd80c5082a105c06e84ed093a080400d815b02ce2ad450a93b5231e2b9207cc0cf011a106c1068019040201cc07c8541178e031420b842b01ba08bc2d382b711060f449e189230d1611f207cc0cf011a106c100807301f20adc210928917b103e606785ed040201cc3df8bd90a262f9c36787490fde006c0ad8b95158604a418888b0819f0234039815b019e03e4214842d083e106c084800915a24a245704109885210b420d927125122f2207cc0cf0852107c20d815b003617b403980f90212051c5c886d126ee48543f74147818a1efc06e8b8d02ce0174368811114a5042655f87bf157503e60ad800901f212fc9ad815b09121efc55640f982ce1772067c15b003617b4067860301f22abc36893770fee41949c08167141d03e60678603003617b40398009171e1b4428693770fee41948d5816714a9033e0ad801b0bda01cc0678167099212fc07c800926b62e5a07cd35b156d033e20d815b0036023410685ed00e610bc21380cf018a07ec07c8009046e2e44857816717ae463c52b40f9884e056c00d807304721224857816715ba463c50840cf82b6))) (q (q (ReplayFast.packedGroup 6 0xf7c1f283e30c0a083400c888f1bbe24d400e855b04a205ec11682db05ba16943cd86c0803f004c2fe860500fa083400c8e871d1632fc701826b04be3e8479a90171fc219e4412888f0ab616842d3822c802701f400c80950c02007c00986571852196433c8146802700cc00f820d0026007613e827b0459004e00f801300e6007401ac2d30645007600f801d0cf2025401a866500e6004c00d807e806b007c00e8679002601f4039801b00ad0076019801f012a1804009807d041a006403988830ab605ec62b8231127206842d385a503324e7c161825325fe134c00e80df199e13a429580d301064cbc43686c10cca31b4627826b197900ce00f80950c020064019808d202e19e401a84c7110630a44488661014a4d1c28e819f24f24ed2052c095003e023401a86650032180444886791852220c80b807d05a6234c49c85a704a6037c15e865118d9023604a807d126a1994030c0611b663a241348e5e80c3018470082671bcd0186132826b1ea5015e17e83231f1237e41358e788067007c04a807d0066198c330803510ba3d5201ac6010032405c33c84c700c100ce00f8245012a1804009807d0032077401986650cae015c44880350d32405c33c86b1110602349a38cfb245a067c00792792111023604a80191106007c16988d312724bfc36581a104a60eec06f932f09d24ada01ac0730d8e0234263814f003609ca019c01f012a180400c88910d921b0c2639016803f025401986651126007c01a803280bf3b0c6e94035812a1964009820d040201cc114801b046200d4191401f803602540198665002601cc18b813b02ce007a01dc11d01b605d201ac05f046100ce03e8033006a3b6c12f8dcc806b00cc03e87ed006601f404a80a50c6e083401a803b0e6e1ccc7f68753047e029c0de80971da900ee01d87e9152500ce03e8bf5012a0324052801b0d3217ec31b820d1c9e34f47148c6d1c7a3a146d980330d6619c49508139027610346ca873b1eae1c3470a8ff3044a07841638e78814b01f43308e8b0cc201f405240c980fa00f204ac07d019202540e4822f0d761ad48c9422f812a032403e8073102e08bc6c18f0b1f323a2c2c281bd007615c48e487391f3e1eac391422f902e464a0e8c7b704e5072604a80c900fa2fd204ad28d0192072413a8239012a08340398237046208bc0e882f2846f01cc13a8013046d09d611c90d70afe4a34064820102ce117c1d281c90d761e440c54239847203240098073102e09d400d82b9062f0c8c17e84ca84db14241f841a38346282a11cc095251a0324106807304da08c4117823903920bce14182c284eb4a340e44239812a08341368231002601cc40b80731f8608e2136d28d0192004c039823703920aec04a92a3041a4c64136822c84e70f641398009161a421457f4273951a4214542426d80e6004c11cc01b064508de100822981b205d20e4c89307861ac41f093a083472aac8c78ac0822b2a34542918f140502568e48585019201cc04a8817022902568e48585102e02520cbc8170317045404a417b8b2e1674116414d944e2c048c78b1c8193004c03e820d00e6032440b814c829f0724471414d829e08040a6827d057608ac1168175239203642c28146829f09ec40b814d926a161480b84c707c1032600d928d04a101fe17e805b9f1e39fc1358dfa807b00f47448e4f04c636ca01ec2391e66097c70040138a5a01f41068019040201cc0c58013251a00f409c8535029a05640ad845f08b604cc0bd80c92742205c1e182c30b9a4d8c36084b127b2222402d8587004e01fc884414d902e02de74580a59c06097c79a403d81a2031c8d7807d0316004c061820108b60534296801b027600f411b86990a0900f694685db0db1004e009818b00fa2fd43328892802718042fd818b002614b403e820d003201cc14e80b7007a0bfc18f8153029e05540ac815b058604cc448826d09fe4a840528229039e065c01380410346127483884350f721ddc159832d037508a601e80b702aa01cc0ac82c30b9218dc03e820d045109b603982c30b9218dc03e820d04da08a6114822e84db01cc161829d0032066444186810d160acc82b81ba807b02dc30085fb0c6e062c296807d041a0064039826d0256056409d82c3034a172401e82730332073c44184690d02141434586b3079e003404f8375046219646cf8c271f2231bc7cc4273845a08ac62b8469081900f605b8073041a062c30081590586172400c8891003617ec31b801300fa00f411682298cae19647cc8d831d1606b4758403d82b24a8416181cf007a089c32b8e2126e900f695086cd0a5a17b400c823102a200f402081a3093a08a20d1c8251a9e133c97440b7841a0c8413681050c0217ec0c580130a5a01f42f680190402006c095815b02764dd406680c7079e02dc49c84690d46141436692a104e6120c0d184cf08b109ce35e8229a0e23f0421a41a38ce21afc24140b7844e02da0c5c20d0032068c1148321020a09f411682730c0230a4234867f0276062a139c229064208340d1827d045a08ac06885d9254618d2114c1a3002601f41068073003608a2136c63106ed08a69cf829d048a14b49a3824f04a216d409d800f0abe4a3433f867d1dae44b431880d122624dd4117847f05fe062457a85370f5a1ee43ae877704e60cb45b28b6f16d2) (ReplayFast.packedGroup 6 0x2dfc3789031028620dc41886e709b201cc17b915726a221521d7d38102910e4e07684bf0a421e8c3cf88050f5a1bac26b91aa824f0dc40a484bf0a42118c1a48393024d0cae1b880ed029212fc1a4852108c60ebc3cf8b7f10623f7c1e280b31f7620b41a383db0dd2184c30d87c12196215426c88b9118620842f5883d22e220dc158832a875f052425f87ad075e14e4211883c87b70dc40a48fbb105a0d241a5879316fe4cd41ff8831106e109c17b915710a90f160a48371097e1484231834906961cd441e83af0f260e4c20343af82921eb49328fb1075e21021c9c0ed1fbe1e7c374938286e305242318349069620741b88847072620dc28688590d9e3b4442a83db10620f1440a84bf270217dc3d687af0f7220b43c990310eee3d740598b271e42101c420883d0c2623447169377104217b449343db87b60f1440a440da0be0ff449443db872620dc42c83050292207425f816512da20b4158892510410f160ac881c875f42bc159439382ba20721b8c81d06e2057441b437190b20fd440e814908c60d240ac8815097e0dc42fb830507250dc60a48159102a12fc42c90d326f220b20a4c84f0292057c40e4149881a21544278371106e2164367830b0292211c30d86ef100e05ac3bb924d102905261b8883710b20c2c367840d10aa213c40483db02d62054076872d075e20c40a488410a2617bc15692c4875f0dc4427883702d647dc40a41498a3243a42fe8605078a14a409883af10fa02cc1c0814920d21cbc309921a87b721642068855109e0d1c1a5841b0866210428985ef07b61e3c3fa927c881b213c1b88837005a21621b8c171109d07f61b8833b03fa0dc417b80730bbe183c481817307850dc61b881fd0bbe01cc3078585023d0dc603983411a9907f6107807306e2008c0fe840d04d6130a206c073081a36920fec073082607e40fe8023081a369a209c1fd1a6201cc1b88d1d0c3a1036134833b0c3107f603981fd03ee0dc41b1826b1ac10fc63f0883f03fa07dc61c437180e607d49d0851d06a6161417b85671bbe0cec9ec882f22a60954007837087d731ec63e850487cb0c8c17e82a112590f8e35f84b304fe16d219ec33d041d0f8632b801c867b0f8419e86f710ad0f8619f82148753106c02183a905510f7e2ef860887af131c48b43d58636230c469819d11ae034a1e4c5c724e50ef617483bc87771a3493443b585622d121d7c517099a3f546a584af0946181444543a586364a421c9c831103a20b46028846811303d404442418a2a09020bbc20302ed0e462a7879085e313e434242e98aba0bc20cdc5c1033500c60188390820f041c45042758cfe0ba2097c18104e9032e065812e86ef1e14108436b917e004a1a9c7e50025083e760820e8307060c33c856886870c6c315431d884a16c2044c08909be137409a40898a4a44aa016c5190dea05bc8248089099a057c0b58201005a25449a7896f277225ac04880651a1500b637a816f099a05ac100802d063a4d3c4ab431d86164ee44a982ab1eda24fc18d8958805b0c2c18e85190dea05bc8248089099a1d2c36780ed005a4ee43508339053a428c96385d502d60244100852908ca0a2c10781b103ce261219cc51906ba133482482011d4a1b243ec8216805b0c2c2898339108a211c016433989820c2c2898379067220ac416802c863b146437a816f20920224266874b02be05ac225897712be279418584c106f20c744d7833995e6137c2fb431d92be4ee4048898b056201948518d0f063626fa18cc201042f34dc10b408982be112c0b58975061627644ae883b107a0222008c00d0022003c3a342f18ab2153417842f38c060fb2174c2e9123d0226289802d8d9e00b4044924c813b15fc3074025813a060401287eb18410b6e4db82a309910b4e15182ad11d23bbc5b442c7893e4dea13ac5970bc909c6350885a84a70b84470400187ae000438887150f921c143eb423f914e3d3211cc87519a908de3468b42845f08bc32186491f5108be7ce863d1f3d066e15c819a845704142da41a19cfe06847c542258d860ce4360412584020492106caff08ea2c32047c389011d078658a8b191dde288a0e9c3d50b650746082831d053507260e783b683433ab40d68d7e82ef0f54019817682f7080418c40c3818625aa0a7c5d101bf037c6e482611ba1037e12f8c5e81af080452d871d17bd03267228dd304d63c6a061c009130d02fe4248c9d18f6098466340bd8402029e52c8a47210a296a052ccdd012a334466c409591c6053c0e18e34811b08040ba40839092217a03ec1c104e5007e64f8c7d04c23322009c0130c0601cc40b801e806b0f941384033a322000200fc0130bfa1814301820d003e0f8c1f28033006a01fc49a807d0ab211a433f808310960b6c8cb408384fa09ec767407d8026007c1f283e30c0a01cc106807d0c0600cc01a807f08fe24d400c888f0ab6168c11586330b2e168c2cf80190402074c26984cf08ba030c05e80bf01ae076402080570e060b0a03fc6791bbd00d61ef83e507c600d202bc1d903a100ce009801f07be0f941f18605006600d60c592b50d32377c33b88268067004c00f83df07ca0f8c106807300661564234867f0cf224d400e8035045a08c402d80532632073c020805722ee141202bc073003647d201ac0350a5a48ba019c013003e)) (q (ReplayFast.packedGroup 6 0x3e047c288bf11f214ec15c90f0871705ec4ea81170be20dc42a6890b11b63e0c212853b13960ae4857869e822f261c08b81851c6d0dc64eb89d30a1a45141b8434b8bda147c4eb8d4b21d2274c20d85370f5a0d2c4b98b7f06e3019c4dd434b82f604ac8a041bb82d606ea1a4c27701750d1e1008bdf030e296a0e3c201038d0cbe1008870865701640a482b3210a2722194c98908522642192c9e3132a019405d431d893e127486f418f9b3a3dfc0c78eaa862722d43ac42b1961e0ac434186891fd22c32188c2d90e510ad62848624836f3a3c70d81b719c502be26392690d8202bc36142b189de2c42149c39505d905ee02c89d682bb016400489808293080402c89fe828b01644ca41439726458c5ac40fb87164ae2077c69312b103ae05d80ed01de25ba049ca0b147640e4523407581d6057c2978093130200b44548305040202ec3be807512d60ae41568f3c80eb0c147b682b104763cf403a86bb0c7e3d9a049c0eb01761b44094830301261c9c3b382cd048a08042978f6d0efa428c38086f5053a0ac4454835b0c864c044ca40eb8176057c19282c516c203ac4dc896f005a04a486288290f2e1df2075c491145d02ee4b480bb12b601cc07585f50be2257c264844b12ca03ec0ae806712a103ee05d895b01f605744a840fb8176256c03980eb0be213242fa895f089625948fc895881d703ac0a1896101f6259428687f720ca1fbc82380bb12b61b3c97d8537090a12f4375895d0c264d140fe83c92381050e07587f720ca03ec4b2850d1e9e257448885370566107c857895e81f702ec0b8895a81d702ec4ad86cf26ee05c44b240bb8d9e016405c8965005a146429484c901f64d3c4ab80bb12a20c2c0a1814912b204c418d8f6d195e05ec4b0861b0dde3da43ff88051fa640c4807886724fa03ac26c814482f70c2c02c84331eca05ec3f787f9266a1ddc321832e82f70164093814ba1b60aca0a4c143017625445bf8769127e1fbc12e86dc82874d3c4ab80b912ca00b426480bb12a20c2c07d86cf00b217b46a589610c361bbc3ff88030ece40c43ca8127056642bc4ae845106f20ffc271877512b20b3c0ef8214824f1a2449940fb8172259401684c912be17bc289815f12a20c2c3c589570eb61fbc3fc8b7f0de21ddc4ac832f0636190c3be40bb8172057c4b240b9817203ec05d410989fa102c43b40fb8d9e01649858e6702020064159903b207a49a421c896f0d1a04c440040bb81720c9429781748173399c15983250a5e01640ac851d0761016600c80b9017603ec08482f70262049c4ad80090d9e2544350852d1eba04149a18e6705663fa4341843f097a25740638058821302ec17b80fb017204244ab8e670d9e0acc0a0c4c71255042607d8109024e256a084c0b901760c2400d86cf208a1ffc40390310eee4ddc19485ed0e3e0b5438540fb821202ec00d82f7017204049b587f90eee03ec0ac8b671abe030a07dc0b902020424286903701f6050a084c0fb01760bdc0ac897281f702ec17b80b9001204049b587ef01f6411c84389aa82031a0c344855481f7002405d82f702020bfc07e80b9003208043fb906505760e640338fb1270a27341598109083e03ec1dd83cb139d040605d82f700121b3c00d80b900ce17cc4e685f526ed02ee05c8525017604043698141062204a44ee850d23d2255c20687ef0fee3f7c8239065212a1bbc24a84850916184c0a585390f4a02cc1fb841b077e10544d84141817605040a4895712de040405c8b1b02ba26aa0a4c1410176050e0ac896e8283040485a87ff2062277426c905f07fa040a080c10112b2050405d89a90626040405d89a90172444c3ff903126d61a0c34484d0820302ec4d480b902ca3eec4dd815d12e102ee08080bb12b2049e36781268177040405d89bb001205060ac8970820302ec36980b902020564093895b060a1f34081903a824f02e425f8eef087e040e1a682b2820302ec05c850d02fa04048a2897282031b4c05c8009163625443e68929207502ee05c86cf0a1a04041598169017625648d58fc10bda188205dc0b9098e0ad40b4850d02ba049c25f914501761bdc8b88ed912ea02444b58065229902ee039856712fe215c2f885ad110225e408180ba824f02e4286815d228a2542080c6cf0f9a02e610086cf003204e405c80730036274c08089c5269e0c140ac89b512ca05ec15682b3065a131c7f4876d0ede1a0c3b2903120be4b8c26c89e9059a08f41228133110902e610080b9138a0bdc080815912ca3bbc159846513a64d3c4da8139020a4d0c1568f5d0a5a04ec00c86a1098e0af49168fe90d061e0415b8c050596031c3bd89f113221fc402c823d13be1f8c4f4878708b2107437e40b984020b14394833b02d20cfc0ae896512fa22f41228892800f0abc18e4005800e20dc0b48004800f052442c8371001200141a380b90566142425b800722b620b205cc37110b20c2c0a4800524d21a0c81d400785763ec43d785bb12324452002c859029220541958847024e02cc002926510820a4c7e4885507f620f2002c8150656001c002812701721c643b580b306e2052429785210a92151c1a3846306961eb43d78b7f0f1a20c428686cf0f42050437886130c4618dc033884107521f9a093c37102923eec41680ed08c60d240938393075e1eb43d78fdf2496) (ReplayFast.packedGroup 6 0x57400c82950532056c9ba805302760ce400d8dc504920b741bb81630a0a027c0138925069248b4020886d08f602421a4c3e702f10ce6350810505324dd410d87290627004c10842fb88360caa04cc2bd245a10241cd408989920adc4db9053013202245cb429389920a3e5cb918f17c109e60ad80ba84ef02ec138c4bf25f63f3438940cf89fa033a12dc6311ded057612d815902ce057212dc16702f504d63678135167a187a12ccd0122423362126c4bf04f1082615d8270840f2e5c3b08be883ff2e4c5f188b714b102ae0ff82090156081c0a7422b9b7e3a8c1318eb28413350c619841103fe347413180ab1a6506e60dc82091e72097c703420984d609846ee41b99d2236dc1318e52836b22ec00481af95222a120a6ce8d1b6a098c72840ab85b222d414940a785fa0c8c11c400b8d76002c35783c28137082411581b504d2158c6d3400b867e002a046ca5b00122852035c5832019015602a83a108120e1a030c201172a463c5ef402984020abc15580a68017026c00582d906ed002e12d872903d6080437d85c90d761abc005808d0052059c1f24029811a026c00582010df61ca435786b90d561aec2e486670cb6170c2e380ab03d201847f480190b7a15a4122824d00d6053401484f3007209dc0dc828e8053018400c887f01ba00a410d81b9051e384c0d78e3483730abc1558a4714be1da4505414d87b2053421181e080d700640358120811b002c10086fb0d5e1ae435586bb0b92171c7f4808d0372048427990f304b102ae0308fe90e5223741b680ab04b106e612785b510e502ae01c80c504ee0a3c13382651ba236347038d2b037202aa147c28f1eb635bc7af8577092d0a3e2bd826b0afa37ac24b8d2284ef00e414782771a6a39947318573092d0a3e6a18e951d223a042ba849684ef00e41348d1d1b6236dc6dc8579092d08ae135860a801704ac12d82d90016080435786ab04561ae42968849231212cc0ad87290df6171c1c388dd1fd20962005c01900161bca12dc09b06ed096602c814913da36bc19542059fb608420fcc1f913f107de7ae879883c7103c9ba417d84f647920b6c00920a6280a04bc09703c605f40b681f703f307e414781b51912081c12d8d2883f3080c1028d6d04b21c3a0b6c1e3012e0804070867904a6159c3c282d9116a240c28f816d07de1a3c13a88ad236505f604b81f904a60cec04b81f902fa094e39482d90f0905f60fc81e3012e159c19f867901c21e1409d82f70eaa21a40be826518ba0c4a0fcc1e3012e27e40fbc6b30df1078e04b81f703c61ca43c282d9029d078e0fb80970676078c46341f7812e065c0f1c78505b22524394419784120d4464482630ac5025e04b833b10ad025e17583d10e5204c409d825304ee065c011816311de241c2b58587251e0a4416e803503c6226c0fb8d311c7e387471d8097071a3f9a0fbc26b06c5078e0f1820303ee09ac68f41e3807224540fc8d1d1a7634fc237838d06be192c0f18be10f9608d42dc41f983f236947158e2708de192c152838d056636445fd80d5076d0a46011814f190e098413187b4832f1ca4098813b04a60b640cb428b85b2062a13bc72904020fc437d82d92569094e175817d0b0a0dac48385df07e1085607480ba83771a942d484af11bd05f627c84050d324d9a0b9c50f04a6088c01a867082c71f0c14881f703f230c20b0c01303fa1ca41e182d90f7618620a5c17311ea0b641e1412789a60b045a4411780321a2c3468825070a15a2069c2750a09022625f834d2095018e7528568800f001c0448063056614740bd83b08113018c159851d000e274c4eb817b02b225cc286914520c226ea031c00713a63ec43d79031024e275a003c0890566001c3a589d500c627342f789d70d9e05ac1a4408980c6001c3a589d502be25cc4e685ef0a26275c367817b20e6436c34189bb1e3a1b6a003c9cf000e273c06982b302be25cc0b580bb08ca133428c852913ae1bd482489cb06f2130404489ab0d4202a419c8241130e0a2c44a40d380c6273428c80070dea0d740b59049083602ec4e580e90805018e2258063000e273a031c9d702f620d40b580bb099a057c367806312e6034c86587270e5e16ec40386ef0c260e0c08b82b3047a21dc8a04117830e02ea069c9d70d9e05ec0be90db056614441a5827680c7112c00389cf02be25cc0b580bb13ae1b3c0bd84d902520d2c4dd82770295001e4ea80d3130e018c0af816b12e6275c05d80ed000e0abc4e588530cea42bc4e6406393ae275430d83f50d9e274c17d850d0a6e018c76881630f5a02cc1fc89cd0f26411c2d791b913560bfc1b8861712e5034e069897302be0e4a069c39302c226ac08b80d30715045e4eb839302c226ac4ea85f102d602ec3e989bb022e2734175842111b505864ea89d715e6048c3678cdf137609bc41a81bb056605ac33a80bb139a136c22289ca81a70fd41c989d513ae057c4b980d313761f4c083c16b0175034e0ca82b90d42057c266817b106a04c40f38d5f020e0c6c36b83a50c6a034c10a854d02c21a7c00692a3088a022a1c9c9d713aa0fd436789d305f6143429b81630f5a273482385af135624941b889728717275c4ea861b02f63e1437d853d1ef210944e58ef90b9a192c7be411787ea275c1b8831b02f604c436b89d50c3617c408b838b0c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x80455a82ad013e37946b582cf01ce27ea04fc00904022ad404cc30515d901fe0048201156a49841968aa505fe4a7202cc011001200dc0ae801d040205d401e86830082015e25f904b087e1b3c55c404180120164504850d0da2412c82f87cd097a1fdc5098a0d20ca030485793851422107c507403d80123fa401e8059141242e4509403d8012080401c8ae515662c6c57440398402463c3449025156900de004815d00220074005801b012e263401b86b31fd200e401e8eef22c62aa201bc01b001200dc7f48039055a00f43449232807b2ba49a78aa28073002402c8a191cce284a01bc00900321a0c03f80f303e2075c0ee81f906a6066402e85ed0bf21b7434587f720ca1c8401b80591222284a01bc0090402043c9c08ae4805300a413940238836036c02b401d8022057400582010df60104394801d0276008c1e181f9105e27e434186b1101e17b433281df05c20b540f7814b0dba1fdc8328037030a0f6403392fb097e280a01bc5ed07861a0c36e87f50e9e1fdc3ce906504722fd434c8729026211041058349007248b401b8e5d1cc2074c732403785420c9c84d8347076611b497d40238e5204ec09882d904a60b7403f861902c6008c1f886570692058413482671b7200e41e88da71a3a00dc6d2401d82ba207c359804104021bec00e80410e520b64359814f02ba004409d820102ea010439482d90d661af4838809907b20a7437d81970bda199401e809f014a029c00480670491029e3448a8c814b0b6405280a705be019c4888a8c814f311c1018c40813f124c06287bf15ea03740f0805d013e10a44ce8a8a814b02940538c43040631e2053c26304d63182052cc51189a098463c409982ba207c35980410e52080437d8099029e0b641f0825281330574008820102ea207c35980410df6026444a827d032e0a44332821b01b90266020815d0d66080435e801120e205d4394881f072e0c6c37d800b00ba00ec06a8343013223ec05340998a9a0a7411a815d01ae004409d820102ea061439483970032062413e8c4718f202640cb8291007a17b432b85f90b0e077c16f8af5087a11b486687af0f621d343a1820b039a0a947408db104c63932020c201002205740ba804102ba004400d800b04021bec009825b00320f640da80a51fd21a343458c2907d219b4124841b02d90106009821103d604ec09c801b0016080437d825b003201042328fe90d661a3434592a10ec630a428283e9014502960da81150012288458680bd01190106009821103d2057409d81390036080437d800b0082106c336862f0446087406e81a918aa1acc40f86ad0d7a029c424827f014a12cc2f192470c21029e0a780c701e206cc0a640a59092034a020c0130422006c10086fb02ba002c01480410cda08740e04041802608440f5815d002204ec09c801b04021bec00580d901b6113c229865f0f6e028c10c80a501be010423c82c3049e029a06fcc2b224e0db42a892b3131e1414408814e814b002c61587b702ba3b5c9508213014a038c144881e819f09ec98e40c781be06f40d3822a80ff1ca409883f106ee058c2c2813b105e239c1a4807e8157296485c8a46811b03a4004826d00c10166100808c80a71324147800906ad012631c82d08023014c40b815d00221ca4024881f0d661ab402c801d8f0a195c00e829080b33d7416c821b03a1012602982b900221ca418f88170256014c29686b3027601242f084a700b21e1417082d903720d440554059863e1784253852d0032199432b8af9046208cc17082d905be066434085ff03c9012609d80530d661af435680110e520c7c40b812b0a5a002c06880cd02a2012417480cf09660e1c1bb82910cca195c16e822d06920722024c0530d7a1acc09d9075102e0044394800b05b201243328197029d0126111866d0bda056c1598911029100460ad881700a605740bc8201103e008435e86b30256207c09d90750a6a03340638321020a1ab400d80130a5a0064005805902f601244428011044e05020bdca2d163e463c58340118536237c42482550966157c33f83870a0a0f3c22380108093207c29a800f0266012413e889482f3006c029829d02ba05e40bd80bb029201644e4824d13710ac605d82b300b2463c4e441798572014a0a0c2fb0cd902666c58d9304c6365a045c4a308d215ba029c15d0256022c02988610175014e02987290026022c40b800b0282131c878868b0d4218a4082812b0a5a006419085350732033461480990cd90506045812b028221840a4414182b609c2029c08b0d420414029801b1b8a1862045c08b02b605ea045c15d011609e40058141028b056c0a44141897e4e043d887b920fe1ddc0a0938f166e01740bc801b1c5a056c0ee814482f3056c4e4414182b626e2045c15b00b1014e40b815d0016014c04582ad04f1022e10088eb0d9e050452d808b0f9a2962045c8eb028228ec34b820114b61b3c150808b0dda1ffc818834d26d5022e0ad851d098e1194095852d00320c3c00d81d708aa077487d8199011648b44a38361074e05e433641418d9e080416982a302822daa14ac34d087d014e1908052841b4b3c37740bd817a0abc0308b0d01d2083205eca5f148e1b4c3948013017a296420d83fd0eae19b2124c20116120ac204fca29144a0d5451640538d42041409588170a5a) (ReplayFast.packedGroup 6 0x1f417b81fd0a3e177c005808310860bb2031c0190016090c263806280fb01f419d809a80fb0cec0fc82f7116a002c481867901c221a448f82e5066a0994599883880d7002c1454023985222248da85688037008c005889303161ad400d807300020c5c0ad80c28047004c108800b00be224c0c586b50d6e00dc00d807304020ae40638175000201ac011867300fa014c32586491f4901ae0058893002601cc141821d099619ac0358f62818f0ae40398044818700dc15840c1801635a46a2825f1a5902d600580af8d8a224a04bc00b1126405c49a408980e60002035c00b015e015479b825f1d1d000600c800b006e1634263851d003601ac0008251064614b404482c3062608640f481eb03b2406c07f8fe90266045c013408980d6000400d83230a5a002c263801300321b243618fb309621a3441281eb06ed000600d84c700160002035c01b098e002c03580018d4202c436486c1008a0002035c00b002602247c68f8b00d6191c780406b803600dc100806b056e0b6c26489b7040e05941268bbe8113006c01b808100d60122040c2fd02b602040448d6313710226040803704022dbc5ac8a3b16d612fc177904b26fe2d92040c2fd02b6001c18483011391012626489b7040e0c241808bbe800301ac00d84c7006e004c0058201016a01240d280b105fa3e347c58f010ada191c6bf8001011101c69a38080809302d400d803700924d1c16182fd00e1012628e800b0b1a02d4346809700d6006c26380370026119400c86a102720ddc48f864d040a17a42b480490b4218cc2f18825047a1faa024c19f0b1608040ba85a9037608cc1be8381001e203406c81fb009102d604b801b098e002c2c683230d421b2413d82850d1a131c009801902720ddc07180b503d207ac3268569022e0bc411e8026812f01ac00d84c70016004c29684ab1982330c64a86c90c8e3d8c65c832304f64ad2035c00b0b1a004c00c82371fd1011600e80430e52004c35a81050d4204ac2968019001619ac022851d057a16843ed40458d6a004c005866b0d4204ac29a810502aa089c111829b1182405a00ec0430d6a1a8401b801d0e52011202ad3611e2e18e43238f18808b004c082812b0ac20414141815704360dda00ec29d020a09bc33c827b109207dc13e8cfb001e203409d852d0966056c095800b012e004c00e838921b235f402a80451d6a3e947d381ab1d1d01160358e971c363a4c0db8639008901ae0e188b30e621ce480187ab032216e475b86391d710076296801d00aa064c19280ef0da60c148208e7f1d5a3e2c34a8571031901566668d1b19da338c68b8d190c7206b2024c01300163e646138f9d1f3e01247454043820a1a84095852d001608043608fe90e52004c060832102ae056c061884907c6462402a806b07da010c15481468087004c1f6820121b2010c19540c382b6080401b800b123609dc56240c18642002c35086c10b86429c3948013020a04ac296801902ae030414d8227033a086c06891d309050306082800b0d421b042e3812b02ae429c39480130a5a21241f1801d00aa19ba05ec27b031502be7048e0b0c723812056cef3179e3be2053c52f115102860f992a1116a0282052c6f50402353204fc67909cd024e33c929b268d01fe7358f6b04ce3cf202cc11f0083002c49a40398016119426380af073a11f201bc059001600e486180fd05763f0c3508041006e134c090816724620eb401f899b24de0f1a01cc04100b24d1c01c801a80b3016415f82bb00fe006c0ac808180160c5a03fc059057e00dc0b3807f008201ec34c86b50d520aec1008159023a046436587b7018501fe00592b480f7002c37c4071801608fa02cc00b112501060ae800b057e24d201cc00b05b2183201bc00b058224d416080370016134c3bf911d0242443c07b873f02d20cba01bc159001608040408087006e12ac295911d08ba05a40fd8cbe806f002c01b8039223a025a01cc2c102d21a74005803700e2006403d8877010e049c39480392742094c0fc4039911a3b1a01bc073010e020416081590016080401c8037095614ac88e845d03f63a1a01cc2c1001619e44494037802601c400c807b10ee00dc1e68901004d00de00d801300e2006403d8877010e002c09384d304a2095409d86a11f86430c1088ca108d61b942f388ac803b078c2594011867a01cc008801d03fa147c005813c803b140c27b84fd09e20b9c47e4011842e002e19f820102ba004401b800b14162b0c25f92fb0f5e16ec818818715823fa4341936b158d002e01b815d003a002c01c801b131a010403380590a1a01fc3d78fb12356296203fc5bb206201fc2fa833714a901fe286891124fa2f8a02cc0110402057401c80370016007409d898d0082019c0ba92291fd216243598b7c808308040e38be716d63fa43418134807300dc0ae8011027608040ba801d0032002c39480130072296c5ca8061207248a47f4803d16d61624359819503b61bec06d8744807300dc0ae8011003a002c4c68038807b1a2c7f4403985fa024c90e84bf052a07fc8c78142806f004402c8009040200dc55a800b02ba007401e86830d661a9c0ba8041055a00e4572868b00fe1dbc81892e302261b4436f84d90dba1db43b286b1027643ec39480130032027c17f9029059a2a9412281950df63afc056409f8012)) (q (ReplayFast.packedGroup 6 0x177c04e80011a9a180a023c1710dea0004003802d0896057c18c853f0cb205ac05d898113da011c02489b9118a0c1c1538750809300043a5815f014a0f52023c44b000e00b44f6815f0e9627d41e0816b0176260407685130a3241244f189c9091a01d438d8323076a02a44ca4045817602e40ac898080831b3c9ac403982d6132201bc001062900d60008d74806700046a64029803215a200fc4a501150076194898a8037000410b401380021002005c2150565002604a825880030004005860d0625000601a81e7001200049a3803880030024341801b0002056401480350026002c100810526ea088c0228041056e132494b893c80130074000820102b60564014800909920adc0238270803b00a400081590012132400e8201056e143420c803500e60122004c00900020514000801d003600d40398033010205640ad82768013002c01a80bf00360004296802900260804082815b26ea062c49a80c904460a04020822f26f20e8422e4001803a006c014803500e6002c00f8001006e002401980c9001608ec0da82b9032a307a019c0350026002c7808d7f1f1a39fc11d85ef006625ea004c00900162adc5778f631636146c7c740378002007400d80290d06002401b80570992143400480350026002c5048a1920be0c1481187f71e023e3424290650c9214ca000c01d0012006c01a8201156a014c01b8a15231e2b940048201006e285415680730016000457686b5060a3d32029c01d0012080455a8029056e007c00d8099006a01cc0058f011cfe3e3c11d826707b20ae47a6401f806a01cc00d801d003e4754038800b00b5007e0048a9d269e2ae200ec03500e600a401b805f0526007c02980550036004c0058061131a0104111821d003a297c510935304f2206200ec00b00d60a74350803700f6007436081a30d06023449e8b930da62f8a03dc4a1058e4dd412281a3011a2e4c3b48be280d71a841f94061806a01cc01b801f00be014c03082b90b8a025a030c05f0016018449a8581012d018601a8073006e007c02f8053008a068c02a801b0026002c35a805b031606d413e92cf036201746fe81cb02220f4c1f68a54808b1a8400d803500e604ac08281570436249414c86bf0089017e00d803500e6000402f851d098e21ec01a8019001607ac10d88891fd200f435a929b015d017e28e84c710f600d40f5805f046600f4097405f8a3a131c43d80190b3a00f42b44055806a01cc100803714b6018400f8b6b172a00a415b801b0026077c0058be7008e2b0c09492bf11563c047c687670c7a1ffc1064047806a01cc00086a1003604ac08281571fd200e410d86b50125007e01a8073003e1f4400f8047021609bc01a807303fd011e151826f003600a401a80730016000410380811e9a1ad47f4401f806a01cc01b8a47003e282c0ad895a803f337c52f401b806a01cc00f80370036011c07c80ab006a01cc00f80370036011c0ff801f006e00d4039801b008e458c029c0f916d22d6451d84b72319011e17f801f006e006c0048047024a33ac13c8a06808f0bfc00f803703be0804023805300aa2ed43b08c1680ab077c17f801f006e011c25d80538402293453b83fd048e0b243f74047853e0bfc82b82ff003e33ac004803704f2284a00dc037003e00a401a801300e6002c023801b012e160411083210082014a00dc03504f6006a023c00b017a24d201cc0350035007e01a801f064201f47f4401f803200d40f5851d00e60004263887b111200a410c8221043e11940058943003e090c2b4859b007221bc1464039805200d4039832e803f00d4039800b0d6a05f415c8285003e00e2020c0551f4e3e9431e8f10805301047f480288087368478d8ebb008e1f12014c041005200d40098073001601ec6d4805f0256010c29a86bf0d21017e020800b005200d4039806b00be05f40c5406b8082002c03d802904fa062a02fc00b006e00d400980730402017c33782290465017e03585bd003200d40f585c30ad211a402082230c62197401b803500e6002c100813b027205d400d80dd120a09d4051805f0a0901ae020800b00f636a40148035002601cc100866b0ce6087420d806a80f700dc02080290c6e00d4009807300164e743358221044608746d5937500c70bf40d04041805200d4009800b008219ac339806300f601f69a3801a80f71adc354841b043a088401a807300160804058807b05360414035407b80161adc058841b043a088c01a80730402038429a806b84e600ec3db4063806a0224020c6b5005300d40f580290b86018c04b4029808200a401a80130032002c335867304460874317841b0352075c3ee803500e609cc09581570a6a128405a4029808200d40f580130016088433585c300c600642de8569111200dc337841b0b920864039867900d601ec1908273006a01cc00588650052312c734407b806a01cc0a9832280d700d401b8073052e0c8c0ad82b080bf002c66483eb04d6314a01ac06b00fa002c041809b014201ec2ef850f184a0d4c34c82e1006a017c44980b704061ad4035807d184a0b8434c850f0bbe0d4c1f3800b1d0600d459a836b02e63a3c1528d988143030404dc07d0621020e005884280d701f4035872880fb0cec041807d05ee177c13a92a10785020e03e81fd05ee147c2ef800b01061a6442180a08107) (ReplayFast.packedGroup 6 0x2b34185807d01021bec044903b21860974038408180fa020415d81590d421b3c3e680890556022c81e868324d2216c2e48b14811704c40718acc811304c40718088810301f4020808081131b3c3e686151599010625f8041010717b400d40818d4201f4367807f141a14b40828f5d0f9a299428e84c7057a4de416580cd20560e1c2cd802f144501fe00886cf00fa40f430a87cd0d060aac5328e2f144501f60088bc700fe2e7c03e8acf02b6277a03fc9df00fe056c567407f80222f1c03f816713bd01fe8fb8a6680fb01fc03e8a6680ff2ffc9a78b7505760c2c18d8d5f162e022a03ec131038a038c5fc4075826203a2039c0110106057c37d406380c62b3c0b7897480c7018c4ba8aa102ce28340088ad30a1a4e043d7903124fa17b467f86830f721ddc297868916362b345568e2f151238b4484406392ea059c0b78a0d159e4e043d69047208a2b4a030c06117e6018c0af8aca80c701845f9816b14c614640398b9d02620282030c0611596056c4ed406180c601845ce406397ee04c40718e6717e10186031806113b501ce00891f71785018e5f5850b228a2fda030c01100ce2e740948bc30606410c0b38a6280a70bac00d404381e61acc02d403b801a008e332801a800f0044003401d8c06006a006c0330032006c448801d001a008c2fd85cb0c0218dc26786c1080a03c40c18fe10b162c146608c7d05a230b2006c00d007619e4078403b8036180400686030d1e1474916810f1192003c67d80f0806307a402a400d803a006c3008019112200340188c2900c6220a018c011001a0064011801b0c06224400e83dd044a4ba4361863701de1a0413e8030803b006c00c85bd110600f4008801b0cc6171c3018023001a092c00e86b500760b0c0c5827d0362018405f80b1011205dc041403b803a1ad40b382b30d1201ca00ec01d0032006c2de88831122014a00ec00d0046006c30185c70cc614fc300803b2152010c02a8011010606fc00e815b01ba015c10f807e808700640988113027100ee00c801b0b7a027c44140238036006444880230cc6010c36484c70075010e01186590cc6180400c88910c060034021888300c64e8435b851d1026377a031c011214e0c7411240438046003408e86630b1a006444890dd099e01d436040238c02006431b802304de018c32a8c290b1a00ec03e80f104fa0154111804301ae02c406481bd0249010e05880c91d76069c021407d8b1a01d643680f0807700ec3614063803219c42de888300c6027c57840638b8e003404880750d6a03cc06a80ce8047004400c8891001a008c33885bd1106018c1618075813e0162031c11d00a7027c70640238022180400c8891001a195461482250b1a21b402d811d058500362e4800d00a60ae40198023039e0154111822103ce018c9ba85b501e1018e008863700c5008e01181d88063020405f8075006201f202fc877125d014e00685c903ae008e10e8054801b003400c85c90cd63ecc22b80530b1a008c2ef805480a700342e491330cd600ee436805a801b17243358671057204ec01d849d099a133c019800d09da152c029805f02b6459422c40538066039a006c011003217243358671027600ec24e91b50932126c26680330c0217ec2a580530262047c43e811908860032029c0110572050c0ad80528287172433582c1027600ec26681418022045a09dc01900662242006c00d079d00ee16085c90d8219ac8e3803b02be04ec00c811f05724d1c078411f863e079c1de811e82771724338813b0022113c28f81168277172433588510c1d00ee077803b0b9219ac36080a5238e0b0415c86710fe6017c098813b03ea183c9d083910bbe14741f8834882770044227817480bf0044029c2fd0646017a01dc0110b9219ac36080ef02764e842ac91c7202e1fcc2a582b90ce200ec02a81e704320bf4029413d802205d201dc01105820ae42e481d9027a146401d413d827a0504205413d802217ec0a0813d0e9600ea09ec3a3027905060088529007504f676b92248277172433585fb0a96471c00c851d0b1a15a40118199095e12a40ec901b0dfd04e600882a1058601ea09bc13101c504d6185848f0661005600882c2801b006400a800d01a502b628080a0802300440014001800202b2099c001071d04be000859080ff000403f409f8002027a093c0010a850496000818e82430004760411f800204da08bc00107610456000834e8227000444b411180022432087c001061903fe00086d680d30004034402f800200ba07dc0010a8903e60008d5081ef000447240f3800239d2078c00126c903be00092bc81d300048a040e780022312071c00125dd03860008c3e81bf000469240d7800237ca069c00110f103460008f66818f00046b840c380023aa2060c0011ae502fe0008f72817b000477840b780023de205ac0011ef902c60008e76815f000473640ab800239aa054c0011cb1028e0008de28143000409e409d80023dd204dc0011e7d02660008f40812f0004737409580023b8a046c00119f9022e0008f3c811300046bd408380023dea040c0011efd01f60008eaa80f700047a140758002342a039c0011f0d01c60008f2c80c3000477d405f80023db2008c3410022016e00080fa80af22ec8f181ae80ab000410740038002000a029c00113a237c2024c001169a))) (q (q (ReplayFast.packedGroup 6 0x2fc0678023156902fe067826f002233aa002c0bf000901e603c8004800f001c0024085810a0012037c06f00090376227800481b7113400240d981b2001206ac0db000901de03b800480db01b400240d181aa0012067c15b0009032e27b810881930e241b640c787120dca010c3b30041031621d802081870d8401040c186ca008205fc449004101e603c8020817b0e7c0104085810a008205dc5bf004102e61d5802080df01bc01040af86fe0082055c37d0041029e2678020804b1a8c01240a3814e035a04fc5cd004102660b38004812b086c046c0dd0009022e06080af040602f203dc1eb00a9019e27b80a0809313f4050403387720082011c16f0009000e00d8055004600cc00180090b0e0f7a001c0050066000c038844d05d500ce0198023000a1994004805300f5008e2ef88f90cc20122005c02300120014033800b00aa01ee06e80370b0e2502005c1d90015015e1a280d28017001406e805502b618dc0f3800b00ae030c06880c7035a02aa033c05307d2180c56b8376808b0314002400b843e0152004c3b702660082003c453004100160058045105600244b78067000e001432789b8808b001c9a7800700ce0a9c004800b021603ac4c0804522c6040c05f4067800e01ec05d80090172260400589b9060e03d4033407b80f602ea044c01b254a015203dc00902d625f400589b501ea001c1838067853e040405f40458016001c183830b1371002e00480670016260436780450116133428c92d320ea0aca033c0070016022c0768359008a3fa2023c12301410116005808b001201140648980808b1a0c02282b30032002c0458047014e05ac3508007001201ec15680c912ee1e0433a925112f21fe406581ed0eee0904033407b8d060114159800b02d61a84857824100f61db4033c00b01160324033407b8d060114159800b02d61a8485782410042022c02380a700121e4c06480670ede40c467f86dd09aa17b46a580e512f1019e005808b000e0ab402380a7001227bc196833312d60bfc15c81950ef203e2022c511000e002c045800901123bbc07689808017002c004813d008a082457885c900e1011602286af00050116004800b027a0aec8a1400b801204f415d80070016264408082ab013201ec35780a9013606f404a400b801204f415d810b000e02e4022899502020aac04c807b00ce1abc15980a9013606f464840098012056405d4009821600248b182b30a3a057c0a040098012027c0af89b5017226e2004c15f02b202ec00482b300163bbc81389fe801304ac0ac815f0a6a249405d80d7001a001c15680190a3a48b47f483670b121a0c35786b3019e0024051808d13224a7c086843e81af01c400140cf820a044a066c37b0041021e029860280cf02ec00c868d0d06001c28e816b2462033c4ff80cd132e0a7414f82ab139226e44ca80fd221e021c316806706dd033e05d816b026e02ec00380b9138a337c4da82bb0d4203f449f87690556091490c8990819b05ac00389ff0f12272409880cd017e0cb424390f8819b001c18389b9057603f408940c9800e04fc08582ad027a001c0b580bb008e14bc45480ed0d061e0405f82ff1f2603bc17a40bf9f8a0da41964037806e19b2008c01105f9015e00880568163004471740a580222eca04fc011135502460088b928103004457f407f80222d6203ec011171d01d60088a4680e700445ca407180221bea035c0111555018e008832280b700445cc405380a613c427e84f70a06006c02a813111f9014e029812104ea045402d405381c2006c09383e68073133c4d940218072018c040805300fa05ac534802123ee2e8a029c063007202040108ba323ee29a436889970f9a1a0c9348bfc8073018c01c402180a60084098807d00c612dc0718bfc80a7018c01c8081004201f4098806314e62ddc18d80ff00ea0084073807d00c62fbc2fa801b12222ff428e83d6804300840318c01014a039a010c06313c600840b7807c8043018c4f180630042056c569402180c600840b38a688043018c0408021272a2dda01ccad302b6278a010c6370042014c008863700e21bec0318039174604c4490808100e608ec58c82b9032a0c6c17c80ff00d61b54372407380220204031802117de01c403e8c030f661f7c21685ef0c6e1bec32985ab1f860184534402180e201f403180391746019c010407180c605bc4f1403980c600e4010c02115a500e6040806323ee01c403f4021802218dc095815f02b2218401c802108ba01ca03fc07d02d629a2038c30302521b443c4906d1fbe1d94238902e80c701c4031807f02b2059c4ba407f84f22832031c07100c6010403e407180e20204185807f02de20ec002874080ff020403882ad012101c6040809f053e0aac045807f00e2059c4de89ad13120b5c3b4407f8102022c04f829f00fe28f204fc0810116024630a807c811705bc08340638102057c031406188e64e0201cc07d08ce4de4030402d805a00e2044c2ad21cd0206008808100fa022c28e8bc51f621ebc2dd8089030e0564529408b80220204044815902b6045a044c0111396004455d8011010201f40b38a53097e2f2c0448bc10a161b3c97d91451f822e342f685f512110226008816714a6020403e80670ff62e32040c16f0022272a038c07d1cce056409880e300e24d3c5b940718022) (ReplayFast.packedGroup 5 0x17600c803b007a017444488f080bb006c30180a3009600fc01d806d0002028c0618465007600f42e7859900e2017203ac03b00aa087c04640738076019c035c03f00d3025402a406782fe00ec01e834500aa086c069804d011900f62c38583000d00ee088801b0b0e00ec0444001807a000432586430169019632280a280bb32fc64a864319890126042808c802f005c069404783de001201ec001013a190405b402f83ce0012010c4a1095e0082016c40b011d001e31d866d014500160118073000a3ec43d785bb030e00b2002c05d00d200b40118073097e00f401780cf01222acc0028af5219a26743d68065177204d4925823b0166001c046401389d2019a002c03d008e2d6c35088ed005e00b428f806b00ca029c00280490142004c09784f7010501ae01680cf007a2acc034802300ea01ca02ec069005a008c039803d019e01740358ab300eb14344ce406b80d2008c039805d056a00b2034c02f055e00b201ec02f034a131c28e802d021601ac001807b00364c5c0348015112a067c01e802880d300bc263806b0a3a06fc03486af20e901ae263851d2036006402a801b0bbe4c5c030c889012500be035806100da01dc00c80d300d6008c039802d00ea130428390cd0f721ddc28e851f00fa1cac017841880fb01ac011807300ea00b403e893101210186035802300e6011c01681d500c101d603a802300e501d6023802d00ea0186030807e810302ec072406b819e2a1445288a3010200b43278b0680b713b40564047805a011c02d80cf00d5024e06580a080b700b40118073017e3eec02d4083825a030401387eb015d0186675802f00c101d604f82b9032a02140ed402d813200b40678a08805b29443678075061600b403980bf14721f3481d8a4b0c2a1a0c15580b1143d00b60418075005a2942041c02300e614bc020c63701ad00be0678099004601cc0178a0900822ae2017c023013201cc017830b01062942017c52f017e00bc54e8b5b0f5228e2017c0930572033411d80a3001a1aec01780930572033411d80a3046a003435d86bd01aa026c04e81bd012d026e04d801b003a202a04dc41b05e6026c20f8429018a0294558409ba41a2eb2049c6a105fe026c0ca835b0126016204dc32705fe03e4066823b0146038c04d81bd0151038e330801a819b2c0c50f87a91509020e26393810f5e40c4838868301061b72003c007014502be05784b2809313ac02440bf819e026403980cd017e2822066c073272a0a7c30a8a50818b0314066802080e701cc04c8a4d019e038c55a40e581560082071c8f311ee193c5de4047804602fc07189eb0a3a0c1c023868681c7)) (q (ReplayFast.packedGroup 4 0x46067801080671b2c8ff8032806b038c0514031806e028a006c00d014500461628010800b00141a180a28057199405140298cae028a013c62f01450076171800480270b14031400b8016036c06e80d6801704bc00e800b004e006c30285d9003201540098223011a03ec01f804f00de012c41280c6804f006c28f85d900b6218a00ec01d00a604ba012c03501160e3406f401d800204ba00bc40b00a2023200ac0a70101002e06e812f010e006a000c03b0002009c005803f00d61eda005c03b004e000401e8039002a14a43b1800b0d6601c400e907106e9005601d8027007a01ec03380150032007a00ac03b00f600ac00b803d0072102c00a4017807a00644444015802a000401d802b007a00e40d28017096602ac04c808e802b009c0008067035200ac01d803d0072069403d84af0962012c2d4801500520a1c02a80250465005608d8014805700ec013800100d21eda00bc4b3017a491c015804526b9000601d80270002002e3388064800301ec01d803d00e6005c44e8027000e007c11980010c06002c05384c70191002e03d88890026014402b803f0015000600080a2804f008c00d80d70cc2003200bc01700f601d402a8181007600f401f8345018e02e4030401780ea00fc28e8031007600f403d8019002e009c02e802b00dd) (q (ReplayFast.packedGroup 3 0x15640cf802718e616a400f8005095202ac0cd8099005a003c2988042800f006c00080d501a2001c0068029001608cc13d804280170004006827d0085001e00680350016001c02a85df00b216140c18042801700a400d4001801a0154005800100221aec35e86ad023a006406a80d1003600a42db81f50bbe15a409380e10b0e005c01280790092008401980150466011c00e805e8003004408e80d501a2015400d802f0052000400a81cf00250056009804d23fe156400a808f001e095c021401180aa034401c801b005200bc0088013043203da009c233019e004a01cc01b001601542ef860f0b0a016201bc0290001) (ReplayFast.packedGroup 1 0x230082003401a8001000e02340068003006200dc0024007801a00ac00d400580020364004400181a2006400086a1001a00d4003854d0aae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29103 : (runProg 6 (evenMask 217) (s29103,get4 s29103 0) p29103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h78 h80 h82 h87 h88 h90 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R Z4900 u8 8) u127 127),Z1105,Z1105⟩,⟨Z2018,(R Z5813 u127 127),Z2018,Z2018⟩,⟨Z2773,(R Z7281 u74 74),Z2773,Z2773⟩⟩,⟨⟨Z184,Z4192,Z184,Z184⟩,⟨Z1390,(R Z5053 u127 127),Z1390,Z1390⟩,⟨(R u43 Z2210 43),Z6384,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2942,(R Z7472 u82 82),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),(R Z4550 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z5366,Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z6843,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3322,(R (R Z7666 u64 64) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4783 u8 8) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5693,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,(R Z7791 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3987 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1189 87),Z4942,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2052,(R Z5984 u88 88),Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R Z7413 u82 82),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4252 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1415 26),Z5249,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2230 107),Z6540,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7511 u64 64) u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4618 u127 127),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u87 Z1615 87),Z5408,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6905 u70 70) u74 74) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3437,Z7691,Z3437,Z3437⟩⟩,⟨⟨(R u87 Z981 87),(R Z4807 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1869,Z5721,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z7172 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3719,(R Z7842 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R Z4019 u8 8),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨(R (R Z1225 u8 8) u23 23),Z4997,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2084,(R Z6094 u70 70),Z2084,Z2084⟩,⟨Z2847,(R (R Z7430 u82 82) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z333,Z4336,Z333,Z333⟩,⟨(R u124 Z1459 124),Z5271,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2251 43),(R Z6688 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3099 124),(R (R Z7569 u30 30) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z738,(R Z4690 u127 127),Z738,Z738⟩,⟨(R u80 Z1670 80),Z5473,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2490 49),(R (R Z6942 u70 70) u82 82),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,(R Z7739 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z1004,(R Z4852 u8 8),Z1004,Z1004⟩,⟨(R u45 Z1892 45),Z5753,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2663 124),(R (R Z7215 u74 74) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3773⟩⟩,⟨⟨⟨Z150,Z4060,Z150,Z150⟩,⟨(R u26 Z1316 26),Z5021,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6308 u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2877,(R Z7448 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z449 65),Z4516,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,Z5294,Z1501,Z1501⟩,⟨(R u45 Z2309 45),(R Z6788 u82 82),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z7642 u64 64) u88 88),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z808 80),(R Z4744 u8 8),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1768,(R Z5662 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R Z7768 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z1063 u23 23),(R Z4872 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1975,Z5775,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R Z7247 u64 64) u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3895 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R Z2782 u126 126),(R (R Z7289 u64 64) u74 74),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z188,Z4212,Z188,Z188⟩,⟨Z1394,Z5199,Z1394,Z1394⟩,⟨(R u43 Z2216 43),(R Z6446 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7477 u82 82),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z559,Z4564,Z559,Z559⟩,⟨Z1579,Z5374,Z1579,Z1579⟩,⟨(R u45 Z2330 45),(R Z6851 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R Z7676 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z936,(R Z4790 u8 8),Z936,Z936⟩,⟨Z1837,(R Z5701 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3660,Z7806,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z35,(R Z3992 u8 8),Z35,Z35⟩,⟨(R u87 Z1194 87),Z4946,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2060,Z6010,Z2060,Z2060⟩,⟨Z2816,(R Z7417 u82 82),Z2816,Z2816⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4276,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1421,(R Z5257 u127 127),Z1421,Z1421⟩,⟨(R u107 Z2235 107),Z6560,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3082 124),(R Z7531 u30 30),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4627,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5448,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6913 u70 70) u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3463,(R Z7697 u30 30),Z3463,Z3463⟩⟩,⟨⟨Z991,(R Z4838 u8 8),Z991,Z991⟩,⟨Z1877,Z5727,Z1877,Z1877⟩,⟨Z2626,(R (R Z7191 u74 74) u82 82),Z2626,Z2626⟩,⟨Z3739,(R Z7850 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4024 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,Z5004,Z1292,Z1292⟩,⟨Z2088,(R (R Z6176 u74 74) u82 82),Z2088,Z2088⟩,⟨Z2856,(R (R Z7435 u30 30) u82 82),Z2856,Z2856⟩⟩,⟨⟨Z341,Z4474,Z341,Z341⟩,⟨(R Z1487 u30 30),Z5277,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2272 107),(R Z6712 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3103 124),(R (R Z7577 u64 64) u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4696,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5483,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2500 49),(R Z6960 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3521,Z7744,Z3521,Z3521⟩⟩,⟨⟨Z1008,(R (R Z4858 u8 8) u127 127),Z1008,Z1008⟩,⟨(R u109 Z1925 109),Z5757,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2672 124),(R (R Z7227 u74 74) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3795⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4080,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1323 26),(R Z5028 u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6316 u30 30) u82 82),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,(R (R Z7452 u64 64) u82 82),Z2887,Z2887⟩⟩,⟨⟨(R u26 Z475 26),Z4527,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1510,(R Z5302 u127 127),Z1510,Z1510⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3229,(R Z7648 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4750 u8 8) u127 127),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,(R Z7773 u30 30),Z3595,Z3595⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4878 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1990,(R Z5785 u127 127),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z7253 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),Z4930,(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z2043,(R Z5831 u127 127),Z2043,Z2043⟩,⟨(R Z2786 u126 126),(R Z7400 u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z192,Z4224,Z192,Z192⟩,⟨Z1407,(R Z5207 u127 127),Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R (R Z6460 u30 30) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R Z7484 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4572,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,(R Z5381 u127 127),Z1588,Z1588⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6869,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3375,(R (R Z7681 u64 64) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z960,(R Z4794 u8 8),Z960,Z960⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z7069 u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3677,(R Z7822 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4007 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4960,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2076,(R (R Z6042 u70 70) u82 82),Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R (R Z7422 u64 64) u82 82),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4296,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1430,Z5261,Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R (R Z6597 u30 30) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3090 124),(R Z7556 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4652,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5463 u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R (R (R Z6934 u70 70) u82 82) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3488,Z7718,Z3488,Z3488⟩⟩,⟨⟨Z995,(R Z4842 u8 8),Z995,Z995⟩,⟨Z1882,Z5734,Z1882,Z1882⟩,⟨Z2647,(R (R Z7195 u74 74) u82 82),Z2647,Z2647⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1302 u90 90),(R Z5011 u127 127),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2092,(R Z6228 u74 74),Z2092,Z2092⟩,⟨(R Z2864 u64 64),(R Z7439 u82 82),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4488,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1492,Z5281,Z1492,Z1492⟩,⟨(R u107 Z2277 107),(R Z6754 u74 74),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7601 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4734 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5498 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6967 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z7755,Z3545,Z3545⟩⟩,⟨⟨Z1024,(R Z4862 u8 8),Z1024,Z1024⟩,⟨Z1943,Z5763,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7236 u74 74) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩,⟨⟨⟨Z175,Z4092,Z175,Z175⟩,⟨Z1367,(R Z5035 u127 127),Z1367,Z1367⟩,⟨Z2176,(R Z6332 u82 82),Z2176,Z2176⟩,⟨(R Z2891 u88 88),(R (R Z7456 u30 30) u82 82),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u43 Z525 43),Z4532,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1516,Z5317,Z1516,Z1516⟩,⟨(R u109 Z2317 109),(R Z6819 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),(R (R Z7653 u30 30) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4773 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1780,Z5672,Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R (R Z7001 u30 30) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,(R Z7777 u30 30),Z3616,Z3616⟩⟩,⟨⟨(R u87 Z1083 87),(R Z4884 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1994 u70 70),Z5796,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u62 Z2749 62),(R (R Z7257 u30 30) u74 74),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3981 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1185 87),(R Z4936 u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R Z5859 u127 127),Z2048,Z2048⟩,⟨Z2793,(R Z7409 u82 82),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z206 1),Z4234,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1411,Z5218,Z1411,Z1411⟩,⟨(R u107 Z2226 107),Z6510,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3019 43),(R (R Z7488 u64 64) u82 82),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u80 Z597 80),Z4592,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u87 Z1603 87),(R Z5389 u127 127),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6880 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3390,(R (R Z7686 u64 64) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u87 Z969 87),(R Z4802 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1862,(R Z5716 u127 127),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R (R Z7081 u64 64) u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,(R Z7836 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1216,Z4991,Z1216,Z1216⟩,⟨Z2080,(R (R Z6056 u70 70) u88 88),Z2080,Z2080⟩,⟨Z2841,(R (R Z7426 u82 82) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4329,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u124 Z1448 124),(R Z5267 u127 127),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2244 43),(R Z6628 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3095 124),(R Z7565 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4674,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u80 Z1661 80),Z5467,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6938 u70 70) u82 82),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3496,Z7728,Z3496,Z3496⟩⟩,⟨⟨Z1000,(R (R Z4848 u8 8) u127 127),Z1000,Z1000⟩,⟨Z1887,(R Z5742 u127 127),Z1887,Z1887⟩,⟨(R Z2653 u60 60),(R (R Z7199 u74 74) u82 82),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4047 u8 8) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1309 26),Z5015,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2097,(R Z6300 u82 82),Z2097,Z2097⟩,⟨Z2869,(R (R Z7444 u30 30) u82 82),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z388 80),Z4495,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1497,Z5287,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R Z6783 u82 82),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7633 u88 88),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4740 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1745,Z5653,Z1745,Z1745⟩,⟨(R u113 Z2512 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3551,Z7761,Z3551,Z3551⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),(R Z4868 u8 8),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7240 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩,⟨⟨⟨Z180,Z4104,Z180,Z180⟩,⟨Z1386,Z5043,Z1386,Z1386⟩,⟨(R Z2203 u74 74),(R Z6344 u82 82),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u113 Z2928 113),(R Z7462 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4536,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u78 Z1553 78),Z5353,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2322 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3309 124),(R (R Z7657 u30 30) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4777 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),Z5681,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R (R Z7005 u30 30) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R Z7784 u30 30),Z3620,Z3620⟩⟩,⟨⟨Z1098,(R Z4890 u8 8),Z1098,Z1098⟩,⟨Z2009,Z5802,Z2009,Z2009⟩,⟨Z2763,(R Z7266 u74 74),Z2763,Z2763⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,Z4921,Z1107,Z1107⟩,⟨Z2020,Z5817,Z2020,Z2020⟩,⟨Z2776,(R (R Z7282 u64 64) u74 74),Z2776,Z2776⟩⟩,⟨⟨Z185,Z4196,Z185,Z185⟩,⟨Z1391,Z5193,Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R Z6404 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R (R Z7473 u64 64) u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R Z4552 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5367,Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R Z6847 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R Z7673 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4784 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z5694,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3653,(R (R Z7793 u30 30) u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1190 87),Z4943,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z5992,Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R (R Z7414 u30 30) u82 82),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),Z4269,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1416 26),Z5252,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2232 107),Z6548,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7517,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,(R Z4620 u127 127),Z618,Z618⟩,⟨(R Z1621 u127 127),(R Z5411 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6907 u70 70) u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3439,Z7693,Z3439,Z3439⟩⟩,⟨⟨Z986,(R Z4808 u8 8),Z986,Z986⟩,⟨Z1870,(R Z5724 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R (R Z7188 u74 74) u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3722,Z7843,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4020 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1226 u8 8) u23 23),Z4998,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2085,(R Z6096 u70 70),Z2085,Z2085⟩,⟨Z2850,(R (R Z7432 u82 82) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z334 87),Z4340,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1460 u90 90),Z5272,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2269 107),(R Z6700 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3100 124),(R Z7570 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4692 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1673 u88 88),Z5474,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6944 u70 70) u82 82),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3510,(R (R Z7740 u30 30) u64 64),Z3510,Z3510⟩⟩,⟨⟨Z1005,(R Z4853 u8 8),Z1005,Z1005⟩,⟨(R u45 Z1904 45),Z5754,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2665 124),(R Z7217 u74 74),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3774⟩⟩,⟨⟨⟨Z156,Z4064,Z156,Z156⟩,⟨(R u26 Z1317 26),Z5022,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6310 u82 82),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2878,(R Z7449 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R Z455 u74 74),Z4520,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1503,(R Z5297 u127 127),Z1503,Z1503⟩,⟨(R u45 Z2310 45),(R (R Z6792 u64 64) u82 82),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R Z7643 u30 30) u88 88),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4745 u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3578,(R Z7769 u30 30),Z3578,Z3578⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z4875 u8 8) u127 127),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1981,(R Z5778 u127 127),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R (R Z7248 u30 30) u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1120 u30 30),Z4927,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2032,Z5824,Z2032,Z2032⟩,⟨Z2783,(R (R Z7291 u64 64) u74 74),Z2783,Z2783⟩⟩,⟨⟨Z189,Z4214,Z189,Z189⟩,⟨Z1395,Z5200,Z1395,Z1395⟩,⟨(R u43 Z2217 43),(R Z6448 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2975 124),(R (R Z7478 u64 64) u82 82),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z565,Z4566,Z565,Z565⟩,⟨Z1582,Z5375,Z1582,Z1582⟩,⟨(R u45 Z2331 45),(R (R Z6855 u30 30) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R (R Z7677 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z957 u23 23),(R Z4791 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1841,(R Z5704 u127 127),Z1841,Z1841⟩,⟨Z2575,(R (R Z7038 u74 74) u82 82),Z2575,Z2575⟩,⟨Z3671,(R Z7811 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4001 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4947,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2061,Z6012,Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R Z7418 u82 82),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z270 u8 8),Z4280,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1424 26),Z5258,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2236 107),Z6562,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3083 124),(R (R Z7538 u30 30) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4632,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5449,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6915 u70 70) u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3464,(R Z7703 u30 30),Z3464,Z3464⟩⟩,⟨⟨Z992,(R Z4839 u8 8),Z992,Z992⟩,⟨Z1878,Z5728,Z1878,Z1878⟩,⟨Z2628,(R (R Z7192 u74 74) u82 82),Z2628,Z2628⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4025 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1293,Z5006,Z1293,Z1293⟩,⟨Z2089,(R Z6182 u74 74),Z2089,Z2089⟩,⟨Z2859,(R Z7436 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z342 87),Z4476,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1488 u30 30),Z5278,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2273 107),(R Z6725 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3104 124),Z7584,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z750,(R Z4706 u127 127),Z750,Z750⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5484,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6961 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3524,Z7746,Z3524,Z3524⟩⟩,⟨⟨Z1009,(R Z4859 u8 8),Z1009,Z1009⟩,⟨(R u109 Z1930 109),(R Z5760 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R (R Z7228 u74 74) u88 88),Z2673,Z2673⟩,Z3799⟩⟩,⟨⟨⟨Z172,Z4082,Z172,Z172⟩,⟨(R u26 Z1327 26),Z5030,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6326 u82 82),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u88 88),(R (R Z7453 u30 30) u82 82),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z512,Z4529,Z512,Z512⟩,⟨Z1513,Z5303,Z1513,Z1513⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R Z7650 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4768 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1775,Z5667,Z1775,Z1775⟩,⟨Z2522,(R Z6993 u70 70),Z2522,Z2522⟩,⟨Z3613,(R Z7774 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4879 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1991 u70 70),Z5789,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,(R Z7254 u74 74),Z2731,Z2731⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3970 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4931,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2044,(R Z5834 u127 127),Z2044,Z2044⟩,⟨Z2787,(R Z7401 u82 82),Z2787,Z2787⟩⟩,⟨⟨Z193,Z4228,Z193,Z193⟩,⟨Z1408,Z5212,Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R Z6476 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),(R (R Z7485 u64 64) u82 82),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4576,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1591,Z5382,Z1591,Z1591⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6871,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3378,(R Z7682 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z962 u23 23),(R Z4795 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1856,Z5711,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z7071 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,(R Z7829 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4008 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4961,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2077,(R (R Z6044 u70 70) u82 82),Z2077,Z2077⟩,⟨(R u87 Z2832 87),(R (R Z7423 u82 82) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z300,Z4300,Z300,Z300⟩,⟨Z1444,Z5262,Z1444,Z1444⟩,⟨(R u107 Z2241 107),(R (R Z6598 u30 30) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3091 124),Z7559,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4656,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5464,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6935 u70 70) u82 82),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3489,Z7721,Z3489,Z3489⟩⟩,⟨⟨Z996,(R Z4843 u8 8),Z996,Z996⟩,⟨Z1884,(R Z5737 u127 127),Z1884,Z1884⟩,⟨(R Z2649 u60 60),(R (R Z7196 u74 74) u82 82),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4033 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1304 u90 90),Z5012,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2094,(R (R Z6232 u64 64) u74 74),Z2094,Z2094⟩,⟨(R Z2866 u64 64),(R Z7440 u82 82),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z348,Z4492,Z348,Z348⟩,⟨Z1493,(R Z5284 u127 127),Z1493,Z1493⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6758 u74 74),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u45 Z3121 45),(R (R Z7604 u30 30) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4735 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1731,Z5499,Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z6969 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z7757,Z3546,Z3546⟩⟩,⟨⟨Z1025,(R Z4863 u8 8),Z1025,Z1025⟩,⟨Z1955,Z5764,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R (R (R Z7237 u64 64) u74 74) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩⟩,⟨⟨⟨Z177,Z4096,Z177,Z177⟩,⟨Z1381,Z5036,Z1381,Z1381⟩,⟨Z2177,(R Z6334 u82 82),Z2177,Z2177⟩,⟨(R Z2892 u88 88),(R (R Z7457 u30 30) u82 82),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u43 Z530 43),Z4533,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1518,Z5321,Z1518,Z1518⟩,⟨(R u109 Z2319 109),(R (R Z6820 u30 30) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R (R Z7654 u30 30) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z820 80),(R Z4774 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1781,Z5674,Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R (R Z7002 u30 30) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3617,(R (R Z7781 u30 30) u64 64),Z3617,Z3617⟩⟩,⟨⟨Z1093,(R Z4885 u8 8),Z1093,Z1093⟩,⟨(R Z1995 u70 70),Z5797,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2750,(R (R Z7260 u30 30) u74 74),Z2750,Z2750⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3982 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1186 87),Z4937,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,(R Z5865 u127 127),Z2049,Z2049⟩,⟨Z2795,(R (R Z7410 u64 64) u82 82),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z213 1),Z4236,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1412,(R Z5221 u127 127),Z1412,Z1412⟩,⟨(R u107 Z2227 107),Z6526,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3021 u60 60),(R Z7502 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z599,Z4596,Z599,Z599⟩,⟨(R u87 Z1609 87),Z5391,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),(R Z6882 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,(R (R Z7687 u64 64) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z971,(R Z4803 u8 8),Z971,Z971⟩,⟨Z1864,Z5717,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7127 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3712,Z7837,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4013 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1219,Z4992,Z1219,Z1219⟩,⟨Z2081,(R Z6064 u70 70),Z2081,Z2081⟩,⟨Z2843,(R (R Z7427 u82 82) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4330,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u124 Z1449 124),Z5268,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2246 43),Z6666,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3096 124),(R Z7566 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4675,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u80 Z1663 80),Z5468,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u80 Z2480 80),(R (R Z6939 u70 70) u82 82),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3498,(R Z7732 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1001,(R Z4849 u8 8),Z1001,Z1001⟩,⟨Z1888,Z5743,Z1888,Z1888⟩,⟨(R Z2654 u60 60),(R (R Z7200 u74 74) u82 82),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3767⟩⟩,⟨⟨⟨Z139,(R (R Z4048 u8 8) u127 127),Z139,Z139⟩,⟨(R u26 Z1310 26),Z5016,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2099,(R (R Z6302 u82 82) u88 88),Z2099,Z2099⟩,⟨Z2871,(R Z7445 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z397 80),Z4496,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1498,(R Z5291 u127 127),Z1498,Z1498⟩,⟨(R u45 Z2306 45),(R (R Z6784 u30 30) u82 82),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7637 u88 88),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4741 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1748,Z5657,Z1748,Z1748⟩,⟨(R u113 Z2513 113),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3569,Z7764,Z3569,Z3569⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4869 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1964,Z5770,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z7242 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3825⟩⟩,⟨⟨⟨Z181,Z4108,Z181,Z181⟩,⟨Z1387,(R Z5046 u127 127),Z1387,Z1387⟩,⟨(R Z2204 u74 74),(R (R Z6346 u64 64) u82 82),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u113 Z2930 113),(R Z7463 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4537,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1559 78),Z5358,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7659 u30 30) u64 64) u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4778 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5682,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3633,(R (R Z7786 u30 30) u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1099,(R (R Z4893 u8 8) u127 127),Z1099,Z1099⟩,⟨Z2012,Z5803,Z2012,Z2012⟩,⟨Z2764,(R (R Z7271 u64 64) u74 74),Z2764,Z2764⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,Z4922,Z1108,Z1108⟩,⟨Z2021,Z5819,Z2021,Z2021⟩,⟨Z2779,(R (R Z7286 u64 64) u74 74),Z2779,Z2779⟩⟩,⟨⟨Z186,Z4206,Z186,Z186⟩,⟨Z1392,Z5197,Z1392,Z1392⟩,⟨(R u43 Z2213 43),Z6410,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7474 u82 82),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4556,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z5368,Z1576,Z1576⟩,⟨(R u109 Z2328 109),(R Z6849 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R Z7674 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z894 26),(R Z4788 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1830 107),(R Z5697 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R Z7032 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3654,(R (R Z7795 u30 30) u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3989 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1192 87),Z4944,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2055,Z6006,Z2055,Z2055⟩,⟨(R Z2811 u23 23),(R Z7415 u82 82),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z244 u70 70),Z4271,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1418,Z5253,Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z6552,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z7526,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4624,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R Z5414 u127 127),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6910 u70 70) u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3460,Z7695,Z3460,Z3460⟩⟩,⟨⟨Z989,(R Z4809 u8 8),Z989,Z989⟩,⟨Z1875,Z5725,Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R (R Z7189 u74 74) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,(R Z7845 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4021 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5001 u127 127),Z1254,Z1254⟩,⟨Z2086,(R (R Z6100 u64 64) u70 70),Z2086,Z2086⟩,⟨Z2852,(R (R (R Z7433 u64 64) u82 82) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z336 87),Z4356,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1466,Z5273,Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6708 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3101 124),(R Z7574 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4693,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1678,Z5476,Z1678,Z1678⟩,⟨(R u49 Z2495 49),(R (R (R Z6945 u64 64) u70 70) u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3517,Z7742,Z3517,Z3517⟩⟩,⟨⟨Z1006,(R Z4854 u8 8),Z1006,Z1006⟩,⟨(R u109 Z1918 109),Z5755,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2669 124),(R Z7223 u74 74),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3793⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,⟨(R u26 Z1321 26),Z5023,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6312 u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,(R Z7450 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z463,Z4524,Z463,Z463⟩,⟨Z1507,Z5298,Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R Z6794 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7646 u88 88),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z812 80),(R Z4746 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1770,Z5664,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6986 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7770 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4876 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1983,Z5779,Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z7249 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3910,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,Z4928,Z1130,Z1130⟩,⟨Z2038,(R Z5827 u127 127),Z2038,Z2038⟩,⟨(R Z2784 u126 126),(R (R Z7292 u64 64) u74 74),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z190,Z4216,Z190,Z190⟩,⟨Z1398,Z5202,Z1398,Z1398⟩,⟨(R u43 Z2218 43),(R Z6456 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2986 124),(R Z7481 u82 82),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z580,Z4568,Z580,Z580⟩,⟨Z1584,Z5376,Z1584,Z1584⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6858,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3372,(R Z7678 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z958 u23 23),(R Z4792 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1849,Z5708,Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z7051 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3672,(R Z7814 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4003 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4951 u127 127),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2063,(R Z6028 u64 64),Z2063,Z2063⟩,⟨Z2819,(R Z7419 u82 82),Z2819,Z2819⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4284,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1425 26),Z5259,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2238 107),(R Z6568 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3085 124),(R Z7545 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4636,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5450,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6916 u64 64) u70 70) u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,(R (R Z7704 u30 30) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z993,(R Z4840 u8 8),Z993,Z993⟩,⟨Z1879,(R Z5731 u127 127),Z1879,Z1879⟩,⟨Z2634,(R (R (R Z7193 u30 30) u74 74) u82 82),Z2634,Z2634⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4027 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1296,Z5007,Z1296,Z1296⟩,⟨Z2090,(R Z6192 u74 74),Z2090,Z2090⟩,⟨(R Z2861 u64 64),(R Z7437 u82 82),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z343 87),Z4480,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1489 u30 30),Z5279,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6730 u64 64) u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3105,(R Z7587 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z752 80),(R Z4708 u127 127),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5489,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6962 u30 30) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R Z7747 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z1013,(R Z4860 u8 8),Z1013,Z1013⟩,⟨(R u109 Z1931 109),Z5761,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2674 124),(R (R Z7232 u74 74) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3800⟩⟩,⟨⟨⟨Z173,Z4084,Z173,Z173⟩,⟨(R (R u26 Z1330 26) u30 30),Z5031,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2155,(R Z6328 u82 82),Z2155,Z2155⟩,⟨(R Z2889 u88 88),(R (R Z7454 u30 30) u82 82),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z519 43),Z4530,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1514,(R Z5306 u127 127),Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z7651 u64 64) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4769 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1778,Z5668,Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R Z6997 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,(R (R Z7775 u30 30) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1077,(R (R Z4882 u8 8) u127 127),Z1077,Z1077⟩,⟨(R Z1992 u70 70),Z5792,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,(R Z7255 u74 74),Z2734,Z2734⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3975 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1146 u70 70) u82 82),Z4932,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z2046,(R Z5846 u127 127),Z2046,Z2046⟩,⟨Z2789,(R Z7405 u82 82),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),Z4230,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z5216,Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R (R Z6492 u64 64) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),(R Z7486 u82 82),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4586 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1599,Z5384,Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z6872,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3380,(R Z7683 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4798 u8 8) u127 127),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R Z7076 u82 82),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3684,Z7833,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4010 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,Z4962,Z1212,Z1212⟩,⟨Z2078,(R Z6052 u70 70),Z2078,Z2078⟩,⟨(R Z2834 u127 127),(R (R Z7424 u82 82) u88 88),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z315,(R Z4310 u127 127),Z315,Z315⟩,⟨(R u124 Z1446 124),Z5263,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,(R (R Z6599 u30 30) u64 64),Z2242,Z2242⟩,⟨(R u124 Z3093 124),(R Z7560 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4672 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1655,Z5465,Z1655,Z1655⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6936 u70 70) u82 82),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3491,(R Z7722 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z998,(R Z4844 u8 8),Z998,Z998⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨(R Z2650 u60 60),(R (R Z7197 u74 74) u82 82),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4035 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1305 u90 90),Z5013,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2095,(R Z6296 u82 82),Z2095,Z2095⟩,⟨Z2867,(R Z7442 u82 82),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z384 80),Z4493,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1494,Z5285,Z1494,Z1494⟩,⟨(R u45 Z2299 45),(R Z6779 u82 82),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),Z7618,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4736 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1742,(R Z5502 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,(R Z7758 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R Z4864 u8 8),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1956,(R Z5767 u127 127),Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7238 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3818⟩⟩,⟨⟨⟨Z178,Z4100,Z178,Z178⟩,⟨Z1382,(R Z5041 u127 127),Z1382,Z1382⟩,⟨Z2178,(R Z6336 u82 82),Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R (R Z7459 u30 30) u82 82),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4534,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1547,Z5322,Z1547,Z1547⟩,⟨(R u109 Z2320 109),(R Z6823 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3307 124),(R (R Z7655 u30 30) u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u80 Z828 80),(R Z4775 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R (R Z7003 u30 30) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R Z7782 u30 30),Z3618,Z3618⟩⟩,⟨⟨Z1095,(R (R Z4888 u8 8) u127 127),Z1095,Z1095⟩,⟨Z1996,Z5798,Z1996,Z1996⟩,⟨(R u62 Z2754 62),(R (R Z7263 u30 30) u74 74),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3983 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1187 87),Z4940,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R Z5970 u82 82),Z2050,Z2050⟩,⟨Z2801,(R (R Z7411 u82 82) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,Z5247,Z1413,Z1413⟩,⟨(R u107 Z2228 107),(R Z6530 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7506 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u80 Z608 80),Z4600,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1610,Z5397,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z6902 u70 70) u74 74) u82 82),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3433,(R Z7688 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R u87 Z979 87),(R Z4804 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1866,Z5718,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3713,(R Z7839 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4015 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1222 u8 8) u23 23),Z4993,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2082,(R (R Z6066 u30 30) u70 70),Z2082,Z2082⟩,⟨Z2844,(R (R Z7428 u82 82) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z329 87),Z4331,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u124 Z1457 124),Z5269,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2247 43),Z6668,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3097 124),(R Z7567 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u74 74) 78),Z4676,(R u78 (R (R Z722 u70 70) u74 74) 78),(R u78 (R (R Z722 u70 70) u74 74) 78)⟩,⟨Z1664,Z5469,Z1664,Z1664⟩,⟨(R u80 Z2481 80),(R (R Z6940 u70 70) u82 82),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3500,(R Z7733 u30 30),Z3500,Z3500⟩⟩,⟨⟨Z1002,(R Z4850 u8 8),Z1002,Z1002⟩,⟨Z1889,(R Z5746 u127 127),Z1889,Z1889⟩,⟨(R u124 Z2659 124),(R (R (R Z7201 u64 64) u74 74) u82 82),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3769⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,⟨(R u26 Z1311 26),Z5017,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2100,(R (R Z6304 u82 82) u88 88),Z2100,Z2100⟩,⟨Z2872,(R Z7446 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4510 u127 127),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1499,Z5292,Z1499,Z1499⟩,⟨(R u45 Z2307 45),(R Z6785 u82 82),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7639 u88 88),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4742 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R (R Z6974 u70 70) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R Z7765 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1041 u82 82) u88 88),(R Z4870 u8 8),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1970,(R Z5773 u127 127),Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z7244 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩⟩,⟨⟨⟨Z182,(R Z4118 u127 127),Z182,Z182⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨(R Z2205 u74 74),(R (R Z6348 u64 64) u82 82),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u113 Z2934 113),(R Z7464 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4539,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5362 u127 127),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2324 109),(R Z6839 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R Z7661 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4779 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z5683,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z7012 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,(R Z7788 u30 30),Z3635,Z3635⟩⟩,⟨⟨Z1101,(R Z4894 u8 8),Z1101,Z1101⟩,⟨Z2015,(R Z5806 u127 127),Z2015,Z2015⟩,⟨Z2770,(R Z7278 u74 74),Z2770,Z2770⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1111,Z4925,Z1111,Z1111⟩,⟨Z2022,(R Z5822 u127 127),Z2022,Z2022⟩,⟨(R Z2781 u126 126),(R Z7288 u74 74),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z187,Z4208,Z187,Z187⟩,⟨Z1393,Z5198,Z1393,Z1393⟩,⟨(R u43 Z2214 43),Z6442,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7475 u82 82),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4560,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,(R Z5372 u127 127),Z1578,Z1578⟩,⟨Z2329,(R Z6850 u30 30),Z2329,Z2329⟩,⟨Z3339,(R Z7675 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z906,(R Z4789 u8 8),Z906,Z906⟩,⟨Z1833,Z5698,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3658,(R (R Z7796 u30 30) u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3991 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1193 87),Z4945,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2057,Z6008,Z2057,Z2057⟩,⟨(R Z2812 u23 23),(R Z7416 u82 82),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4272,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1419,Z5254,Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z6556,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3079 124),(R Z7530 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4625,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1630,Z5444,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6911 u70 70) u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3462,(R Z7696 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z990,(R (R Z4812 u8 8) u127 127),Z990,Z990⟩,⟨Z1876,Z5726,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R (R Z7190 u74 74) u82 82) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,(R Z7847 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4023 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1255 26),Z5002,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2087,(R (R Z6174 u74 74) u82 82),Z2087,Z2087⟩,⟨Z2853,(R Z7434 u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z340 87),Z4472,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1477,(R Z5276 u127 127),Z1477,Z1477⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6710 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3102 124),(R Z7576 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4695,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5481,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6959 u70 70) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3519,Z7743,Z3519,Z3519⟩⟩,⟨⟨Z1007,(R Z4855 u8 8),Z1007,Z1007⟩,⟨(R u109 Z1924 109),Z5756,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2671 124),(R (R Z7226 u64 64) u74 74),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4076,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u26 Z1322 26),Z5024,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6314 u30 30) u82 82),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,(R Z7451 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u26 Z473 26),Z4525,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1509,Z5299,Z1509,Z1509⟩,⟨(R u45 Z2312 45),Z6796,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3224,(R Z7647 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4747 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1772,Z5665,Z1772,Z1772⟩,⟨(R u113 Z2520 113),(R Z6988 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3591,(R Z7771 u30 30),Z3591,Z3591⟩⟩,⟨⟨(R u87 Z1070 87),(R Z4877 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1986,(R Z5782 u127 127),Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7251 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3926,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),Z4929,(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z2041,Z5828,Z2041,Z2041⟩,⟨(R Z2785 u126 126),(R (R Z7399 u82 82) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z191,Z4220,Z191,Z191⟩,⟨Z1399,Z5203,Z1399,Z1399⟩,⟨(R u43 Z2221 43),(R (R Z6458 u30 30) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7482 u64 64) u82 82),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4570,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1585,Z5377,Z1585,Z1585⟩,⟨(R u45 Z2334 45),(R Z6862 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,(R Z7679 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z959 u23 23),(R Z4793 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z5709,Z1850,Z1850⟩,⟨(R u49 Z2578 49),(R (R Z7052 u64 64) u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3675,(R Z7817 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4004 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4956,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2066,(R (R Z6036 u70 70) u74 74),Z2066,Z2066⟩,⟨(R u87 Z2820 87),(R Z7421 u82 82),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z272 u14 14),Z4294,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1427 26),Z5260,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2239 107),(R Z6570 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3089 124),Z7552,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4648 u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5453 u127 127),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R (R Z6933 u70 70) u82 82),Z2435,Z2435⟩,⟨Z3467,(R Z7711 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z994,(R Z4841 u8 8),Z994,Z994⟩,⟨Z1880,Z5733,Z1880,Z1880⟩,⟨Z2640,(R (R Z7194 u74 74) u82 82),Z2640,Z2640⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u90 90),Z5008,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2091,(R Z6212 u74 74),Z2091,Z2091⟩,⟨(R Z2862 u64 64),(R Z7438 u82 82),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4484,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1490 u30 30),Z5280,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6742,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7593,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4720 u127 127),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5494,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6963 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7754,Z3531,Z3531⟩⟩,⟨⟨Z1023,(R Z4861 u8 8),Z1023,Z1023⟩,⟨Z1939,Z5762,Z1939,Z1939⟩,⟨Z2677,(R (R Z7234 u74 74) u88 88),Z2677,Z2677⟩,Z3813⟩⟩,⟨⟨⟨Z174,Z4088,Z174,Z174⟩,⟨Z1360,Z5032,Z1360,Z1360⟩,⟨Z2175,(R Z6330 u82 82),Z2175,Z2175⟩,⟨(R Z2890 u88 88),(R (R Z7455 u30 30) u82 82),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u43 Z522 43),Z4531,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1515,(R Z5309 u127 127),Z1515,Z1515⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R (R Z7652 u30 30) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4772 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1779,(R Z5671 u127 127),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z6999 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,(R Z7776 u30 30),Z3615,Z3615⟩⟩,⟨⟨(R u87 Z1082 87),(R Z4883 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1993 u70 70),(R Z5795 u127 127),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u62 Z2748 62),(R (R Z7256 u64 64) u74 74),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z4933,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z2047,(R Z5856 u127 127),Z2047,Z2047⟩,⟨Z2790,(R Z7406 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z200 1),Z4232,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,Z5217,Z1410,Z1410⟩,⟨(R u43 Z2225 43),Z6494,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),(R (R Z7487 u64 64) u82 82),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4588 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1600 87),Z5385,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2357 109),(R Z6877 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R (R Z7684 u64 64) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u87 Z968 87),(R Z4801 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1859,Z5713,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7080 u82 82),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,Z7834,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4011 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1214,(R Z4965 u127 127),Z1214,Z1214⟩,⟨Z2079,(R (R Z6054 u70 70) u88 88),Z2079,Z2079⟩,⟨Z2840,(R (R (R Z7425 u30 30) u82 82) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z318,(R Z4312 u127 127),Z318,Z318⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨(R u43 Z2243 43),(R (R Z6600 u30 30) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3094 124),(R Z7563 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4673,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u80 Z1657 80),Z5466,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6937 u30 30) u70 70) u82 82),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3495,(R Z7726 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z999,(R Z4845 u8 8),Z999,Z999⟩,⟨Z1886,Z5739,Z1886,Z1886⟩,⟨Z2651,(R (R Z7198 u74 74) u82 82),Z2651,Z2651⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,Z5014,Z1306,Z1306⟩,⟨Z2096,(R Z6298 u82 82),Z2096,Z2096⟩,⟨Z2868,(R (R Z7443 u64 64) u82 82),Z2868,Z2868⟩⟩,⟨⟨Z386,Z4494,Z386,Z386⟩,⟨Z1496,Z5286,Z1496,Z1496⟩,⟨(R u45 Z2300 45),(R (R Z6781 u82 82) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),Z7628,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z776,(R Z4739 u8 8),Z776,Z776⟩,⟨Z1743,(R Z5505 u127 127),Z1743,Z1743⟩,⟨(R u113 Z2511 113),(R (R Z6971 u70 70) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,Z7759,Z3550,Z3550⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R (R Z4867 u8 8) u127 127),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1959,Z5768,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R (R Z7239 u30 30) u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3820⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨Z2202,(R Z6342 u82 82),Z2202,Z2202⟩,⟨(R u113 Z2924 113),(R (R (R Z7460 u30 30) u64 64) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4535,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u78 Z1548 78),(R Z5326 u127 127),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2321 109),(R Z6824 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3308 124),(R (R Z7656 u30 30) u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4776 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z5679 u127 127),Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R (R Z7004 u30 30) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,(R Z7783 u30 30),Z3619,Z3619⟩⟩,⟨⟨Z1096,(R Z4889 u8 8),Z1096,Z1096⟩,⟨Z2006,(R Z5801 u127 127),Z2006,Z2006⟩,⟨Z2757,(R (R (R Z7264 u30 30) u64 64) u74 74),Z2757,Z2757⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3984 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1188 87),Z4941,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R Z5972 u82 82),Z2051,Z2051⟩,⟨Z2804,(R Z7412 u82 82),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z233 65),(R Z4250 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1414 26),Z5248,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2229 107),(R Z6532 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7507 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u80 Z610 80),Z4604,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u87 Z1612 87),(R Z5407 u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6904 u70 70) u74 74),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3434,Z7689,Z3434,Z3434⟩⟩,⟨⟨(R u87 Z980 87),(R Z4805 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1867,Z5720,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z7162 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3716,(R Z7841 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1224 u8 8) u23 23),Z4996,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2083,(R (R Z6068 u30 30) u70 70),Z2083,Z2083⟩,⟨Z2846,(R (R Z7429 u82 82) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z332 87),Z4332,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u124 Z1458 124),Z5270,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2249 43),(R Z6672 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3098 124),(R Z7568 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z724,Z4680,Z724,Z724⟩,⟨(R u80 Z1667 80),(R Z5472 u127 127),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨Z2482,(R (R Z6941 u70 70) u82 82),Z2482,Z2482⟩,⟨Z3501,(R Z7736 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z1003,(R Z4851 u8 8),Z1003,Z1003⟩,⟨Z1890,(R Z5749 u127 127),Z1890,Z1890⟩,⟨(R u124 Z2662 124),(R Z7210 u74 74),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3771⟩⟩,⟨⟨⟨Z149,Z4056,Z149,Z149⟩,⟨(R u26 Z1315 26),(R Z5020 u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2101,(R Z6306 u82 82),Z2101,Z2101⟩,⟨Z2874,(R Z7447 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z446 65),(R Z4512 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨(R u45 Z2308 45),(R Z6787 u82 82),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7641 u88 88),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4743 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1754,Z5659,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,Z7766,Z3574,Z3574⟩⟩,⟨⟨Z1042,(R Z4871 u8 8),Z1042,Z1042⟩,⟨Z1972,Z5774,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z7246 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩⟩,⟨⟨⟨Z183,(R Z4120 u127 127),Z183,Z183⟩,⟨Z1389,(R Z5050 u127 127),Z1389,Z1389⟩,⟨(R Z2206 u74 74),(R Z6356 u88 88),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u113 Z2937 113),(R (R Z7467 u64 64) u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4540,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5363,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7663 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4780 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5692 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,(R (R Z7790 u30 30) u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1102,(R (R Z4897 u8 8) u127 127),Z1102,Z1102⟩,⟨Z2017,(R Z5810 u127 127),Z2017,Z2017⟩,⟨Z2772,(R Z7279 u74 74),Z2772,Z2772⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29103 ok29103)
