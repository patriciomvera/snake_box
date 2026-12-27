import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s36988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 6051252713483388846100) (lf 90117)) (node (lf 11879653543) (lf 138546787516421) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 918833285130797108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1022435872199081998) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 8925839388) (lf 103364159832086) (lf 1646737)) (node (lf 3959857203) (lf 1008908577555300380) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 112156897542198) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 1022431475360464928) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 1035923578652311557) (lf 96767761055776) (lf 10134659219)) (node (lf 12550758555) (lf 918833285130780716) (lf 12550758555) (lf 12550758555)) (node (lf 136903762043081) (lf 9150620990736868098106) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 124809469624400) (lf 3227907) (lf 3227907))) (node (node (lf 2214780943) (lf 1135009369605242938) (lf 103365904662576) (lf 2214780943)) (node (lf 127008023109831) (lf 810743594062610478) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1135024762163953750) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 114358605185036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3457383) (lf 7674638249566820237332) (lf 1138823)) (node (lf 3959775243) (lf 112155286667292) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300559) (lf 9297996781644673400884) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1022431474555158548) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 123154228576284) (lf 747685509408800800) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 963883575726948380) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 120960373522580) (lf 123152013983798) (lf 120960373522580) (lf 120960373522580)) (node (lf 17114783975) (lf 124809335046180) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147957909) (lf 98962757812229) (lf 122060555943968) (lf 12147957909)) (node (lf 16980091061) (lf 138546787041324) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 8265105227498765598796) (lf 16980386013) (lf 16980386013)) (node (lf 3195149) (lf 7674485122781442850828) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1144026463994478599) (lf 14899675192) (lf 2885984291)) (node (lf 7047159881) (lf 1144009971319881774) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 9372063005305799114848) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 846761401870942222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3539313) (lf 127553281785876) (lf 1351813)) (node (lf 26941189349415) (lf 1008901980485435420) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 9298122882434240004148) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 124809469149206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723237347941498886) (lf 95666437472300) (lf 1044926383350677542) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 1035951066443415580) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1144050653250650166) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904835801273) (lf 1022425978875985968) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825410071) (lf 117656670355510) (lf 101166076067876) (lf 3825410071)) (node (lf 12416589985) (lf 1035940071326973996) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 1035940071998275660) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375389) (lf 972862191303327756) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 1135024762768031830) (lf 114362363281476) (lf 88255274414891845003001860)) (node (lf 614467) (lf 9150503890549486485550) (lf 614467) (lf 614467)) (node (lf 136355080093896) (lf 1135043453861691504) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260743) (lf 7305703364793423233038) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 3391869) (lf 999887088273063958) (lf 598033)) (node (lf 131403519221903) (lf 1135006070465789980) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573265) (lf 1144013269855240244) (lf 123709085573265) (lf 123709085573265)) (node (lf 13651122103079349665842) (lf 138002669191248) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 138547391594540) (lf 122060287459416) (lf 3288604689)) (node (lf 16711622825) (lf 139646433361948) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 9298086856935755857978) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105000063196) (lf 1022425979681292348) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 7674728331454972461094) (lf 14563942553)) (node (lf 1630279) (lf 1117015860944044076) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 1117005965339525198) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326245) (lf 90169349013516) (lf 3326245) (lf 3326245))) (node (node (lf 8486285992611741450374) (lf 136348368306276) (lf 14765719640) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 1035923578652753966) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164704931299370) (lf 1022435872064864268) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3342673) (lf 1044957168870948878) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 990879888884105236) (lf 155655)) (node (lf 12416524453) (lf 139646903238768) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 98963563135028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 16845488142) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 999907978994302998) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1116994970222805020) (lf 12148170915) (lf 12148170915)) (node (lf 14832836819) (lf 1135019264605519926) (lf 14832836819) (lf 14832836819)) (node (lf 8121147495) (lf 1044959918857977888) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1135002771930857477) (lf 999900283083882528) (lf 10403111059)) (node (lf 33539064504349) (lf 98963563118636) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272217) (lf 1135009369001164858) (lf 15101272217) (lf 15101272217)) (node (lf 3416479) (lf 124809335472216) (lf 3416479) (lf 3416479))) (node (node (lf 19193315342) (lf 963882479369502796) (lf 114361021104176) (lf 19193315342)) (node (lf 8486466157489772093574) (lf 9150395804158429397038) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 9372081014206750490710) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 14899314700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3391851) (lf 999900282278576148) (lf 1597579)) (node (lf 837765199679471754) (lf 6711246876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131406606508239) (lf 918833286741590068) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449927727) (lf 1044959918052671508) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 8926298140) (lf 936836693758705696) (lf 80999653353768227677749252)) (node (lf 103915996995733) (lf 113257214492700) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 1144037459110920246) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1022413883576811558) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 98963563118597) (lf 127554087092256) (lf 5838675991)) (node (lf 2089135) (lf 963872580610506796) (lf 2089135) (lf 2089135)) (node (lf 123710025162959) (lf 9150548943038434689100) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 113258623959118) (lf 108864268189756) (lf 11476983971)) (node (lf 15638012103) (lf 8264979110216524578862) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 1144040757645852772) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506491) (lf 122056126611470) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3473779) (lf 846761402407813142) (lf 319495)) (node (lf 11142049619144025096206) (lf 1116988373152940060) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 62128917192783) (lf 9150593965840568942644) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 16845553686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927820697673220230) (lf 112155286667269) (lf 11812421680) (lf 927820697673220230)) (node (lf 11437512780695877238806) (lf 1144037459110920220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 8265060181606887161914) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531562716496056) (lf 124809335144496) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972893717) (lf 7516635141) (lf 114360215797796) (lf 5972893717)) (node (lf 13356277955) (lf 1144026463994478636) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1117004865827897420) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522845) (lf 6493974566855176880140) (lf 3522845) (lf 3522845))) (node (node (lf 98967120789636) (lf 1144031961552699399) (lf 127556503011396) (lf 98967120789636)) (node (lf 13758980235) (lf 9298086850338686091310) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 1022395190134030348) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440973) (lf 7674674275065304383502) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 999889287296352278) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 113254932594716) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 918836583665713206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 16846127258) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 95666437537838) (lf 1802394) (lf 10805715087)) (node (lf 1414163272303001642) (lf 810743593928343596) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526963769369) (lf 9150548933142830039098) (lf 66526963769369) (lf 66526963769369)) (node (lf 1139548160517701820) (lf 15235252284) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12483518610) (lf 963872583764852794) (lf 118758396592166) (lf 12483518610)) (node (lf 56630151012419) (lf 7517012012) (lf 56630151012419) (lf 56630151012419)) (node (lf 1013430876934635680) (lf 9372081009808703979598) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375405) (lf 8560081960708442816524) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 139646433263621) (lf 15571058792) (lf 1384489)) (node (lf 112713566560397) (lf 1144009971320258606) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 15234859020) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 5903633724897170210836) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 7231862348601457147924) (lf 548875)) (node (lf 15637881001) (lf 1135043453861691399) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 7527109350565335220276) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 1022405086275698708) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 102263507337244) (lf 114359276273686) (lf 10403029131)) (node (lf 837768498751226002) (lf 963882476215304220) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832787605) (lf 1117005965339246646) (lf 14832787605) (lf 14832787605)) (node (lf 8523800663) (lf 1022408385884373028) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 1144009971924451374) (lf 103364830920736) (lf 14161240211)) (node (lf 68723570860061) (lf 102258474139692) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904298930329) (lf 9372080998813587701818) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 15235530972) (lf 3383707) (lf 3383707))) (node (node (lf 6509830173) (lf 1035940071326973957) (lf 14899609648) (lf 6509830173)) (node (lf 5436416071) (lf 918829986595913774) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 1135030259721994336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 81373390077966) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 103364025614356) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 138546786959388) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 9298077846437966217268) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 1022405086409916438) (lf 17114718439) (lf 17114718439))) (node (node (lf 79174300680324) (lf 136347495137285) (lf 10738679840) (lf 79174300680324)) (node (lf 101716973625493) (lf 1008923970718318620) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713690646) (lf 139646433263670) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466164312) (lf 1022425978204897318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 7231916400593078714404) (lf 84023517546404981246148614)) (node (lf 1548465) (lf 102262098051116) (lf 1548465) (lf 1548465)) (node (lf 1144037465621446862) (lf 8486511192379956658252) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195157) (lf 999880490532110348) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 1117005966212005966) (lf 14765490236) (lf 1351717)) (node (lf 14564335817) (lf 9150422825756193669166) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 1144050653250650212) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 6493974567954688507918) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3375481) (lf 972862191974416406) (lf 1368199)) (node (lf 11142328842320922066958) (lf 837768490630152220) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418129) (lf 98963563511860) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 124805711085606) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 117656670355500) (lf 12349292600) (lf 1187857)) (node (lf 66524279136297) (lf 138546787418140) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 9150503897146556252218) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 1022420481854636088) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 136348368306230) (lf 127554355527716) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 1008923970718318636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 9372062994310682837068) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522847) (lf 87970325725196) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 123154228707424) (lf 14765572166) (lf 30239724216359)) (node (lf 1679437) (lf 9150548926545760272430) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 1022405085738827788) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 999902480899211278) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384583) (lf 3408255) (lf 999890386807996438) (lf 1384583)) (node (lf 11216124826914795126824) (lf 126450682740764) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1008921229187940496) (lf 102261292744758) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 2056346) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 918829990421299246) (lf 6789140497428692369440) (lf 11879456909)) (node (lf 172627285393450) (lf 963865983540641836) (lf 172627285393450) (lf 172627285393450)) (node (lf 12691900407449987383320) (lf 1008908578629353530) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 25636626550) (lf 15235317828) (lf 25636626550) (lf 25636626550))) (node (node (lf 18143888187405) (lf 1008908580172857402) (lf 127554489745446) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 1117019159478976556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 9298167937122211463254) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 999900281741705228) (lf 3522861) (lf 3522861))) (node (node (lf 7046766631) (lf 126452763590758) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 9371981913024715604014) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 137999045214222) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 82473304375316) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 7674593213570546450452) (lf 1138821)) (node (lf 3020251147) (lf 95660598984732) (lf 3020251147) (lf 3020251147)) (node (lf 12322920481182758518798) (lf 837768493448773684) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16913375436) (lf 1022413882368851988) (lf 16913375436) (lf 16913375436))) (node (node (lf 11476787339) (lf 112159112134684) (lf 1044957169407819798) (lf 11476787339)) (node (lf 31339638464533) (lf 112157702848540) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 117655261069366) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 1022424878559035428) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 918833288956182580) (lf 990906277968871456) (lf 10182728842672787832836)) (node (lf 68723570745373) (lf 123151745204268) (lf 68723570745373) (lf 68723570745373)) (node (lf 2834506) (lf 927853680941187148) (lf 2834506) (lf 2834506)) (node (lf 3260681) (lf 1859806) (lf 3260681) (lf 3260681))) (node (node (lf 15100813465) (lf 1135019265209892940) (lf 999913478834225208) (lf 15100813465)) (node (lf 5973286981) (lf 95664222945326) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 1117015860944175200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211577) (lf 82472901722126) (lf 3211577) (lf 3211577)))) (node (node (node (lf 303109) (lf 3441009) (lf 114359142055956) (lf 303109)) (node (lf 90673421184014633310388236) (lf 837765192095219740) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781587041621250719886) (lf 9298086853637220974644) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 882787996981035030) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 138547391594524) (lf 122056797798436) (lf 1171471)) (node (lf 828761849185206420) (lf 1117010363385823260) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 136347495825462) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543862660726840) (lf 1044959919260631078) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117657878806662) (lf 102263507337270) (lf 96768029491236) (lf 117657878806662)) (node (lf 1450145) (lf 927853678659469356) (lf 1450145) (lf 1450145)) (node (lf 1144037465621446862) (lf 1035940071327170636) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326229) (lf 720660612170121228) (lf 3326229) (lf 3326229))) (node (node (lf 55528894308389) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 55528894308389)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1144040757645934694) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 90169483231246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335877) (lf 3473785) (lf 6789122477532624715798) (lf 335877)) (node (lf 11879702695) (lf 1008905279020367900) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461164236816) (lf 9150620987438333214772) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 124807187480636) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 126450682658821) (lf 12617728060) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 1135033558256893980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 8265069188806141919290) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598835772) (lf 1044959920468590648) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10805780629) (lf 139646903238710) (lf 8560118003799113007142) (lf 10805780629)) (node (lf 11953940559313576148996) (lf 1135024762163740716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890961569) (lf 9150593980134220103758) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 7231862344203410636812) (lf 3277089) (lf 3277089))) (node (node (lf 88858040197222780681601030) (lf 126452763508836) (lf 118761215164496) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 8486511175887282241582) (lf 59928551661581) (lf 59928551661581)) (node (lf 909355) (lf 1022418279878557708) (lf 909355) (lf 909355)) (node (lf 3490127) (lf 114358739402766) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 3539327) (lf 6936804516513626652694) (lf 1384581)) (node (lf 11879702673) (lf 139646432886812) (lf 11879702673) (lf 11879702673)) (node (lf 5839151123) (lf 1144016568389681206) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 1022418281220735008) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027202705) (lf 1008901982968873006) (lf 7674593220167616217120) (lf 14027202705)) (node (lf 103916399648923) (lf 1116988373152940076) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 102262098395194) (lf 14564384921) (lf 14564384921)) (node (lf 17114718431) (lf 1044959921408114758) (lf 17114718431) (lf 17114718431))) (node (node (lf 1279039888305586188) (lf 102263507779642) (lf 8560118009296671146032) (lf 1279039888305586188)) (node (lf 127007486189767) (lf 139646433361964) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 9150621006130030886998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 103363488743436) (lf 3457327) (lf 3457327))) (node (node (lf 3825606697) (lf 1135033558256893957) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629957) (lf 9298276001523035996206) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056395) (lf 1022420479036063758) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 120956615032852) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 6789122476433113088020) (lf 155653)) (node (lf 12416524455) (lf 138547391594608) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 927840484519755828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 124809334865934) (lf 7584194661) (lf 7584194661))) (node (node (lf 1384601) (lf 95660598853637) (lf 999906879482658838) (lf 1384601)) (node (lf 3959873587) (lf 102261292744732) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1035940071326974006) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 1022435873407041568) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 1035923580733145134) (lf 6936804522011184791584) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 927840484519739436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 9298194943326812946490) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260675) (lf 1044959922079203408) (lf 3260675) (lf 3260675))) (node (node (lf 157232310435854) (lf 1135009369739460666) (lf 7674728336952530599984) (lf 157232310435854)) (node (lf 7896134315035445444742) (lf 6862999539014284247086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 1144031961552912470) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 118756651761676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3506535) (lf 999895884231999508) (lf 1204359)) (node (lf 11745452171) (lf 113254932512796) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945543) (lf 9371783757939645825076) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584210991) (lf 1022435872601735188) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 123151744991239) (lf 792721505682587680) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 1008919572671741980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120960776175764) (lf 123152819290166) (lf 120960776175764) (lf 120960776175764)) (node (lf 17114783959) (lf 124809469263908) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 98964972798004) (lf 14765260832) (lf 810731505810817156)) (node (lf 138551150198964) (lf 139646432886828) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103322218701) (lf 963882477154910284) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244301) (lf 78074720927756) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 963883578881130574) (lf 127555697705016) (lf 11208532131)) (node (lf 13490512069) (lf 7527109347266800336942) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 9372081019704308629600) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391803) (lf 891797398144729102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3359091) (lf 720660612841209878) (lf 1613957)) (node (lf 26941189349391) (lf 95664222879772) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 9371909858729212428340) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 1044959918186889238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198713999) (lf 98964972404780) (lf 11141333030) (lf 113811198713999)) (node (lf 11437512781245968695334) (lf 123152819290140) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804250415255) (lf 1144052852273938486) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905708339416) (lf 936845486160740400) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5972893719) (lf 6711328773) (lf 999902482375606308) (lf 5972893719)) (node (lf 103366442483872) (lf 112157702848556) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401054597152) (lf 9150621000632472748108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391773) (lf 120956614967308) (lf 3391773) (lf 3391773))) (node (node (lf 810740302977712260) (lf 1135024762163740679) (lf 8560262135479863541828) (lf 810740302977712260)) (node (lf 614411) (lf 9371864819434403758126) (lf 614411) (lf 614411)) (node (lf 136355080093864) (lf 1144050653250650224) (lf 136355080093864) (lf 136355080093864)) (node (lf 3342663) (lf 7674638246268285353998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335897) (lf 3416479) (lf 87970996813846) (lf 335897)) (node (lf 11745452175) (lf 1144013269854748700) (lf 11745452175) (lf 11745452175)) (node (lf 123709085556937) (lf 9298276004821570879540) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 118757591375960) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 139646903238700) (lf 14496776280) (lf 5436088337)) (node (lf 16711622809) (lf 1135043453861691420) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882121) (lf 8265105217603160948794) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105000063164) (lf 1022431477239513148) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14564139161) (lf 918836587625283642) (lf 7674737338654227218470) (lf 14564139161)) (node (lf 47834058006599) (lf 1135030259721961516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976714764448) (lf 1135020364117442638) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 7674593209172499939340) (lf 3162407) (lf 3162407))) (node (node (lf 1035920284480454790) (lf 136347495727111) (lf 14899937368) (lf 1035920284480454790)) (node (lf 12249124497688531337228) (lf 95665028628526) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958125) (lf 124809334849548) (lf 1958125) (lf 1958125)) (node (lf 3408215) (lf 14899331086) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 999887088138846228) (lf 548871)) (node (lf 15637749925) (lf 139646433361927) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 1116991671687888948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 1022399588717477908) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 98965106622492) (lf 108861718052886) (lf 1138699)) (node (lf 12148170899) (lf 1135009369000722460) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 1144026463994478646) (lf 14564352197) (lf 14564352197)) (node (lf 8121147479) (lf 10738229280) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1135002772535476270) (lf 101165807632416) (lf 12013723795)) (node (lf 68723570860085) (lf 1116991671687872556) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885001) (lf 1144016568390123578) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 124809469689944) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 1008918475643289676) (lf 118759067680816) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9297969756748374245422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1035951066443448416) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 127552744914956) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3441003) (lf 101165002326036) (lf 1335443)) (node (lf 26941055131685) (lf 126450682658844) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609573945487) (lf 8486421107193269551156) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 15234924564) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 6711115783) (lf 972865490777735200) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1117005965339246620) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 7517012022) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 1022418281623388198) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175955) (lf 98964972896308) (lf 91270471270436) (lf 3691175955)) (node (lf 17114292399) (lf 1008908577555300396) (lf 17114292399) (lf 17114292399)) (node (lf 140202833862871) (lf 9298122895628379537484) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 1035941172919189582) (lf 999913479102660668) (lf 12013854883)) (node (lf 14027399365) (lf 837765194913890350) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 138546787516516) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522875) (lf 1044919785475604494) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3506547) (lf 882790199426842646) (lf 581639)) (node (lf 11142328842871013457958) (lf 1135002771930857500) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843434513) (lf 9298167918430513791028) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 124805308432416) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600842263877932630150) (lf 112159112134700) (lf 846777895350665272) (lf 7600842263877932630150)) (node (lf 1515577) (lf 126450683117596) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 918836585276473402) (lf 135804653068487) (lf 135804653068487)) (node (lf 136904768684216) (lf 1044959919931719728) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 3825475609) (lf 8926396470) (lf 118758262374436) (lf 3825475609)) (node (lf 13624713411) (lf 113256409186348) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 1135019264605814860) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359007) (lf 7674566187574735667212) (lf 3359007) (lf 3359007))) (node (node (lf 98967322140804) (lf 123152013983749) (lf 114362497499206) (lf 98967322140804)) (node (lf 13893198019) (lf 9371873826633658515502) (lf 13893198019) (lf 13893198019)) (node (lf 136355079848104) (lf 1022398488668962828) (lf 136355079848104) (lf 136355079848104)) (node (lf 3457357) (lf 999900281875922958) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1106053) (lf 3539325) (lf 90170020102166) (lf 1106053)) (node (lf 62125695688749) (lf 117653515976732) (lf 62125695688749) (lf 62125695688749)) (node (lf 941365585509941392) (lf 927843783054671926) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056419) (lf 16846143642) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 95661135872007) (lf 127558248251496) (lf 11879456911)) (node (lf 172627352576050) (lf 95661135872044) (lf 172627352576050) (lf 172627352576050)) (node (lf 12691792317210438467608) (lf 9298122885732774887482) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 16845865020) (lf 2089087) (lf 2089087))) (node (node (lf 12483518602) (lf 963872583899070522) (lf 122060555993126) (lf 12483518602)) (node (lf 56630687883331) (lf 138546787418156) (lf 56630687883331) (lf 56630687883331)) (node (lf 827491) (lf 1008923970986836054) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 96766418878476) (lf 3440941) (lf 3440941))) (node (node (lf 2751782949) (lf 139646903238756) (lf 15571075176) (lf 2751782949)) (node (lf 121509793849485) (lf 1035923579323858990) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 1022398488803180558) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 6789077440436839301140) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 990882087907393556) (lf 286739)) (node (lf 3154485291) (lf 1144050653720461432) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551622) (lf 7600896326860307644468) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389500973) (lf 1022407285298987028) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 102258473926663) (lf 118757322850326) (lf 11476770955)) (node (lf 1482805) (lf 1008918473160097820) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 1135020364117164086) (lf 14832836805) (lf 14832836805)) (node (lf 8523800631) (lf 1022413883442593828) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 98964972421172) (lf 107762877497376) (lf 7748434236364146507923)) (node (lf 33538661785629) (lf 112155286749228) (lf 33538661785629) (lf 33538661785629)) (node (lf 9150593986187843141784) (lf 7896134317226884448332) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178761) (lf 127558584336488) (lf 3178761) (lf 3178761))) (node (node (lf 6509830169) (lf 112159112429644) (lf 127555160834096) (lf 6509830169)) (node (lf 5973286983) (lf 927837185984872494) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 1144037459110953056) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506487) (lf 693636815516778510) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3285391) (lf 999906879348441108) (lf 1089541)) (node (lf 33538393350157) (lf 139646432804892) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491791) (lf 9371864822732938641460) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911055) (lf 1022408384944848918) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 136348368306204) (lf 792723704705843236) (lf 918813498284261508)) (node (lf 103915996881045) (lf 117654455762972) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 126451354222646) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 936839988602601510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83573018345606) (lf 1144013269854748677) (lf 7674638258362913259556) (lf 83573018345606)) (node (lf 1548449) (lf 1116994970222805036) (lf 1548449) (lf 1548449)) (node (lf 123160269340878) (lf 1008918474234003532) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227925) (lf 81373255860236) (lf 3227925) (lf 3227925))) (node (node (lf 29139809902627) (lf 1135020364721520718) (lf 1044957171957956668) (lf 29139809902627)) (node (lf 15638077641) (lf 9297996778346138517550) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1144052852273938532) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195205) (lf 7674566188674247294990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3408249) (lf 120956615049238) (lf 1630343)) (node (lf 97318524510375) (lf 918833285130780700) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1116991671688265780) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 124806382174256) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 123154228576300) (lf 972880883940524092) (lf 1140973581)) (node (lf 66524279136281) (lf 139646433263644) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571270) (lf 9298077849736501100602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1022425979412856888) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 138546787041285) (lf 6789194543922755797030) (lf 10805780631)) (node (lf 1613893) (lf 117654455762988) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 9372081008709192351820) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 6493992581253686394892) (lf 3178785) (lf 3178785))) (node (node (lf 56628003282983) (lf 1135030260326170720) (lf 14899789894) (lf 56628003282983)) (node (lf 42336231399437) (lf 9298122879135705120814) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 1022407284762116108) (lf 892971) (lf 892971)) (node (lf 3408207) (lf 103363622961166) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646727) (lf 3441023) (lf 91269531746326) (lf 1646727)) (node (lf 11216124826914795094032) (lf 7516635164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 102262098051126) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1022407286104293408) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 927837189676056622) (lf 6936714450018637217824) (lf 14026940557)) (node (lf 12685107379) (lf 1008901980485435436) (lf 12685107379) (lf 12685107379)) (node (lf 15101272279) (lf 9150593969139103825978) (lf 15101272279) (lf 15101272279)) (node (lf 25636626542) (lf 1022431477910601798) (lf 25636626542) (lf 25636626542))) (node (node (lf 33537319477269) (lf 102261292744709) (lf 6936804530807277813808) (lf 33537319477269)) (node (lf 98531217821732469624815622) (lf 1144040757645852716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 9371954913417183887446) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 101164465455116) (lf 3359023) (lf 3359023))) (node (node (lf 3288670245) (lf 1117019159478976517) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 1116988373153480750) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 1022405085873045518) (lf 1958059) (lf 1958059)) (node (lf 3293529) (lf 720660612706992148) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 91269397528596) (lf 1204357)) (node (lf 3154468899) (lf 98959536521244) (lf 3154468899) (lf 3154468899)) (node (lf 12322920480632667160590) (lf 8486340042399976734772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 1022418280415428628) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 113258623778844) (lf 14899396630) (lf 13624270987)) (node (lf 33538661720085) (lf 1117004865827602460) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776290500) (lf 1117010363385823286) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114800375) (lf 1022425978070679588) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836929063844724740) (lf 927840488210939956) (lf 999913477223612448) (lf 10182836929063844724740)) (node (lf 12685107381) (lf 6711328812) (lf 12685107381) (lf 12685107381)) (node (lf 23220338762) (lf 9150512914241415659596) (lf 23220338762) (lf 23220338762)) (node (lf 3293449) (lf 2056414) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 1135019264605519879) (lf 114361557975096) (lf 15100813457)) (node (lf 7047028805) (lf 95665028251694) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1135030259722092640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227961) (lf 720660612304338958) (lf 3227961) (lf 3227961)))) (node (node (node (lf 565253) (lf 3457393) (lf 14765162516) (lf 565253)) (node (lf 90673421238059478307651596) (lf 918829986595848220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297806) (lf 9371873829932193398836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 1022431474689376278) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 138546786828295) (lf 11007115300) (lf 3154255887)) (node (lf 846776247694688404) (lf 1135024762163740700) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653084887) (lf 138546787516470) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775456473) (lf 15235072038) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 102263641554998) (lf 6936804524210208047140) (lf 1253401)) (node (lf 12685090993) (lf 963882476215304236) (lf 12685090993) (lf 12685090993)) (node (lf 139652943757518) (lf 112157703045196) (lf 139652943757518) (lf 139652943757518)) (node (lf 3162391) (lf 738675010679635980) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 117656670568534) (lf 108864805060676) (lf 55528894341157)) (node (lf 5302231115) (lf 918829988206706734) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 9298276032309361573990) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 7305658328797149446158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598021) (lf 3187075) (lf 7231844335302459260950) (lf 598021)) (node (lf 97318524477583) (lf 98962757812252) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573325) (lf 9371981916323250487348) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 138001327013948) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 126452763508780) (lf 13154598980) (lf 2214731789)) (node (lf 12416622761) (lf 1144040757645852700) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 8486430117691059191866) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208915598770236) (lf 15235219512) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12416393365) (lf 139646432886791) (lf 101166210285606) (lf 12416393365)) (node (lf 13758931139) (lf 1144031961552699436) (lf 13758931139) (lf 13758931139)) (node (lf 123709890896033) (lf 9298167932724164952142) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195173) (lf 7674584201973245181964) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 7517011973) (lf 14765654096) (lf 88859811084653856798556166)) (node (lf 12249124497688531386436) (lf 1008901981559586862) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 1022420478901846028) (lf 811083) (lf 811083)) (node (lf 3178833) (lf 118756785979406) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646725) (lf 8925708295) (lf 7969822184643240591382) (lf 1646725)) (node (lf 97318457376912) (lf 918836583665713180) (lf 97318457376912) (lf 97318457376912)) (node (lf 680003) (lf 927853678659469366) (lf 680003) (lf 680003)) (node (lf 8121131109) (lf 1022420480244023328) (lf 8121131109) (lf 8121131109))) (node (node (lf 7674638256168252850316) (lf 1008901980485435399) (lf 91270202834976) (lf 7674638256168252850316)) (node (lf 103916399583387) (lf 1144009971319816236) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509769) (lf 1116994970223149114) (lf 123709622509769) (lf 123709622509769)) (node (lf 1148555360443678942) (lf 15235334214) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279055281669775380) (lf 102263641997370) (lf 101166881374256) (lf 1279055281669775380)) (node (lf 127008023060679) (lf 1135043453861691436) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 9298194958719975735382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506479) (lf 108861046964236) (lf 3506479) (lf 3506479))) (node (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 9372062977818008420398) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 1022425976594284558) (lf 2056363) (lf 2056363)) (node (lf 3440987) (lf 122056126660628) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 6936696429023057936404) (lf 548869)) (node (lf 15637749927) (lf 138546787516423) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 963869282075590708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 1044959917650018318) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646745) (lf 95666437472284) (lf 107762206408726) (lf 1646745)) (node (lf 3691405347) (lf 1035930175722176540) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 112157702848566) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 124809335013408) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 95666438012974) (lf 7674674284960909033504) (lf 12013707411)) (node (lf 1548349) (lf 963869282075574316) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 9371981919621785370682) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 15235416144) (lf 3293443) (lf 3293443))) (node (node (lf 19193397270) (lf 1144016568860000314) (lf 107763951239216) (lf 19193397270)) (node (lf 8486430125394151096454) (lf 7527082325669036064814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 9298276023513268551766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 1044956069225103372) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3539303) (lf 96766955749396) (lf 1204363)) (node (lf 12550758563) (lf 117653515894812) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967751) (lf 7896125296833490157620) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 124809334915092) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143965709) (lf 123154362794012) (lf 828750302701617184) (lf 42333143965709)) (node (lf 103916265447603) (lf 113256409186332) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1117015860944044086) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1044959919126413348) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1035926877187244037) (lf 1044957170078908448) (lf 1237015)) (node (lf 1532079) (lf 918836583665713196) (lf 1532079) (lf 1532079)) (node (lf 16980353229) (lf 8486466156383682871372) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 693635715870916620) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1008919575154917454) (lf 107764756545596) (lf 11476967587)) (node (lf 14027399367) (lf 7600896323561772761134) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 1117019159478976612) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440955) (lf 936833394418515982) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3391859) (lf 792718206879268886) (lf 122887)) (node (lf 26941189316623) (lf 1035923578652311580) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1008905279289163828) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 10067140630) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198697611) (lf 8925921324) (lf 846773497304154160) (lf 113811198697611)) (node (lf 11437512781245968695318) (lf 1117015860944044060) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976631495) (lf 7600977394952135344186) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708339384) (lf 1022431476434206768) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214797333) (lf 8926298166) (lf 103365099356196) (lf 2214797333)) (node (lf 4765294659) (lf 1117004865827602476) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769312) (lf 9298194953222417596492) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473693) (lf 1044919785341386764) (lf 3473693) (lf 3473693))) (node (node (lf 92370051022980) (lf 1144031961552699397) (lf 14765555780) (lf 92370051022980)) (node (lf 13893214411) (lf 8265069182209072152622) (lf 13893214411) (lf 13893214411)) (node (lf 128108541313192) (lf 1144052852273938544) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375437) (lf 96766553096206) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598041) (lf 3441021) (lf 6789140491931134230550) (lf 598041)) (node (lf 11745419407) (lf 102258474139676) (lf 11745419407) (lf 11745419407)) (node (lf 123709085556881) (lf 9372062981116543303732) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 124809066528856) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 810743599364210734) (lf 14899970202) (lf 5436219409)) (node (lf 1116994424494424216) (lf 1144050653250650140) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882073) (lf 8486466146488078221370) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104999932092) (lf 124809335242812) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 102264984453258) (lf 927843786745823290) (lf 999913477626265638) (lf 102264984453258)) (node (lf 56630151028807) (lf 1144037459110920236) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714698912) (lf 1144027563506401358) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 6789194529629104635916) (lf 3260711) (lf 3260711))) (node (node (lf 1035923583082487942) (lf 138546787418117) (lf 127557845188696) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 1116988373153382446) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 124809469067276) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 127552879132686) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 87970862596116) (lf 155659)) (node (lf 12416589993) (lf 1135043453861691397) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 1135006070465806388) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 124804905730068) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 8925921308) (lf 990906277297782806) (lf 1006739467)) (node (lf 12550824099) (lf 1144016568389681180) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 113256409186358) (lf 14564352149) (lf 14564352149)) (node (lf 8121147447) (lf 15235022880) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1135002772669693998) (lf 990895282852429856) (lf 14161207443)) (node (lf 33539064438813) (lf 1135006070465789996) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711884953) (lf 9298276008120105762874) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 1044959922616074328) (lf 3514795) (lf 3514795))) (node (node (lf 2214830105) (lf 112156897542149) (lf 1044956071641022512) (lf 2214830105)) (node (lf 1646665) (lf 9371756733043346669614) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 123152819322976) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 693635716005134350) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3457387) (lf 990895282047123476) (lf 1597587)) (node (lf 33538124898317) (lf 7516553244) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609439695047) (lf 918833287546896436) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735087) (lf 124804905746454) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 126450682527749) (lf 120957017735200) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 1135020364117164060) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 136347495727158) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528305946681) (lf 1022420480646676518) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838659603) (lf 1116991672560844852) (lf 6789194542823244169252) (lf 5838659603)) (node (lf 17047175342) (lf 102261292744748) (lf 17047175342) (lf 17047175342)) (node (lf 140202833862863) (lf 9371909871923351961676) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 113258624057422) (lf 114361826410556) (lf 12013887651)) (node (lf 14564270277) (lf 8486340039101441851438) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755017) (lf 139646433362020) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 10335928334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3539315) (lf 891797398681600022) (lf 1171591)) (node (lf 11142328842871013457934) (lf 1144009971319816220) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 62127843418185) (lf 9371954894725486215220) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 137999447965728) (lf 974965) (lf 974965))) (node (node (lf 927837190414786694) (lf 112155286667271) (lf 972878684917268536) (lf 927837190414786694)) (node (lf 31339772813353) (lf 7517011996) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 8486421110491804434490) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 15235153968) (lf 2072827) (lf 2072827))) (node (node (lf 5972959257) (lf 7516635143) (lf 14765293604) (lf 5972959257)) (node (lf 13624729795) (lf 1135020364117164076) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1144026463994773580) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408159) (lf 990879888347234316) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 123154228609120) (lf 118760544075846) (lf 1368103)) (node (lf 13893197963) (lf 8265105211006091182126) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 1022399588180606988) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 8560117990604973473806) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187975) (lf 3359103) (lf 6936723451720333836310) (lf 1187975)) (node (lf 62125695688745) (lf 123151745204252) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322190992) (lf 963872580610506806) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056403) (lf 127558583795816) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 837765197128482862) (lf 1818778) (lf 14026940559)) (node (lf 172627352576042) (lf 837765192095219756) (lf 172627352576042) (lf 172627352576042)) (node (lf 12691900403601495359512) (lf 1008908577824047162) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 210015244697710) (lf 1022425980218163268) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 102264984453258) (lf 1008908577555300357) (lf 14765309990) (lf 102264984453258)) (node (lf 56630687948871) (lf 139646433263660) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1008923971792142422) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 7231952416195958210572) (lf 3457325) (lf 3457325))) (node (node (lf 3288670247) (lf 139647037456484) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 9150620984139798331438) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 675618016075104270) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 7969669061156398088212) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 8560027921910960783380) (lf 548883)) (node (lf 3020251171) (lf 1144052852273938437) (lf 3020251171) (lf 3020251171)) (node (lf 100949364581849158054887438) (lf 7896044232040197341236) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 1130493676355878932) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 102263641554972) (lf 122060555862038) (lf 13624254603)) (node (lf 33538930286629) (lf 112156897542172) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832836757) (lf 117654455762998) (lf 14832836757) (lf 14832836757)) (node (lf 7986798679) (lf 1022418281489170468) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 837768495663366196) (lf 990900780410650656) (lf 1220629)) (node (lf 68723570810925) (lf 113254932594732) (lf 68723570810925) (lf 68723570810925)) (node (lf 23220338762) (lf 8265069198701746569292) (lf 23220338762) (lf 23220338762)) (node (lf 3211529) (lf 1859804) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 1117004866700378188) (lf 103366441533496) (lf 6509830161)) (node (lf 7047028807) (lf 963865983540707374) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1035951067114553440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 6124994650483552600078) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3375473) (lf 107762072190996) (lf 106501)) (node (lf 33538124849165) (lf 810743593928343580) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 927840486801653812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 1022418280549646358) (lf 16040911023) (lf 16040911023))) (node (node (lf 112159649513604) (lf 136347495137287) (lf 846766900234387492) (lf 112159649513604)) (node (lf 846777897163571364) (lf 1035945568885194780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610110882003) (lf 1117019159478976566) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466033208) (lf 1022431475763118118) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963853893275631750) (lf 1144013270325116980) (lf 990888686051000356) (lf 963853893275631750)) (node (lf 1515697) (lf 1135009369000722476) (lf 1515697) (lf 1515697)) (node (lf 139653010940118) (lf 9150593979034708475980) (lf 139653010940118) (lf 139653010940118)) (node (lf 3277077) (lf 5903633720499123699724) (lf 3277077) (lf 3277077))) (node (node (lf 29140078338083) (lf 117654455762949) (lf 14899707964) (lf 29140078338083)) (node (lf 15638143177) (lf 9371783754641110941742) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 1117019159479058534) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227973) (lf 87970459942926) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204807) (lf 3424633) (lf 122056126677014) (lf 204807)) (node (lf 11879702699) (lf 927840484519739420) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1144013269855141940) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 124806919045176) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 6711246853) (lf 120958896783420) (lf 2214731791)) (node (lf 11511025036863824265240) (lf 126451354222620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8191327264458147414166) (lf 9371864826031473524794) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208915598835820) (lf 1022431476971077688) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416393367) (lf 138547391594550) (lf 8560081975002093977638) (lf 12416393367)) (node (lf 11953832472922519257092) (lf 117655261069356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025113761) (lf 9298122896727891165262) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 6789140486433576091660) (lf 3211553) (lf 3211553))) (node (node (lf 30239724199971) (lf 1144037459580928096) (lf 127556637229126) (lf 30239724199971)) (node (lf 44535388872717) (lf 9371909855430677545006) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 1022408384273760268) (lf 909411) (lf 909411)) (node (lf 3440975) (lf 7674728318260832927758) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187973) (lf 3473791) (lf 999895884366217238) (lf 1187973)) (node (lf 11216124826914660876304) (lf 136347495350300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 712787) (lf 1116994970222805046) (lf 712787) (lf 712787)) (node (lf 1728691) (lf 1022408385615937568) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 963865986695086126) (lf 999889287967440928) (lf 11879587985)) (node (lf 12685107355) (lf 95664222879788) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 9298167921729048674362) (lf 14564384969) (lf 14564384969)) (node (lf 210015244697710) (lf 1022435875957178438) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 33537319477261) (lf 102263507681338) (lf 7231952435987167510576) (lf 33537319477261)) (node (lf 98531217821735768226848774) (lf 136347495825452) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859747) (lf 1035945568885309526) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 990895281510252556) (lf 3408175) (lf 3408175))) (node (node (lf 3825541157) (lf 1117019160351539302) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 1135002771931398190) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 1022408384407977998) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 828747003764080660) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 6789194534027151147028) (lf 1335429)) (node (lf 3959808043) (lf 3624239132) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 837768494254080052) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 1022420479438716948) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 113258757996572) (lf 127553416003606) (lf 11476885643)) (node (lf 64324987297813) (lf 1135019264605519900) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960776290452) (lf 1135024762163740726) (lf 120960776290452) (lf 120960776290452)) (node (lf 16712130791) (lf 1022431475628900388) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 963869285229969460) (lf 114359947362336) (lf 10182836931263069331460)) (node (lf 16980091067) (lf 7516635180) (lf 16980091067) (lf 16980091067)) (node (lf 23220338762) (lf 9298086866831360507980) (lf 23220338762) (lf 23220338762)) (node (lf 3326217) (lf 15571116136) (lf 3326217) (lf 3326217))) (node (node (lf 123156108083344) (lf 1144026463994478597) (lf 118759604551736) (lf 123156108083344)) (node (lf 5973352521) (lf 1116988373153005614) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 1144037459111051360) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 792718206342397966) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3482023) (lf 1044957169273602068) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 927837185984806940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125265038) (lf 963869283820683316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712428351662) (lf 1022435872735952918) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3154239499) (lf 138547525812252) (lf 846767999746015270) (lf 3154239499)) (node (lf 846777897163456660) (lf 1144031961552699420) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610110881943) (lf 139646433361974) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456441) (lf 1022418282294476848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910037) (lf 112159112134710) (lf 7231952429390097743908) (lf 1677910037)) (node (lf 12685090977) (lf 1008918473160097836) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 1117004865827799116) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 828747003227209740) (lf 3277079) (lf 3277079))) (node (node (lf 88253503491431971867082756) (lf 1117010364258517078) (lf 7969930296323065118788) (lf 88253503491431971867082756)) (node (lf 630859) (lf 8486421103894734667822) (lf 630859) (lf 630859)) (node (lf 136904835915977) (lf 9372063008604333998182) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211591) (lf 7674593210272011567118) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204817) (lf 3219847) (lf 7674566193072293806102) (lf 204817)) (node (lf 11879702671) (lf 98963563118620) (lf 11879702671) (lf 11879702671)) (node (lf 114912858316945) (lf 1116991671688364084) (lf 114912858316945) (lf 114912858316945)) (node (lf 811059) (lf 124807858569286) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 8926396460) (lf 13288816710) (lf 3288473613)) (node (lf 12416622745) (lf 136347495825436) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 927843785336537146) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 16845832248) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563877013) (lf 139647037456438) (lf 999902482509824038) (lf 14563877013)) (node (lf 13758963909) (lf 123152013983788) (lf 13758963909) (lf 13758963909)) (node (lf 123709622460577) (lf 9371954909019137376334) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227941) (lf 990882087370522636) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952419553286) (lf 8926396516) (lf 14899871824) (lf 88859811120685952419553286)) (node (lf 12248998395249496195084) (lf 9298167915131978907694) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811051) (lf 1022425976460066828) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 122060555796494) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253521) (lf 136348368306183) (lf 999900282412793878) (lf 1253521)) (node (lf 1466419) (lf 927843783054671900) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 963882476215304246) (lf 679955) (lf 679955)) (node (lf 8121131061) (lf 1022424878290599968) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 95664222879749) (lf 7674638256163890004000) (lf 1204243)) (node (lf 12550824107) (lf 98959670804524) (lf 12550824107) (lf 12550824107)) (node (lf 136904298930391) (lf 1144016568390025274) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162371) (lf 1022435876628267088) (lf 3162371) (lf 3162371))) (node (node (lf 1279055281669775372) (lf 1116994971095728186) (lf 999902483180912688) (lf 1279055281669775372)) (node (lf 127007486173379) (lf 1144050653250650156) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598382910851810972958756) (lf 9371981935014948159574) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522863) (lf 999913475881435148) (lf 3522863) (lf 3522863))) (node (node (lf 7046897705) (lf 1144040757645852677) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 9372080992216517935150) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 936826794463068174) (lf 1663147) (lf 1663147)) (node (lf 3473755) (lf 1044919785878257684) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 7969714097152671875092) (lf 90119)) (node (lf 11879653541) (lf 139646433361925) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 1008905279020384308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 15234875406) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 95666571690012) (lf 990900779739562006) (lf 1646761)) (node (lf 12550840499) (lf 102262098051100) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1117004865827602486) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 124809469231136) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 1116988374025961518) (lf 7969822190140798730272) (lf 14161191059)) (node (lf 33539064504365) (lf 1008905279020367916) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950553) (lf 1116994970223247418) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 16846028880) (lf 3326211) (lf 3326211))) (node (node (lf 19193397262) (lf 1144016568994218042) (lf 108863462883376) (lf 19193397262)) (node (lf 8486466154191170060422) (lf 8264952088618760306734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 9372062999808240975958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 14765096972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3359083) (lf 7969822183543728963604) (lf 1335435)) (node (lf 12550758539) (lf 123151745122332) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 8265060178308352278580) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 124809469132820) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 6711115781) (lf 846764701211131936) (lf 42334217805837)) (node (lf 101716973740181) (lf 1035941170838618140) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587207) (lf 1135030259721961526) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050661371723990) (lf 15235055652) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3691192343) (lf 1035926879268028468) (lf 14899478560) (lf 3691192343)) (node (lf 2089147) (lf 927843783054671916) (lf 2089147) (lf 2089147)) (node (lf 138553499295948) (lf 963882477960216652) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 113256409186309) (lf 999907981544439868) (lf 12013838499)) (node (lf 14564270279) (lf 7896044228741662457902) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 1135033558256894052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473723) (lf 120956614983694) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3424627) (lf 828747003898298390) (lf 188423)) (node (lf 25841409253391) (lf 95665028186140) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 1008905280094470196) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 15234940950) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 783705509597364358) (lf 102263507337260) (lf 120958091477040) (lf 783705509597364358)) (node (lf 11437512781245968597014) (lf 1135030259721961500) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122609976631447) (lf 7896125300132025040954) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708208312) (lf 1022435874480783408) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3825410069) (lf 126450682740741) (lf 999913477492047908) (lf 3825410069)) (node (lf 5570601027) (lf 1135019264605519916) (lf 5570601027) (lf 5570601027)) (node (lf 193520556703776) (lf 9371981929517390020684) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490077) (lf 10335911948) (lf 3490077) (lf 3490077))) (node (node (lf 810740302977712260) (lf 1144031962022789206) (lf 14899773508) (lf 810740302977712260)) (node (lf 13758980291) (lf 927837188266770478) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129196200) (lf 9372081032898448162936) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3391821) (lf 7305739393590442262542) (lf 3391821) (lf 3391821)))) (node (node (node (lf 598057) (lf 3473789) (lf 6936714444521079078934) (lf 598057)) (node (lf 8781442908838841073806) (lf 112155286749212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229322191048) (lf 9372080995515052818484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023635) (lf 15235514522) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 95661135872005) (lf 127558114033768) (lf 9731956877)) (node (lf 1531963) (lf 1144052852273938460) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 963872582355566650) (lf 66526963769417) (lf 66526963769417)) (node (lf 1139548160517701820) (lf 1044959920737026108) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10403070090) (lf 927843786880041018) (lf 114360350015526) (lf 10403070090)) (node (lf 56630687899719) (lf 126450683117612) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 9298276019115222040654) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 7674638245168773726220) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 138547391594596) (lf 1818844) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1135002771931299886) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 1044959917515800588) (lf 2056429) (lf 2056429)) (node (lf 3473751) (lf 693636815919431700) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 6493992585651732906004) (lf 286731)) (node (lf 15637815465) (lf 1135043454465704056) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 1144013269854765108) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 137999045263380) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 102258473926661) (lf 999913476552523798) (lf 9597722763)) (node (lf 12550824083) (lf 927853678659469340) (lf 12550824083) (lf 12550824083)) (node (lf 14832787653) (lf 113257214492726) (lf 14832787653) (lf 14832787653)) (node (lf 8523800679) (lf 16845635616) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 999902482107170848) (lf 12013756563)) (node (lf 68723570860077) (lf 1144013269854748716) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930377) (lf 9372062984415078187066) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 15235481688) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 112159112331340) (lf 14765391920) (lf 2214830097)) (node (lf 4899528773) (lf 837765192095285294) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 1117015860944076896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 7674512145478718750734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3506539) (lf 999902481301864468) (lf 1597603)) (node (lf 33538393350181) (lf 136347495268380) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439694991) (lf 9150503893848021368884) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449731119) (lf 137999045279766) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 8926396444) (lf 122056529362976) (lf 112709673787531)) (node (lf 103916265447573) (lf 1144027563506122780) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 138546787418166) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 1022424878693253158) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 1116991671687872519) (lf 6936768495413189017636) (lf 5838921751)) (node (lf 1548473) (lf 1035930175722176556) (lf 1548473) (lf 1548473)) (node (lf 140202699579599) (lf 1008918473428697164) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178773) (lf 990873291277369356) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 113258758275150) (lf 118759872987196) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 837765195719196718) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 1135043453861691492) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 6125039686479826386958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3252619) (lf 936833394955386902) (lf 1237127)) (node (lf 11142328842871013425166) (lf 98959670804508) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62128917192781) (lf 1035926877187637300) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 124805576867876) (lf 958563) (lf 958563))) (node (node (lf 927837190347636870) (lf 113258623778860) (lf 122058139975736) (lf 927837190347636870)) (node (lf 66524279136309) (lf 136347495727132) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 918836586081779770) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 16845766704) (lf 2089211) (lf 2089211))) (node (node (lf 5973155865) (lf 9060614198) (lf 14899511332) (lf 5973155865)) (node (lf 14161600707) (lf 1144027563506122796) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 9298276018015710412876) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490079) (lf 999887087601975308) (lf 3490079) (lf 3490079))) (node (node (lf 30239321546787) (lf 123154362826848) (lf 122060556255302) (lf 30239321546787)) (node (lf 927853687049044106) (lf 963865985285799982) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893027) (lf 124804905664524) (lf 893027) (lf 893027)) (node (lf 3539277) (lf 101164599672846) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253511) (lf 3383707) (lf 7305658333195195957270) (lf 1253511)) (node (lf 11215841098488869093392) (lf 6711328796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322158224) (lf 1008908577555300406) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056371) (lf 1859738) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 837765197262700590) (lf 15570518120) (lf 10805715085)) (node (lf 1414163272303001642) (lf 918829986595848236) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 103972048137830297584074776) (lf 8486511182484352008250) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 210015244697710) (lf 124809335308356) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 102264984453258) (lf 1008908580038639674) (lf 14899527718) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 126451354222636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 9150593984532266614870) (lf 811075) (lf 811075)) (node (lf 3506477) (lf 7674674273965792755724) (lf 3506477) (lf 3506477))) (node (node (lf 3825541159) (lf 126451354222597) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 9298194936729743179822) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 124804905680910) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 999881590580625428) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 1144052852743716988) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551566) (lf 8264979113515059462196) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484301) (lf 1022408384810631188) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 112155286536197) (lf 14765178902) (lf 10403045515)) (node (lf 33538930286613) (lf 1035940071326973980) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564237461) (lf 1035945568885194806) (lf 14564237461) (lf 14564237461)) (node (lf 7986798647) (lf 1022420480512458788) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 918833285130780677) (lf 108862389141536) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 117653515976748) (lf 68723570810909) (lf 68723570810909)) (node (lf 2834514) (lf 927853680135880780) (lf 2834514) (lf 2834514)) (node (lf 3227913) (lf 2056412) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164750401552) (lf 1135019264605519877) (lf 108863999754296) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 1008901980485500974) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 9371981940512506298464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178809) (lf 990874390923231246) (lf 3178809) (lf 3178809)))) (node (node (node (lf 172037) (lf 3408241) (lf 999913476418306068) (lf 172037)) (node (lf 90673421238059478307651620) (lf 95661135872028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8191291231262545068174) (lf 9150512901047276126260) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 1022420479572934678) (lf 17114718415) (lf 17114718415))) (node (node (lf 112159850864772) (lf 138546786828293) (lf 972867689800990756) (lf 112159850864772)) (node (lf 846777897163571348) (lf 117655261069340) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441748119) (lf 1144040757645852726) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643491687329514818043960) (lf 1022435873809694758) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 117657945956486) (lf 1144013269854748679) (lf 8560081973902582349860) (lf 117657945956486)) (node (lf 1515681) (lf 1144016568389681196) (lf 1515681) (lf 1515681)) (node (lf 139653010940110) (lf 9371954907919625748556) (lf 139653010940110) (lf 139653010940110)) (node (lf 3293461) (lf 82472767504396) (lf 3293461) (lf 3293461))) (node (node (lf 55528357437477) (lf 117656670470230) (lf 127555966140476) (lf 55528357437477)) (node (lf 8560262142083443769540) (lf 7896125293534955274286) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 1135033558256975974) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 7674584203072756809742) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598023) (lf 3449251) (lf 10335993878) (lf 598023)) (node (lf 97318524510351) (lf 963869282075574300) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 1035926877858742324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 103364428587068) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 8926298156) (lf 122058408411196) (lf 3288473615)) (node (lf 11511308765289750265880) (lf 1117019159478976540) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798002144061571222) (lf 7896134307331279798330) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037500) (lf 1022435875017654328) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563877015) (lf 139646432886789) (lf 96768163708966) (lf 14563877015)) (node (lf 97926681079912863791333380) (lf 1117010363385823276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 1008919573745631310) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 6936714439023520940044) (lf 3244321) (lf 3244321))) (node (node (lf 56628540203047) (lf 126450683117573) (lf 8560262142076933308496) (lf 56628540203047)) (node (lf 59928820162573) (lf 1008901980754280494) (lf 59928820162573) (lf 59928820162573)) (node (lf 909387) (lf 1022413881831981068) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 108861181181966) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 3506559) (lf 96767089967126) (lf 1253509)) (node (lf 11879702697) (lf 138546787041308) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 1135009369000722486) (lf 5839151171) (lf 5839151171)) (node (lf 1126035161941164210) (lf 1022413883174158368) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14027071633) (lf 1008901980485435397) (lf 90170691190816) (lf 14027071633)) (node (lf 103916399648939) (lf 95665028186156) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885015) (lf 9371954898024021098554) (lf 16711885015) (lf 16711885015)) (node (lf 17114783967) (lf 124809469542470) (lf 17114783967) (lf 17114783967))) (node (node (lf 33537050976269) (lf 102263641899066) (lf 990893084902883376) (lf 33537050976269)) (node (lf 118211393167559) (lf 138546787516460) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 1117010363385938006) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 999902480764993548) (lf 3440943) (lf 3440943))) (node (node (lf 7046766629) (lf 1117019159478976519) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 1144009971320356910) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 1022413881966198798) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 846761402273595412) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 6936768486617095995412) (lf 1597573)) (node (lf 3154468875) (lf 102258474057756) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945547) (lf 9150422829054728552500) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523751535) (lf 1022425976996937748) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 117656670355484) (lf 738678310154043424) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1144026463994478620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118761350267028) (lf 1144031961552699446) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712130775) (lf 1022435873675477028) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 1008905281503756340) (lf 118757993938976) (lf 12147925139)) (node (lf 139100906021045) (lf 136347495350316) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305037) (lf 9371873843126332932172) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 5903597691702104670220) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1144026464464650316) (lf 14765457464) (lf 2617548835)) (node (lf 7047094345) (lf 1135002771930923054) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 9298276029010826690656) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309881) (lf 828747003361427470) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3506545) (lf 14899380244) (lf 1220741)) (node (lf 1433647) (lf 963865983540641820) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 9150548929844295155764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 124809334931478) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301985295) (lf 139646903238684) (lf 972868789312618534) (lf 5301985295)) (node (lf 31339772796967) (lf 123152013983772) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 1135043453861691446) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 1022420481317765168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214797335) (lf 113258623778870) (lf 990893084097576996) (lf 2214797335)) (node (lf 12685025441) (lf 112156897542188) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 1144026463994675276) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 846761401736724492) (lf 3293463) (lf 3293463))) (node (node (lf 88255274378863047984037892) (lf 1135024762163740677) (lf 8560226106682844512324) (lf 88255274378863047984037892)) (node (lf 647243) (lf 918829989012013102) (lf 647243) (lf 647243)) (node (lf 136904835915945) (lf 9372081023002843512934) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227975) (lf 91268994875406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335889) (lf 3375485) (lf 7969714098252183502870) (lf 335889)) (node (lf 16040468655) (lf 1116991671687872540) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 1135006070466281524) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 124808529657936) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 136348368306220) (lf 13959905360) (lf 5435957261)) (node (lf 16711622837) (lf 138546787516444) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 9150512904345811009594) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 1022424880169648188) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416458905) (lf 918836583665713157) (lf 103365233573926) (lf 12416458905)) (node (lf 918844288368394372) (lf 123152819290156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764496) (lf 9298194954321929224270) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309861) (lf 999889286625263628) (lf 3309861) (lf 3309861))) (node (node (lf 783718705347707014) (lf 136347495727109) (lf 127557308317776) (lf 783718705347707014)) (node (lf 12249124497688531386380) (lf 9371954891426951331886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 1022431474018287628) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 14765113358) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384593) (lf 138547391594503) (lf 101165136543766) (lf 1384593)) (node (lf 3691421747) (lf 963872580610506780) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 1008918473160097846) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 1022425977802244128) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 95666437914670) (lf 999895885037305888) (lf 1543675923)) (node (lf 12550824091) (lf 837768490630152236) (lf 12550824091) (lf 12550824091)) (node (lf 123709622509721) (lf 1035930176393625658) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 124809335406672) (lf 3195139) (lf 3195139))) (node (node (lf 1279055281468375052) (lf 1116994971229945914) (lf 8560136023695180660784) (lf 1279055281468375052)) (node (lf 127008023044291) (lf 1144052852273938476) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 1117010363386036310) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 8560226075896518934540) (lf 3211569) (lf 3211569))) (node (node (lf 11342766245) (lf 1144040758250029158) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 837768490630168628) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 1022431474152505358) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490139) (lf 10335977492) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p36988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c438487f926ae318c2929205185d4d5e316935590161bca9a9c70926454d460eb8250a69f0efc9a6c4750a294d2e38c8068a6931d5c3cdc84f0f354d1e05f8fe2a68b20a443187d2a6871fcc3cfc8030f3d4d0623a84aea65713cc99547118e221da299fc61f25fd497692e86eca67b14848f3533b905a178299cc0a71f114cde097909aa66b1a8c37d533386da474a998c70910c14cbe2228648a4bb21b443887110e12217c3fc925ca65b174436d52d1877a184496852ff90164bfc914532b88fe135a97fc7f70dda1c4432692fea65321bc3fb53238ff2218499153278322449a992c081010a0672405c86d10e21c44384885f0ff24c8a386c70d10154a76034929d05b14c8e28c85170ba2194436a5321821204e298fc61f24a54b36585861306321b6c966885f0cae1c443fb8516a59b184c966531d8902120c01844db851e19da26ac4db0cce135298dc62d24a54c661e683cb00614c5e36a87a3262b1a3c31286eea62715b42c453118ae218cc1c086a50b354c3e2b8857503c14c0e98185e0a61b145432d85e0a6171c4441385e0a6131784125882910c61dd2983c6dd0bc2217c4378826a60b1ffc8f79252a60720bc28a93018e1a1ffa97fc85f0da94bf630892f9a5f21b5442f92fb8e221fdc43691f4a5f30efc315864d0ca24bde37692f5a5da1452979c8630ff14bc61e483c700614bbe37692ed88da1fe2975c02d02cd4ba640f8872a5cf15cc2ba8030a5cb1a4437647cb907a1f2a373c5230c2e1b9a971c609088a0eec05383dea5c3494c60552df8c8e4b764308863106d4b6e8fb8834a5b3182496086470ee64b5e4378834a5ab19fc36a52d388ea04bc25952d190e21c243fc886d0e22217c36a86510a294b3e30f86eea59b1b6c965c85f0e2221b437652c984d619223d1d2a510d91df61878b0a8e1715b43d187a70e121c2c3ba881d105a09442c484110bc11c3e387877ca58f161c962c777103f215c40f52c3843a092a960c21304d6092a8fdd1fb0bc14afe1b68588a57b208441e87e6a5771bd4951824aa57320f441652b78ba6177c3248243082d4ad62ef8416a56702fc0978188a5630874957c28305e14ab629086e0a55714541ef92a98fee21bc3e252a78fee4a96437885e8ef320f43bc52a38ef220f443a52a185ae4a7e034929d8f3a1c664198718a5370d241c25299808207fc0d181c6a52f0144100825903bd4a56398885d0ea94a4e08381050ced4a461d2842508d54a3e334867509a512d625a84bb0ced4a3601f815b01114a2e2c683a924f9163e2b8858f0bfd070e0d182b703854a260d181c4a50f014c1a683c507054a16216834d07054a0e31983c50bfd49f6028927ca503040c0914001801e00040fa81bca4ff040c0ad8122a4fb078c0178386a4f7132c2628676a4f30e94211846ea4ef014c1d48088a4eb44a4321911ca4e70cd488052718ae21b3c3508676a4df0bd40b240b1807a02c23adc85d0eb549b60ff80510346078a935c25924d3014410081e48f77216c3dd526788c60222932c2f103121e8c431874ca4c7497c28c82eb0fee194c930c71110be1b7292fc7a10f521c44386885f0ffe497628b85190ca2174436e525b817e061a92cc2ef24af197c28d525585c20b8c04452538d261bd2928c3b30111493e92786dd10be1c443d0884305d21774330524f8b9e174c33082e9249b211c42b87a4a49749148f94f7d814e3df2924c86f0f41491e1789245a4661bba921d23b0a814906437880488db1c24438446788ce0204236523f88860eec1ef523d8886151a91cc7a30f521c2438688710ffe1bb42eb8518a457185491552218ad61a0c3079220a41b0a1c15d51f58c560efc37686570a2947ce186821705d91b8e16f82b68b872b540c8920d1b6a36e42e191f31b6e1b3491c91f50dc548ee8fb8804a3eb47d467f86171a822dbc053831318ae0b7c14382b7022a32cc0bc86930e921bc43878878a4732b540c88db90b8647cc6db86cd0dc62b544f886171a822dbc88880a71ef203bc05b46e58d9a1b9291bc12f030947d61868b6ea3e747d442f871110da47ca90bc6810c260c5436b45c39b72170c67f92370e22217c18e8db7060a485c36d523790da47cc6dc521d85d6194c90e522fa45e1c4442f86d90c9a194c378923585d648ce438923190c61e8a917c7a110da48b617586590de1170e2e187a30f521c2438688710ffe48a2915c0a7047948a637886f30cae489e2eb851ca44b0a0417452238d9a1b8a910c1bb0afd170e18285c305d5487e2218540a43b0bb42e986d6a437217c90cc71110da1bc290bc61316dd484e3fb87f90e221c2442f88710daa1734376520d9b721a1c378886d10e21c44384885f0f461fe49098beb241e33fc906831b063a2dbc62b8db70c2619f436a520d9b721a1c378886d0e22217c90691f51b6d483e10e920f0a2d48369068d41242b185c36685250dcd47d68fa8b6ea42736e434386f110e21c243fc87a3064a33fc28c85172423177c907c65f05e148366dc920b8d0e4826378920790e21c243fc9205877a1462900c6f110e21c243fc83bd0c2a4804901c65b0a294806316821323ff1bbc8fec5e110e247ee4318828a3f30a0c17751f790de21b28fac6130db60c6456a51f3996647c634986f0a3df1c3443b51ed814e05f22e1c283196517062e080870b85) (ReplayFast.packedGroup 6 0xf149688c84a827459c83980e5282304a4950540f973632646598389191e033405f940d86da3f5a7e3cb9b19663b748ad8edb1f8e079c0d485ff28120f1465e8c8525a24fa27e0cb9b193232cc1c48c8f019a02fc1b68fc08dfb1bf400b4fc7973632646598389191e033405f836d1f8d1f96a03859d0d96137c659858319321a545cd9409197a4fa443988570fca11d4256540b832229caa04c69b0d89501e6598cb9280b16846555403818e0264a00c09b0bfd218643188610dad4ffe358885310c6218436a517183ae169c8b853fd83ae04bc83953fb89c2424a9fcd19323161abc8bd434d887a10ec1a68386a7ef0e1c2b9834f0ced4fd633b811323dd4fce88891ad0a7e46ba8f7c5f723dd4e6e0a4803b273547be2fa80a125cd1f6631285868deb18ac20b86f523de1f62210c0ed08424fb29f8c41d069a0e129f7c6650d854fb604d80c8a7d701340288266846f183c0dd8236a7bb4f7402984d4a7d318a434786f4a7cf0eec2218416a7cb1a3c3488d7aa7c71a7c36353e18d3e13dc36353df8c5a18945f753dd8d3e135426b834f07094f6e23f849ea7b305c47a153d782ae055436353d5891e19da87ad0f520160a6488453d38042008c0b353d18a161b0a9e7c2df05794f2e98a93b3a3ee203a9b1c56d0c521a5c9e548db91b6231446088c70ada18a434b81d7043a4eca2a4c54926c621829e6c21724c14f2e0eb8586a54b18b495253bf828e4a823d0c03f00864efa388c7110f4112de25b86c6a79321bc4369314a78f4b1412553c58ad6203c3c2857b053e167416586c4a78719fc30586d68edb20f43b653c1a28a40c414c9194a77f141c2514fa3807e0104906406b924e006c00c806b003e01ec295852d02de0e1c48e891b017e0db47d153bd843a48929b5c4750a2d4a9636b92a526d51f5e41e87d6a777429c79fc1711e7d498617492610f414e8e01f804127454ee692291f8a76f0a4433b53b5843a0ba240ac29f102a20f43c4476b9026215c3b553b38b0e4e1c17453b18ef21e9a926d24d0cc14b1e314869703ae4b1c127477390de1dca9d7c1bb1d2d4eb60f58eb8a75721bc3d082e8a75300fc021849f09be15029d3c3bd08ea14543fb886f100a15029d2c69f09fa1b0a9d1c2df05714e8627b84d2a73f20f440a539d8a0e127a9c2c6250b091c5e427871700d14d969b28068a6f701a49bd81bc9cd7204c42b88649c5f09640f04df19be2060471784cd1cd54e0e9c293830d8d1cee42d873aa707057c9c1484590c62114330539ba72604649ccc7ed0e632174398539786162caa9cacb0f06162cda9c9c39909e11fbe3f7884f27231d5c0cb538f82ae04ca3c7c8570f1d4e36341884790ae211c330538b909e1fba395c85b0e554e26347862508720d8437a92e90b094e1e9b687a6a57b1a5425692bd0b091c8642e8720a70b05849c1c0f501114e061d886c2a6ff062c1a1537d8a1a1b1a4e7c9cd139e02229bdc75b0e294de69b68788a6ef13c438cc0690e321fc29b2d3650e2d4dd63f79365909e1f7a3aec84f0eb927b64f589ed01114d760768088a5c3058c04452d78da205a2956c4f709ad490634884750a2e1ffc40687a910ee0bb40b5c5d90de905a60b5802502d147fe176851d8f561472624c1910a8d30fe14182f10a2e1eae3d587af100130de2a38829a4821fda413c69926b91df636692ac86f30de460f87098e120c9c63245e7825e1fec259846d90ae1f921bcc77d18c62c2c10b8617185e317430083bd0bce0de461f8827186e14bc632861f25c211b4414482786f230fc3be8c630c2e30bc1de8b0b042e314c2b58c5d0c0217942f18621088a4d142f08361104e21bc41a86450b3a167c62c86a50b250de63be8c630c2e30bc1de8b0b042e314c2b58c5d0c0247fc6328379189230dc31084452383178432292d7104d3126300877d18c63174629856b1616085c30b8c2f077a47fc63284750bce14b4624844f26c90de62f3877d18c6185c61783bd1616085c629856b18ba18042f285e3125a16742cf8c590d4216542c9929906c24d1461b852d08460de41be8c4906be113c8e0857722914d1631084450bc24d14209482d901a1f622f3c77d18c6185c61783bd1616085c629856b18ba18042f385e3105a167c62c9375187e47fc63286a10df54dd63be8c6318ba314c416859f18b2167430b85e50bc624b435285950b264a641bf837b06be4dce8e38577229d20b63be8c630c2e30bc1de8b0b042e314c2b58c5d0c02179c2f19373187e4cd4632861f0bc220b441e887525c14dce3be8c630c2e30bc1de8b0b042e314c2b58c5d0c0247fc9b98c64a3ff187c34891fea6e7179c2f186fb0d4217048f553718f5e1eaa3bec77d16154dbe3c8936d907a20823bed36d10de217c3be52b98bc24ae43d3536d842e0c3c3d082e90506302a9b5c86d0f424da6377865905d14d9e924885e8efb18043be86daa6cb297c05392aaa6c7218c403536190be1f4643787d0a57f15b495f535f8cfe182c98b535d825e0b229adc36d0b094d6640592288e131c241928b88a59b025c0b3523f8c2a029c91f470994be1c24316831d259a318a9abc3c508014c361d7808890531fe4414930c8e1318b437988710e124d5c9918c62a6af4d5c31686f310e21c2441486d10dd2180430b8c2f1616314c1de82130ad617829abc62d0de6)) (q (ReplayFast.packedGroup 6 0x1674107808908ea034407586c709be21741b0836706d610e41dc83c5269a32143fe87fb260218449b6846d0e3a161c9a0821f0436074c0964823996618a405f882325831674a0445898faa11b4256434d81d60332094c6a90a8632cc64c8137173618a465e93e910ea1de41a681290b3a4b02094cb9b129225348d091dd213607f419c839f0252162489392a101aa3f8a1a6cb9b197a32cc9f4887526da150c64c86950c5215b44a7894b0b0a21341b08c8f069a4b64044820f25834b0436552d981ea14d428392c78ad24b4428f8c84a583141c29a434d973632f465993e910ea1de4314894f0b120d3295ec21310751f9605d9258869b0d3421bc5f1086d162613480b926be09322a1c94f0b1232646598b9b0c5215b42a1894f0b124af41eb8cb9196650143f25169a2d2160c8e64fc1a3421abc8f147f786920e1a3f2ccb3173618a43f28c8f017e208a3f2c94f0b124af43fb83d719721b3464c8b9b258214b47e08ca30a26138478791e50b9201fc10287e5048a45a2960d1eb069a3c642e4807f10c51fde4a787f6904732cc64c836d0ada2134411882d26a50f5e34d86c70d8a167464c8cb3173618a42b683d70a87180430b8c85163a084c23a83bd26050f5e26f8c990d2a18a42b692230dc20c1423a885d06da323c31b86fb0a96328c2928c8514e60ef40c885150ffa2004994936d0e921d44402858702fa061c2a183d7048e20ea95ec94f0b1248be6598b9b197a4fa443a9273245d4ade2d086b0a4e732cc314856d0c02185c6428b1d042649be1de883a825b04a409692598dfa1c1a917d223063a0cb279fc68327891c2e317870a9c5f0eec9a24df18c5e4ada437c2172829218e026940290bb15b495e485b9be2393242bc3bd24b1215613592d8838701040e1484f8ada4b1a426c69526b5212e188922e8fb315b43ec44b78cce12da424c1731e7d210e2b69384907b014471748338c464b02415c33724e5206e048926e8af315ac2bc4117806e045a2c2c56d0b0906fe01c81be838300e40e041bd807206f21abc03b06ad0d5601d835486b300ec1ac40ad806a02b2054c035015102ae01a80aa8263011c098411b806e046a060c0450181076e02481da83b301240ec411d806e04720eec04903b9046601b811886e3012c1b8437380960dca1b7c04b06dd0dd602583748b0f15b42c3474390c61d0a3e3c8630f8d20464318810901b21bc41547c190de206a3a5c86f0e951c0e41987028f6f20cc3db476590661d92392c8330e491efe41987c08e03213c38047b5909e1ed2399c84f0e651ebe42787be8f2b1ebc3ca478b8f5e1e2a3b8c7af0ee11d463d787508e931ebc3a447e9901a1fa23e6c80d0f991d3e406874e8e8f20343a3483b907a4cea409c83d1075200e42b88548f0f215c3c347b990ae204a3d6c7ad0f711fd63d687f48fc31eb43f047c38f5a1f0a3c1c8030f051d9e40187668ebf200c3af46ff90ba1bfa3d9c85d0f651bf642d86fc8ec7216c3b14661909a1982418c84b0cc120be42486609057210c33045e19062178238ec82f0bc11c6e41585e080d31c7403447158e3601a2389c71500d11c1e3898068802f1c1c00b47038e06005a382c705002d1c0638080168dff1bfc00b52f785d6197c17685df0cb2176497b47f990c61fe428d457b8ad615ea2bec56b0af915fe2b5857ea7e3014c9f853ed809a4fb29c7c04f271d4cd63679334a83703c4058529b80a64a6a990c04f26411b9e36686e6a83318ac972528580a64a12944c1ff251149fe01f927ea51708149455281807e4a02987c0910161077e02881de83c301440f041e380a2078a0f3c05103cd0e1e02983868717014c1c5438580a60e121c1c05307050e2602983888df71b3c37d41e580a207920e2c041038902d601e80b4835f15d40d743518ae60d42091c03f0245032e02680ca819f0134067459b8ae2166a09ac04f026904e60278138826f013c09b40cd809a0332063c04d018d032602680c8816700f405940b7807a02da099c04f026516662b885988b2f15c42cb45958ae216522c9c5710b25072e02081ca838f01040e341c9808207221afc04306bd0c0e36883028dd31b3437446e18d9a1b82210c04d084121b6028930e8b1332ec2c4886d282f2e6c58e8213282a0c9c6395415861e504e92f82eca80f19e436a486d99662e6c65e93e910da21bc42f8601280d504603f85c4a81f08cc1178f60a80f4b546554589996632ec2c487f726454d7e1098b1c8dbb184c34086dca6a70efc20d47f7993232cc31b8389191e0db437c91d28b1332cc65d85890fee4c8e65e921da6be32aa7e3cb1d242e30223fbcc990fee43243ffc32702d11fde6598695173618a42b687f7048a161c9a9881c8fef11d41938c730a2e4c8c3fb87ff10c621bc406874d10be1ea40c38fc724394dfe18283429f8f0c149bf4fc1997232642898ca309c2462a3f2d40f1972326436787e52806144c651882189c23f6a3f2c6cf0a5a1bec1a686652805162665d894b0fca501c2c491571d9e3b340f2926d03ce06a403f9139005e17fc7e083c519560d7c2bb91848b131aa464c894d129204dc0fd858900fe03440f2916722b641cc1cf94108b1307ec354859d1966326434a8b9b0c5215b44a68949026e3f1ca079409197a4fa443a883d104216241b083952826079c01380c70872) (q (ReplayFast.packedGroup 6 0x32cc4a4894d234213fc65c85c923d63f040fe85ad02c2055c893909b030243b47f18097018e097411f919101c209ce38a878304e514267e091ea86cb4d1c094808319660d942968529197a3264312931510ea21cc9b6880309fe32e42e486a70a1232ec3668cab28ba168409c8f1d0a23042c08686768a1314b465e931510e6200c43a936d0c4a14a464c867925a2321422d8509280a4b1c0a9882289ff4d1c09480830a22510a1b2d347025201f40418cb3191e502c65c85c906ca32641c4836d232e475435791cd02c2055c88b908b030251621b2ccb319721a2409d84ff0a5632f498a8875273e4db465594390cf61684421836906ca518ca248cbaa8c714ac65e84a50a7a4bf430584eb0af21fb43d98354a8c34a9c36b54378c261b5aa05d34702521444363869b04e214ea9a3c12919464d1c64c943728c232e427091e302c2502c893546181061434a21c5c50d9550de9a394372883326423a8ca3197213849ad5437a68e14d4094869b26f94d6e5398829832220a29a3ccb30252020c03e8271197217241eb8cbd262a21c4979943687af0f5ca209431173603349a38c8e87af14bc1948c8f19662e6c0f280cd017e3efc7e78fe50b061abc7eb84b91fb509c634f85030d8d04a6659812926b609c41948cbd07ae04dc64c943521364c5423a94430952141c8f143d784e24f84a1a427199660f5c65e827128bf516c64c545d997232cc65585c10cf61684411545ba62a21c49fcd2f326d51fce30b86e084e332cc1eb8cbd26b604a49f08cb90a52323c252931510e24cc4439880310ea4db49cf868f0a7a08fc4a78949129a252c13b9449197619e4279940510861f6435986b106ca07bc0a784eb0fe61fc43cf87670f064d2c16a81d901a2485c0cf808904e244e410593f8a8b33f5c86e9457812e0322a2ac55f0ac603dc235545388b60f1421a54518dae513e953936aa89b18e4a25c69b0df5512623f84f30efa148424d86011956511e1a9867b0b4215e2a21c69510ea510c439427784f209dc0445443a6da11b442184ad0b3a137c365535ba6b650d49ad8cb32886074c65e931510e24bcc9f08c99101632eca1692c1190951161b08842a8874f84a1f54418c724cd2a1fcc8f19663264999c389266550f60b490e2a87332e46598cab0b8216848f2535ba6b650e4094543b85020bc28f6c19123d920a628b88290a8950e61948534a6b74d6c659852f197a4c5443892f327c232e4a1bd43719764d16a169344a86f21c499886790a861b529afd42d190a488c5398305032205f40538b1ca6b70f5c29b46f58c221b521ebc329025304a45cd8cb307ae4d6c37a845b190a4d7ca1accb9196632ac2e085a123d550ce33c942f8c224b04a14d2a70da94d7e314856d0a5a32f49f4887525a232ec1de877d0c024d7c41d540da6ce0bb237ad35b025211045cd8cb3191e02fc37a8cbd28463f8c2958c9907125032a11c0ed01994d6e1eb812908822e6c6598ca326b650a4a179423286318dc99a542f994632e464c851309c2478aa14c44128522e6aa16c6170a4a1b82a15c0f7033950a66519423194632e42978c9909c211d42a08807284b4bcc28b535b99722e6c659846f191e01fc07680bf03ca17247e78fbf1fca3f8c35785831fb63f5c20cc4b90a250f5e0948441173632cc1eb8419197a4fa437a8c8f08b6321419692d119764cee290831d0dc90f5e0948cb326760f5c0e98b9b197a4fa443b870d194611049ad43d782524cec6518441173632cca128cbb28520f5c29a54298d3e14bc3638cbd09be490c9f454278e1a1502a12c129194611045cd8cb3282e508e65e93e910ee1c349adcc4914e54cee6518b9b08de323c07b80ed017e502c7da52c188ea48be1de85148deb1a3c05f83bf0de910660948b9b19661a6c9ad8419191e487631b852d0df5106664c8695088218a405f836d08321f5440f92c10b0904a6094921d0d462e6c659922f1972508c297852b191e328c99d80bf197632ac2e085a123be3f9422180cd019e039c64283c90c2e1494203542397361bec31b8c8f017e3f8c067809721d94cee9178cb90cf232cc344921d02522e6c314856d1956170430585a123d614bc64780bf077e3f9436a80cd10ce03ac9b6933b1075508622191daa83f081c0e552738d4649caa0ec20f0b8949ce2f186fb0a5e323c1df92730ffa1462a0ac3bf0a29500e400875114e64f160c88186a70b042c099535b89fa4f8a9a9c02d02654c5e0848132a43b48bc65c8b9b197a32cc9f48875243a18049398cbb0cf24c5a90ecb9b197a32cc9f4887125e6487465d86e10a4a4d169028c84a43b32f490e8cb284eb1c543c18274a677161c1209192a5b313542698487026548be9f081288a87184c58e412999662e6c31481370a8604a465d922f07ae32e438e8cab0cf6168499d522f825248bc65d41298a8604a438e8cb90cf204dc6598b9b0c524b64a02933b9972326465991eb213a4cec1b684a9191e47942968512a67732cc64c869523aa16141c4936d0a5a216465184e10d614c0e10e82f0a5b319e46598c99026e2e6c3148cbd27d221d4439936d10065014411485d840e071a411c6950b0a1ac4254909c8e3b083c2e4436b8302449a0e9c69b025b18dc37d41298a8632cc64c8695173618a42b6894f129225344a581290d36208c64786372812) (ReplayFast.packedGroup 6 0x14b465e852926b7326434894710de12e6e6518107025218cc2b88b9b197a14d41c086a508fe164c2cd859d282e32e4a4b8cbb0d9a19dca4d84d909be5264328935aa93708140858133010a172aa4cc6870d62486442854978d0e525633c921326b1505e23f81070d4a0e04a4584f727c213640aa8133021239c25cdc52f1932505c65d942d190a4b0440093711735505e1949416a92747dca48c5150bae1bb2256c6c30b26137c1b084aca91f1674361548d804e0a42a45c69d0ae20e0423f93e109ee16b25cdc327065231cc5cd821d163a0bb41868a72a90b16741b08592a9074c0428b54758f461b5aa39c6350b2551b60d381c6a8c70d241c154278dea110ca138868a80b1b5c9b382eaa58f02fc7e74129a80a326423a8c8f077e4b1c65c8129197619e4655860b0daa517642f9459a652146aa23c7e9106104a69638107280a14ec31886a10252511ca2c85210dca518c2c983a528b9518e1d9945d866615a23f9c5230fe5516631886a1074e0ed42c95447997232ac33d856b19321a2c23a8c8f077e51041c1834f24e209f442387fb0a29510631886a10b36164c10285caa58f041ca02853b0d42326423a8129191e0efc65585070d861b1c2ce92c719761df4290860128821b92963ccab193211d464783bf0a2a19fc96354458a1e16f43615441963a145418287fd10024e7c9b894410ca61a0c604831f05d631caa20c57b0af206ec1a98c09055e128aa02c129191e041c2b8852b0d4a32f4315940519721a1c3768875195619ec655939f287232ec366847f09e61df4290849b093a19dc30086e506a60aa458e857f03763022a02c129020e1a9427e86c30b7a04a427e8c8f0a5632f408386a50ae21b1c65594052873182c97c540599761b34a02837f098a252493d543588fe126aa02c6cd020e1a942b8847f0b594d1629086e48253323c0948536a64f06ac991c20503bd04a60948ca2a58f182ca14524f90d21b52659c1ab03bd2526a16835f093e056c355d293054e048a2d6c67709b2042ca2d4129877e0ca45cd80bf0b59041e3558c8f020e32cc0948c9928b250d2094c6ab191e041c094894928691aae0839435077e1aac6599485193211d4a1c8cbd25ea4c524a6c3170dad2526042869f0a020ddc96c46ab9946041c0948085010229cc0ce932689f70d541dbc7ad00d1041e65983b71932041c27d852d129113ee1db8c991966323c27d92c7197113ee6598107076e4c8c64c4107876e51041db8107197604a464c85350d362534a3b43d7874e0ea436143b7820e32ec0948cb312960edc29584fb197a4c5443a939f195611fc3be852128e6180424d944719710ede0838cbb19660edc2978cbd262a21c49799344876f04a40838cbb1966323ca418cb91946021c040894b0a6e1a8c27a942d28ea321423383d708860b2c8ef91d90d56518a083c129010a32cc92783b7193204dc0839405191e14b465e8625262a21d4439936d10065172a02ccb919664b1e313856d280a1fe44264107876e32649278129010a32cc287946d197a4c54a22845f258e153c9688c8506ba128c24d81070cce048c16f9476a88b32cc1db8c99249e4c8ea36853a876f493c0948cb3129614a429584fb191e32f4347931525fa21d4642936d08c632aca39835d197217042d09445076d493e991924f288152264318438a64732cca44852f264552266478537249e32e433c8129010e0204659894b0d4651d41eb82cb28c551d623f84f5010e02140409474a49f04a4659948519321a5429a869b28ee11d49275487a6621f8aa42c1292907252ca40c69f0a02021c042808108fe4f44a3ad277075e51d2a3fd2f3258151ce34f850f010e0214040847f27a249dc1d784d928e64e72a3ec2cb056951ee9808830a8f3025c06354778a161b1aa3ac49f09b251ce08081328e874cc4429412982521d0ca1a546b88b6147c2af545f8212516e0aa8132a87f4954a3784610acd4f7634f93dd02aa04cc96c802d070904a63a18cb302523264a1f945983a62526a2d8cbc82532524094535f990a328c6478467088647723a1c129059632cc3a1945f19721a24a2c8cb3059632e4a358c9926be14b4647838906da50148ea546b8d1214aca2cccbd262a21cc4019458a8bf1d0c0948cb328d63264a36945f197951c643892f326d63262a37c19b24a951b62969439191d51ae34f84fd28d31b0ca33c2110b891d0e0948743197a519c4a48534a8cf32cc98a887310061a3c1658cb928b332ac939c67b0b421aca4a4c69f05c225223a1d2730e8651029afc2110b9149ce3a18c9924e632ec4a68128a4e711d465986950252493e16f8327181231cc340830b0502493a3a1c1290a5e516465d942d190a32cc647862719460ca45cd80bf24e64f9c9af87430fa5519640187faa8b314bc64782cb1966516465c867928c70efc28c86890ff6200ca0286b2a8b314bc64783bf1f8f3f1ca24c85f28874ca428c4fc785be3f1aa1cc69b0c4e15b43fc884d0b3a502e28386c28ff30efc23a87f91039500e290849ca68f11b43fd47838f061c52922c15b02454736a3085189f83491497b494da85a3214960880126e20b7c194832718122e6c6398a7306124ef24a4c4f70b8a1b0a411c1bb1e7d1a9e04b80ce8b5b500c28c44ffa526048a1b2d129223e1abc885412986ca04a409d807d0106)))) (q (q (ReplayFast.packedGroup 6 0xa12a83c62d17d5541634e90a6850b360c23a869915c2145c3fd880126024dc443494fb050a11d428b87fd26da54146e186790a3e50bc6a65505a14e0b7c34e86cb1b721674192936317ed540e34f90a6929b1a044a6412b830614a43ee8107025637146b194f9a9fa0efc4389259a5e61462095c1830a521f74083812b24b23594554884b19b949661df851910024c049b8887729fa2b84142d4e51a1504ae0c185290fba152c083812b0ca24964a7c880b050953e61df8519020e060c2a587dd0a5204ac328930110d221dca7e8ae10a3e353430886d706322de292cc69f214e4964980851f29d6146292cc86910ee0da492994fd0b9a2aa44a68c3486d32b8463083170a3e1b5c3088d4c8257041c28b87fb260221a443b94f902560a16a7f86f11ac904ae08385170ff64c04434887729f253f46e18679020e145c980887729fa2b845058a07077e20043a887fd26da1f5c3bc87fb064a2fdc05f862f2982532c20d8189031a063c1c88361024a04aca8086a51b72075c1b493630e9609442d78285043e4962a80c47f09b153fe349868d1b8553e634f90a729f253ec92994fd0baa30d413f8681108d53ee5708c6104fe1a0418b94fb108d53f63159252a9f319343498ae118c20c5ca7c86d68fbb060c083852b0a5a1f746c08d63025e1a6423a83bf0a2a1fec3c7846d09660d841b68db70d4218c42cd8327039a342414182c8a9a31a6c85347dd8fba041a959c28329a11f76193851f29da20043a8937106521f74a728cdd19ce4acc5d754618c225182a7dc5cf0dad429e16f86c6940b04bc1b684b2839f05440994183a14e14dc29a8183017a3712093c80126024dc443b82f10bb2494a05ec1070d26366c5008a05081a149c56f83d1032202f46e091f110e621c443b878f25e61d3c38685170a32061c0c285470a8a197c23e847b0786036409381ce817b0f44083840d094a1aa48f888770e9e1c340c381850a8e151406c81270179060e8538537030614d2a7bc6930ff64c0442388770baa494a9f4d3e925d24d8aa78c6a50b294dbe9b782c28e9715b434b8846830702ec29340bd873a115c9ba84ec81770f4408394f129ee1a3405e80bb065a08fca798ae11a160c440c140bb864a02ea05ed4f31b3902ee20686790d1a0f44a798a0714162b845fb819129f6219442f88690f1e1d2c994870d030e061428c85171892151405d80bd024e04ac1e0865f039f0e7422b87df0e2e1c0416881cf058553ee36a94f98c262de2a78c10727c253c416f86d129ea31845708d0b04fe0c24a6454f79b8653d634994f390161bc2a78d3e109ee1a7ca4586c328ce520603d9480a57b18bc95e5449a8921b52a77c59d0b2953b628c8517077a11d469354eb877e0ef468c54e985060bc42ef8518a9cf1eac28c54e585060c4417554e3862e1a0436c54e1842e0c3c8fc54df90061ad2a6ec0bf0c5e0932a67c283299d536e406885ea9b30a0c41353e7817e18bc9f354d7a88e12baa6ac1cd0b35534e33c86f4a9a309fc60e54cf987e145c2ee947aa99b04bc34c9340a9970efc05f862f082d52eea60818519ba04bc2978ce6a14f0c9c0b494bb214d531e14182eaa9770c140838333065252eca6381912161532692f82eaa98b055c09b50a7864e05a408386f70652429ca5d94c521b1531e6cd8bdb296a33c2a62d4c51b360c4467854c5832253145fa8d09043a530461f8d6308ea14bc6c054c583220c445d78d07298233742978ce7298711d42708828a9830efc05f8519030e52fe3a88800a977291c54387dd256214bc3d48aa9296f4c04a59c3bf0a31429e0b48107296652dca5c94bb0322429ca54833727c21b1c9be90cb026e12540e590491fee42d40978299187952ee6cd925f297552f60778404a977311c5ed93bd19e152e6a5c8c5f06123422a5cc31706223072a5bca5d15be291c543830b296b497c95854b385be1b143638495056e52c615e8289295f082c0e247dd956e291c54386fd88ea06d610e8c3e8307064433c86d910ca217c43487870e964ca43a3870d0a2e14640bd817d1892151432f847d08f60efc1e18037073a037c27484570fbe1f6c3ee87330e561c8408d80c1015a0b3c0c1829f008e06d437e54ad878a14caa55c20303c952a603f80830339529ea53831706262ddaa53cc5f06322c22a52c15f2947067403f82e4a94302041af549f88fe1272a4ec07d08e1526614382b6a8ab0bd40b4544582a604ca9b2c21724494cf61438676a597085c1774fc7a6ca115a64cc6872595323e30592d4929f02640674543844e4c72094c0930161041e0948543020e4cf465d4107820e04a4a4d8cbd129e150c7e38c8f29323264a1fc6a5070211fc27984d29f8f150c0838129293632f497e8c850a3e479a4a7c94f1f8e32eaa0bc15f0111253e2a1810702521a74a22894f1296505c29085070abe158c36186c708c2057c2df8088a82f1a74a2287f30a42141ca2a4fc7820e1a742a194450252253c4a58fc7191e141ca1f86c69f8f1a741df85071f8e1b1a9afc74702f9150e0838129293632f42a18cb90d0e525c65d942d241232129add30110ee1bc22a1c1070252150ca4d8cbd282e4d6a2a1d49b197a323c9af942d1976150c97c549b8d4218c437d5499997251c623a8691259719e4909d2130a2a17442eb8b9ba5961b52094cb9b0252) (ReplayFast.packedGroup 6 0xf6aaf1d415260221a436d55e1825e415aaebd5d7149a194451b8327143228e410b8c3eabbf194c32686510f1e11b416284af0596137c363483f8f9a20faaeec3210dc9575eaeb864d0ca248bc9808877259e291aaedc3bd07b5576630f8607089e1912aebd5d7149619fc52155d7a85a28eaaeac61729e9574e10b8a18ab5f187c34385b12b5a1bba2a1c6752b42150c181535788b64d5a96ac60525aa56baae8c87510e64e7ca3ec8030af61acc0d8947cab9f19a415a55cd8c0a1b6aadfd5bf10e928162368a04ab5f1814ad786daab97204441b554daa9a21caae4c5b10af6570c35955c788fe144aae2c5b10af12e2633c86811711570e408885290831dc442055c186221b6aadfc8130c8d56f63498a36ab77181436a55b98d020c2c36b55b7a5b61bb2adac6052b671a0436a55b18c0a1b6c36a867f148656be18c8af4ab5b4b6c32245c38b863652659c5bf1966166a086c10d271d56ae233847101da10fa086c10b021a1aee35d8676aa530a640de5287870e0e0c94395288d7f055435f95a98a2204d2ad3c08f01ce02c2ad2c0ff023554262f185f10809102e2e295090b95100e20585e90805568e1ff83eb0bfd568614682250605567e08b82d52b3b1e7c39b559b871e0d1408c958106a956660aa820305c9565e1f7835eab2b036c01a804701fe1c4c39880668fdf00ac013816c80cf05c408c405f80ce018c02f87ef09d5564e1d4858d0b8910f61a28354886f10dc21e55918a7e478a394c3550f5a1ca2ac7c0830a25563607c8470ab1701f42895169a2d24792ac4c3f508e1561eab78470ab0b004c0ec55838bc617c420355818f5a1ce2abfc1610a2555f632191eaaaf7021c03f846eaaf3167c1ab55778d821722abac109271d4b7e30292deaae70e5438b5571825e54bc849556f87ce0fdc2ff556d83ea00e40238141269555ae10883b50d82172aab4c5130d3a19daab3c48b0ced55960878676aac703fc08c55618556048a393c1ff03bd0196032806100ce06f43af87370e4e557e08b800d015155762608134aab7108c2668382aab302440595557811a0302aaac08f01ce03229b4d1f724924da2aa9c6550cba5546377923305d14b7e96f86d4a61b010c986554fa69601a439e87c3026200541b74e15806e00e470a554d90061acaaa5d31d093d5526346868b1939551e73585789f63038c06c8fb0aa8b00dc01d80392021550e1ce8f02aa8319a433a84d6aa7f087412647f787461fdaa9ec80310e554ee714829b1d4954e634994c0aa6f1bcc91d8546aa6b0c64a99c6130db554c607780b6aa5f054c09b552d866e4652a95c0e9019954a631985feaa4f02440b3552581ce02daa91d2230bd60c0aa90c6790db1547e1de83e0aa334d2ca8c4741a6521d02a8ecc471b1a06ec5af551b8d0e1bc2a8cc7f109d954560848134a97f09fc162540b842653722d6ccdd0886333a095c687298102ee09585ad01751966400930126e221dc32c45ad8a4216b4292940b2a32145c28c86570bae0ef46678a9924962d0aa05c8010e92502c98088772711502e6858d9d1a9a2b845bc830d23d94e268f881068b5b14842d652bb8c5a4aea2d6c5350a6e545418e86cd020e149491185e30bca17a42d6940b2a3247c443b874f0e1a145c32d8519077a34cc54c8d3b0322151c0c38441017210e41c094bf0b424e22a8cd2051a99545e31986a50702164aa8ad30110ee0c7436681070a4a488c2f2860123e214d423f88010e921ff43e58d9d16f2353457083bd032247b4053831307c205e46308353022a0a1c25a849e8b5b11fc34f948b09ee4f8436185ad0752519aa89c3b50b95543e0dd86830af5541613f8846a97748c417846598de61bc42ec865905e14ef618593bc883718b4379412b820e04aca5d8525083552ee400937129760a0c95882f1042e0ca457b54bb8256148419388010ea233c41948baf150e0644a5d54fb8d12211aa7ac321244553b610e880126e20bc2a75c1bb053d52fe9028d40a81748146a448278d36502a20dd4ed0a3214bca7542f9877e18bc20d40bd85f219da05dc107017602f468482832a1e371409385190bbe175c178923324a5049e1418126817b041c05d83271b8a02f428f8d4b077a1464980887724a618b41928bf4817b02ec0838adf29f2358c6cd80bd03223604097936b297e06123cac1d7104d19863ca8660a9871c3c2f054c1a4361b52a21c31129914e1627b847f0d3e4f8426b867705c64e1205dc10729ea02ea838c12f20e10da627e95028177041ca8780bb1a160a0ca64831115c102eea8783691b8619e405d851f1a9a136e30883bd289102eea8783691b3a370c5708527298606446c1832501762fdca608d6486d3543ca828c610d02136c28f83691a9a217c1de944289b75414a87812b020e149c26d8d830d3211d428b87fb260221a4a7d44db8da202ec23f869f27c213dc9ee84d705c615c426d8132aa23176c28a5505850e0c6c16f82b7056a543c1928bf702560b7c08393e1092a04846c19505026e04bc6dc926d20e3075c838550f82565436193950b82d243b29eed3e109ee52049ee484f811e00c23eec6130da9060e05f884e8257041c3ee812b030637146c0847526d64c0443b92530bb218b461f8bf5064a3422a84c69d0b350a16312874b10e6494a0c1c7dd0256060c2a5810729ea)) (q (ReplayFast.packedGroup 6 0xd141b783552d731ecc3de5693886e0f1421a95830c765a4aa18c6790dad0986297943084af095c13085fead6f020c042858d0b915ad61d785caad67153c0ce56b182ae12f409a56af8e2a1e7c16a56ad82324e64275562d898e58b2b55c43128ad5aa623f84f7093d1efe3df934b000a0dba928c0f924a15a9e12d81e1004e032a792c03b07324d2a424c8491e495a9672c81751b9d390e2548e42902315ec408881ca5cf025c973563bac762afab51ce650a7e397ab50ce131d2a3b4414d8e1aad3f03546ff569d8c863a02b4dc297028e045ab44c59f1a85314e2b88c4f18a6169c62853adad124eb47525699829a05147115697a6961cd408c569581ce5a4e04780c6ad233b440ba8dd8ad1f4d2c357879d05b15a3607280d71bfd59c6292835e98b359c462c4e13ad1a387414a8e12ad1b0a5c14c8e96ad1703b404783f501655a260fb81f11d214dee0cf937aad0f39640b98e0cad075a0c389568581b6038c6ef566bacd62b12aafc7170e261c8c398955ead071cc408e567bacf6376c0b88e1cacf705ccb3d5681856259b2b3fcf030a7e3c326fac049008a37d2b3ec08f019559ee0ba8dcaaca30e9cb2856799e0214fc78556779c4614fc71056759c3e12a4705565bac863c72702c2451c0956be30195aeac8715c4b21965b2ce7169c2d88acaace3167c62e566f98a2168462b405782a2015ab36c5752c6d59ae2b88ac10b422afab34d6671b1616c46ca56678b42169c6c64785a4921e12b32c0250165598e72a8e4f0532383273ec5771cf909d60708274acc30094091565f8cca19c42b8857309b2135c2118384acbb3c7478786af1db5596e2b88ad50b422b32b2cc5df0a35595e2ba96558416071ab29c42b2aa959462b8857309720e1ab27c88911160222b26c885110e0222b25cf0f1e0a14fc746564987da591e1d5835eac8b0b047185633807e58cab21c5712c832b3c56e859f15ad58fe2b8807300e217126f1cde302e23892b1ece851bc605c471296251ccd58ee560859f158556260799588ac731e0c13753818cca0ecc9c043d78cca0f5ab1bc209038d58d673c8e7305323842720cef71e1612a4720563382060244973562b8ae2557604280830b8924be400937105d51c661d986bf81f211ba2c8c61f09a31a1c3774055808e01547cc44c98e3213aa02ace091c0e012c0248fd71f7e13242c6859100aa1b0c36284c10d7d015602a80491f7e56647e78e071c12012c7eb84c90b2214442c68fe525323ee42688fdb0d5e24bcb15829902463e4293ec1ab052113460248fbf1c0e38240258fd709921644288955a899301247df804b1fae382470384d103c600ac0d584c924fa04d2aadc1572ab913460248fbf24da3ee40258fd7010e020c2688fdb09820e1c016813489a301247df82031f9e08147f2808300aa137c35786cb125e0a647c880578202048a02ac04b1fae58cc0248fbf00963f5c02a84d102aa055c93e8fcf1fb616343578fe480ab0a4c004805509a2048402b8f910fda1cc408d44d189a201247df804b1fae3824703963480af015402b815302ae3ed47ed955b09e11346268804b1fae0e9c1d18085093e11fcb16c48302691346042804b1fae3824703810109a23f3c153962c89a3012c7eb83a7010e021404084d08f6f1edc3f85635826a00b42888591070d13460248fbf00963f5c7048e0709a2078c01581ab2c5b132409a44d19fb601247df804b1fae013c7048e070b1a1644b168fe50a221abc09a887d06f60222264c4c909a219dab19c4cd1fc549f6042808324f958c610181e2ac5f04040a88134ac5b16342c886c2aab7012c7eb853d0a7e3f647f183a52ab61334016813500fa49e2b15c15102aa3e4414c8fceac53056409156278b364c8c2c9562582ba4a02ae2c67b2b89450e7bb9143046245f2a5ec0f72979588e0778406ac4303a4a3c54dfa9be21cab0fc13309a9587627b9502ac3715c43529614ac33127c1fd849cac2f0c7c911561588fe19da909c69108ea484aa30d461258151d6a3a86ecac2711d4953478b8f16291a00bc7ad002d21362b6884cac230c9c29a52a78daa4a9ca0a480d84fe1a64406560f877e51263029448ac1b1614358836109be134ab05c3812a2e56c426e859b271e0814afdc02b03bd1e2e3c595faac1304bc830560786c2110421a560582aa04dab01d321213558063e0885eabff219c4098644abfb119c8ee55b187021a9426953918e2e4e423c5d5b114821e2c52586050c3e1e2c52595d7146e2e6e3498b9aab7b16c435855b1ab7a187c376887510e221dc40993310e1a56c452595fd14920c7491186010c2e290c51d844f0a82191426f859d0b3e1b0c34e8a44abfb187c3768871266256c4525831d24460c9c526878b1482180430b8a3b1486113cad755fb864e2932941c571250557e6ae1857aabef1acc40188388f17291c9a287f31476181c3c58a492bae0c1450c8a430b620c7451c8217064228d414081bb0af64eac40755f5a6161da2af9c52b293557c6296949aabdf14b40e948178f9a205aaf6c20b03951e2e3f985210a0e1df43728601060a286452195dd146a06ec3c588198936128c3338483248a1b1a3c5ca432bae0d4c240857f093a206408a878b054609fc51b55eb8a425772240c66709021b0caf4c3af06bd579e1b6941910ea1f5c20955e586a6) (q (ReplayFast.packedGroup 6 0xf142025787813a5e1a79cc1771e712dbe5b485a116dd026604c843eaf8318c42c957bf90262022bdec6a309a553ee2b694faaf77024c05a44ef874213baa82d50505dd0d5e2bb8356af732db42cf8b72af6f1a742c957b58cd21b22bd9c62f10755ec602880530b355e0630e9780af5f0ef41ef57ad83ae20ca2c3c61d0b4e1a242c357ab8b4e1a243594bad974a2e9ca8b8bacaccb073442a476780fa5992382c7670e094ede016802f276d5c2e222970aaf531fa43d457a78d121612bd2c56d0c4e20eabcfc6212f3d21064208648af47021404185caaf43180c2d88644af3f111432255cbab9619123b7c7470edd5e76bc787a50a36176c423579b8f4e5e663bc88130496191cbcbc1cd29dd5e563dc871aaf2718c43508594af2318dcbbf578f8ff6200442393710bba0bc23fcc7f910995e3641a87732a7d5dfe1e2977eaf1300a4bc4578b88b60f142035789805a05babc3c11102dd541632e883aa21b1a34a82502d814e185411d4f75a05a3dd40b8910caf0b185441d578382ee44327e5d1091f9641f2997c621265d5e062d38646aeff116c21d4dab9b8236ac2d08db6aefb16c46dd43e987d20ff42ff577b8f1a0b12ae4c6032b915de607880b6aeef178c2f884008dd31ba418157758c46191abb9c69d0b294bae01492eaaee301a43f08454aedf03cc987576d8b3e36fabb5c7c1106952262f985f70bfa5222bb4c5a71b515d9e05395f4aecb4a3c9c784dcaec7189c1b687f92625215e1de85e110764dc43fe8856a5eb4b9423a92f4aec33de486c975f812202d2baec21d0506075c161824b0ef21e42badc6a7019e026418154c7ac0a04dc0a882b6a49b0a0c23a924d298d5d66305867f0af5499e01880532e6511962329266a6cf1b5c9b391f8a9870efca6194dcaeaf5d3cad0554daa9a16429e3c1d7278e5d1aadfc61f0c0616442d895beaeab18342b581bb04260c4c985876924554dbe0eb936f2ea716849b151ff8de61bc42ec85d70cae47faba8c6830b625d02b7bc62d017e5bdc377574f804e00ac0b351cd877a473292bd25705e157d613582132bea08eaafbd5f70c8d570e30786830b625d04ae1950e9eaf029c1898f56ae9b16c4ba648118c06167c4089746ae9b5d04a9e8590ae970c54109826b242e08dc3b8886aae931a5c0eb936f2e8d56e6adc936727795d1e2cf9362ae8b0a0418482eaae870a0418392caae830b3c34686b2ae7f08440e34009828a00229a1c14f2685561e0799586ab270814ac955698ae255a25cdc6051735000e1c98002a73305249cc56c1871e5b023dfc04b0f7d12062458480ab3f051cacf4cb38cd232ca9fbc05327ed38be3038e2ea5570ef495553b98d264ee23dbc3930f6d5c961d09724ade31a1cb785595827e56520e7c101039d579e31595e6aaa71754aa948558c4621520e1c1ff03855cf614192caae6718c4b99572187425c82b8dc1472e355a9e07596a680cf0514033443d872610f2ad2c1432b4954a60fa9528aaef0844abb52738d1249cab9dc42b2845565e1d99596884b0ea421257398756565ab64c1612d91552e08f954aae6f082cb5a56e1840a5b82ae2c6032b892136313884caaaf034caab5735840e07127d8c0e51f611f6634787d890871a3c421483d840220f251cc78b14711cf6073873c80ab011402a567d81ce59f2a31c3a328c54fc61d293f0a5370e8c94d528980824a22b99c6a12c4d3f2e0c08fcaae270a2cb8952a3a5465372b56c1492d594b869808518841b08349705731841e172a3dbc143068a12a41ac87b709d9553e07980b68e7b023caaa863b018d000e02584a92a9e1efc001873d02615cbe02381430e2d06fe0f88577033e06fab96c01101815cae28f8536ae5303b42159456ae4f18ec21c572583fa5c8e0a78716ae43053c35784f0801700ec3da871700160d52b8fc0f1261d5c760759478ae370a6408e571981e60fd4aac5717a8821702928c20f24a1027604f809d0bfd5c5607c820f04f5162e07b8470884b162c2128384ae270a240185711805e0712393c1a30e4d5c3e21580ed08d1576e30895daa67b1b4499e570d81d6218ab85c3bb07b55c264a6827f29b55c1e33386c6896f135434f84b709a55c161d28384ae031b3c31c86fb0cca17faac5c0812b150936311824c8dd317ac37454758d0251d291bd701246d5c0e143831b0dc55c063a8887924a55bfe1878a80adfb219c9cf857eadef5bdc0c356fb82a64c5ab7cc0e928ad5bde3a78876ade71124b7956f581de4c3ab79c0bf1fb15bc633c9474aacb199c3615563827a558a277d34b0fe213ba088c1112ac95bbe04680d301555bb601d83972695599eb3385c2add7012c9c8539982324e6427656e98a9e58440b4554b804a008c00d802b2a955b9e149811aadcb0584b5e56e3804a02c2b70c58d03c55b7e1d48386adbb0fec05956db81de02cab6cc0ef01615b5e06f83d501555b5610880888e7f1e7c39f56d387aa566ab68c39b0e255b3e1d38382ad9b1d540cb56cb841649dab64c3b10aba144aab9c04b2ae55b1e00d802301115b1600c802101115676ace811c86970d2c1af56c38d3e1a741c356c180960d1427d4095855e49fa049c093012a17fa004c037032e1d543ab87310e2e002408c534389e24d0c16c5697806e5a5ab5fc03702920e74b4b56bd807a03bc04456bb871e) (ReplayFast.packedGroup 6 0x5e5c96f525b9f9e41fc0c0910a888f0bbc32f85168313062428d4275877e62ec13a41bd877e1d340de82758f4e1ff4c6341bd832602fc31783bf043a15ac3bc87d7317606f4a6e82512996180c0f6844704e91d361df925b0e9a4bcc91898c78a36197c981418990021d440c4422ba6621bd20dec56b318d06860f9822b034206f20d2c1a50451636e3059547191d5836344960cb1b30c6c0b458d786360c0ac6ac5fd0801634e8d7911f02ea3e0a3a1c743286163460fa9758b19f16c468158cda3ba15748935493a652524ac65cd0929d232eac64d4e91911631e30792bca693052c0cb934905a963161868b20b18753a453b58c1864a1e2aa9ec6870b2254f4ade58bf8d222ae2c5ec0f12ab162ee10e97b2b16721d420d58a78c3e1bcac52c26b0499582e1948bf2a9af0a0c097869929ad49960979264ac0303e423554e38b3e618aa4ad3292492483aa14c3a90416172a9ffc6332c154bbe34486050b4e4ffa6d7c6050b0e580436a4d05a5de4daa681c6872a992f2e3108623179534062d3859f1b5d33fe28386c699df18dc21a4ccd886a306e1d38386965f184432b864d285248ba542cc1b199a62cc6778a8502d22cbc0c880a7216254c47a34cdb89ee14ca60dcc1b1a02336c6828687285a52546814cdb9836340466d930110d2629ca168d0299b7146466d851699cb14bc0964c1ba9c6306c542942d1a06202c6728d0526b24c0443498a50c9a4b3c67f4ce585be62cc67794d127c2137c67284751051538e542942d1a06538c42f932926b2146428b8d0519b70efc23a8cdaa49f202c9ac94f30de64c0432685cd249d62e60979096b16f025c0b758b58a0e5342c59d8b13166340c28f8a85199a18441de8519260221a436d8319165d5b561d996d499b733941308cdab1671484c58c16921d162be1de92f4b15b187c97a58ab8c2a029c95554c18cfe182ca6058a9877e18ac97a58a78cf262963ee8b2eb1470eacad558a1a6621b6ac4fd583313b124ca8452ad88fe4ab2c4dc535086962669418253840206a412981dea6f707ac9bd5897826e04cc34f8510b12b0ef430a80a707be0e5ca8f589382b24a02c48c7350235623e05a975f044e0c0ac46c025311701f40915889a58211d4a3d481586262052c43d7591cd6323ac42c7a926024812c41c0ff2d2d5f7633997dc86af0e6c1ab578382e25e0aa1fc529287d543e307950eaaef0ed4abb49498cd22522ae8c67b2ba15c263409708907f20fcbd7588180fe172a40ac60f2a1e06ec40a587f828a5a5ac3ec5a11b5961ee2f19334b0f34f9c41687a8b0ef178c91155d3843a574abe0c6a12f8117763fd8801108e4dc42ee82eeb0eb184cc0a5873860e2dfac38c27b068561a60429868b0df0c2c50d4c518b4e1684628586d8e2248aac35c81330c961a603e846ab0cf201c2a058658c42112432258638c3a1912c30c82d0ef5617e64796012ea54a3e36786a30cee1374947815730bb1444099585b85064ed2997c607265d5e8631084492f4160b6352982cb0b30d241af5659a4624bccb2c58578e66558ac2ac65b245d614e22786070c91614630f8644b08b126c24e835d3089613e24e84a10a0a0d7ac26c5f10811604e33d8283059e06ecba1830730261e92ba0c67d2e81612e10b82f0a9d347c443892f3246253a2c24d5c52b7a0d4c26f849aab7b19ecade5847875a1282be5d7cb2fc561160908088b0870d4c25058418cf618342bd583f824e1462c1ec4f30a52157ac1dd83b16120c24516583b860e0c3452e52f789c215028ffd2f7246647faa48d37110f21ea49808475292160e694d849eb06f13cc2b158358bfa099ac19c5a7109960c622795aeb05f1c3490f582d87021372c15c62b1869609610b9824b05340c480681751ffe55647995827b0460d0ac12c61f27714d7e9af87a8b04701fc03e82e4b0434a5c1a1540b84d6502a421c5a71085607e189821304d640b217cc0bf05f152fe16794be90ab169c0eb8854b03b087493053518ef24d42c0dc60b24c108e6109826b047160663d18c8ea58f0b3c9635817821604e2c0ac30f2fad604e3c3829eb023178cac18409075611bac07c2db0389603603e827aa9b715aca6d8c8eb01708c47c3580982be0672be2c3152f895f9ebf38590b00f085c9dc548587761914a428412b00b144409c58038b4e4e1e958938726c560061d984689737187c5cd57ff843a5f92b2cd65905e15ff636a951190ca217c42393292a214d1e0979341268e145abfdc2172f0b0eecbc257f9840a0792bfbc1d70b0d5e3e141978eafeb169c2c257f38c5a4bb69b592ed25c95fc630f92e4aa0b0c3410b86092a095fbe2b885c11e395fb6301826b2a1e1dae3b58236adb70244b6d47858502085c0dd82ef0f0a0a8aaa8c62d043a554291ad2350ddd5fae13595beafd34924407579daf3a4c0abf3c87124625d0abf2c62f07764c2abd9c3bf2f655f8e31586eca54b0c3c10b861325495036a0686d8afc316c46c557df8c0620eab53c2012d4d5f7694482b4afb746bc8db86af23295f663518676afaf085c9b357d5808200fc15d57d39b1a16846ca57d187021a943199626a61315b431481d726115f3e32c8516a627075c98957cda6b64daabe5d2ed2829554e2ee9552af930ea426a448589ae13542428384af8f448c81d81711f0d5f1605f8fd2af87))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c702c6c7076a50726fdc10925cd370633285710b8208143638d07876a1712682c5710ae6103405f836d071637ea4c3ce051d71260e1d8846e92ff084cbf6497b88fe13cca01497195b62b942d38ae092d70ec49ae49678c0a4be24b1d0f71ea208c4880493ba246478429f91da912b46248a482311f01165e01e8041229a602c8c744ab89ee1b0a208c6110cf2169caff86f4848f24ec0268053048e10444b88597112a12ac4b3493b882225c42ab824723cd225622d84368d7319e4977459792f6258c2088971048e01b4029804d00e6165c4b384370aae479a2cbc40d088a11ac8ee44aba3ba474c2078fe2882314f4123806d00a6013403984df0822261c4bd84ab1b82259c237844923b912ae4bd853d00da014c026807312c611c4227843712ce34142a04411848e137c2cb896b0822258c029804f2136474c255922f265220147b7459789be091c2cb89831f2e1ae468384731052225235cc24700a6014402784df0d0a1a9434f8a8512fe24ec98a852510e6473c8b590951006160c16086b89f2f258c123804f09be3dbc40388051a0a4bcc8fb8967245e4c54239982d15093dbe029804d0a82487c220843712cd370631b83c5087d165e2cb89630823091c029804d09be10444b38437078a110421f85410c6e18cc4028f97130d104612384df1a0a10442a04d05877e014c0278807100a4bcc8fb9415269a47d4239896b130e1a8c26e4597848e014c02684df1a0a10dc4b384430b2d341626f84410b2f25dcc33424789be34144b8824712ce3dbc4c1859712c625dc4038541089e25ea4bbd2f3266248bc32886f48b2f014c02683c512f618144bb843908821504404880710264bcc99886d50ca2489c2cb497792f6181430d863725fe261a2cbc97b00a601440268439088219142ce85971b8225da7cbd3c915093dbe4bd8d0512e2137c7b7896b285a258c22793a69edf25ec4bb824712ce137c29789872a7a13dc4bf4dc38776579a208c44912f5091e206806d1a0a01cc237897709be370c4c1867f048e25fc208886510be200c8fb8599130e368454288ef8d124ada2ccc62b09a110466478976848f25dc6e189830c1615ac682897100a60144026897b0c4211247b789871f2e2a1434e85990b36167431a98651fb2472c8b388ef106e104412391fa9f2f182c98a859f30d621d27b7cd0512e225ec224897700e201cc6d08a850b8a3dba6e1c9771a0a25c403880731b86261c6d08a8512f617142248f6f8b3e477a6e1c62b1a0a25c426f8dc312fe1a1ca1686ed12c660bc43b4dc38dd6103468284f70a6137062cf8a849b4318c435097b09aff169c8774d058aa2014c0268d7f12ce14a4296896b130e11d46828a850c665ec421c869d0bd225fc3be8c99130535fe2a8854b1afe154c0298023004201346d0816f1f4d36860c09115081e44626bfc053009a013c843908d081e3e5a682c6950a5a261c3128d049adf0e9c1d884349ac30104b654d499ec63dbc0e0c20303bd004e0a382d90f321cc43ad811b00260702683c04f00a613724d7c9af135a00c265cc1cf09ad3176334976487830f0428d441d874a4a44235841d0bfd2fce18680a726be47ca5bac3f30bfd2b7614192648dbb1b7456e83271a0e35246d087a895bb370436e8add064e341a56ecadd06221b741948cb9296a2fca36ecdc318ba4d646e086dd1a0e370c92b851716ea195c91c4c5d9ac2370a5bac30506422dd49b28c5c9a932b748f98b748dbb35fc6e08dc31ade21c499886dd064a2fcc65c8b7529fe48046a44d7f95ba35fc18c8b74a4af14641de8d49a42a35226dad32926b136869808519077a50b46a44d8f8cb65eca6bfcdc31ade1e8c6c746dd860a0c7418d8dc118ba1b745ba4d61a60221dc6b7424f958a370c1278d0719720a0c6d08d6104c257c41948d7f1b6a2fcc23a81d7244b59643c694d89b43093c6838ac51b8632e46d08d7f0a564cd4b05949b0c36087405f92b11b6a4d443d34da1877e093c6838cb9050611d428d880126e20bc410b8b74849f0c9c6e14249849e17641244d9f8c524ec26ccc61306321b5a6c7c6db0c262dd26b7d1f1197105ae23a94912cb20bc4438816a9a6b217c994922e9083181c311826b108240b2679c3a5070d3296140868124c12d8634a92be958b2b146d098e519e632941828b61042e63bc6cc4ca5994a367c90a8d35077a63d26acc30924492b166528d9f158a4c04c6e86171a6a35649608d6e9ab3363c1308d589b1f32946cf98dd0c2e34d41de8d8f0ad663946798b61042e366456293010c425fec3d39256b1f709ac99757df8ad65f7ac6ecca51b3e2b1498098dd0dc163e642f86da994b2d8465298e519e6184cc7bc30f042e0f8c8fc58f5a5c22b121f1d37110d61b6a176c21d05d90f761f185d107b963ce2b885c6b1e31844bd758ef8c3e4ee465252cba73e543a562cac531ca33cc5b0830d31de1ea4c7292cb19e563bec728cf305063292c76c6050dad4b2e9658b60a763616c0eb93b1049563ae30295b8b1d342040c08fd2b1cb63941938da0b1cb639443892f326b214646cf83bd1a6a639e18e9214b1cb47c46525229a65247dc91458e3ae9e072295fc627257d6386308894cb1bf024401858dd8a320ef42928d34b177010401f82b8a8534a242cd94290b295e5e31186050daa219c3bc826b1066) (ReplayFast.packedGroup 6 0x1e6e2fb85ed12662e344998937064a17dc2f6893327d61e6c2d18db30ce60c8c15c81cf1b6124de49b8db30cca15d4a57895c971b099c62d8b8c9b6336a41328e509b5300fc2ba8573012e040c0184d9985ea62da5c6c9371b6619944aec6c52fdd24de6d986650b3a1b14b7e493392ba1e6c5fe8be90c1619fc2d1830515f624dc4998b8c926f257457d879b17fa2fa433f8a4d1b32219c9cf97b32a1d24ce18d97d717691e6e2d183210f3636cc76d479b8bca1b842d1831d0b4624cc16783310aea07246d986650bda17dc196893718b6099cad3879b16fa1b1c24a941098b715c42ba8c55840a078a49bcdb30cca1b146878db116fa5bf4a0149338b460c144ae85ed0bee15c42ba8c23161e2e34141821706620ba453187a90e8e24cc05195a702fa099c0c881e3189a01fc8464933961e15d40e4879b82d2394a2d1c95d18b63b7c6de85a30ce617dc1818db31da21e6c16786650ae215d419281e717f61b1c75695751b511e6e6d9879b064a2e323cdc6731dc63b422d1cdb30ce637e471b85a3039e0ada2d1ce131bf238dc7b78ebf0b46038473d8153222a04ca2d1cdb31da2384c6fc8e371ede3afc0fc8c6718aa182c33f8c230b461e04beb826e8b4736cc7688f6f1d7e07e40e78e1d028e24dc499879b0e66168c38b82d91dce0e3435498f30236020c07e81329edf31546d983391ede5da463051cf8aea4466b9a82b48b4724cc62a85a30e2d37e67098db31da219cc2b88575008e0b040a08ead03c6079c132926b24da07a41028df91d7e0ad477380d71266315494885a304e5384e6d985710aea0a4c7098ead03c649b404196a125023962709cdb31da20a4c2ba82c11c6e4454099808302a2071c70951158212396276fd11512ba36f488c83251dbd45ae8b58317061234428b5cae706162a3288ccbfd171a0c5c5264edf9dbe3444c398c66a22b25742f2911522320c44186922316fd44662ba8db30ce60ad40e2808300fe021ca57914d22d62bec18c8bfd2bd648545ef819d08e22fdc0c89118a2d717941928b372446524288ad115151a0c945265115a22a17949118ae6a22b0c3c5194e519ca238b41608e549c9f591473a4c5b8ae236f46df895d17e236cc3398e4f1da2316c771c2b72fba073cbdc4da9858238da62dc57116e636a42ba81c9275e316a727c571064a45ac5424dbd8bca488a4aec5710aea08fc0f38ebb12ba3b8c2b8857503ae36a46de82f50636316c0e48b730376393a6dec571047e36cc2fb86730bca488c1a183031b7e588456d8dbd1d7e09146fc4dbd8ae25fb24aecee3047e36cc33285f70ce617942b8911512ba075c198833924460c0c6df8adb2d220b048e78dbd0d8e55d471b97ed86322dcab48ced11cf205ccb4896331c35473e2b88adb0ce617dc1818db305820b3c62d9499039e58cc71b8e3102ea373288ac5710aea4452771d1cf0ae215d411f81e71dc63aeabf4d63300da4c3abdcce3705823ab28e7c2e7047e0cb28b5c31115b544560f38eba9dc72a140eb8bb49d2352445194db39dc63c74b1f85711b6645acb7e8db9197a0b7c0eb966d222a3a428b5cdb30bca0cbc91185752dfa5fa45fb82e105be0c940e38c611a160c2c88a8e969b670cbc8b582df239e5ecc19285e524465ee46d951cfa2d60b7c94885e5065e488c6d98335239d5ee676f8ee8a39f473cbdc83151d7d5fa66d98dc4af7309ac8e757b38ae22fc45fb859f17d136f66de8cc103ae2feabb6c50727dd5da62cf8ee6aecb5b2c779569dad3a39fab7ed16b0ae21b74c3e8db8aa87550c1d0839f1df9550eaa18f0cac9315ccb2456cb9e06160c75a569d9cea160c74449ff93fe3c72b2bc60b0cfe5bf4647563f8ae215d4b184eed9dda15dc74d49ff9d76160c77d495d92ba27fc0eb89109b6715c46d9562b9e3a3bc42bb8ea6abcf39f4744508d8fe602da771c32f29fe0b7cb2b963f244e0844b15930d211a179491195e71dc63ba288acdad222a3182af3c2df0ce217dc339830325024e72846d5e71b264234a7f859d05be0c94626966399ee500c5b255e7a9fe1b042b883372c960ecca33508da9fe0b7cb2b908d29fe0b7cb2b85710aea08440f196631d763a9c0eb95e717d1598e65894ff05be595c6078ea703762c8a846c5711b52316c8468b72ac1715c4a334ee39dc63a9aaf3cb8d03762beaa7fc5710b8152d6a488b7f14660c4459b5491a922344418c8a8ca9230c3c1868ae6a82305a4b315403aa1e5fa4ba153c9876a3a729d8ce4b272b05c47064e9d841e63ca74cce9d1ba60f5474c52bf8bea17942b99671080e0d7a771cedf257e319a76fd395062a0c3c6114ddb9bb63b7c1ea8ee2a74f374473b82311ce51d0e3a186b29bdf38b46f781811c954d9610281e09ca7393c72982311b9d4d7e33286c6a6bb0fc41af53518ae215cc26083869d5f3a442bb8eaea5df0c549d752e78a3e0d7a73ece7d1ce536cebb68db2a57f36cc0dd8b7ea52315c494852b7807207d49c8440b876a102a948cc550b3e316a932cea71d9a08c46f452579d4e3b6c14c8e2aa473081443652278ae247d60409410a2d715c48b551cf8ae25ee28b5d16b0b62167c6de516b8ae25da46d851678c863b328a6c5752e694466744969d1ced44560dd8b78a11b06ec7534eef9d4215dc7775087801a019a7cbc5a12fdd3dbe2b885c10cca)) (q (ReplayFast.packedGroup 6 0x10ec29494a90b8e582c9f04725817217b42fa8439154a17d42f680b908723bc40ff83af0cca15c439285c72c164df477883af113a1674b5e92bf1f2d1c9605c85ed0bee083c1028ec11d62099c1228a3c83ff02e42f685f503fe10e477c8571154e4d74552471f8e4a02a20ffc5ed0bea15c494d843b2ca24fbcb2d413b817217b42fa86710ae215cc779929b07461fdc21d835f2ca213341e88e3b02763884b0c95631bbe1cd439296ee827717b42fa8571253610ec3fb857307460d7c29485e50932588c91c40c19ca23bc47138ea301823c1409d83391d9904ee6ea857307560d7c1e896ef0e3e1cacaab823f0e461ccc39080d3006a011405c85710aea091409d898703c2080c0ff81e91db23a94948971b1e1a125c714413b81ee59241b08671072a07ec389813b022a1274705c55d247104ee88a80430ae215d409d8e0b009e47bc08081e71c2d382e70584970756597c2b9835f222a03dcb2485e524725e2c2aa8e40827704ec2b983ab06be445407b96490bca4c5c705849724725e2c2aa8ec69c1715c42ba8e171c16078410181411c35375e7b780f70cca19c424b84d30aaa0672396c13d310503061b083af0182034c06b8e53222a3aac6eb40c18ae60ebc1af83d106c2030439196ef0e5a394e2b983af06be02e42f685f50872377c1fd92ef113a5af410782051cb23b141228eb49bab44546f440c1875e0d8405c8dd51ca603040468e590e5b592407b8ebd2471030605c83611ca637542b983af06be0f4402280c10e5a1c840558e59222a1ccc1d785710b8a519c0f4820b1bb2374c01c971b2522372c24b8de0a4734bbc0ce4ebd8cca15c42ae85c11d53519c3634e598ae60ebc1af85ed0bea17dc21c8ddf07f622749778a3d1cb25af2729c3af0086394a6eac3af008608fc91c8dd51d6a09147298ec49bab08fc91c83af222a3aac75480351baa09146eb4eab8ae25072754cebd01ee08fc91c80451d520cdc75581f925223adc2ae8ebe9d7b1ccc1228ebca5230e4cb914ebd875e19942b885c50b82519ca0e820b1d7a3a4cb8d8e19092e1b1a751c5710ae63a041d59649222a0d7c6e883d1006a023406980ab0e461c7c39580c1047e3a8c91c8e75048a507473b4ea38e661ebc0228e89072a3a8c74184971c22558c71892911cf2051c0fe8716a52358fc744839506c25a741ba84a52c093a8e1ca80450ce2137cb92849d1cf25a0473981f72e5e073c7184e2786c2394405c85ed0bea110421c8e271de23a142b98aa51d4616741d796711f2f3e5c5564ea38ae22a9c552935d1d11389e77892911de239442fa83610bda02e422084391c4e3a8c2498ec70a9e05a419385369d8f199433884d31ede39067208aa09d4715c45538aa50bea17942b9840706be0ebc9ae8f129c4f17d41b085ed0172110421c8ef1113a010c2f291ef2836389c20393ea9c4f3bc41b085f50bda02e42208439113a010c8f7941b0cca19c4339866b27ea288c07e80d9008a124c7138de11e16054c2ba96b30a9e52a407a81c51d8e08c474f4e2782a6288c2ba8e272d66153ca5480f5038a4992713ca23154a15d471396bf03d206dc0e28ea2a8370d843328671092e040426c8aa109323c242548e3ea8230c3c36b53eb8ce215cc1af83ad09394d762cf8aa89cb308141334e519de2394472c935d1d0a15cc1fd835f010202da9aecdd1276212647424e599ca24d7472c53afacba1b749c1cf1d22ce3c1272ccdcf1de23c5424c8e0d02ee0ccc72c52ef808619c42b98085010601bc03e816125de0d7a9aecef1252303bc9488f14a6a312a472352efb08a19c41ae849d02b25b1c091529187f602da936c6c729fd44562b983ab26b939467288f18a11b3c042078ef69f2f19fcc6d4f6f82a65452771c57301220feca5096dc90db013c084886c9ca3387477886711ca2592424e8e851dbf1544768c0f71d7f05840ce4e519c3a3bc433885710ae63a34728929b07461fdcb28835f0a525864a5483330cca19cc2b8857506720cdc15b86c70b8a0714b2e92652d422c2a728c0b90bda17d421c96fb0cca19c42b98e5106be3ab426c849d0a9e14ca756c5f50bca124c2a98161080e3a76077819c9ca703d4332820f1d3a4e0c037819d068233fa728c671010202141d696b30939393e0e784d89c6f0564a154e1d9de2126478a4e13874e4d42702d46719fd37063328671009e014c26c484f809a213a6deca8519d20db466f47658ae259a216bc5e50dc107660a082c103b20b5c3b2879c9b6703cc1fa80b69b5301346d44cf38ae215cc679486d8aea15cc01e98de84b7080412d886c9b630974a3c4c5b811e506a0ecc1ef058207625c6c6651b821b124adc5a10b3e1b724abc59d0d891e6e32392dd31d9168e2d18cb11b6619943cd86c50b3a316c4ab8321063a2c8c607940318f1255e2d18cc30b462e343cd8c5b060a19946d986c50d8e0ed4354857112ae256c65e85c503d236c46de8e0519fe32a2702cecd1db63a3478280e1029637e622992a09b7b15c465b861d1962182c2ce84412bfe4f0a6d8c5a30f360ccc62dc6651b661b1436383b5196219cc2f285712446330c2e2820b056a2c8c9778c0e8f3715c42d1879a971b168c6d9895d0ae21e6e65b8cb11f2e33022d1c5a306621e6a4aec6650ae23814362483d8ae215d441e49379c9e39e2499d8bb1269) (q (ReplayFast.packedGroup 6 0x3040ff837500c6053401b80690e2e1f843ab87bf1bd20fec264937713e61aa422c85a711391efe0318171032d1ebe01b8039006a374c6e54375ac7e382a002c063029a3bc4b2483750f7e27cc22a87df271613c477d87af2ae600141b885a11396147c4c649f3894a3bc4b248ef3095238ec0aa95151cbd1efe778964900c6023e0688dd52d0a023cb6e4375829a13ac3f587bb0f7e038c0708dd51de63b141ba825b2d951efe27587f11c4e1efc77941ff9de23c54b2480630ae215cc94d83a30fee10341af84a509320f441fd851f13e65a140ff49f39e2a3bc42b983a306be0fec24c964900c659e429f96771c86377a0ffc14d09d6389c3fa8ddf1c4200d40b888a300d10306031814d1de23c54b2485710ae63c0cb3f80e301824a6c1d187f7081a0d7c25283d11c4d0306031814d1de23c54b24967f0182379c78180e32a863be402580350e261cc40048499099238a42528c5300ce055407e813481833be402580631de23c54b248f0301c659fc0a69543093238a401b89f280133bc478a96492a86018c2b98e0503fe00240608f0d1e06379cb3f80e309320fec714835f006e0e8c77c804b13e71324629886d1cd903067788f1503fe00240318e052c92550c2b9849901823b5c76a8dd91c3614fc07183fb006e0d7c1d18ed3009613242548e3510da3952060cef11e2a592424c89f303fe002433286c900c63814aa180c11e2a3bc4b2480631c023bf46f080e31dc65a8c70e4e019e2a3bc4b2480630d5e380429f8ddf1dc65a8a700cf151de259240318e1d158a038c6ea851f2a4a377a4f9c6650d9215c401b8e230d5e27ca060cef11e2a07fc00486650d9215c402280c10d5e278c4ad89f6818337840608e009c3b3c5477880690fea5c846f08ee31cc907fe2ba81e903fe07f40fb81c51d2907fe0f485710aea3b640f781e31d71002670e806301b63bc478a96492a8607fc7208499001238a2720c0631de205c424c8e2883ff3c540318ef103fe39040b884991c3539067788f152c9207fc70e806301b600d433286c91c0a550c72096eb1da507fe70e80630cca1b247028ef11e2a5924aa18e5103fe126471141ff80c6036c01a8ef10ae61abc56281ff09324ddc0258e1e9ca3387403180db006a19943648e051de23c54b24954302e2390472886af116a4e42728ce511de939062b983a306be147cb354e1d80c638147788f152c92550c2b896792cfe3874b3b8e411dae07f47288ef50fee1334aca8e3c9ca307f4031817101b600d42ba804b0e261cc408e971b0526072474f4e4180c63bc478a96492cfe3874b3b81712cf214f406d80351c0a550c021853f1daa1abc0fe8e411c863bcc025871300d21cc43fa85ed0bea558c2768e3b094a013c6fd84390a65390e0318ef10ae21fdc26695951c7539060318ef11e2a5924b5149f393e6256c4ef4e3784224c326e9cdd32d023762713c39d08aa4dd42754e17829a04fc71e4e0b809601247584e05829a375e0a58ed69bab038cb4f4c539e1a390c77c489d8ae235046a185b11a711d9653594e914fd04ee2b88c53113a256c2d88c5681830feca92406380c60304746410184224a32060cef10cca15c4080813b1baa1d941d780c08ecb0404332867127de381c0748f190eca60240ce84312cba054c36e84d90a6a0ca419c947918b2397a6eacf150a9e3c6262cd1671e39040608089878aba3b42080c493092e4fac2f685f50bca15c420389870aa613cc3fb84350201261e0778ebe913b15c462c8c528ecb03a406683290a6d1c963b28ac483ff0e8c973413b9de2592478a4101aaaa381a060cea929fd018e7788e51018207fc77885f50bca15cc031810102b2126409d835f080e03bc0ce813b0ae2103494d889d0cca15c4702976c827715c4206929b075e1c94b21866527a104062b8840d253642343388101093a153c3328573264a52a41af96190a6614dc26c833302a6067406887ff0aea07142b8840d2536078c09d840f1cbd04ee0228ddd1dea387c7588e9b02763b8401a839d02920a6c11a937a820315c4206929b0202423244ec5c12c861c96781840f1df104062b983ad1d5a0d7a031cef100c619c4b24849d01ee382a031cef1222a15c4206929b0172010c0ac8063009e04046eb91ee80c73bc424b857307560d7c1e891150ae2103494d86650ce2136403187232dde1c946f240639de2125c2b8840d25360eac88a8043113a3bdc6f280631e15227624b8571253619c433284d90e4b155429945c78aaa38da031c0d3006a4e2c022839300c65cbc94883371c69018e0ac80f70aea07a4044805100c607149d6406380c607a41c985710b8e1aa49a884ec83ff15c4206929b0cca19c42b98e7f081e3a0474383ab2c9244541af8dd107a200d406996ef0e461ccc9c581ff092e3a0c1c981cf1c621364254972f02862ad40f484ed0b5e1aa4c798e8883ff19c4708849d2ac6154471884bd0a6503067288ef1018207fc73f87250ae60e8c1af85710fee4a6c05c85ed0bea10ec2668e31113a0fec742489d87a217d42f28dd1080e5bbc24c872330ae3842392ce7f0ae24a6c2118e8683ff3bc42f285710ae607fc1d5964901ee44541af872524725e2c75e8aa7154a5db44ad8ef88e4b15cc1d5835f0ae24a6c22d80f72c9248e20ffc0b91de217b42fa857103fe0ebc392929b0fee) (ReplayFast.packedGroup 6 0x545c3aec5a713b11d0e2ce85b10b4226eca8b85c284df1674a1689e1141e19fc137895b13ea545c90989bc84df50b450789e1287226c2056c64b015a278436e86030c3e50b497f8a0e815b01e403d85cb285a192c0568a0313ba19e430586d51b6a217a056c04122a200fc820803d1f1650b40568859007e410401e8f8b00ee01d445c91eb02e25acc89440ad8c96187c34383d1047e19e430287432b764b7c432823101ba07cc13788030f021dfc359875d0e42000405647438cf20a6c14c87428c970ca46f2864b133e3814509942d13d619ec03c807b0b9628245098a171c0600fc020904122a256ec43288030ec224ca42cc077007e010c03d8dfe8c970ca450480791bca01ec2e58a131c06192c1498a1300ee01e44ac82e5059e468a325c0791bca01ec70085cb1c0a0ca450989eb0cf6282430383d11c0601d401e8935126621649cf8813308257ac4ea8471089e3dfc47182310c9538161948de51c0a284a700ce01065228246f28a13142e19e470186f510ca200c4998e058d1a2562499c03f00861ac435984df0596127c33a89329c030ca45048de51426285c33c8e030dea21944018e009c0701dc03a807900f616c44f64e0186523794509974112b137fe25195c7094137de01e80411eb936c66d884089be70c849e74deb8ad64e326f2c329008600fcb5489c71bca1e849ce851f0a4219d445f899f142e1844960930110d225349d189349bcf11d4a2394cc9bcb010c01f96a9065214d44ea807700ea22fc0ce81910652010c01f96a9138e006c03b81352c1225626efcc372581377625496ba888f14642ef84469bb318448e64dd5a1e20a6c8814dd3807e010c6e6c6670941372e33a849e9b93145c28c8475077a2622497c92f0a2d1e1618987849b630f142374d75814e3d1a679c14b204d314e11a88c293e7182c30988d69397255449882cf141d227630993cc89bb0e1426e476baa1e0c1c3b5484f814e22fa3b0c2990d650d5e01f804309e6128a0dfc0dd046206fc3b0875d0f5a1c8c1ab801101590e8e1d19858907b091413747e180fe020cb3080b08f8704b4a4d83888f7f0364b76425b891a19da030c69314c90176030805d2b4e553c1fa87bf0672096a3dfcec901ae380a030c05d00c200141a985f50bca1004a928eff01b2380a030c06104b6034400283530ce2127c1c5c16103ff15640ce406184b6017406881ff2dc60564339857500c2048c1c59735067e0ad20ffc25b00ba07fc030834107175a346fb80d91d8907fe02e80d12dc5018601e85750ae6213a02ecde900ba0e2c03080dd03fe39dc06884590e2f00141a98671093d0186030838b0e2e33cc6f480d303fe034400283530ae20dd43df883d068238c46f98e831d125a7473f84a91aea097473e94792d024ec455a47bf80c20e2c0ff87c3107a19941ba86c90e2e33cc8a6965d0ae232b465a8c9b0f7e314a3e1c83d067224da38bc6650ce21f0c26c406180c237a21c5c05d01a23afc12dc1ff1d1901766f481ff00ba01842ae85571d09018606f8f0480bb37a406f86650ce2017426c84d70a521c5c782405d9bd207fc1c587e100c20174718855b1c7d0186741855b1e11017629e80dd01a607fc02e8061000a22746f98e771cfe0dd412d834509525a741b987bb0fd613aa44ec55b1e291f866f480df03fe3a0477f854f1e010e2e6f480d301be15c42b98cf3071637fc2188f008f870e94b2f445982b206720ffc45901b607fc06a8dc92d0a0974b9d8de488b3035422c8e068f7f00141a98eed0b063aba3d7c693050605aa38bc5710ae65c1222ccc5b03fd0dd61d98eaa86df0d141b741ff81c23b32004c1e903f607dc00440059de200142498f14818303840cb40b387224d2a047c3952695018e08e87312d9900167788005075e15c4a3380050cca49b2004c575038a3a4a002c00503d200242ba81c500c5019e0758db080c758fc9d640059de23c5424c80051de23c5473280631dc63782031c00500c63bc478a96492a865a647118efd01c600240478375006e1c4c398959500ce38f407e945a811f023c0318ef11e2a59240028efd01c6002416595430ae215cc94d83a3081a0d7c24c851f07a20fecb4c8e2308aa37843d781710fbe228c38b408f9de23c54b2480630316592a002cef11e2a5924031808f00c6001429f80091de23c54b24954303fe0dd40a68573016600dc38980690e421cc43e187f501820d7c04089f309da5a8c35484592ab2377a22ccef302e2019caca811d002a38ec14983732b325d92060cef11e2a5924031853f07a20fec6ef8171210e02aa059c063000a3bc478a9649093259da002c0091de23c54b24954303fe0dd40608063029a0b2c2b9800507a20d7c24c845901661ebc26484a50f7e5814b3a47bf86ea053416587af26ee132404284a51cde1efc0b88ddd095254546e647bf8d52590a059cf151de25924aa1800903fe15cc00283d1093211641af808501020dd4031814d1dc602cc0128e0d006e132472e84a5095204d471644599de259240318dd52a4a5a12002cef11e2a5924031808f1e2a3bc4b249543001203040ff800506ea018c0a682cb0f7e22743d780690fc2116424c8e1e88b3592424c840d1c42383422c840f0c8637ac70c80eb28ad2276778964909320fec7108e1f081e54946f547bf9e2a3bc4b2495430012)))) (q (q (ReplayFast.packedGroup 6 0x44c4a16847113160f54899459793ea278449681bb0b2e50b44ca4597808200f442c8f5286af0d5c4988dff0c5a251446f85970e860c74700474380ea00f4021807b24463de48d2861711960f548d689f508e1165e4288931128a37fc3a1893d11ba180c2cb87690c5a00fc01e8043060a0a6c9118f33206a185c2bb88cb12820f54ad64851928a00fc01e8041202e3d84428914502ee2202428c851126125166ff87430b2e1da4498893d0376387c7104769925609ac461459792621d0c03a80ad00f209ec01e8041128a230c89c8f6b046a460418e8769123214942cb494580ea02b403c827b007e010489c902505320a6c8bd832f230124f603a80ad00f209ec01f803d0082277446b892304d644e48128f6b1c520a648c0917b067a22a40b8910086af1d0c4988dff015a01dc03a803d008201e4354894505ca09ec49e831d06ae277446b892304d60b3c8b9912d046a3d921abcdff0cf60d5c629826b2e9a230a629c07900ee1aa4172803d008224ac46e81bb059e44ec1198f5486af01d4056807904f637fc98d8873100601dc35482e50d0e56fc49588dd059e0d5a4a2ce07126237fc31687430d0e01e403d86a90b960c747118075015a09ec4a58c53128938a601f803d046a0a6c7944c53807a010433d86030b6244dcafb8f6922fe0a546294e23929637fc13588c49c0f01e403d86a90b961a1c3a18dff007e01047148e2304d6235c46388c30cf616c4703954d052a0a5c80a4e298d0e37fc4bc892b1c0e0c244574e238e86388cadf88d69c4756fc4ba97e712451d0e4988dff0c5a00fc02083211be60af416587430d0e24f44a58945118a19ec30185b104d657da49ecdff29d225e446397eb12e91d0e4988df304de37fc31688df12a225f43a19806926324f449880ad00ea010403c827b227124f649e8a031c0a37fa498c93d140637fc4988e0584d62382498c93d1bfe00f47118f6b11c2084c11a8e05126206ec4f34e059c0a37fa711c075015a01e413d4e21808221448a24e1f807a0104a074e1d80ee01e470dce0d05ca382a70cc03f007a010480b82351e65383601f8041052a0a5c80b4e0b807e01048a0829b2055381e14095508ed337fc109862d1112245481693690ed13816316893d1be625549dc898086af19ec0208357225a15dc3594e01918e08749dc88c49bff37fc70080ad127a242c482861f1182381c18f8e049c0f02b46ff88c1120a187c700803f00824834702c8e9300e23b2700c0ad007e0104182920d11d253a44764dff815a239447f8dff037623026ffc0ad127a242c46080ad007a0104428921511e23d5c442485180360064020831d10a125060568e01118124f64a08e0510be47dc49e8dff259d2506702885f23ee24f4bf8931b1282381442f91f7127a00fc02196a90b222542702c93d0c0a56ec64786db0d020c1449188a91f4657044ba4e03889e476a700d31b118937fe056803f00861a1c34889072d5223d249ec8dd015a24f448289dd0cfe4a946f98978927b184c056894b0d262414495862d127937ce01f8041063648326f2c31b118d372613f8dea936f4b3c3d1c7a32b7524ce30f86468c97485c735922084df00fc0208df2815b02b401f804312665aa44a2826f136e50b4325898e93eb14843d0464b877a192c97a861f13b909be49989e71266235c309826f31ee27d2137c9331b920c3c137472d808e1cb26e4c64b0c3e601c137497bb14220da49ec31528e924ce499897b0c96010c056803f2d5225046478955285a24f41de92f50c3e252a4bdc97b10e24bcc6478de5285a010c056803f2d5237226f2c043015a00fcb5493f9138127d6192897893b319fc37a49bda926217a4bdd1f10c9524ce499864b0d26486a499c0ad008600fcb54885f23ee192c4a097f1129521460b690ba8e870c344594357807a0104021913d1eda08c48ba40ad92f602b4499864a815b02b442883570e86192a056c0ad131221444de864b28e226dc2d889ba937b25ec3b08850931300fc021898892f72144056807900f614842e5897b11ba276446b497b815a01e403d85cb0c9621441ab803f0a4225ecaf583bd137a187c4ec92f5136d27662d891e8937b277449588af0376029c6fb485186ae02b4325803f008621444de898988fe13cc24f48518dba201e30f98ae86af02b401f803d0082010c03c807b06ae265428f885113c10d5e0568807131e00fc01e8033003e010c03c807b0a3e128c20183570882154422d85cb13ba0e0c7c498cd23d640fc8e391d3028a036c2dd96c0900f02b401f803d0082010c03c807b100e147c428c4a3080615442e5937323d5201e3258687100e137c4c488512b7a264a4c4d2190c95201e01f8043094614844cc947127b62622056c807015a24f432594e9064a25824eac5cb08e2256601e80431f1647241ea91de92672554a748325130122e690f923b0b31201e325920b100d216605388b2900f02b44ca864b158a0ef436e861f089e4bd44de847f2752201c40292f323ee48bc3c0c657259d1dfe42f91f70b211d0e343803f008619e4a69886510be200c99486b109be127c239922e84df0c944ba40ad8c9650b4056826f0e861d864f385b114051d0e32580ad04de1d0c325801b0032007400f87610b62182c97c89ae8ec3192c4d489f325f11d0e137859d0dd651c43a189b713ba) (q (ReplayFast.packedGroup 6 0x1ac2228443140623744e88681062a14aca3089ba882b02b401f803d003a01047968f5b1ece0a641228d4887b301d4056807904f618bc1dd807b0b2e0f442358019019606d4035803f007a01040218fd51e423edc7c78fc3082e0f64118829b053a1f4c43088e0848701d403d859707a211ac00c80ad0196010405f8fb683c3181c0da86810daa1114303862f077601d403d859707a211ac43e8019015a032c00e807910ce217c3eb88130c9219142ce8243082a37f41b097e52f8209040f08fbc8487111430380ad003a01e412182452fca077c75948858bfa101243ec35710f9165e1ab859710fb28240da88e300d60d5c50b80ad121e5d2c4f54597815a165c0da806b12161a0443e4597915e165c0da806b04d6221447048af80d6280c45981b48b2f06d42cb88af11670c9c4a5897925660c2ca6448af8b2e06d4340887d110b1814adc8681064e098449c896904fe1a6423a97fc90fb02b4193826111d223b447a887b8d32214623a94ce8b2f165c03580ad121606d419389551396260413f869b043a09844e0847505e21a640978769af3a577c3d2459780d6280c03580770036165c29789c1026a01ac00d8019064e25540b795e08b2f01ac056890b0c460c9c4aa89810b2e526c4fd45978d2e5d720dac597123a02b44728357126a0c9c23a8913036a24522cbc597123e24ac05688e506ae24d403a801900f60984063846f2de6246a2cbc597015a23941ab893500ea006400e8079243a032c48d824f03c2249c05f891303ae3efa2cbc92b015a23941ab8935003a01e403d86a10d360784493892d0b9245c4489426f8d36487403d801f049e0e1403b801b0a5613f4b0f424f815a007400f807b10a106fe1ab80ad121e16742d09793120501ae43d803f008201ac9e78075015a01e413d859711ca230c3b488ae80d701ac0df8e19049e00fc03c807b0b96237c46b88a112624102035c1bf10f6093c03586cd00ee01d401f801f008201e403d826f057a5f546f995d50b9619cc33a847111422524289826110fa2214498875d13b9221601e8f8b12b205dc44c426f8b2e093c1938915125a248c0df942d123209bcc1d41bf8b2e21ec01f8041008601e403d9145234a06fc15e89230aee172c8db41bf90f6010c8d2803d1ef201048a2806b015a01d400e807900f62214aea85cb03be09ec23891b722be46048d683d5037d221603b807905c9165e43d8077008201e41498597110a22cc8a2829905ca4652459c59705263872442c597052621ec03b803f00f2386c818459790f601d401f92230c2e221445983370b2e60a470c88808b2f21ec91185e5049e1a6c366801d064e006c14982910cee1b9430b806b110a22cc19b8489003205bc03a807b08e2165c020829b21ee22fc29f9148910b0a4c43d803f110a40c22cbc075015a01e413d86a900d623e44e8859711a522fe02090b6910b01ac03b8075033a093c193801b003221ec0b7803d27762212459ce0d1c1522be43d803d008222a68c08f6b046a44e243dc32110f52286056801d00f2077cbc9487d80d602b4019890710fa27844be8ac5037a26c244dc21d1b3d1d76498875c911b188cbcd48898d0653aa43dc305049e01ac05680750036006400e8079064e21ec34d8885065e0cc419980c702ca1b1c36281df0522167444488e5111a247a444c06b008222244ba896f118e06440dd909e911301e4056801d03be006403a80c700d601dc03d888911fe273c446c1911f36428c12290a091130a0426f824f0d9a02b42b586832806236c4628571293649c425a847329ae2342442c24f0d360c9c05688851152222444888810502183c0dd8f3f2492616c446487b860a093c193807700ea00f400d801900f201eca16816d10f6593c4618d75123121ee00d824f064e00640b6942d10f6226c01e804112ea258446381bb014e3cea44dc281113e228444d898e9143227c14080411136232c0dd90ba913f02b410e82171181226ec4282ee90f7093ca16832700d602b40198885115221ec45988a1113222442b586830502213c44f8261037a226a427c68b3111093e1ab824f285a267a127c357049e24d44f5803d0082238c0dd884f1ec109be1e8806b00ea01e403d85b113a9093e1ab824f142601ac4f5807500f201ecaea85cb08e228244cf85b112b1093e1ab824f04de24d2127c357285a267c021803f2d52271c96087fd0eda27ac056890f117e238c10981bb062648aa035c9f500d622a405688ff06ae01e403b807500f627b401e89dd285a263c2908dd3243a09ec46b89a908d609ac05384451ecd01ae056807700ea01e403d806b120e59342e5824f285a23c2127c0ad120a16c401e85211f0a029c460406b80d60d5c2b5853d049e180c31188b3285a4d144ca8305077a5d9c46f406b86ae22bca16806b14124d14af585b1060a24d44bf88e2915f22bc2d893452bd60c14444897f110101ae03c807b0b9602b403a827b00d6264c46585210b6209ac8c6406b80360064193816d00f201ec2e5806b11ba16c429090e680d70c9c05680750032007400f807b014e1df44c485211ba657ac2f1921d0df6032c1c196271bee06ec03549318b6216844f84859815a007400f807b2be2214631886a1293614ac1c196268e870c340dd986d2e85165e03a803d0082010c03d826b0b2e273448f81bb1ea6) (ReplayFast.packedGroup 6 0x7bc0ec48d3861632920b5c69102d5234633a8c5c902b1a0c40a48cf8cfe536a44fc699113d22662fd88988f7f01143df476b842e1daa465c6132821231e0a9819c918b19e46d748c38cf6633a005c13d00150dbe1c7836e80d70f3403543c188f60f02460c61f179522fe023909a91671824afa48af813a059a450c5f13021227e23a9346913317aca4448958c3a4f1a448c69726dd2226252957091031a949ff41178cfa4432055c67b2b91006e33e974c8007050c00140118c0e5c2a005c0ff022d001e1ea800b0e4602ac0038011003521fe08192cc8167038c059487d98320c4c541486186320c5453148598622503241ed2cb10e9206e30b92828f43425c7ef81812245196632c85188f0716449d995c48ec311fc27b849c8ebb178c2f484388e1707b43c1883c8e0b1a7c26c436b9fc60dac84d443388b6514c21b873d2b0510be219842f0bfd1ade25e94c482ab05540998137099e1442203c409080e0eac2cbc0ed08dd12ae00c9254882b0064b6a43e3a64a144a0edc0490e0a076a1ecc345071e0d621e9c03501a61c1a1c1c0db01c63e021abc10910350a7623f869f274109be36882872c35093e040807f0b91083600c86670d865c1c108941683c31a2c27095bc837f188440987d7088a5212065c5a70b0e5eac358864730a203160f6839d029e039426440ad8906059a03dc69f095501e622792c12652201497b407784fe0b3c4444075a06205c47bc406b844603140504043889e111466c40418b3a167c361869d150900fe18f920c807b1ea49b8930110d64cb428d403380320224106820f0d89007e00c80f924a20834362401d866a0af415b8207034e071200dc03b07aa0e5c27d4019803e006413e98bb065e5f5200cc03300ee19fc30580ad007a0064474821d24c2006401e8033061e231200cc03d0066006c18780188037006401e80cb0065006601e807700664f0c42f924900322194401801b059601e4056801d03be19fcc2d868d037e1aca00cc019015a241cc2d8950807b00f40198c8f00ed00f60358939003225f434680ad11da0d5c4c2801b059601e400e81df006601dc33f856b007e010c433886526da200c423975308e62a14bc9859d0d6e137c24f401b803e006401980770cfe182c0358357015a00fc01e8041057a0c1400d898511da24e44be8de511221b5c433936d06620cccba98a8510b225bc0c889628037007c020803f057a0c140198077113e006a00cc019113e010400f803f05be0af418293a304fa00640198077003719fcc0d4019803e01ac1ab803f0082261434d82df0d8a0af44bc801f00d6379444880ad11da0d5c4c280750036006403c807b04d609ec2e28859066625bc0b28191214501de035807712e906d633c92de80ef01dc46b40cb8622220203bc0cb036a00cc187807703c2188c135897b003e4e8c33482df12ae191a0f0c033061e06d44a583e330b501de019830f036a02b400e807903be078441b80771296616c9b8886b0dae19e44f0407786ae01dc03a807900f6188c13586470b3a27b44f097930eb9078601992312662616c36b867912a106f62968382836b02b447f40cb93e600ca035cdf3003d00ce0358a0300d602b44858e0500d6279c03c807b0066172c03580ad1216188c1ab8a17003e007403c8df31302077c4aa821d2f264f1c4fd4033815a01d403c827b00d6007c4aa8357142e1a6c4f380ad0036006400e807900f600cc2e286312c4e37cca68955b0df612e40b289c1025e4112019c06b12aa01e4056801d03be242c1ab8a172f2627ec2cf81d722a9007e00c8075015a165c065806b00ee01e403d803305ca06f400f89b3141e272c05f87610b963f3200fc1bd00f201dc43e803305ca093c193801900ea02b42cb80cb036a007c4b292c712f9007e00f8605037a56e40da41bd90fa00cc0da824f04fe0c9c00f80ad00d6242c5c481bd11d900ce0da824f04fe21f4193801f015a01ac019890b11da1a040dec60506165012019c59703c206d4127827f10fa0c9c00f806b006609bc43f89b313a626040de89e684df165c0da86810c0a09bcb07896484df1a0413741e1836a093c13f887d064e078403587a10a3e26644b094431131093e43e8327003e06d403580ad12aa23a4c758938803f252c056890510fa093c2ce88a113e2075c34b806b14062774305801d0032006c2cb801f135e06d41938979043a1c2c9de424f849e2772137c30b3039093e0358a03036a621c0dd88dc83c3165c0f089ad053a113c4d2807500f60f44235887d00f2093c4d5826f136217242d3895884df06d40358597136621f412788cf062a26ac2b6868104de268c193869512ca493449f429d8b2e07844678597015a078447989ad0c4601ac4d98611036a1a0403a807b07a211ac01e804300f2084c18a826b04f63d9c8c18ec307a64c1a0f0c07500f6165c1e8846b015a00f4020807903c22414222827b112a2302121c6112b6507860f0861504260f641dd887d036a01ac12184451406485c43397a5293627c2121c075015a01e413d807b0b2e0f442358019019606d401e829d048608c420a8f20853b18541098075015a01e413d862f077601ec2cb83d108d606d4035803f008240848998ec3053a0a6c8fd9785106e219c32486d714050f6643080bf07b1078603588dd03c22382430c87d036a))) (q (ReplayFast.packedGroup 6 0x2ec21d8d6490832b146a8884115ca0ef4427495181560c9c6198327015631341de8a63109e113c630494981560c9c18e86e52eae25146268a6318c230cc4a3c3bd089e213a4a2c31d050e0b7c371849511da0ad2429c67b0f7251f2427c191186e1462420cac50dba113c6a84817997a322c2278ca88f132b24570844f153d1dc6167868d0d6902ae3b8831d242a0c9c0558b23197a322c1de83251742188cbaa8a7881571dc418e9215064e4d140558b7916922d941de8a33064a2becbab81910a321ff440087d726da1d449f39747030a2d3c5b9812f2fa22d6a055c0ab063a4d143b886830ad6488c30085e3242a0a4c19381bb064a5d5c0e4881710822a7c3c583bd0426188c408930b23f62b6c407878890830c4c4208d37178609ac0c8912f067243ca420cf572ebe251a40bcae11a9a36740c889448f9f1f3c0ef4789aa1e1dd434e8788902b1a749cf87792a1e1e263c494ee8f9f080c10286c48f1307344194771863a48541938d3f1b5a2db49118601268a364c569844f014e5ebc3e78771303e1e22055c85301560c9c56983131b5a0c9c18e9345242a364c69f844f10821e261928be88157205c4298327063a15ac9a292150156354457286dd077a0c4c05388b3064a2fea055c27f059e02ac6ce8949159102ae34682cf03761a0c2b5827f01563534570884f062620546c180770b3a16843c48db90f96545c91f8d64902f0c9c6588853064e0c74307933b198232a490a8c8b14f20ef465e80a70b62113ca87881707bd214e1938b7d064e2c8c1938b6d063a2de4ba8885325e648549028b4892971824109862304d6192441b92f3240647ea4a4c5b11029251e18990b49083084c420494586260f4487995311ead0d6625593e0802f005c1ac4943810a52724a0d09107aa3cda49fc20b04220ae249ec607089e618a49cc7a32fe124d6c23849c9263189430f9506925b0abc02b492b856a0a240ef492981fe5a6a493c0e92d5524962b6836d1c5d23f6310844911f91ca6b6b83d50e51248ea41891e924307f4c68491f90ee2476c53938892371b3416f90a70d8a122424a94b10ced245e34e85bd27a1245648b853d10ee4c54c5386eb122a170c48d89190d3a1b34c1d82df214e4f849be94770912125436294b12ad1246e182891990ee1ea4916491790ee629ca8d86dc922b21dcc538869122a1bc4379864d0b9a1b5465d491590ee47c2256c69d0959244e1908a5c92130ef4a2e86f48ed709ac3b54903886a0eccad54901876611c247ec5412f7e1912470c26b2ee90f1e1e3835091ab048c01581c6912f00bc47a8350909b00d401c803b006e404c79383fb202108e6304823887bb00d401d83dc8f83189497247458a0e15fe34d86c68afb3cdc7c184a91ef50b1e048816485430eac235417f91c2213202dc0f104f501660bf857f00b215f44f240598f8215f402c805b104e27a202dc9db02fe16744f495ef134e016c19488fd06d2248419398eb12e50a16c1a972680b71fe44da405982fe15f43e082a10c4a269c4a1850724a621d4438936d24620164340892105be1b2c2ce936311fa0c9446a94e112e5016634786251286141c929887125e621cc236878f0a7a016c02c874506c2225c29489b508ea04bca668285050609fc4b99343064a0b1c0eb88fc912f141c14e89b5258251ac4c642a18f8215f4150817e8e8b18943478039006e1e1c40f85850b3a1b2c16582df112e2482150c9011286141c3a289210d020a823a2c2df06d21b2c3a289b4854309fc15089b508ea1d2c4399418854318943478039006e4f8403d82cb0b3a0a849bc8584920300ec002836106da26d427e869f06d24f8423f807b05c613640999897039e00acb9f8e1491b31a04a3048ad84d24dfa3e0c57d13bd1d162ce87f88afb05fc2bf87450f820ca450a8a010c064f2c2be47c192122804301857d101e1f04ba38952912f09fc150446585c60b8448184650ad11e16360834285db0c441764745807200ecb2b457f8afe1d142b6877d268a4cec300830512e623544ed82170c3a215a3a2c7f3131915fe3f9857f0c1a183c464457f806a00ec3a2951f0f921ee4af5857e8e8b1fcc44b88c9268a00dc190831d122e1e144af457f8afe24a42bec0390076167c2be43dd889e0f720bfc17f115915fe01c803b0d0615fa0bfc91313f205fc3a28a8511b20c4c4928325064e575448089fd1322251c34992008e8b0c3446c417f82fe236430789d682ff05fc328803500761d144c883bd07c251643e24745922627e490a89d70d060c84492417f806a00e401d803702fe1d149cf8914922727bc46c891910ce246c48998ec9233246448dc67f13ad24669cf8605007600e448ac57f13ad08e601a80390471244e18c88ac8c4f0a5cacf45898d2a0db431383bf08ea16242094019803225aa487c0191bf5119600c846492170064933490780325c4a482c01924a1150e00c854284ef006413b4903803251ba47fc019263123e600c92f091eb006498e48f3803249da018c0190061022600c808891e32c9c5a68311144523b6a5786ca84633de4118914491d3027c1e748e58ce2610c00248e38d9e5f62470d2e92831237e2b5868304fe211246ec6710cce19b4c0248b38c4622ca059c04b01650f8e0b083e28f0b1a0c3c24743842e1d0a46dc04b2521235e2528d0483b3) (q (ReplayFast.packedGroup 6 0x57ac2f485e3313614c4876498b95862a4c2228aa293130a0cc2547118e2247e24c2c699311125fe7bb902f02e2443a4bec54f236925ee11a857705f123361d7849e91930204043827a91371a7c9564895a28616b6a0791908087010c2d68cf08087010c66484491989215e86490df1067190c877482f861a215a411c0ab1a15205634f97c90d8507668b29199228e07648474795807600e401a8f58868f085c18381bb27563cfa126c82310e2093491897432e8a2882126c82310ea093413f8b1318d24e7c18e8325244632145c885e3190220542c28c82849b208c43a936d10e6093459e8b43164a02ac58982f90d261a0c6f583470d3a20ba1a3c47301562c4c349831d244618042f285e316860be430f88730f1e21d4409936d273e1b3433b879505960b1444a81cd068e1654417cb412e8e0c94577434785f223245a188cd0b3a55ac2bc86470c8a0d1c0f680e508a620bc0a184fa905f0bfc8714795863a488c3008b430156187c43b870d10ea204c36386c509be167432382690686062c2a2424d9066208c417879510e61e3c43a8779273e226c5428c8301561a4c69c83252a1e2ef42ce826b04261b14126882b05960604162489b904620bc3ca88750ef24e7c2c2889b19025eb44bcc3251775226e4118875273e20bc3ca8585199520ce411882f0f2a21c4979869f10664dac66348338d3e208c439878f10ea4e7c05583250c3e20cc2c2898b190120ce9768d248f2b21cc3c78ccf1a823214419869f064a349c3ca8bbe906734ec8fb898506262a62417c82310e61e3c43a939f0d3a20bc6678d3b01560c74a879223190a16742f186c50b2a0b2c0e68894905f182434e882310ea20bc66580ab063a187c91185e3064a2eec13582132f3120be34e882310e61e3c43a8779273e47dc4c2950f060a167491186c50bc60b2c2ca81cd106620bc44a8c69064a2e4244ac693058520be0558cd506522e8a411c29312f225ec4be80ab113622544118cd5199e332c130856b0d06331c23a895918d21a646f3882f0083137c9cf80412a1d208e34e8281060e5d0c92489851a7634fc19482612e861ea43a793010f4a11b492483070502182441189891776348c09794cd0c4625fc29f8184912b25f44bc88950502263244ac0ab19aa333c5428329174609ac1098c69112a332a4c6c97d12f20c1cba19249131a351c6a0869b0c12208c69c498d92f25d0c3d2878f12fa25ec4c68d4d065209845df8d270f2a32124c6c9792e861ea498087a50f1e4924183897d12f618244c7898d1311263e3048307125e34b434f898e925f11d4497498fae86492418388231a7d2636194869b04c2208c4c5cd230f2a2eea4c4cc8b04c24dac63e489b92fa02ac4bc8d33199234dc3048281060e5d0c1949249177226241358d31113631fa4c4c69d104634ba4c2c60f104525f63788693314e32124bdc97912f634544be94fd18fd25f669980ab1a6e332419482172e862ee43d3826b0ef253724bdc97912fa0a041839743249225ec68c8609130a347c34d88231a2d261668c861f300e31ea4bdc97912fa25ecba149818a66526a4bfc6092e861e9c40992c892fb25f44bf80ab19aa0ca45d18ccf089220b6a05877b8ef620b4a65497f8c56629c3778693190925f668c897d198925e65a18979164a25f6c5380aa92f30a044bc8309144125e65a18979167225f4c538b4892fb0ca457793b512f752dc3d44979b14e2d24194869b04c22bbc59d93b508ea1e94589812f0d32577cbce4975865e1b1a4b9c32f27c125be1de896ba9ce5d124b4c02d005e0a424b2c965028e052c199900a92cb40a419981452211258e857905503023ea24b0c1f5117e42247f7906121060cc41c7829920ea0b64070929e90af085c30a885692bf1ff4960495998d209fc608495798f209fc61141d9833e0762210c263084217fa4a4c35308e6126a18fc287063e1ba240bc8770e1a48f217cca2902de2db448f930105f22cb440b935916d50be64a482f916d5254e14481c485f30be4514494982de25245b642f982de212c5b64251a12254bc88e416f82de0ca457a416f963605bc5b381d704a22d2c1308b5308ea0c9c59682f185064892128c16f16ce2c6c05f8251064e2cb20b7c327165a05bc1b08b1b0506087417887a70f4a1f5c23682f9169609845a9869925a505be58d8b2d0506087431886a1047e5ccc2cd8027005607340b782f10f4a1e3ca6c8b5304c22d2c4a98955817e3eb2128c1d70c5209424a9c0cf019a009c03f81de92a308fc2c081d729563efc35390c284a30874141825129761dd24a5c1f927212526a168b3f128b0ef4429c51910834c0448f4817863a4cec90a8b5d16d2251c59f47898cee126c1a980048e37364c2ce80ab2cc516162cf950e894f1a2c40f880329f6161425386b0815702ac192871b064e0c7465e8ba1268a48546548c8b102e1e2466086e52eae25123c4c607077a188c03c8c9f04de32dc2b685a70c8a20dc8fd8213164502ae38d80ab064e303a38dd33b0e351d4631493128e37639c4a48327063a254419282872bba585c2f185e90c022104346871b1a7e35345e18b490b62214c41c88e08e370a1c1de87890ea236746c98bdf16ca16c42b586230426214c38d478995c21e2c3c4894b14651d461de851910021d440c8884f030e110422784430172) (ReplayFast.packedGroup 6 0xa0c607471b80820c844cc460d8d261a3c3488c968a630cbc02044ad8a7e437a1d7c69314390d2e613899f188d0766140876e82d714842838818802750b40208321063a1b34af48481005a05ac00985210a0e33fc24e869d2aba048a0b5c6bd1055004ea168915101e05ac29a801282d70104190831d060a12b2009c041285a57a401480b5063a5e2401683210d9a1204415869d2aba048c1d785c5040a01fc23886a906a600144b486bb2bda0e8ca0e8965219e21f445f833303d21a1448a834b0b3a203c009853121ea036c48d871b10f208fc0ec8ffb21c241540b880ff2d7d004e2ce942d107e208c16c885312061e6430d863b0eb61bbc0b588710026246c8a783bd0ad6183487f81a123f52456a16848100820c8418e86cd0d3620aa43cc93102d705ac5648b651b2e33dc2b6882e82d71bbc43a876d02d62a0460b8cf11656607c5d4416b8dde21c4918830502d621e4603416b85025d0c0b544f1873a13c20b6c0eb01110446088816c90fb0104190942d101e0c74366887c9167442c8ce853f233521f6af48481005a20ac09a869d2ab9004e8d0914f207e07d414c80129047119c182883f10a6208c60880431efa2bfa429cc3326722c3a411c85310f2301c6008c0915fa029c411487985061a4c91a48538c3e60aa41fc305149e244c5288a63304a286a298cf311ee20a647af44ad849a2c042568c1082d714c41de816b12322c12415c3532bd200149db48238c0e113c41f95d8902306445f9480f92e601023e6c3c50c6610e20d6c1ad04520a460128290895b12b461646418ffa20043e5876d26e20f7c81686412a091dbe13f8c6e8e87014410280888a6328b45138a2b259e21d4409893c895b30cc30f9807180101064158040846f187c3168af68083203c2568531122a010411b874319fa33e41948bab077a2a0c43e80a71cae22ca3a1c915101e0ef442994e72e8518fe4c793e2846f010448a8853101e488c300823705025d0c3a183470f4a1a1434d869f1bd611d455e423790a6010448a880f24461804366823703761a0c2b58a8d150e0ca451c8a6504d6188c109881104fe2614a618a8514fe522c53e4237901e245411b8853037601042568531062618fc4118329175e084c8f6876f245508de42984ad0a6208dc31f934519e108de9a28a808083245411b8853101e12b429892230c024d140208cf9150633b4053891f089e1f34bd7404180820c4c31f8cf1123e1d1c8f6463f862606ec31f91b72bda451231fd2230bc616742cf8a85134a1a74944859480832a04543844f314e23340208874846f214c40792230c0248541408307042e5d0c3d393710eda21e44b5856b0e86500c1a3823724de1a7431f862515a925ae4b580a72ec125aec538acc922b203c1de89150cb225aa48cc30925c224624b5c915101e2c443498b310c3e26aa48ac85305f21a0c2b5880f077a245459b832915da2c4413f93451656261428c8b290ffa09843eb93e7164d245640783bd10a60a0448a8b7906522bdca739302922b214c40783bd122a25ac5194915901e0ef44298329122a188c4b78a18922b0be428c87fd10025f7c9b897452ba5214e40785312446180442982f9161215ac1de89af15fe24544d88b0e922b0ef448a49b186522ba457e821d0c460a0c95c9302922b14c43729345160e4b8448a49af8a62214c584880f0156187c57e89ad8d2626ae90386ee90a7203c1de84ad0a62488c30093451056214c4a2899f1356296c5318a510ad60ca410b8a35149e188c95c89889357113c1de80a707be1f149949249258247cc60c8c23182a15ac19482611706304c13586230426530a4cfc3bd188a313452c8c170ad60ca4053830d11662e1a429cc1d30764362415c80f077a214c055480f895a14c491185eb242a203c9a2824d184e267c6168a531356304418183250cd22e14363826b032220aa4d5ca53134f0c3486c49a5862606ec85a49a3839657b417086ca901f203c9a280ab0a624854126899f1822085c6008c3f09ee11d4612480f8a6248549a2824d09ee30b44d48c24895b12b44078531242a268c48f8923260211d428c83bd09ee3092466d243314d12b69a289a7134a203c90a975f0a62093427b83bd0a321ff43fd8801273e11b49b888cd135a5d0c2568ced135635aa4d6ca2716a25d1459589ab815626a630f92ec895b485412697430376543c7ab84ac934f14c4c7144ad8b3a488c2f18ab1150258ec536847501561a4c25641a7834e07224d2c53131c626948da86e5134a203c24a921509265d7c8a78295053640a479890332ad625ec81e49a593461bac29e880f09ee14d20b6d48d02d9203e90a9345101e09341de85192602247c4d148cd96be2b0ca8e8f56901f14c4466927f2446180490a89a32452203c48f8923260211cc32884750a32127c1de8353185230942bc859d00f5268e0558168933f14c490a8999849a2c021bbc69f07020ddca34499582ee05d48054993864a05a24c8c46108be02224c7c69f09aa2054361838128cd246eac891dc919b1b2c363869d2aba5c1c2989281119a1b2c363869d2aba1714a0e807f06864d140ce4531a446179437282df123619a4ae782b7092a1b2ca57974f0a6126362278443155114c616f86e52446179448d8669056e1254365869d2b9e082c2e283b3295e4f8401796df0d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e0238b4e879718dc1c3c43b086e0f2c1c34b518076038c5b34b3d808e2d4208ecb3d023928d60a28a3493f3083c4fc4b6d813a00c25b5c1a703922da62ba867696cf0e5c9c84b5d845e0be25a9c1f5053227f21e9c3d30e56555a5a8c04b009241ba5a7c049008a3e525a5c0510402022259ecb3d20ca0a6c83c4b3f9baa0a5c14c90f2967b0a5c14c9066967344047e2818120ed2cde0a3814923392cb601b968293bb07f44ee4b29902233ca593c0df01c63d42511ca23158928a60718a289637051c0a2813d20b12c267678ecd0ced16d607191888b5716ec2da85ab1b4905b6026816c96032c048ef839523952c061cf839123a92bd657a80db01c63d9a57acf4901be43f2576caed15ea037c06c8f1e95eb3d2c0698fb295db036c07180d51e4123d647a84a1022625a2574cfd90302424251ac14b027e3faa514c0d51fb1288e2d397e080c705140314a178d3249323cdc6050cf21e6a306c60d0ddd285658c8b6516562cf41de983e942736c42384a0fa78619fcaa34a09927e49c42e44a0385825aba500c1f913f927a60a289e893fb051cace82d893f73e347f981811fcd088e111940104cd27e62e48da1011127d61f895e893e7060482749f18b62167c5b849ef81fe04c21a7c34f094127b684e81811fc927ae0c0909893d3052409e905e93cf04fc0a68fec811f012c04740c1828a047494a80c093cb099439349e1871a5aba4eec3a12d1d276e079847093af133409c44c1874e13040ab851289f700ec27d49b9895226e24eac6cf0a69274e2f285f508090aae155867693a318ec19649cf809201147d749cd939a45dc0f9913e939b07d40fc91349397272c4e681fb03da45624e6c9cb22a607c48bc49cb83de07f40fc9154938f456c0f6917a9383068c94b49bbab020f6246ec4c711b926d6c618a8a9367052c95b49b18a9a0fcc4a149af8402077a39fc73f05a926ae27094cc934b04bca5f4849802a05d4424499f8dba113c2248d1a8d6b1a9426c42d385a60b140a186b48e5316c4a014015a7763fda006d39b001a00543944999a3b63e1c1ea91c4931f3f142079186915307d40fc9138800f0e5c00342319152503c1184985a9d22b824b9c01314e9233e1438a87050e261454089731512233c54595d529ea287c53d8a830c0260c454683291472188c13582131045261614388cf2bd62a2a4b9c287119e004c545496fa9362a124b5c2df19fd233e14388cf150525a61ad8030919f0a1c53288cf151a1a4ca6048cf850e233c4b2ca7d065228e448c8a1e919f0a1c1308a7f050e299434c847504fa233c5414961af262a1248cc61304260efc317891910761ff443394150ca21f7248cc65b0c9e4a9a48ac1d71189240e2248621077e104c9b095ba917f149c8d84897912e00c243ec5a72c19205e40b85988cb30ef432c48798ac6157c429c15f01ee105241fc1032a4d208e22783bd0c9220dc979985523f500660268018903319d424d4811829205340a79002901f17d42f684388f7f00dcaaf479dae2257a2298c3fb2ab1120625480ff27310d2e08382cf0db90d1e041980c85233e748518181208906b60d685fe849b1114c5541d98f564daa0b5c0270521004e0208321285a0764290850702d6004c24086cb093a0cf49228569005a591a0ecc041107e1a6c0ec832f0d8907663ce883f0d360ca43758041063a05a4a16880f064257b4198824d0a621efc307834b037607641a390b3175209ac67847bf963204bc5a84531994204bc6b5424da85a09348fa80b70f7d09364078823107e1be434d85310d8e51dc194804106420c743668571049a1b7c2448677196606b494285fe849b0104407882306660cc4a16883f0d3614c4a3b879d06520c740b4824d1022113c3e1970f21bd1f0e85681811f4d1efe0208321285a20fc34d85312bda004c3ca880f10460ccc19886f926fa51dc3ce8329063a05a436691f50b8a24040f482050f7e031c01281230f86218c36f824d21be113c40847c3824a206472f87c31d752066b1a8937274e2bf23e1c005072e049402e8047027e3a9c38a819f1c563b6c932875f2a511efe3668041063a0c84407883f0d3614c4a3b87c3285a47d448088230a661b1c3ae87bf092a1b823e1d3f712d20e1a3dfc83f0d3614c4a3b8041064250b42e2820503d247d448095ed00261e5440788230a660ccc19886f90d8e1e74194831d02d21aa436684390eba17d437084890cee09f43df87c321863ec4023881902820b046fc8106903345ec1228fce8f871f0c86182c121a11efe3df87c310320b0487c901922c63d8c8b0838f2b29206688281811f911f0e5cc8b8117222e3c40c8aea8f7f1efc0c08fa48f7f3ecc87c824521f91e763e1883f0d36203c0208321063a1b342998331065e0ccc362937d0d8e004c09b879d092a0b5c27f479da0fe57b483588792bda55140b486a910a610c42118ff103ea0a6416c879d20963e4c3df904e90f3051c0a58fe890a705a435481f5208a410c8258fe7209a038414c804b071e4a723e1c83f0d36203c02083210d521b34a25832f066617b4362947726fa1b1caf68013021a1f0c27f90692a8a41f44b289609023041c0978b5519ce204455b483f901e14d4411c041063a542a38dd0cf1ff60a6485c424d80820c84126871b218e2e141358c2c903318541a3476f8502) (ReplayFast.packedGroup 6 0x1d488848a18762155c6e745f18c0a181c54e450d82ea05cc79944098aae119a203c39b072a46ea1d6c145029640aa1d3ca352162434486d81f916a1044600f944b2936074c1d3869b0d9e1434283890b075a0444143816912a619d42f885f30bc6101c249840506a2260c00c8906880f17c42f985e308122284203835b120f01b405089068223007ca25890b0d9e1a6c1d685ed13da0bfc08849ed803e074ca25890b0d9e1a6c1d6850d0bda513419389ed066e56a40b580cf12c527b600f850712161a6ca2581d312a6142ca4d85c50d89254e03f957b1c0904463678110875b17b4ab383ac92171ffc6d048bda67a05a2445d8e9222100ce0198c088f3f30b43cf8f8a910f27b4894479f82e2410239bcd7513da2ce4321825a88bb035406d8f22881709148b643ad8cee12246fe437d82e23daa14dc28d0061007e3ff801e84b72ba488e4041866e1b1200fc041003e14b42a985510a96096c24b84032aaa58bc6d34267a216418c16090fa84b7007c296855304b65554a628da684b7010400f85510a9614b42a9840328c60eb42838d172e2e3364123cc3721dd069e0b990d880670a6c80e8295201d007e00f8533006610ac1d8851302ae0f8c6d3416f86460d0a057c347068500ce5dd801f8dee010429983c50c6e1b3c00f84950066108c215845d015e3c5428581292b0d02be24a84970a1a142c5098d050bd613fc6fb929304b602843628289112e1d0c038840a8067125424b850d0a160f1431b86cf080610045b895a709fe37dc949825b08721b14144805325160df40198267015d007e286850b0dee010429986370d9e05bc215845d033a007ca62832905be1b1412381a702520fd44729586848f0b7cb8a8342834f143416f819d05261aa419882d913f60a44500925a803f1434020853302de11740ce850b0dee50b419385bf034e0ca400f82e109565934b278737048d007e1a1801f048e222c4438737b1d622f22dfd42d0645069e00a83f521d105be37b80410a6605bca6281a705be1b142df94b10dc516fe0b794c5065236bc39b437d80fe16fc6f980b0815f23cc2e280af06fa242a39bc0410a6605bca6281a706620b7c37b86c505260ca435486370d9e309c14487cf1b4e10c420581e9167a2bd451a8fff05b22cb44fe90df0722465a16cce072161069e19383290dee50b41918daf064e0ca428586cf184e05ac0d382d9018e03ac1a186c110ad0b661e286370d5210e40298953066a1b14ac98a35002a2d4c7ff811d0e6e1e7c92d90d903de0a5c16c4953868603ec255416f8a1a1bdc020942d0d9e0674a548339066e0ca4193833301de309c4a98fff28da08c40b7860321b237ec50c8a31143e56e450d4e0b9ffa05dc7a24e079ffe05c47a34e05b13a2282700c13f029641fa6ffd09d20ee190c8484dfd8bc661324b4c5f10bc603dc077896896a744ac80d8b5322b525a64b494bc9ba70b7c15a49f3a15227cc7d249f981e227e26d7d6951b4d0106874854b0082374c5ddd58b197a2eec42b832904f50106874854b1b5e01042934dfb82ee3d1a6fcca9d088a2ab26fbc4ff054e096a019c0f1006537ce0148c1a9bab3dac7c586431f0136be19890e91b42152c65e958b1ba61b3c6d78df30dbe14cc31b8dd5085f10bc13188629bab53146d390e91b42152c9928dd49b7336e48124df3a1d2152c2934de584ba0d326eac5532afd374e1d885511b9f250c2894db9a082190c81c4db1a3b6463c32191e89b4f369c8584daf8ae2341c9c14da79f5a060482b4da581d600ca6d0c5070026367e29390e899b333648914d938b7e02226bad2752201309e61384890926274c33b4c2791ca309a6b5c1292b45352699e8c1891eb187454245b9ae9e4f4c0b388ff0b710bde17b8227044a23d2442c6370d9e0f2c43180c70bd200a46b78c1b18b90f262f5888481430f240504d41850e623a63cd0ad18f24352698ccbd1091345ea3194409a2b09ac50e44018bca17d42004d058bca17d42044d0192a60ada4b4c4932b0523e647c8969112d254e4a982bc99fb241c15b4cf39822113c60b429b98120a6c14b912c99db0a2415c47c38f86414a509ca13080533669ec8ff89093058c17240159092005479c8ff2997b021cac74549977a288c30285490db532de9d88dd1194b4e546e74c97ae625e4a641c25b0552306263dc7f71b9931e60ba8f4298bb18dcad58cee901f59444074c53812202b2628c14b2539313ebc68648988f0574949956104b531166238c452011311e7ba817502e63cba622d7831e992c6e2d885a71a7128d651a8b1a931b1b3cbc3498b931626342248a8e986f59ccb2043a7874e0e22616c1911445309eab384029833057427f4c158c063052111c57100fe081406480cd0c6a088a60ac67b2bf256f2609c63904cd302689791730532407a603cca70892324a5e5cc510b62313a59fcb3f2002400c14a9004977b3404bbe8da6971300dc01d80351e552da60e3946d16d12bd657a8b8896372c6c7f4814120052eee1da85cb2e2e020c20c49eb93d63f824e5c1e903ca272a57ac0e115e92e2657a80e501ba3d2a5c3c037007200d47934b818b3e16c465a4a138762284a1e5c437074e0f2a5b9d5e7274e0be22dcc097087510661d384188b6712e42cd45a98b6616e42d48da496e317acc6a4b678ae64eda08ed5630239)) (q (ReplayFast.packedGroup 6 0x19e409546b38cf61aca682c3a33145243e4878cf497bf2f7c5434985950e26145394ca5b1862b9a487c90f1b45328e6ce8cf129d2328a63dca6d29d22a0262ecf91048a406a62ccca7059e312a5efd7432466546a5c4cda7085614da5b6c7ef2f1204245b64a35a08e3e7c0c090a494333e64122907293071a1c33e91f1059e537a487d4e9194d22760118021009a013c0b38dee8cdf227493085ed8c160be22a4ca3520551376c3d86e089834fb412b417182e2449a21fc04d1b49101e2ca84dc874f097c12c859a82e340fc0b88f8882df181499f40bda24242540c08fdc80130cc405e800902de4e0c1d88d052b1215c42ba80130642072478e92651215002668280bd0cca05bc9c183b1092a562462c80050ae20c1426f83a7080e3c746f48009073610fc2a48d171d1910fe72395951c55101e9c183b12b12124c2f685f5094a12f4709890f2b5610fc1e88a191d9a3c747468e2b1df6051420343a7817a05bc9c183b11a0a562462c8571060a137c27b8495074e32942a497ee874f15c461b97ee82df02f42b884f70b8102f6199945509f202f40b784f70b82260c68a8da684470e043e6416f817a55ac260866f1a0a124c27c80bd076a13dc24a816f18ba1b3436f85cb17be088c6d3416f95ea2e241da824f0b921d0c0f482d921be432487684b9167a0e9c227816e98bb31742938d0498bb13dc05e85c11a0a124c3379509017a13dc62e82052a253176352859b181312e4876466f89ee302405e44c1898613dc26084bd08fe3c6c3374b29955e29f4a748a6886e70d141c78372946b05c47b9437d86fa40923e7c1ab0f9d1e7e1ea8f4682df28d486e96c121b502f619984f71ade02f4233951702dd19be28888d10ced05bea2a90ef02de42c205ecd05092611fc27b8d6f07621254ac4866f0f3e02f425d84c306d51e7e27c879f130712f42618f1b30b91e7e6b783b11a0a13dc2209589092a11fc29284930cde260c18284df12c612e429b94410f3e43ba4c1c30509be545c3cf90ef110e130c05e479f965230da337c3d1094a260c62e84272a2e19bc3cf8c7a9adf11fc4f684bb017a215a68bc33d0d8919be6ba8983081a2c6a203c40703f603840258b890e0e1c4c3dd87b3238e0d14abc8372835b19bc0d642eb84fa0bac4674d15ad2a555413293109a0b51548744ccd839e5f1a63dc9832a2e30dc8f54c5d8856260a613c1092a4d2f7ea898bdf0b8130262e095132af62f7e1029310965330b42a4400781be001a00ec33100391cf6a55873c941f051459449578c16283a3b7c76f12ad238630488e097771814c3249f18d2a5d8a407c80f13e12e1e296979093df04f44f74b7182b23a724f3c14513cd1e76105879c921f01344874b538c465e62385c0490e152d4631794c2882318742084b3fa1f641cc0c08fbe817b02f40b44b1ba22e5aec88945f98bde17e421f4ae9943e53a450e4a198762284e07b846e94131a4c52749fd9a2a28da4c1c0ed130527c62fa85ed087502f636880bc93db4774abe919092a72d941358bde920f572c2bd411d9636047247cd2cf25b624ca321d12521fe190c88d48a1a04640f43219036910b45f48d9864323551cf639381e705120ad239bc2ff0659159610383ca8a0b01440d588f8886b00dc9df43ebab6e19221e6c6030c120be21e5cd010395091e7d5824521810476b448d3c803f007c24a8434811f0b7c1a1401fa98a023c00f811d0796091c1e683ff07d61414b4a971f12c50fc61da871c879b023cbbc83ca848f023c1e580f1003e526c12383cd07e204b21e6c08f079604746f2971f0f85091e123808f0796047400f83cd01e2007c6f2955912c50f361e6954f0ac90f3609686652936241c19483cc8a0b0954b8043cb823a023c12384350796007c36785052aaa1cf4b4a812d04c61994ad195248a0b007ca4d85c10e6d10d600f91e687e310d41f88dcc886b31ecb4943cb87ea2282123c01f03a6023caaa89fd023b0ce408e801f2936254a08ec08f066e1a6c077816119fe0672088c0d901ca3f12047d4c50222023c08e801f0652526c2e086cf0a3e562c1f18247019a031c0968637078a00a4332886318360fcc21a424793d6449c0b7cc2d186d047600f8329011e05bc08e82470aca116ca11424782de5f1c08e8111003e526c2e083292b1651e4123411d82de044400f949b0b825f1c08e416f803e0444a4d85c12d920ce46d8411d986e27aa047d4c5003e0ca4088949b0d9e27b409686370cd219941e5816f066a0cc493482b70a0a019c075970d018e17a401480271ade306c38e8c5d0a7a43ac13d885d03d20054047811d01b63e2208ecb3f04ce293a047cb87002a28d47ff811d0e6a1cc40478755032e445a0b7c01f02220ca44f6812d02de228448384610a0a031c0148667309d141600f949b02220ca44f683cb142505be00f949b02220ca44f683cb064e04b433286670cd20f342b2949b0a4214140b488572aee28240b743cdab1622121e5c6372d920f2c07480c700520f3466649ed93da27c400f8de514271ffc4b149f1867227b600f949b065204444f689f1049e03344fec32713f705a46d349f193da007c194832713e2508c4fd49eb93d644924fdc16912c527c642b86a70e6d27b600f949b0222254eb6483e30ab217046d8490b93e20be2210c42110c5241e1d88dce80eb) (q (ReplayFast.packedGroup 6 0x59744318da6835b49c40b581ad020a49f41e7842d0b3506b62b881ad24e110be0b490e908b20d0c29a805708fe14dc1918ebb102a1b340b486df0b8210bc5c48856885f14dc4e881690dba59742178da6873705a416c402987360c8c779839b0646569c01486cf02d21be42df80b7016a01f401281331bde024c36f90e88b7f16fc1cdc39b005205a442687e10d9e43a437c9823025202dcad18e5f242a2bfa426c6cf06861be407781292a623afc42688a991ca3b12426c7172b451f86077980887372dc46c987e106463bdc1a1402982d200a477982238646386a014cf010646364cad385bf016e02d40148081064614d40b4847f1d3612f46d34147a1a222a486490e90a4e0fd486f80e5109a0f441fd8537081a14d402a8da7044612f42e0814710ae0e6c7e34f018a6a14dc0b4834321d236cc7808e072a2d3c062e08eff90ae37dc86c4ef982d2386a77bc15b05c92c3658690ca9deb11fc40ac3810d69098e131832c89af0094922849e841b1a7c26a84d700a620541064ef3a85a54c214ed6a907460a72776c0131dd93bc693f8e409c0f084470385ca9ddb11fc27b96190a4d148e29186172f153b8e29098369dc342c40ba8f468a934344b8f85489db3624c6d545498a92442a25bc4b711e61b2a09dd7ef24ae04ea0d3c1a721613b4eb8f8e4180ea14362868f5102ee403222ec45d1c823d4275ec34725013aee366849505ae279a728d42d08cd1c461868710917f2bfc45f4e1b95fe43626c9d42d1d7532d623f8ed2983313641d1849a961b3cf40bb8ff4941f16349b249e988fe12824f3c4bb1831204602b889a8d1f1a1c349868e8c87279c321468f8d1e32d2321c9e91ca2050c7f4439b9022190c8eb839b23791d0e3a1858d049d20461ce8d92828f283c408814695ff2c3475e8afe910b053470d45038a06221276bc39d26ed051e88381470296401a6c9c397073e470a450c393073246e2321c399074246fa281c8a102e6190a277c1fb09dd14062818501011116f62de8d9297c3169c2d88be09dab11fcc1c97bc9da7015c24a84d69da30e74264446f874a11ba385c0d70e153b36b3786dc9ad703c46b54ec782b213fa762c3e90945301e6038cba9bbf113c6ef4ec38b4e56ec96e8bba9d8316741b097c115092c0e18c8b029843149c70149bd88ea54423b8c67d0ee120f641e8590932b265423a89bc95ff0c4457f49398cf224e25acd2070b2126564ca925c906320c45ac4b0d9d7a2c346104ebd86260c2418b8b348d93137c3644c419882218418b8b0e920f180c4834ebb816a623405b4eb984d60be266cc2f519b13ad62b6862924dd326e3488c9a9a6b34d4c70465584260efc32a86570cb647f4bf14655877e5054be587fd0caa4af2582c1eb26ed20c618b83191609173e13f88690d0225342e788308c6b18d4bdb4c4198ce0c4c5bf4b4d98720c4c5a64b5998820c4c5ac4c658cf231943408dc6905f0ef410993088c83182410b92c1077a029c320451b877a20bc186851a9d670efc1de8cc495ef085c10e8af69d6353a45894c158b623052736c3091cd9326e3438693193539b63458e6c8a37193c28d4dab9f0e46c40bb903a977b2ef46d54b0d86120c345864eaf8cce127a388c2170e2240b228dc65b0caa197428d4eadaa42129e253885e9d5753a463e4ea990e24cc496a4ea38cf22df2736c4751cda4d3a74dd42d06be127a63fd42d18fd129e9248447a652111a15fd7ab057e129a74ac5a72e813a4e36b885f2652146428b85df108f197c930456f8ade11dc4234e89aed61912743c6332ee5177633486c68a37177428d4e818d325c2273fc5b12a1d39f634e8e778c6a06fe30381be9cdb0a0433e85dc9c7f199471f47a38cf21e8c2c84e6ba85a5de2732c6990506211a337c2830cdd35263688d489cbf5a1c73d4e5daff60be24cac5cd0db521ae9b8886b2b9925fe4ca897e9bf737ec8d84995932a3d3c0b98f309cb312548d84e57a2be1c9c8a24e55892a479a022c04507a5394e33f921294472b145119666869f306c3fb834e83830704c104e5193ce27a48034e4383de07e48ab4e4188ba034c7da474387525adc3a149d3800a0d4c4e94e3f8ce619c43c44e3d810a01f42374cfda9325e2467e44ad895a42c248dc91b224d0bf610583ca844f568417e8227022600c271ac25d065938b68be8fd1048a4572711c0f912012d8e35e8676960f388c5838e2c907b16c441e4b079c460c5c18c8b06965738d45b1831906222caa5b1cb63061a33d2057d28124fe02ba71dccc91a6e53a463f4e35958e5bfc5134e2d94b20c545134e2396c62b1c1898c4a982f305c7118315272d305e6258c17061e2c1a711cb63060e33d270dc1431c4503ce0798e1a9c5328bc2708a249c47053c82c4e21829604fc83d4e1fa9d228da70ec53523cd386eaa781292add38668f090970952474270ad3d10cce126a709ca8b14c20c1c5184e0d950e2b7c1878a2c9c0f02141724e05a36237f689181751f0d37ee8918173207537dec1d8b31062630726f9c6910d2629aa6e7c30f1449373657388611465308e8b58c230622319a6d2c0813101368e103808893bb053c4ee493192621bca6d0c8c92b191b8e85386690dc535be8b58a628bdb184c2f641a58bfe024c0d24aff86322bfa68bc30f062a294268ad8c919a532966528a8a8257) (ReplayFast.packedGroup 6 0xb7c5a644018802203e78c853900f62cdc33285390d8a24dc1e7877d02d214cc29a832b2d2a203a49bc32f0f11235e24a8f148a733c641e786c127c20f3c581877d2c5e12547338da9101e14e41e7801f101e1b043be85f712ba2e34609810711ae064449b48d78ae235b45ed8d5711ae36525a6c4952c7910061e7877d000a0d4c24a8cdb080254944074b0396062cde1e98b07a8aa32da581c3cf0d824f841e7877d0a66569c40744d784160ad21e7c6650d8e0f3c33286c70e2e135c4e3c2df24fd135e9af84d7065e271a4e8c30316563ba226bc6650d8600141a9867105be135c4e84af58bca364c1579222879f0f3c040960b27dd0f3e3be866530121b1a014c3cf0052399a4fdc14f029a39e23bec77d1e3125d674181431c6122fe02480471c651df63be854b117d1df633286c712ea056c3be90a7250125d600283530ce24e723bec5f70efa19cc181866512e91df6332877d1e2a152c361851f244e02da4e8d22701611e26b438e4a8efb1e240b48e670a96271c65b86650bca1b1c3be82af0645271eb528e4a917f19ac2838e3e8f13199433886730cd6153c2a98788850b18ec142489781e235ac05b406b866601aa392d62b24ca0be2039c07300e263ca035c06b1d1a5fbc0c887248567073c15c406b866601aa0d7c72719da077a0d2d5a52b0210f20a3c4cf098e4cf2035c8bf1ce201aa08fc6791d8501ae4e388bf0006051c15982a9034a0c6c44b84910cee1bdc03595a3065a18ecb95406b892219dc0e786f70006369c026832d04ca047c24c972b035e0f1403549c7917e000c1908d9e931b10ac23348e5a1be0e7487148a18282052c83141478006225c0a388a10d9e069419086f92b46149a450c147034a000c18d8321112e05a42938e712b46274429b4263873a22820d2c0030636098cad381a5039e0b1c6d341a584c6000c0d282632b4e17cc2fd80f3025217acbdd88bf112e239403e8da72c5a5862472c07d0bfa17cc20c84392e55225e45f90e8834b17cc2f585fb012617f418d832f0652069444b48bfb1b2000a131c263000617ec0a382a90be617ac18d86f7131a19dc24890e8912f33b411442638006051c18d8263039e27ea1cdc14b117d051e001831b073501ae0358431112d00a600283532ebe5dbc2004003800600a40a3921511c900a60a3831d0051051e18b80032b4e051c02b8b711b4d051e0a383170052000c58181a701de3afc09483030cea5862485ce43138d2396a9880b72ef2609a0a3c8e500062c0c18b95a706660cbc198890b15ea000c1fa83172b4e02ec42b95ed028d2c0e2938af5862e43a2485c0571b4d0c5e00196f5062d213641f8dfa862f00a400182f502775c7cc13930e80070c5c09d8003264a52a41118159285643a405d85cb10ad000e001813b0359000e18b8029064e04ec87480bb0276015c874849521c6369c014831d060a0c941978331019a4344864840d085610c40fc8af510ae10bc991884d0322418c88b8267000510be013802b3116031a18bc029064e10bc48594a9027600a4ad0832503be4c940c58339062e1b942e580bb10ae50b42c543179b5602ec09d90d918822c1c30f95370882112442b83170b92288e988853492170ccc21748e5864e00a2463cb9d172a13845cb484d958a1ab462c86d910be47dca8d884d195122fe0a0814f20bd218e2678676909b0b3c626442f82760b621e9d67b1ba239ec0bb8e10813f027c0b343cf9bc63a1209dc3cf0cca19c401486d116d62394c49833702750c5e5a6831716050f3e47294a9264a231cba792eb117e00a4368833706720c94b74832705fe0c04b1081df0a6e4c442e489cb07a659c41e78617078a10bc20243cfa446162c1e743d3a64a4c44a5485c9081a624c97580290da2149c1e28055017610bc6dc8dd502ee213459b8fd32302457c431824507a510be2178b7491cb00a445f832511ca3af472048e5917e3bc41a148d581ee49e2463c8bf1db2381445fc2f50051218e93d8b00909b627c25a8533183652b421c47e1895a438a0d3c1a71ffd1b7e042808705c916fe1fa8466819b033cc4680cc885f10a4509442d9a2a354a163c103058d0ffe08e844f14450b5e004801e844703d422c4029805205a41988223020a43a407880b707fe05a49118e1a844700a4198833902d2088c0d6424fa1a642ac0ba8f408447015c014833902d2569c6d3410586720cc400a4029844604140148169294a0b62111c105065e04140ad94a3005205a40d6cee121b104160d68223066600a4082839a844705a41a180f71b4a3bfa082c1ad00fa01fc040802911aa048c0168483020a088c191942d085a49c4127835f06661b3437b929305ae2dcc24a965d0dba30b478e442d835a088c02b8537066605a419680c31b4d088e0d6807d024604141a180f701d2088c21686cf0dee10bc91185e51d8d10be0b48d9e885b14dc29a88bf0d9a488c2f283cfa4f61d72111d42d1df106b601481ad04460f3ca549325066605a486c8df70796172c11888571c1649e4a20890a844714dc29a83cf29524c944638ebf044611c419981691dea172442b86dd1bee5f6a111d42d02d2088a1e7c1ad00520e6a0d6c16921d205a422c8343064610bc19486f7285a1be402b86cd0dbe12542488b67035a17041e78467128610ac6f784fe879f015c0b488570dba)))) (q (q (ReplayFast.packedGroup 6 0xc6c6a0439b842212441cd815ba74a1a7c9f0815b07ae05a47388400880b11147304401800a056c3558b6287af0014368933d09fd0f4e1e983bd25da146464e812719d50f4e9768d2a87633cd482e83d520b50e6e2b3853b042258bc1cd81690ace1aa429e8da721c6239486f952508620cb471a8b27035a09941978b3d0d8e2214485869d00b24dda1cdc567042258bc354853d0762040cba79527259a271c36586c70d3a016462a805515da096c92d8b3f28aa0e6c0f78ed731a50ec629d962f07610f3e6a081ac87631aa46d390e311ca437cad38431064a2c9c0d6831b065e0cc421786cb110a4344b2a93231c861e5459e937686eb29ecc578a7e85a72b9c54f8abd1ade2364531426d953a62bc55d4211800a0b4c2b3939d0cce1b0c3368cff02aa084424186a90a7a0cec0b4974f015a549c9668aed28aa0cd419282e3167203ec3c581c12d8a31741368a19071a1cb219dc64321be438c27887ed0e623ffcab190568657001407584c085f71ff4409979e85ef0ab40b4952705ea3902169c567273a199c3368cff012a120c1569527065e390215dd5cd10be47dc96797f10d26010463e42ad85b254946d3423b8c3a5fd2117cde513e508266f28da683ff324c61c82cf1acd06e634398be836f0b64a928da7026e1d9c09c4095800a0552045c30d0c8101cec0b94c680bb32ccbdb4051829a3882020d2d1165e4b3a01dc2fb05ed00a634c8de6801b1a3416940078c0e208a002cf15000a01b4037800703fe00146e0800d00e6014c028804f0ae23c3c72389ff13723bea003c89d000b3c64020803b001a00a410486730006473c0039681011608240028db300b9022e10485e52446001c0458e6e800f00a401d8209000e010600283b0800f003433985750372000a002c03b067200ec00685e5000a488c1ba93c9005217dc339964b0e2e022c4e84005807600341ba93c9005200141a9806b067e4534b258abf000e39ac2928a2715263a640dd832114b1001e01d8029001a0cfc9e4806b06ea592c19d83d3157e0c142ce8269000a2b1c30593c310ce4e7c3b69759144e06dc020823b000e3c12020cabf0c16003456285d90426085cb788a4115020cac2d1403b808200a42f283cf0076488a020c09500820564014942b079e02540208495001a4e0c36e83372cb9022e0149633055901061048095005212541e783b106865a040208db3011501069c1964b1b1a366c5af8319008102561048029001a15c42e0822f0ce615d404a81c8845f003433982bb0006590c7658ee71d4a54ec1178a1a84130f3c014803b801a01ac1d840298052153478c4029807600a204ac481056d00a61eb82090e2e00a48a6800d29fe0172014c00d0ae200a42e0809487af1c5cb198e6e879f0034a7f43b1801a596a104d4551cdd00a600685710b824eba006c209001a00a42ae83b100de01b40ce43b1805200344c3935f001a00a407b83cf076212aa1e7c00d02be00a407b841527dd00a678a8209001a156401481610cca1b14913819c805300341a080288413199410486c6855b274c2934209866e0032020c0051d2e15dc773400d801a01044ae41b9ae6a0aea02ec0051dd23c746f4897b1d4d010619a800d80ba0d0c16f805d001a1b04020966d0559010602e8343037201041fa800d0d820822014c6c127061204014800506a658ac56642ad800a0d4c7728ec91e263a847778b5c83733c540dc800d0cca1b1402083b10aae276c104c4810115010600684f70ae215cc0068c1b0372199402086c4837301743c2800c80bb017478a4095ad02022a02ec00d092a199402e81b90a72017433286c5012a00320dcc05d0cca1b1473781b90412004c00283530bea1794b8f84050a4d0826283800c8373003402e8095812a15c41058d06812b00a435486650ce219cc5848e2b1db6495c500408b800a0d4c392405d8ae215cc00684f718361b041048029000a0d4cb1f89ff2c562b2a020c00d0d8200a42b8938315aa58fc4ff403b8a963c62006d35f08021c5c01d8da90ae215d4b188df502060254b4097e915da592c00283530bea1794202800d005215d42b98a93157e22945138e991bb600c40db8235011637446f0814d008100ee014800d055a592c01d85f70ce60c0c2f29223000a0d4c2fa85e5080a2a4c5958dda8077592c00283530bea17941568405079e1c5cb40800d00520abc4968a5915262afc451805d07ae3a640dc803a855b1c5c006964b0bee19cc57a832f13a1082633286710cd608241568b688efb133409b44818aea08240e2400da6be0034200c6650ae21b0c9c09466801b199400686c68077001401d93911c9501061e780290d52001401d871326ee1c8477e96d71bc1003600683cf0a7a0b7cb4086a9000a00ec2b8857500ae01741eb9631117e01047418e73160a39d2020c0290d52001401d819727221d5c9c593931d3e07ac75b400d8a7a00349f785711cde21b4020946687af385c4ba43d393f6375c74143cf800a0e5c1cc8efc801b0014787839900521aa40028f0f1e0a38ac0068de880830f5c1c680290d523c3c77d8e2b0902391a014c029079e1df433285712952341c02040298052235c1e74029880200a41e987892e323b9474281731c4914e61ba86c4805300a45838db3080310041e7880f092a3c42200c3cf0cca14e4362880f0802) (q (ReplayFast.packedGroup 6 0x5d3c34e8685064a1e2cbaf80c10d7a58dc19a82311bfe05ce50e812f144903062f886cb0686167413488f9153e29e4519882f15b5018e9758117014614f414984990b0a57a419a80bb1aea36e406085b500c5028e0518173055b14ac2b34173822e0ab40b942f38d4218c4938859b2f820ca499342ad864e028a0dbc48f0bce14ea0c7c0cf1b4d05ce0b48499036d049e9f284508147045c0518567055a123c24c835302e60bcc294842d031e482c093418f9b8a35a40c792a900210bce0b481b682e705a42d182f327c2179c7268e0f02e60cbc72d42f385e60f4c30f8d091b0252e492042f39a221dbc611892f1b110ab62b383e1000a1b442478499036e0ab417981a687c3176424784990a1a14a400286d1064a515439b975b0cee133c1f0888a8a1b176424c85f507c30c1428683e1317a609c29845f589324c84a2a8e412a4a222a2ecc6d1091e17642f3c0050d3e4f840aa83a309b11766ba780bb0bb20c1400293210da20c9439b81c127aa1a1434e85e7198636246df93fd17f9179e30f85e48bb35d3c00293210da20c94a2a873703824f54342869d0bb24f7c2f2c6ef10e24bcc17b45d9998636245fe8dbf025e075c83642f385e6218a051c5670146176408b45a385be168c36545d9893200140b482ad1ce20b640db84cf0a2204cc03e80b68b47429c16f86690f3a0ae2051c0a3022d161618d94988147028c2b340a582de354420a8679081a56ec052885f1a5a4ca49b543e18636350472040a38176181424c816f031e1ff498087cb10d225342c280a3280e3542051c60506a60ef41f080a30b460c6c72045a398ca1bd22c2c16f093216142be8c328b0b181424c8353077a010428c87fd26021f2c43483e131c2029c587857d86361b8a2bbc679286629ac53f9875144915d60eb89f08ae728c430a84e3064a292a2b7c55d0ade19e436a885f23ee166459445718a721574095856f951221bc517455d8c261844510453995ca2a7c5468a330cf20c3c6ec44f195364b0455c44ef9a2e61bc50f44e594fe0c2c52b44e38c56195226dd2091a3a52cc980887729fa3222260d4b3260221dcbf14451a6b60bde28c936b077a34aa10fca9f28e22a42108c6dd15c251c497e8c9925a22adc5548473262a14a4ad88ad4822f045c108415b8dba19e426d411782b6045c10f82f70ace14b42958aad1bf22aec9a787fd0fae0ca4a658a4a85ef2b8c5738591240e2a7215fc52d0a560bda10fc21b0ace14b429582bf0cf256ec42f9329043e0bde547934f15210afe54d8aab1572111496087fd0fae532c1948a48843f0ef433c94488437086c33c95bb10be4ca48fb8591240a2a7a10dca9b00822b9210cc6792b762194401861d0b4e0afc4624215a6d652cc28c83bd1a25063e9b594b30a320ef468f85291a59032e252861f0d0e164443a887310e24db4409880325e6145ca5985190ca217441de8d1d1336265cad880cb1a89062643e8a84818b19a465a93da814b19e4add88651006219c40984a50c0a26844ce8d1f2b62351c30e85a70d722314bc097ab018a191200bc3bd014e62542c28219042a005c1f0400d8cf2242423d847d0cbe196c32b95bb10ca200c3c788671392271440987cb0cf218141928bd5193e188c006926f0436087c38186ff0fe20624aed98f10c8a02942dd96d08313113422884eb0e2616ec358411782b60bdc2b3853d022e14ac29484a5031213040b490df031e52cc22293011aa621dc2c844c1864a063ca5987fd26021f5c43b98a71aa613c45fe418f9ad2482c68e41899b8e353c5088a0d1ace52cc30384450ffa44748ec8813031a063c99784ef30a1045e2b381170a5a1ffc2604117822e05a40db962f09ca10b208bc53b0a721b441929549022e36249048d2a822f552420689a908ea4dac6a98bfd1986138c3fe83bd025e0d849b681892fee02e46df875d0c66045c272962f036d045e0028117115e552c63345399b0a26a46e341279a1a371c6b394b3024e32fa278c44529950dc66868d85197e1bf45fc41179b124dac3fd867d0d1611d466184e3264204bc44f827f022e37241c9856f0e9638e41ec96b906e1138e6c48cc308ea179c9b544c189820ca40db962f019a369a260d54b036e04e424884f085ef05bc2b3815b05ee14ac2948481890210566a88d1f0cf2583a17bc6050ace056c26082f70a5a0c9c0b481a721be0c14ae6885f2652145c32884751d26331c2228cd685ef1054271954b063601cc17b44c18ace056c29e84912c5e1304296832702d2369c2788329019913c600286cf1b4e1bdca928677055206b2272cda721be436ca92879e8983130420ac4150622120466a44c18982330464f943319151306b1784c109c73194add885f265248149b58d2c898314ec206954b06360c94bab81c1079e549c966848131a601545768d511a5a26745e184e304b62cfc27281d12ee112061de8519260221a4ae695bb06323a8a0adc15b042302ec2b3415b842212441cd815a885f4be40208a8e882b1814ae6885f2652146428b83bd0ca23a4c66a439b8d9e1a6c41384010e89056e10884910ace0e6c0ad962f0a7610540b48da721be5494218842f0c3e09b4379837510e24cc4add86512f9d10be0b48a9f157a15f41ea90da882b58bc20a861f26aa09b220acae7153e2af453c942f025e1a048428a631282) (ReplayFast.packedGroup 6 0x85696c83a52e0a4d4c24242118d1a52fa0dcc0950d8d026e04d805882b70b4c53d41479d622c9208bc5210019032e10e93030cba49ba006c02d0a9a543400640c1a8f20daa052c3bb0f965792047c2f50685018e15d8ae2801b147c006806315ce00b42a6853d011e11fc05280ca811f09b456f40638a3e056c006802d0a9a1574060808f042a018c10d408f8aba018c04740c18882030410a943f04222a7c5708ae508222b6a060c46108be023c0dc84ab0d961b1c6f9859d0d3a045c56a8a99156e29cc31293052581023e060808f0a19003628f800d02b500160028146891f001444b4481800a35aa228c00513cd10be0028d488557001415540f3800a03ca213c005190510860028b6c883b0014ad44415800a1082202c00511790fa600297ba879f00146234375800a0fa21acc00511c50cee002841c85ef0014c4b42f3800a5e1a172c005251d0276002809c85bb001499e4093800a024a12bc00504ad0b6e00284fe857f0014b0a42ad800a144214ec005250d0436002810c849b001435d421f800a4a4a0aac00524f5049e00284b480b300142ff4017800a19da006c00d005a153410f801700b2049c23f824d02aa1a94269837b08d6580403f807d05ca0d0c13fd45521d9093600286d1050e585434284da824f326c26d4059842a016448b812680b311ac03e80ed026e0daa00bc45f08c2093402c847f287e005c0aac15504fe352c4d68cba84ff09fc439887110064bcc28c83bd1a8a30c46448e951a9d016622f8461049a0bdc3fd93010f1e21dc02c8c9b04fe32ec62f8d81134a1b7213fc61f0b22494c65f40598a9a0c6c02c8016849b12ac1ac86c70d0a1a740aa85e4843f00346a98dc5043e35a4a5987fd0f964b8c5bf421f801a00b42a684411aa6117c230824d1b8e371430383bd043e11fca1f8017198636fc63385a7059e09fc9ed835307b61f2440f9363064a2ff213fc1cf09aa109c7e5927f12c5087e10f8d52849b0d6410fcd8908ea62ac5bf400d8a3e003210ac0050da24e12006c00d02b700b42a6950a814b226c0e7829c801b00b42a6800d014a05ac220832502b610546a6415b877a14643fe87d709023594a658bf6814b023c052881105390296052821502de4c044348877020e53f468c98e11869029610a930110d209fc10a930110d218144a68c43187630cc23a824d161d023e16f808f0d950036016845f08c200341ac816b005a117c230800d06b211fc00b82ad10be4ca42a6853d014a056c6a640a588fe48140524017800a118422f933d002e0b6c16e8990802f0c6c2c283432b9e04846d1400d805a1534230845f001a525c0b781070dba12ac91486cb19fe217c047869d002e349cc708c3c802f11d497685cd0baa18947408c56801b14f400b821f1a5a360c0068d86843f4dac9808869055a087c645943319810ab663295bb04ff3534c708c60843f04bc18d9603079d016624885432e3225fa00bc46108be110435484ab0d9633fc342869d00b2023c10f8c431a5a360c4e48d7d31c218441de8d350ada1874433883b08fa11ec9cf87cb002e2d6a10fc47526d64c04434821f19166384607421f8b9e30ccc558b0e811f15f418d808f024224120dbca33242e298a0c7c1d7167d05aea4b816f0db900b628f802c82ab187c3128db6822f181430f92cf10ea21c440993310c8e22b4ae640a3aa221b5a016c02d055a045c01680a3036e05542b3816b15762a2c9b5880126e228c44c48a7682d714b4a31848f05e605ac5488577157105ae296816b0cf21a2c23a9433057e29ecbc78a6682d7087c5554155800a00b43a286cf022e159c0aa869b27aa06dc0b495ef29a20ca40b5818e843f13c456b8a7508ea1fec34a8a04836f0c9c016c0a3005a06dc10f827f0acd0b4ea748a6684ff14a413f856f15c62ab415dc687098109fe29c8ae6843f06dc01680a3018215c44da41b7805a045c051821f0ace14a40db827f05762a745568adf088a3c1a15dc2bb153217c4217427f82d22a7c557840515c1087e01681170932028c10f827f15762a2c3d78a7684ff045c051802d093209fc10f42bb808202ea13fc5a304fe187c15d837506161394c578a5284ff29cc55b87af150d087e2d182d2805b028c0168567043e09fc19d8529155a15cc54e433b843e09fc29483250aba1e2c316812b145e1954555427f95ce086e10d8ae0843f030410f8a9d15762b8c23a922f260221dc2c88ade843f03040dcc1b908a2087c43892ce80c74be42178aa8805b159c08b848f0da2179c24c80a30b4614340168a9d157629dc5308475025e09fc91787fb260253dc43b95df24a64c5434e861f15a900b60518117091e1b442f384990b4614340db80630a7a02ec00286a90da20aec19d8305312e055409c8325010a01f49eb85dd005a5b0c44c83028a1b2af454f8a7914c61a6423a92c104fe1fec6f58ad280c7018c2b3426d8c3e09b2228c6dd15be51c455b43e18d0e1a4c53a421fa6624bcc27894d3043d08460b782111531032e56f80cb15c50f4e06081b90f160304378880b0c5a4bb455d4063800a018c3688117091e028c19282ff06021e2c33b83d30a52133c26586b5000a4bac47486d10c7a18642ff43d38176188c060821b04d9030655e8ae7153e50cc572406380c61b4408b848f0146179c05d80050da2515417f93d52642))) (q (ReplayFast.packedGroup 6 0x2a42112c29d198e31f414182251a5219e4a028613167508960d582251a5a1a6c4b5829d198e309418586811676184c10b936718f90a7611283271a5908961128d2684eb4a8ca7e4229850e5742112cc7d263e088643892f326b1076e08b856083572a4469080cf1a56064429381ab198e05a41148333215906ae19380cf0a4e3872067cb3b1a4e004c69481ab1a5a18240ed83211a46033c0f5c5b10d0e0a1cae8859083b706ac6968d270c3e004c6948687152230940018313249646d418e8cc68357349c5488327198e004c6948b3b061a31f4690801f035601ac69185b1236e3694bd18901033a4fca0d5c32929362edc42a8d24819f3aac663409b929e026c067416b8d3e0afa065d4e9149d001e04980cb081a001c4c081aa819705ac00381ab0652017400980cb2be22a845558a6908ea1a2c14195eb2f3a19f452a40cb82d6001c00980cb0dba29cc5618ab709c228b44c497a92999032e065816b065207aa065c0070196076c19e40cb82d60ca4065805c83b706ac31886a1065201740b5826b0c120874446898882d7001c0d586a106520174318832700262a245438a6514fe287c304826b042605ac53e95f1150213845a987e7299905ae1938a1f0356001c53f8a65025e2a1c0098a8906520174a4d840d28161ddc3c7821114a257ac299400783560ca402e949b064e09842958007150e29f45408449105a287a003c1ab293614ac1308329000e0a7455440078356526c295832900ba001c5398ac3256261e40b5400783561a84194805d293614ac318800714da4ac4a1687a7037e2a4a0d5c221065201740ed8261154e2b540d580070e9a2b040c5852b1dc508860ed81ab156a29c4a168a9714560ef423a851d1311076e0ed8a73035608840ed856d0c120894130832900ba09d4534429d800e2a8a112c22503b60a7419ec01f064e29a4535833d14da14b4a85433d89c250f214ec2210c12187411281ab042e076c2b68a6b306620741df91fa844b076c4b9422183b628720f5c007144d076e0cf81db0356004c51798031459076e2b681ab0026085c194805d0c5250b40ed861503d60ef42f041eba6e24ac20edc1d715322a6c2c392c52f5906ae1938a85064e29941938a87143e004c5448855033f0ca402e416ba85a2a6209dc4430b11001e009805d019650b4173853d02d2001c130898b026b119c86f400785ce05a400f8623043a438c2708e29152209ac00340cb8c46004c5178609019650b454d40cba40a1ff44009371019504a62b585b1238101760148129149900a609a8a410052098451e878b2bae291c22481692c1e437c7288a4a805328e451b8283026a2904aeb8a3f025e017452484e1027653147228028827701745248135148228fc2708a3714720a0c3c595d702d2398c014405d946e28fc02e8a450ada11d4097869914720a0caeb884529ae1e3426f81aa80bb28fc34d8a37025e1a6451c82832bae18c409d805d0b360d840b588450fc612ca0b5d5d7147228dc51f863102761a640978a4300ba5dcc523801f0c0605ac2ce85810506220c23b8479033e06ae16282cb0afd067e3c8878d273e48c42bd81eb033e076c11092ae82d7167434d869905061b3ca6c87910f1a4e7c422857908e60d4c24f84010afd0176318869b025e1a6414181cd29b21e343c988450fd211cc93881ab00ba077c507836104061b24258413b8ad6290a09ac135147e28e4aeb887b146d04d63c581690252293429590ec8253387c51c41238c0a584a089c67509220ada058c7271255024e290933b316100ee28f845b307a0f1422d851f0076100c08980b106a6148c1f7840d01262fa45fb8afb02462fec2d88a390632255a091c3c508b6147c01d8403022610341f785232f1602c4049891106b60d7428384650ad254bc67f96c30eba588409440938a3e0f4404982f91ca62bc2049c16b0a7a141c2b4952f1472024c18c91b11f0e476c84b91e106360cfc19e803501be0e74023814313462734bb841138a5a33bcaf882610fed02c622d851f0076100c1ae83530a460fbc5d98be717ea02c41938bfc8163243428f861f0f062fe428384650ad22e7c9f0818b246e2f4a01dc03b0bc617bc2f9851f08b65ddc1ae835b022614a4319861b2d2a2e1ca1683ef1472048c2b4818b2dea066409b80b117fa2f4c91b8b9e816302c40948ea90c1904a65ea8ba1025e414a091c4df0a0e170422f91e88227147c22d84330abe13cc14e40b197ee4bb45e740539d524c7a01dd695170e5a54bbf8529285a0fbc28f803b0aa65bd40778199016204a4012805301272eac5d98bb51ca62e9a029c6d106ea22a440c98d7024500eeb4a851f08b614f41e8840d00a63c5c1fe803a80a7448c8ed8fdf238a28a41cb84550fbe1f6c3da872b2e5a0d5201dc51f08b615a49ab849709160d6cb4a977f0a520f1421c850700a60dd4049812900fe04d41128031051e5314230803b0276044a230c22500760714906445f88be256c5f88beb2a7a2fb222fcbe517c22f8a1f7c2e70a3e62c2114c31121a904d60b485290bd6147cbc596950bf617cc2f58093045204a4b6c802b00fa04d43e143e589de384a1e9c3ef07ca0162169c54b022d09b613681170a96086c28f8495064a0c9ca6286d307a60daca9281708577019c1a1426d822e152ca8540c1818243b210dc507022d) (q (ReplayFast.packedGroup 6 0x41a0d8c33527c1028e00e8335065209a408380a30d36004c5cf8cff043a004c34d81bd1926301c3bd94dc8147041c00e807106620ca419c8269014601449a28b9f19260874a6e877525e648c41df98c680a3098429680508147041c00e832901462e5c653862318fe001c28d8b188147007419a833106520ce413480a30ba618042e685d1036209849118b9f1926301c05f94dd30c2105a0d8c10706720ca41988335003a028c301801f036206d46568c8d173232541a680bf104106c6083833906520cc419a801d0146182459040a3820e09a405181b104c2007c0da8cbf193a138488f90e305764c847ed818127f506d6130801f195a3254270911f0322001a0d8c107191a2e6431780bf0892313a051c10704d2028c5cf8cbf043a188c2d88647107220d4401877303c2537464e82611925028e08380a3173a188c36782690362191c32498530b3a2e042248c872f26324430b989883632e7441b92f32462483a051c1070b62028c47388eb03622e54463801f0d1646bc8f2911f233a3054b98814b032a0a540fa89e0836309845c997a1106e4bcca5940a38b6219ec13486230c8e20e441b88350f72200c91887730af606c413481e1043a53740519303287609f415a8c048147098410e9303287609f415a8c02803b01c419a833106520c9c19c8269003a2e3c0518c6f036a31dc0098c7518e231cc31186030b62191c41c883510061dcc3e881e118da098463580bf08924ad4a6e41b598e608bc63a8679171e188c13481b50b4e2a1431886a12f2e2c42117c25318e5043638c893a8147028c3a28c74814731cc9a28c77171e188c13498b10cf209b496f852b0b4e25ba028c01f0305007619a833106520c9c028801d021a028c1a6822f04a74f84078422f975e2cc460e97c519b9028e13080f11662339c60e92b3062a184c34c868108ea028a078c69b01e1043602880130d360cd41938d09021a06f613080f0821b0144009832706720ca403883471a122cd43048bb30426043467a88c9069a1afcb798ce0821b2ecc13495ef069a33840868183031f13f400f410d817e14ac09b8ceb16a204bc6f640f1803e1b1a00ec051066a1a6c67f8051066a1a6c36294d10652083c02d97150d9e04341938339003a53449f080f082db526c31885b281e3007c24b8cf119ce1254201812f150e333c0c883b0818f073c6d3405181e20ca41938269018e49ac542805102d9060e08b856282db45bc0eb8bb1175e19e42d3861d25bd014619380c7150a49ac19c8329066a23241a3871d00a209841a6812d0d6e133498b822e825b0824443925b167e5e242c182c1070a422a028c32701e20ce41948331066a031c93586f7119204b41a38a85026e144c13380510306063c03396952e7610c40b681ad21be438c4728383167a07a429f896d2721063e1298a8483070d34129412d8e3a2a14295852d037a0d341c48183031e007c096418f831e2a12117c22f22d1094e59f81d717622ebc10c8ba6845f430c877858303ae465c3578bb0837b1b3c29582ad0271063e5d78cdd0aea339a0c1ca85176236f466f81d7017e3eea096d25b110e1abc8b440c786720c9c1948331066a526c31886a1018e04b4be09793304200ac4eb8182825b0ce4193832906620cd4078812d0d4218c4a4d80c711920d1cb8a818f0d4218c4a4d86d30b361df46d381bd0832222c92d8b3f04ce096c60b82c10a7e424a0ded7890a5606f20c7d821005604cc0c1c7ef1b4d04b605897930d4218c42cd83a92e6102c610080b081e30c9c07886a1150a1bdc19a8331067204b42e0818312b6094c67c4183a1d60aec4f5412d81e21a8c1948347026d03c619380f129361bec2f1812d06520cc41349223150a2ecc6708bbd030503c60c7822f01e1094e2d3859f19f508be37c81cf064e1b3c0038169020b43a4247810481e3063c1938329039e08bc54580f1020908be1a3931681e303c46848bb31a1a23241a38b3513f22d2c42a8960831f0cc419483270672063c542822f1a1a526c31880c70dba4d14562921519a2113c12d958d07660e94be0422f86720c9c1948331066a063c54283fd2936094c130852b06f61fbc90a804308ce08ba1bdd73303820dec64b4253a68a526c31880c71192526c29986cf2e625104bc9928508460804c10872704a61fbc495858f146a27cc30b82cf19e630721fed49b0c62031c1fe8d09293609a44648b350c12084c20e801f19d604bc9fd8cf52be2338405f8ded16a1107668482610a56338467a86bf0892096a1fecbab17622ebc2d88887041e369413d40c7869a03ac0638431004e589a0c7c329064e0ce42c0818f17622eac2d08baf0b82221c033834d04c248745d3801f17521384871418f83ae16049358339031e0fbe03390c280e30ca4036807104f50dd69eb841c801b153c2a5800c84e71a6c34f8534847b11fc1ac418d977223ec47b83271752001c5798b970c2a0c3405382170e2247e43d387a90f961db4980823d03e62fcc1ba818d01c262541394375a5c62f1413092c117990d6e20b87d731650cfe23a8c3e867b007ca68429da68a34ca112c1ab044a34ac29082251a560a74aee8c24853b0a746968c7d067a34a41678d271186348a19ec225002634aa14ec1ab044a34ac00983271a52331caf58b3b1a46349c3948c24844b0a7466382250622) (ReplayFast.packedGroup 6 0x5764510418d885e393a05ac007159231ec009942d1526289c30a800715922b1418e8a6d15862afc14581eb14b100960128317064e05a4190942d03164c94a54858b0b960cdc680822310ae0a745af8bf319e1009618b832702d20c840d6832702d20c84a168ac52b4e02d405b954f2ef20ca401380251b4a0d0ca2d818d03825e4c42b82912fa6091a18bc3270593000ca8542ada88a54bc35182ac836306c426194c4858b13dc00f42c386360a1c6e9428b8026570c56242498a1624d425195651c6e5c1a0a9c153039e04cc14582b683ef26ec08c41d1892a3f7a0b1c39d029e1c52088d5a7035903268649191231e0324880824920ee058c812813d2e9e07dca5481690586461c08880f72e323b7cb9498091ed6462c7e2917b0b0a034c1c981ff038e44e2088c0c9220205a48c48111064a5882088c2c3230e0e440649101049241dc0b19025027a5d3c0fb94a902d2011c7678111066e0cccb74899305fe45ec2c2918102d6077c18b81d122ad058e16191870192440412490770b8e21fc24c8495231246148c5898f02c63772161d18f01924404124907703ee5ba4a2a899329525d3c25284b9099613148c08337231605148bd81df028640948ab890b052e0b0439f89ee85770aa400b424f8856165a124d6fb219107de0fb80c9220107de8c8854f231d058e1e883d52db63daa0a2c405312504fe21194628193062c0a290c916720324ad3887f06f903268c7818b028a2ce415d814520ee062c8648b39232221fc81280ff2e52462412480970192011c09f919303ee61fa09fc1450316432459c887f204a093c0c581451672432483b91912e52462404b80c9027e03fcab187310eaa065c29e853f2316058c36084190926461cb69918483ef07dc0f8913913ca455a127c14503162ce4161824f22f6062c0a290c916720b0c83b91912e524624124809701920134023813f0a7e462c8c7849528aa409467e918112521cd4ab6934b22724a6448542c3806a0aeead38f6a849f051483b919103162ce48648097019204fc8bd97292312092402389b322724e444f2890a84930e741c883972316461c8c28209886212e4a314145828a062c864945b28aa0d0a0a2c1092191032606880e3019210ac8c4413f827e051483b81cf204907fe07f956d053262420e8c29703de2cb20dec21304d62d4a0dac6230b4e3a24bfb416d9246247c32b865f260214642ef85d7248d04b60e681d7262236ea086c47f0d3e13f420093da809f013c6d3402d805a15a2082c52b0305028e7df82c11f3101c629391da803b028c00e833506620ca419c80710d36004c9f0937d28ee15fc21f801f15ee0414086833f16a9043618781bc820b0a0c5bb8d8117ea262434c812f08ea1da2038c33900e20c9c19892230bc60aea038c329020a06d4051801d00e20cd41988327067204345fc812d304202c43f78b8b059e4342096c1b506720c9c1948331066a01c400e80a3020a04345fc81d517ba09841a6816d17de04b437c836b06f62fd4aba83f11afd04b619481b506720c9c198833500e200740518105021a09845fc81d502da2fbc5ee847f0d464cd40ff812d03a203e471e846f17ea13642d3931721dd04b65f7834d09ea1adc09641ff97ba1c641f881d1867207420b6cbdd04c21a8c31894f102da1c640e8c1690fc1043613482610d460a0c10e93030f4e1e943bc878f29ba07440ea8d5b03fe08240eb8d5f0c6253c40b6810c84130a0c13493030f4a1e3c10e87a70ef253740ff8d670d1a0b24124818102d242820ffcd670d1a073405881ff0585075629584f30305074610e828326061e9c3bc94dd03a2356c279811683a3087414193030f4e1de4a6e87a90e9e4c0428c85d7258605a45568191214a0b040c24105820a0e9410481b5003a028c1418329064e0ce413481d103aa2f4c6b88d8526061e9c3bc824f003e3602127c63723ce24ec37b84231b02188cc0192c329aa35ea0eac2830d3204bc23a96590f1a1f8c16294cd06e211d435684e12f3a2f720e8c0a300e20ca419c852d00a257c40c18bf51b0236dc93594c520e104161d28209036a028c0388339020a014408b84df113e3602082c3a5036a0074051828306520c9c0e8810506e107465ee8d7129da4daa082c3a5036a00740518283065209a408284e109d2139c5e989c3137e08749818c3f0f4e1ea423d847d0ef24c0428c85d707864b0ca9f81d103aa1f92082c3a5041218dc0da801d01460a0c1988329064e0ce436783b117a64c0c3d49301240a06ac24081691576041424a824e8763028c346801d050604bc9a084752cb21f8a1d2c33906620824193863705750e1600190ec85771b3c372848f02d206b4003420985765314193833902d2082215dc07106620c9c19c83850a66045c2b4816905761b9c003954f18f10aee193816906720ca40da80a3003a0cc41348371074a0aec5e48bd3005239b45c542bb8506087415d9302874b01cc1044389858a1ab4257438586520d3419c836b264243b21bdc53d12361c6428442bb8f4e1e943bc878f29ba35546b38c3904db04bc108422f95fe0f920ded0d92642222a0dac01d01460a0c1949443005203c6141821d187e1944a4a930310be1ea436a93010ba21462051c01d0652028c078886f15d62c7c10e867910b228720d8c2ad271d03c619a81b101e2))))) (q (q (q (ReplayFast.packedGroup 6 0x71209ac287066a4462057c325015d047e1d196b528e502be18e92152eae4cec91185e30bd604d4baf83270bd2004c0e0811f0cce14d40578205197a562c6989870840b48544bf849f016a341448d41c1863a5d5c99d92230bc617ac09a801331264bac1f194a9264a3a6c0ef85cb0cce165209ac31d242a4cec00983f1064a0c0c334828f2c4e0e8c08f83e32c52127a08fd6270382165470383a92e620d0a01fc287063a0adcc07803e821b04345a297ad190d04362d397f711c22c4a004c11f175200245d3810d09c2227c5c7411f823e05a4c58800d21d9047eaf5803b9706542c08f8ba50a5a2ed401d861f175d00ee0048ba70076114208fc009174e0efc9a687fb0f1e00245d3810d04da2e3a004c009176a047c5d4852b2a15047e08f8bb30a7a542c04cc169026900260048baf021a02642cc8875021a2ea440997a1175502660868baf0d0e047c5d9809910ea21cc9cf88030a4211fcc248baa813300242cc810c8013002408f8093176500265d78009021a026443a8590813304342d38ba9094a4e7c9b6881310865764b5d95c5175500265d48ba5021a2ebc08f8bb30d9a12945428bad0d4a18cc1c093110b3a08142c888751026576423f8ba3002e57ec30b8525078a206c28282f3001202620c4c6a50a5e0e0400c83d525b1047e1108ba9175e1814086867908fe1b54433886510be4db4409880323ee16445da811f174a14bc0c4888111e9047e33c8903023e3b045dd41898d4614bc44081888443043423d8687175e0884967447b976a11e627981058a561a8c99586cf055a041223bc52f19711146c578ba285f73aa4bf8410d97620cb40868ba504c20bec5d1869b175e007c5d386c7285a513c5d995b505be2e0a17dc69b175e007c5d3860725824c044348013214e2eccad98b82821b11dc5d4840d0d9e2ebc0c788270e8a0bec23f852b021a5ef4a4d929a85f711dc5d488270b3a2e9c17d8ba30a3e1fe42288a8485f72e9c5d784771752004c5d98605104e167417d92c088ef2ebc22486210d360b1400990a70d862ecc5c1859d0c0a57fcada446f80ae4caa232cbcb06f1105629484d281db03b420a4461831e534222fc5b10ed500661c0801888ab156410d44518a0e1a7448b840519fd10fe34f807b018711fc9f084010ec1008601080c285a700841694249804209220eac02103a9060e010818280a3008402841db8042076a006c021001904160108104822f008408b421b8042086a219c02110a5108601085bc883b008428042278042089a20cc0210841105e0108878880b008423243fd80425b92080c02102010fc6010854284ef008413b423b804223fa018c0210061022601080888357424c831853f212101be29e936b0a320ef40d5406d8c3a169c11d96070c89013e24a86e4809b57fca184021a7a60082011c1350a690086037806d004206740264021809e0fc42a780230042059c87443f18042008c0b390ec87d7154c2ac91e687d3187c1f543e5a4861bb21edc6912f990ed613580c882631cec3b1958502610a6e8cd840f232d05965118536809f4f4c026c04d009d043e34b87508187043c14d81648033545c1da9311040a1a9431997b108fe60b40ab8089003210dc0618880803311fcc1681572a2e4c4410280190bf206c21ead7a32a2d0ba610b830f10d60ba21d8c69913790e963bc97ac86fb18841dd8445082d0d6e31580bf06b50dee57e830f18190de61bd8c6306f250b4617437996161c2460f8a5f06f6318c1bc80a707a21b3428d81690c360fa47a3437b98161c2460f82832886297a169c54f05a50dc63d3887524590d363fe88750f02145219fc14b01c2252a18fd205062f1eac4c4429d866642ba148c7a70f4a4db4401960c8517180c3418578848f07e40fe864683d7024c09ac01b001214940098135000e02d429b81eb15362a2432c8ae483d7051c23f81eb153e181c22783bd240a1ff499487cb102620141ed854106a6137c9ed81cf102a2b6c4b8893c83d7164443a881303d629ecaec85b1150507ae2c8887124624bcc28c92112f9d051e5438ae10cb22a6209ac147026a004c004852500362b146518e3b16b232a467b920510024dc44c48a14828f04d429b801300d60024292801b08fe06440f5832d0c76091c30f98a72a6e21d443888770882113c9b692f324621c343a781470a8a47cc26f8cd10a3206140c383b9024a02e421c881506c2210c5424247848e251c4d38b48848f251c66a41eb826a14dc0048525002601ac00986dd2162436499294a92a620ce42e58f470192545c877823316dd04d6009800300d60024292801b0d4614bc11e801d0652009414486f9032204d4021899f019242c486c932529520c342e581df0b2a43bc4198b6e826b0024292852f0269002637281eb0012527c009806b039e02d41998b891275002637281eb003613dc004806b0dba244c5708bdf1459088e074845883d71b94351942d03d613dc035800683d7527c0e7822280370c9c123828d050e07ac2928537002602ac19280032fa202d405d98a7186e21d440995d91536299c529801b1529091e18e952283d707ac18e86e883d70c7c3668669051a0c7490a81eb039e1144111c47f183107ae18f853708fe1d8424e800309be02ac19297d1126202d402e8875102607ac5398a5d13061b720f5cc3711c2) (ReplayFast.packedGroup 6 0x5ffa038c029058a00b41e880712bfa1d144138417066e045a038c029058a06d4016860700e2209c2ce979f106e4bcc3e3811e80e3004401683d108ce01c208fc3bb05a6576c4a48514805307540088ae3023e06d401682030052081455c81bf28fe1f4a0dfc63907761884209836d15ae1a840df420587a214ac2338ac50a4e5082101c203157214ac56293e712ee1f4a101c3bb0c42181c1018ad7124a0db420987d50fa2207c41a8b6104821922101c6a10c6206fe0df895e83ab067c0ea8679036a02fc1be822b0fa507560da80bf06fa1f4441a8011036a63ec518411f87a2047c2338202823f06d4016811f003e0ca402e80bf030654ac7f1411f86520174a4d86a309e607540cc952b017e08547ec4011800e004c0da801115ca2b3c517856b0776188400d834d2ff62a22008c11f268a00420e4c1c905a64772008c02d036a1b4c0328011036a1b4c03297a10776496441b4011877618843038ad3114e22ac34385991172205c43a83e909ce13a407087cb0fae204c00884132bb20f642dd83b6840700b48ee411f860a004c0da83bb0c4200b4003831d0642080c1028a1f14a2047c54142058776188430382050c4256bcaa98e5d06e108165198a6315a6085c2b597951cfd080e5448a2f06f22b3c10b97df0f4e5d0a100cdf100b9079e23582a1076638520e4c467081203120dac1c9165206d400d8aac839306d40038aac836b072455586d3005a0f440da84671546534c434870d0a8e15040c584df0a4e24ea0dac1b503922aac33c81e70a5650bc55041b5836a079e0208aae836b0724555802d0c0e0ca4a4d805d154e06d453441c983922abc0f3820106d229543408b9b14d108060e48aaf0c3e62bc55041c987a207242338aa31c061b4c29341c9840207240c7949b08fe0e6c76a4201839200b41e8801f03ce08042af856301ee11ac1d988268403086c2ad91dc83cf072401683d12bf9072636983d100822abc16281c9154214ac2338c2115450726a17868129a22952016c3d10882262c22281c90da6079c55782010a56007c016854f0882262c00f802d154229a4a9798b8840311140f38aaf04020c9c53e4201888a079c557832900ba29a4a4d8aa703920f444c598eb14aa24542308aaa83cf072422281e7155619e437a844503ce1dfc55541e7888a07240f3820110be47dc98f8a688403090c52a41e7888a201c55083d106d2262a0e4c445155a0724375801b165107262228007155d0706556951715b1019605a8ac6801f123c21485be8017011c0fa82990f7e002c0328735001e1c7a0d8cf371e4606047a8418d951a4f0c432867f0ad611d47328a78826b19e409a944f0da904d63058ad2823b047455d8a7f1b9e29fc08e8abb14d60a0ca64411f8cfa16c40dd8906823b001c3b28abc821b4bec41a40c58ab6045a057c5b10f35013e241828f002d00fe8da903f02ee3e2200dc04f002602ac99d861f003602bc18e9215007e2b140628603021a113c4d48d28821b187c0868d29023a350cad687c0821b187c1de92f5069a35e440994e2818b35dcc578d3c807f004c055861f015e0c742c8887510e2204c97980c5079a00fc32240c5863a004c99d801b064e14d405785c1242a0ffc8f5401b815e004c055868f094a0c7490a933b064e013c30f801b158a1bb443a88770f96204c386810d018a2b14aec8c871a864fa41928bc0818b2b142d5811d07fe16a42cf83dd0a8e15044fb80c4821b1a3c30f86ed10ee1c3443a881313be278c69e9853089e576446681fb0a8e16a4062c193032a546200dc01301564cec027861f015e1a3c00d86ed10ea4db40628d8b19425fdc1928bd6818b004c055868f0c3e1bb443892f310ea204c18e9215007e57646408d3927d225e201fd215240a047200dc04f0c0616c433d801301564cec30f803f015e1a3c25285c1063a54f437687831a06053c43a887106a6204c97993db0c8a24cc12380e52eae0c940f3801b0452031200dc01b21d503161cc810331260f0490294b302ce389c27d80970a7e273a027c0af002602ac347804f26760c9c2e1832500261b740558625020e0c7490a86ef10ea21c49b692f32ea648145df404f81560c7490a89451a7500fe36681b1018a12ec18e8669097e13d423f804f063a00fc3748303092617f41a88226807f0c740869757007d043600980af0b820c7490a975703925d7c975835f229e471c8f591b512f63e22062c6cd09ea137c057801301561a3c23f831d242a4cec193801705ba0a3414780c511a214dc00181eb0476047c97592cd016a0d7c25080bb0c3e4b3c1f288750882113c3bc936d10265c9c51d810d152d047e23f818c818b11fc366801705fe3022057c31d015e04d4062820f04020702062c0af026a1b3423f86a5002e0a3c137831d242a4cec00983270406047c24d93db018a06341c08536823f1a941d1811f09b20d1c09942038d9a02bc23f86a5002e0a3409a831d002613d427c951304ee077c0e0d87729e104d636680af08fe1a9400b828f051a09bc18e933b0026488c2f1813506860c9417f944529524c94b1397d10036077c2e5837f080d04d6352847f0dbe381c92294f10b26080c1bf88491d3502be18e9215267602ac009832719365d5c0578287064a350401f8535026a07041588895046e4bb437792070449070615a83432952)) (q (ReplayFast.packedGroup 6 0x5ab408c839d07320e841c981930e5e46b48d291b72352565c39d842513de02d48af82c1232a03b4219888a813702548d7804b210203f481880ff027a011c25291b5095246a408c873501365afc79280e32359026e8da84a50136444486c96e92361026e0c58095235e012c84084a9235246d4445843121b2026c35340958166025488880c30a7a012c84080fd206204f401b8047111606d486c8067019205149c88095009643640ca91ad236a222c1c88397235208248d2414583da07cc8af89e52289025604a80b3816646d2091c2c1024502ce0a291ad0096420407e903101fe04f401b8047036e436405981612c423a747e980d923625acc0b4974f295203d40648493234a0e5c0ef915f03da1c2c0d482312e06072a059d0d9036e05148d6804b210203f481880ff027a00dc888888b2e3a1a9c0da80c9086204648d48735016607b40f98e56836f264c86c41b581fa01d6ad38074835300dcb4b934b00061cd4b734145828a43620cad1b52e520536025888a828b46d4b94804b1dbe222a07ec0fd21b104fe8db8123a516457a04dcde504ca026c06440fda36203f409196e92369048e07e81231cb250d44be80fd02b243640918e59286a04fcb7a847f033a03a48da8169028a0c9c00d84cb0a6e149c3ae97c2827f156ca154123893246c207ed0d9009621fc44540e3827e4692061c0e3018646b2070c0db03523de2061c0db01aa030c7bc8fd308b65492061ceeb01c2036c06a91811ef23f4ca92967d07ce0fdc12b404b809646d204dc1ed22bd02562ac91b080974364b7d804b2642436202fd19503ea030a025d111036e06d425284bd099a46bc8d4814d00960e4c0e79031006e025407e8f790136017c26440c3832a451204dd1af0726012c888814d1dd614f49f991b10186026c0df8fd307a20fb4b7791a50e461ed409140c3a7e6030c0e4d72921b106fe8ca9031006e46bc71191b72fb607f4a8c40fd839e12f426691a9036a03f49f991b12e32436207ed031235e0e4c25296ad01fa549c86c40959dd602520dbc0e301b603548d68f792ca63f4a0dac1cf034e309c72040dd8d520a4c00140c39fa6465444591b521b20424b5891af2222032401a81f901c24c5c4eb91a911b6030c391853d27e65bbc1e8894280d3050c25491a5236e0e5401a804701ba46040db83d90f6e1ec43d687bb06e60dbc2c085830b5e10348af81b500d106de02391b7234a12a40a180dd2302137c1ca8035036e1eec3f584ed2fb616dc38380db068244420dbc0dd23020e5401a837306de16042c185a10b4a10348af9519036b5a9c0698fd281bb0e5401a80dd03f61c4c38395190f661eec1ec85a106e506a607180d5236246b4b458fd2832b46540f7928922bd064e1c9839923520d248d2413b8da21b34191822f1dd5048e1a2838f06a9047e0db8ae6821b1a8c99540c380960e4c19f40b586921094acb96e10b1a06a49f8805881372634b9d842b07e60caa032c32702d202d404d8063004a019411f86a30d9e0074061852f00060afc144810d295254ac0ef8b2b218a42f41228fa081430f24050410d80060d0c04a82a71b5e0052061c0b50136018c0128b2b02d2435a05ac09b00c601ac13f409b8026026c6cd82c508fe1a8c36794d104c24f8403d8c4b1ab6167420094b327b61ff41a98d91273e0a2a04dc065047e1a8c36780b508fe0b1413093e100f6520417082e30186100417b852727b60fe42e28631064e026c17983371b4d02d60328063064e33c4038c21d0622504a032c32917b601941948327001101960318065016a009403840b5802601c61948bdc80cb018c302831100ca14bc1948bc5077e498a032d49b06522f640328ac504c24f72032c61d0d460ca433c85a708fe0a44a728b9680c7018c0328ac30c0a02d459598f9021a01c435186cf023e492417582be80e32b0c086801f023e018c54080650c0a289ca688070821b29b4561810d1591047e51380631502085c52c806515861814469406380c629b4561810d80ca2e6c33f8abe81071b4434f847f02d613dc3b09435009e0b741eb8057248a0d7404188150b8a5ed2052c59d2cc901c65628679302a29b2031c327159100b675c80c88053048c08e4011836a0044014807100c64bf401681b5002200a4038806315ca19e437a942f0822219c55e8adb10261a9451998fb1cee0172031c06315cd01c601683d100e2072403883d1014a141c2b1855f0336079a052c02900e2141c1e8853b08fe50d42f392d71cd101c601481b5077618840168071014a137c27b810d023e2ac4a0c8dc306b621d45608e7d00b9047e1f2864d284d04361dd86210c0e2b2455e813b032a509c2a088fd15b60d8432788090b3a1a74a39883b0fae204c10040a580e200a400881b5005a04340ca836103262af434f95012a06181c1e88a6300ae56d408f80a510cd06561dd86210c0e104c3e987d10f8e4cc441a83df0db619241198a3283270db456d819310ce276456941938d3a18843038813291e1912086c07125fa06d2038c011005206d40168ae700ca22dc45d86a907761884303810d06b65764324805d0b3a07ec53b8693263e0f9443a953707421f5c0ca8193082654641b08dc30c6a2b62014c029058a1a6c03886c2823f149c251407180e200440da86070b3a5e7c41a832900ba0c9c5688a8b0ad6) (q (ReplayFast.packedGroup 6 0x9bc56d897126c501de08780cb0d0204ac29281bf023e217c9948077157a11d49a685db101a29e203bc12b037e03c408780cb14662184292811f00ee2b9443287870d021b440b5827d15a6192c0dd835305460454b54407790ca1e1c569807714f106fe19380f0821f1494078812b064e2b9a078c10f023a11d429280f1151628c410b8c3f14ed043e29280f102562b9c08782611559043e29280f1077e28c4545810f14ed04f628c87ab05dd043e18b851881e304ac292810f037e04f407894b514662b945578613042e19e442395e281e306fc43780f1037f043c0958a1f151a06fc53e41c1867a2a1a0dfc919033d043e095813d031a06fc54486790fba219c432936d08da04ac5468a890a3e018c53289ab023a14bc23f832900320b9402e8a8506c2043a0dfc12b10de06320ded25f088e217a09ec12b027a06365198a1f01e30ca402e80f1143904f609e8a65031a19fc18784a7119504f609e818d90de2a0a09ec12b0a4a19fc0c6805d027a06f400e8a8c831b0ca4a5a800f064658740c68abc837b04f41da8a86827b084c187866e825706fc09e81bd0256287c30981c1150504ae0de813d025617b40e082f883874fa4c60412b827a06f430981c125f21a4c0958aa503862acc90981b50d020c1406582c32eae0c9439394af00ba3a1c98d8acb159a0e9443a41c388fe1a7c16e80cb0d0226dc56641c18cfe54e20dec12b027a06f402e81c10da2287448c8a6914de19fc647921310be29ac8fb816b262a0a34be88a70838306fc53241bd837e0c94532412b827a04ac53a87a314e504ae09e812b145e1e8c516412b827a184ca9c812b0cfe2b3a09ec525037e2a2c1928525037e28c448e887500ba18b409e8ae303822aecc5492f5155a174453b877903862b6434e8633037a2b7a0e1d7ad15bd070629281bf146204f45718a8b123a21d49b6939f07a2129423f869f14ee0b740658ad10c1e4884a8784e30b3a5aec08781c0827b149454583db157629dc292891d10e6200c43a936d027a070c9b1974115b209bc06541c38a4a247443988030b3a1abc568860f24e6138c0e0413d8ee2032c1378ad9027a2b420dfc525249e630a0dbd61d023906d63488994834711fc00c40cb8346298c5048a5d0346298c0658a51003629844db867f14b5032e0d180cb14c506a62cc92db2f41053628f8cff05c6101416d814c834b11d417841a3800e0ca4530805d064e29440788a4e832b2a740088ade832743a4372831d02d1057e191809a81ff03fc31340d38166034a04cc52b013105360408248828b31046e6413f99b2311204ac0951c1904f633d88ee82471b3c1564119891a10ba086c2d30a4d013e368804e80330064ad840c58aae0312085c41d096d03b616090c281c3028c7e740dd81ba0382071cd090e9a358a06ec6d301ba0c541858b1081c32c8463b8307181903761bd8bfe81a7299453b830f143902ce0598311318902ce588831918ed026e117800e812b0254188830d16ed025659883191a1101d60998137090e042c1ac40698a56043202fc3370d8d012e27e820c801f012c00780e12221003e0258eeb01663f4c06c80d301ae46b47bc9181236a155400791b0809702548d7807500be46b48da839d0a7a012c84080fd206203fc09e804700d2129425484e12352026c08c811b0526000c07191950d960374091843481c701d404a805f066e4fca06ec09501fa0b2c0f793c10bba070c8af409b812a46bc025908100be46b41ce80fd206204f401b80470e6a4d2c04d919503fe07bc0fe914522be46dc0d194ae8137012c840804701fa40c401b813d012a46bc02f91ad073a1cd49a58069095246a4252807527e60d0406481fb03da04fa034c095235e01d402f91ad236a0e749f9853d0096420407e903101fe04f402380ed00d21cbc39c873b0fea27bc27682d12a5901a60259081008e03f4818813d01fe02548d780750a7a017c8d6839d236a03b49f9811902360a4c00186a909da1fac39d89ef059a54b202fd1b500d2012c44580750a7a017c46a91a880bf026c03480750a7a02548d7804b210203f481880ff027a011c1c984a9236a03b40a680f700be469406e80e307a210f40d287b305261fb400186a909d9038e07b932508d1037604a91af00964204254839301fa40c407f813d2732566c0fb83d10b6e60048db409b80d2012c04a91af2102026c8d484a9081a03f481880e3111603dc8da80750a7a03fc09e804701da017c8d2836f0f7a1eec39887eb0232046c06e84ec81db00dca8c86a90351038e04a91af072646a404dc423236901a603491b480bf0eac02f406980ea025404d91a900d24fcc059d0d91326588202fc1e900be057c0444069812a46bc02590810a7a10acaaa824f1ef20eac1d98068813701d404a80ed03924fca03ac095235e03f40259081013602cc8da84a92352038c03a80ed924e4362071c09b016612948da814d01fa4364b7480b481870b4c87480b5adea36aa059c09b009602cc05a8337111502d607e81b52b4e46d40748dab0a9e6022059c09b016602548d7804b210203f4818813d006e011c2649195012a46bc025908101fa40c409e84eb0fd61fb439d873113de0b34ad240b3812a46bc07e839d07320e840c991ad234a46dcaf489f507da36aa04dc09b012a46bc025908101fa40c407f813d1dd6) (ReplayFast.packedGroup 6 0x352a09ec00719a504a60038b46822b001c5bb4101800e149a04dc00700d20c9c199833702a6026a006c0070a52003429e80a7020215542a99455022a309c0e78daa822b515408096f900aa5d3c0b4909723c23f7c8ed814301b25bd42528dab1f0e624c01a826f06723b4406481e903da078c8b64101819e515400740cf860a21346fe40b39bf620fc70240a7800e00348744087800e2c8405980a710be4ca404340b3800e287406783270165021e04394b31629021e0678261010d033e0038b211646033c42f8c8f05f1033e0038db51641021e0038b1716424dac9808869191e021a055c679289e56ea053d5332b9a2c72052d5bb10ce204c3eb860508924a9c6f88d8e8127011c0a08a02800f024c003409d81e2288204cc2a50bb9022ea4a885f2b76194432994ed0a2d01de98880a52a2d01be214809c80b7147c22d983c809b632c6e24043adf655d40c1403d8db21b6c32886530ba600f4177403b876603dc044402d89e6007a012c6050099008e14382b28037081c02d401380ee001e011801b02d2001c0098384800f006c012816d000d00961909215000e01bc343802524123322012c321242a001c03780252416333a012c00706424854012806f0b22481c634802d198a06a4665402d88fe0c8490a8023000e01bc0168a85003205a40f5402d8b2221dc3a7887510264db4903861f0b4e1f64bd397f7039a0d840048b250c125e04322826908820a1405c93c4804b0c8490a8007004a11d40168ccf108248ba016c00700de0c8490a802509c25fc4903953d19950096003806f19ce2d640674023a85a006c003815b0036008c00383d10dd6051a011c06f000e0094031861f004616c4aec883523ee1342011c0070036008a012c00700de4cecaf5934501960c14012802d23fe2a0a016c83d15d10096375898480472a0ca748a6e800f001c01180ab005a2a3453c831f1465008e0498025000e36740128007015633dc011802d16ca146c045861d0c4235cc6cb81a31ab9008e00380ab00460b4c0c9402382d2008a012c007004a2de44a3802c804b00b40c980ab014e0094227816921be36cc7a340258156001c685830d039200b2003c0ab007653d42f180990c020c840098093000e0094016806f00860ef428c87fb08da251c08389ab16a9010e0b483bd014e07240c8830d0a320ca400487fd1002084c3e587491d6a0f7c0bc8a850882113c08a8101020e339c256889e8077004c049800701560b22016c0ab0076010ca168007199604a40378c2905f25d0c3d2878f027a1b842f18099005a09b4112413d825204f4009852102d234bc0018191053904f66148309001d04a619095d505f2332c0e58006808700eca168d3e807702ac09e803b19aa1fcc05580132baa2a34001852502d2439201dd42d0076333c03795eb164a53d4300814d04c20ca46628eb300860024310821302510536a16803b00de57ac664822509c211d44148006807750b40a6806f182231a4167868d12b219ec2b583290076224454295f3044a04bc23a866104210536003942d182201bc009800312b231a4a4d8329059e2a144488008817f02fc66e413d81560754a16800700de19ec2b58013029a53d42f195eb013208940128175050611d409e417582ea32120a6c06f0cf615ac0a681df18024d1429081e1060a285c11241e18a5613720efc14d000e01bc33d856b0612077c2958225142e2c4c394810683bf526c19481de829b001c03780130006526c19481df029a30045c293871855077e0ef8b13020e117c5c841df859e0a04c098b4316825d2457741d580de50b46a681d518661ca45a441d5abd650b46a680ab00de34dc0ba822502d207aca854175a6d651940f0413d8d3251ec9b5406fa85a006c009806f145e2a2410b8a9b000e2b941de86dd159e187cbef834c80df006c00980930592004c0498ac500de53d436e85e30c02075409e830d02ea05b45be417580de004c0ea8093158a1b74a7a85e30c0204f4186844f01322d5c23a92ab02ea377a09ec44f1666029c1de97af0f8a1f2c994834d2582343c674809981324cd2037c01301262b146688b45061a085c0ea8379050235643d4813d2602175c1df806f0a2e346c13086571f8235420eac321001d0406350833728520af203bc0770a4d00b60168caa810f021c638886f05f1021e1938cb114de4d649808869010d00b60808cb1065200740168b9883970c3400741018396217c5378101003605b463841cba3ee629a080ccaf010f54d417c407f810e01fc49f80890202135a088c1111b4d0726902874123d906fe1f68dca83770ce406441779b7237540bb800e831b0c940ef414d88ca3b3209ac3392e3e0cc4720411f894604d4a549325023e0ff46d5831b316104d6251812b8aa6479a08fc4a3023e057c09589e907c504ae3b08507064e387208fc4a3012627a400983e2822f0bd46d34113822e15a2087d0a7029903c60788113021e28c2089c0f1000e28ca087ca33064e0632078c2f9285a28c433f8a2d075e26da03bc1bf025603c403b86d1021e28cc08f8a79064a0b7c18d9703058604d402e81130556209434e870f15c25eb456d4135825606fc53c80f100ee1b440878a33023e0c9416f831b2e060b0c02e811305561a745708adb2e8e2b4a08fcae50cf21f74433936d064a017453c8135157a)))) (q (q (ReplayFast.packedGroup 6 0x28cc42f924914f25cf4008402d8f5e07da014c02d005204a419489fc805b0ca400886fd00b900a60cf8011043a041c0d28add048a04a2012d61d02bd00460308063004a004410d98b08023004401281f300c2018c22a802914fa2a1c4b38a8d066e15fa008c02500c2018c5438011151a1a6c04d801f00bd0046014802500c2018c543801100d2066c0cc8a7d066e01b454280510aa600b4365869f0b3a05fc08e4051804a018403180510a1e118c2af406d8d3a10843624051805229f40128a85005a1a7c999811c805b00940308cff00c500a60308063004a141c0308063004a00b408e80290d52224c44781130316066419c833714ca04dc097907f04a20324444814f03f2039476b402d80520184031802509fa1a7c294805f03b500a60308063004a57bc54681f308b62a1c0208a7a804b07cc5448a8700a201b40128029019500960288a7d03e62a1c5448679005a63b4036811d10ce0efc432868b10064e7c3108893111e0a4c54195bd0b625f7c3599759124202bc01281a108961d7c0b1406d83e62a1c544867900c2018c028802d31da217c8fb801100d229f427985990a3e11fc546949f06b21a8c295846f055203f2028ca8700a22a34036811d00c2018c0f9804100b601a2036ca8700a22a34544893903e50146543806100c614b4130805114ca0474091933680c32a1c05c8079151201cc0308a8d03e6181405895bb10ce01b4055811c80db204c9b686370a5e0624542868900d901e6544807300c22a340f983c514f601e4227811d0822062454240b9950607cc647885f0ad602c40308a8d00e602e4297811d003e11d4a6880cb101a299205cc07300c2074c54640b180c22a340f986790d022a2406588cf047a0702039c061151a25940f94061950e2a0c0f9867f00c226da016c02d14fa259c5468129065201741358a1e805b00b418780f0805b00b400880b900d20c3c510402d805a02e433c95bb0efe090a016c0d30162032c182802d00c601cc130811c80e71294097801f00e64fea016c52d005a05a40c181052a5e578408e40b9848207ec194805d04d604a2058c293045d00a653e867d005102960f685a70dd607dc0e1824080e30c44007405380a628bc57c8203014a0c9c0388b32814b014c5be805302de080a029c053014a09ac02e409383de024a052c1bb02560cb409e805301920cd405283050256014c3048ae500ba29d410288b1116a187c1f0931b11f2084c18a887506f21de440980b1314a092c3248267017203540f8839f18a2496a052c305039e52641bc83150409014e09580a500a609ac09e82130c4609ac3048319039606a498d827510ea08043bc88132f5a62941258649039a02e409684410c66046421d83b93159014e0958bfb0392014c5ce40a583fe04ac052800f0632072c0e481a90d2609ac10992bb04ea04b410040a583fe04ac06c80a5035103660958119031e084c311826b03fe1824c538c9b10ea23e495d83e90eda1de41cf804903e208e4c5280b901b20ed419c8347026e0cd4007925b06320c4c6289237039507fe095806b001a046419883b5031f2fec17d81c8827b003c19880c88257007419380c904d607245ce800905060ba208cc119157104a600e80c8823307fc08c8bd1025233a442583291b0d04a6094811983fe046442f924905da33a48fb841b064e361a094c32517a104660ff953516ad03d6bb797c6816b19d414783c70061029618c800e80eb003c05a80ce80d331a40348cd523e2332cc0c813c80d331a4667806919a204f407a8cc90cf201d411295bb0432217c54293292be2029207ac06919a201d4112813d0cf231a459289ab290e1f72052d34f198901d603a806919a101d6667813d0c0a19e4354960f0daa3314433832926da00240c48a852fee31a2034cccf00d23324194800900f604f460886812b6a02946628261044a31a44ac83b080d304f40c7806929a201d203dc2c529a101d6162869b0d9e1944239807500f616744159435093e087cb14821b199256ec4338813177611dc662407588ea0892034cc6901ea3354c5a87451822256416582e300ea01a41128ccb0d3204bc46f977a81eb31a428380f5044a11fc1b493e10d3e304408c8cc506ee105208cc6932fc621cc6e48cca81eb5fc4a128870810304ac040815901ea066c28940f5892a04ac07780f7092e100c07a82570232266478b8427079e003c1188a21164a0c4409442578a0e125434d8e1c82570e2c0958ebe849f01fc4794249829a0a0c0bc404dac320402003c0070099057e003815e848f001c7484243800e52d2069c00701a5037600380dc832b001c0ca40e3800e038a120c007194904b6003812c845f001c1174145800e051211dc007085908de00389b48457001c5de4229800e20c2113c007121d08860038b2a812b001c04a410d800e043210ac00711e1084600394a6841f001c6c84209800e3382102c00715c5080e0038b7a8403001c6b341ff800e36120fec0071b3507ee0038a3083ef001c53b41f3800e2a2a0f6c00715b107ae0038aac83d3001c56f41e7800e317a0f1c007194d07860038ae683bf001c67a41d5800e35c20e6c0071b75072e0038cbe8393001c5fc41a9800e371a0c9c0071b0105e60038cba82eb001c6b1416d800e2fd20adc0071b8905360038d08828f001c6db4143800e) (q (ReplayFast.packedGroup 6 0x18c7cc802b0e264e44390853d2dde0f446d081ab12824214249909680570ce41b5801d20c6006c79b80db00460164450800100c600e43908755032e00ac12d845300a900e600e8f9900363cdc011800100c65bbc01c833906d603e412d844d00ab02ec84b4039840e09ea019c0230e4e000200ec02300021c9c02c801d03de0ce4019401d867201640009289003a0b04019c3ef167d007602c8001283e0a4c19a83310aca0074011820700c6060413d833901a203ac07c934903a200ca00ec02300360ce402c88a10002081c19a801d0072011e075827a80730ce40008059007207bc39390fa80730ce47a8845d00724474023800100c60164198800f01fe403402a912900ce0e741cb911f092e444a033c0352d5e0a4caf64055867244747a8845d006a016419a859d073e4a841b28495224500e6000802b840e03e413d402380360ce402c88a10002018c198800f066a08fc13c832504be095412c825d08ba008c01580391d1600747a890fb1f6a041c06e8087006a07bc149822d05aa024c3cb87990e5604c439095572dde0d8c717403988ba22840c08f2301c23efc01a80dd03de0a4c1b582d52692024c3cb853d0ec604c493c81dd06ce3f5a015c45d00aa22848318f991e6e3924839803503de0dac01580390a7a15440cb90930eae1d6446d8f252116421403683492e7100e61c68e4924f211c484583d3071e4212015c0350e264e4402287210a7a1034b7783d108cd008e19c801b04ba117402a825904f208fc02c88a10002081c0318331066a008c8318f991e6e41cc848803503de00ac3899391008a1c84039402b871a0e741cf80892126221c0ae82fc80470ce400d825d08ba09641928059114200040318331001e0cd4011801d01a5008e02a81811e4603847df8fd9006a041c06e81ef05265abc22993488037006c12e833900cd006e00d8000803b27041334001803a0cd4198833900020af415a82893042008c0e7826680470cc419a801d056a0a1c069800e803b016419c800121ee0cc4007829500c6032a000c06300b20cc4007802b052a032c1988335056a0a1c00e8039065a0cc419a82b5050e0af4011802b00c60164007833904ba01bc13b81cf058e0e34000403986620cd409082bc800301540fa803902961c4c00081b080df097419883350672031c15e4037850e0ad2011c0db0046097462d83832e763e22011c33908ba28a406a805900560cc4007829500c6007401b802300cf5c7c6d34023866a008c06540379c120cb412f80f280031d6c3908295046a0004054402b80b20cc40078335067200ac895804900ce09740408fb9030201bc835808502a2055c80b90bb229600dc14b8109264227748a79151099e275c1d382710e39019e1a3806f1f72019c85d406f830241ac98b90ba80570cc412c89af005601bcad080671f720d1c099808c80df0964037408181aa020462d8fb8811b06048354081a1ee036c7b0406f803a0cb2031c3310672018c0d68c5b018e069a031c0630662003c19c806f05a6033a037c0630672060c72a813480c70cc419c8ed300ce007419c80630a6a073c1b5406382d20ce4198801d00ce20fc031800f1bfa040c36881cf06d604340b3853707e601ba031c00f1bfa040c0b486d105fe073c1b5809f021a126429b950902aa10e202cc335067201642a481cf0101016619a90d1066a0ce40408059184e3dca02cc3351dba0ce400e80630a7a02048d086b71166467c8688537083e10a40468301262e26c402c408d86720cd445991a1003a14f48cf8edd21a214dc2148081083226c498b4063866a0ce40318081a4b6019c8684063866a0cc400783392216036c04681970eaa1c8404082352282081c3a9872b003a073c050949910ba51b401595a1014a010c03140a582723b7426384cf002d02861968e35047e3f3caab96ef081a0f4486891a102124c5c4eb9869053502361d681cf1c01020605490d1011a019c7e7406d87a60cea027d7f929561b12019c06d1f6900be43f90ec804f02041f58339066e058402780290b0a032c050942b033a4c94a5480d101d203bca62832506660174013818d038e00cc11881731431009e02e80290da253140178027051a5684056824d002e55a44e596c303ca2c040648a190e5a3172050c3eb07c5013e05083eb07c6013c4ea94c502c2067407794a901020cdc29a816906661bdca04801f06522c3408380a5035e1f3c6fb824d09124352052c09520920b0485e40a1809e0facb08404f87d60f8c0b0819d01d250aca8580a1014a1a74319804f087616e41e2810121c902960b0942b033a03a421b932501020e1c1a789690201028604080a10912122c08f40a1aa160fac1f18161033a03a4a54942b01de02acb6780a1264a0bfc19c86d107d60cdc040858502c20934ab489ed04220292050c3eb21ca124c08083c9014202bc058c333060502be14680b481574bac87640a586720c9419981e5014901a60348311047502967168fd12356469c2078bc6813714d4876405180a2289203cc2f5001d01ce22196ee80db3f6c29f8fd8805300a408e4061805206da02fc029023a017cb0e8ae480bf078400886791466091c10b943710be49248fc8a78805b0294102402980520044016802900a2004418781b480a328b4403809c805300a45708029048e0784ae68029048e) (ReplayFast.packedGroup 6 0xaea009c00b004a00b40e790ed06360c94019849521da124438280131b4d00d687686cf009100ce0198534805b00948768e7105b2569c6d386b7005a0fec023402d816e01f417b4017864e1a6c00b815e804b5154005401388620332005c025003a009400582df00ae49fc0094025866e094c004833702d200948764015847e003c48590df21a20884069845300da028c0a780451e8d002e00a8009066e057c15b866927c2002a00ac035064e005417f80012e061b440b58535005a05c40278c530a060934026403582be05a403d8014805b057c62295a70059005687690e9002a3bb429a402d80b2309c05e402b820243a2014c0292a1601ac0328ac50056078c0ef806f03a900ae032867900e2338c9b5930110d256ec0034029958a089c014949719ed00a6562822706223ab2013c01100ce369a011c1a7039e004a00dc011042a0c641868208802f026400b401382220042004c001064a0cdc199801b002600dc06480232df65884b7a9893112a3f8c8d08f89213600fc81f914f01ae0022011c01b21d9004e003833700020c94393890b0666003c064801b004e43b4b7d9621169e004cb7a82ff0022066c1f5819900a63f8c8b791a11f12426c01f850923c6035c1228141006a08cc02d8d612e6e008c1319638804f006c01590ec8037004c00d96f52df60ccc19b8001000e009c2c280370b8e0564014802ba9525d3c0e2402980220fac0cd82d3001a36c46b097370806266470c8224804f0044c4980c30005006e0538011064a006c3938013066e0004193800329524c942c281592856001c42b81650b91006e1998337006e004c00880a70005004e00990ed066e0c9c00d8025a7c214d200dc013066e0c94193819907d6066cb8385dd0d960044876803d016210841698555001a22643fb849a8027004c00d833300720044169989300e9006e009819b03320cdc1f586cb0842004400383252c425bec199818b00020c9c02592eb2e9e5bd4a5796df0586624c00d80c5086e003c46085ad028a08a491b8086803701d4008401385fe004c368816a8027004c161989300220cccb0896f5007d004ea548025066e0c9419380130036071a009c025066e624c009802711d9009619997568023001c0088029064e0c9402e8001019209ac0288a3280271b4434f802a8023004c016804100220174012809c80230c94008402d80220c9c519832500ba009613580808023057c008805f249e004a008c01100260ca4045805c8027004c130807303d5004e01680250da200b402a8013087d00b60f0802d048101560f08055046e00b6102802d0d0e07ec03b98c080ab13f434f808300aa0654368810e810714a431f804321d901de378887500ee1de4a0581ea81030004064407f8aaa0b4c03f80f480430bd4bc4815f00420cbc15c407fae520b4c0e785550f4101ce193816921da01cc03f80a70a6501fe23c806480e70c9c0b483bf0892213c19490df00ba508c4aa406f88ea1a2c1418851025e59643c687e3071101b685f90cd05824142029c32500a5019ead382d880c70cdc199815280c300040474033800e0cf4019405ba4fe624c0474059827e015c05e4019801e033c72095a706d60b4c00c804c80ab01840af402fab4e00bc720404f87ea0402024c06b0cc619b44ea803d09ee1364218885a808f3abc0dc403d8a6e003429d403b92a6032201cc2df06360b0cbab801d07d623b2019c32702bd00ae14382be8033049c29a400b866e009c36340098282002a003c009006600e4015885f26524dac6c194b31aca001c902805b1a99001e01c8033001200ac42f9329000e2b84a5988690e8e1c34432878710ce4e7c5058a071b3a064462492050782146428b817b02fa15141ce80df08ae36b41e186510cbe11f40a487df1f8e1ccc3808921023606cc14f4009864e00e40038019007a00ec0238cf910be19fc99494512966145c6738cdd08e60ca40044019807200cc01584a71a15002629780190011011e01c86db000d00f601c8007037a00f201dc0070c1633e201cc03905ce025201cc03900760c9c5434009820e00243678a8503ae011c252812f00921b7434d8375009e41ca024c049000d011e083800719ce011c36e8049b0be33e2023c6a309ee1b1c13080bf12a100ee01c803315c100e604a8007063200cc1938b788067041c34994f3000d00ae00393c31b5900760008342800f07a40bc8001000e07f400e819100560534192832702da056c48f869326021d3cb7b9205030e06140ba8143024a00cc05d8083000601ac064826f0e7a102a019c15b02f200740d1889b028e08ac9f4402b83d2001c0fe819102f2007417394e902b61a8c194816d19ca038a011c07f0075001e00e8007001a07a2003c01d000e13f4a8181e70d3e060c0cd8199041a0cdc237810b262e1b2c105871a800f007436e8023000e00ac294803303060ce40cd8199022a0cdc284803921da0d2cb7d81e709aa550418d824e8073433cb7d82f52dea13546b08894806713cc00e402b82ea008c0ad94f902f1008e23c801d82f2008c0ad83270039008e011816d03261ebc192814c80475fcc0c9401d8326053412481d906524c0c0b6401b8b0a0cb2000c0010036081c1988335039e0f2a00dc001040e008c0238059003a00cc83981ef00920ce4831801b1e6e036c01a80231142))) (q (ReplayFast.packedGroup 4 0x3902002c003000a1554004950a800b000c0628005030601fc874400580061544a8590ed018a033c03c400380060ccc002832702be000c19b81690056004c130801f001650ac0ac90e9037e0ada005c00f0016000c19c80e90446569c0ce97a302ed003e0018005064e057c031800b001e05a40158013078a543437c8339066e434421c88570e86034c07690568027000c00283270016003c0b493250052284c86f844900350016005800300120014035950a800b000c00498b1000600240b48005000600240af833729523402002c00b001e000c0048029067252a499281cf16e2088c22c849501ee0cb419b90df10ae113c22485c900d200542c687cd0035000e0058013002e000c035801d03220094747802302d204341438535007a0f44252800508fe05542068b1b09320062012c00b002e01ac1938169004500760058029064e005c035801d05960c94562800100761a1c96788c31016083a00bd50b21da0bd4030945f005e0daa009c0131c0a004c874800b00d63334be3836b02063662009d0e90016569c009806b06ae0daa009c0b321d1002e009802521da002c367832705ae057c00b833311ba5c1c15780268027002c009802d0ec24f8421f82af027500b6012809a8027002c199800b004a00b40e7803521da1244009815f04e6) (q (ReplayFast.packedGroup 2 0xb4c0818e05063662dc00080fa802b000c004801300160b4c081800d26424c3c7028015259a045a00ad321316e1e82004c013001205a2009c003014e002a007c00300160b4c0028db08017003c005950b21da4bacba781030062025c004836a801f073c005d50b00060024876832500860bd41b580c101ce) (ReplayFast.packedGroup 1 0x880070006002c00682d300264c8400480011bf65f1cb8f80912b4e003c08b80210fde52ba000c013107e005400180050012044c00996250016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36988 : (runProg 6 (evenMask 217) (s36988,get4 s36988 0) p36988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h15 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h114 h120 h122 h128
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,Z7068,(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R Z4713 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,(R Z5315 u91 91),Z1971,Z1971⟩,⟨Z2753,Z6082,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z3978 u78 78) u86 86),(R (R Z7256 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R Z4819 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5448 u91 91) u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2953 57),Z6326,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4233,(R (R Z7433 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u95 Z1487 95),(R Z5076 u86 86),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2276,Z5578,Z2276,Z2276⟩,⟨Z3321,(R Z6662 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z710 15),Z4414,(R (R Z7651 u64 64) u128 128),(R u15 Z710 15)⟩,⟨Z1808,(R Z5193 u91 91),Z1808,Z1808⟩,⟨Z2613,(R Z5812 u120 120),Z2613,Z2613⟩,⟨Z3547,(R (R Z6873 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,Z7112,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4756 u78 78) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2007,Z5338,Z2007,Z2007⟩,⟨(R u53 Z2809 53),Z6146,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,(R Z4022 u78 78),(R Z7294 u13 13),Z225⟩,⟨Z1312,(R Z4850 u78 78),Z1312,Z1312⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5488 u91 91) u114 114),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z3036 121),(R Z6386 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4289 u114 114),(R (R Z7483 u46 46) u47 47),(R u106 Z482 106)⟩,⟨(R u96 Z1539 96),(R (R Z5100 u86 86) u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2386 106),Z5673,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3373,Z6725,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4511,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R u4 Z1838 4),(R Z5221 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z5851,Z2668,Z2668⟩,⟨Z3589,(R Z6922 u13 13),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,(R Z4777 u78 78),Z1130,Z1130⟩,⟨Z2030,Z5388,Z2030,Z2030⟩,⟨Z2869,(R Z6222 u47 47),Z2869,Z2869⟩⟩,⟨⟨Z304,(R Z4122 u86 86),(R Z7330 u13 13),Z304⟩,⟨Z1349,(R Z4884 u78 78),Z1349,Z1349⟩,⟨Z2224,(R Z5507 u91 91),Z2224,Z2224⟩,⟨Z3098,Z6466,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z554 4),(R Z4334 u91 91),(R (R Z7521 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u96 Z1649 96),(R Z5133 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5698 u120 120),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3451,(R Z6774 u13 13),Z3451,Z3451⟩⟩,⟨⟨Z888,Z4614,(R (R Z7807 u64 64) u128 128),Z888⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5255,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z5869 u120 120),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3647,Z6975,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R Z7199 u47 47),(R u4 Z154 4)⟩,⟨Z1165,(R Z4797 u78 78),Z1165,Z1165⟩,⟨Z2065,(R Z5414 u120 120),Z2065,Z2065⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6272 u13 13),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4182 u86 86),(R (R Z7389 u13 13) u47 47),(R u4 Z351 4)⟩,⟨(R u96 Z1438 96),(R (R Z4900 u78 78) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,Z5540,Z2248,Z2248⟩,⟨(R (R Z3205 u122 122) u128 128),Z6542,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,Z7606,(R u68 Z590 68)⟩,⟨Z1765,(R Z5175 u86 86),Z1765,Z1765⟩,⟨Z2502,(R Z5747 u120 120),Z2502,Z2502⟩,⟨Z3496,(R (R Z6805 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z966,(R Z4682 u114 114),(R (R (R Z7845 u46 46) u64 64) u128 128),Z966⟩,⟨(R Z1949 u46 46),(R Z5298 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6010,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3696,(R Z7034 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R Z7078 u46 46),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R Z4718 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,(R (R Z5323 u91 91) u120 120),Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R Z7275 u47 47),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R Z4823 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2163 106),(R Z5452 u91 91),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3001 57),Z6342,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4245,(R Z7441 u47 47),(R u65 Z424 65)⟩,⟨Z1506,(R (R Z5084 u86 86) u120 120),Z1506,Z1506⟩,⟨(R u106 Z2281 106),(R Z5582 u120 120),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3331,(R Z6674 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),Z4478,(R (R Z7677 u64 64) u128 128),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47)⟩,⟨Z1816,Z5205,Z1816,Z1816⟩,⟨Z2639,Z5816,Z2639,Z2639⟩,⟨Z3568,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7125 u47 47),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4762 u78 78) u86 86) u114 114),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2011,(R Z5357 u114 114),Z2011,Z2011⟩,⟨(R u53 Z2819 53),Z6162,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,(R (R Z4026 u78 78) u114 114),(R Z7301 u13 13),Z249⟩,⟨Z1320,(R (R Z4855 u78 78) u120 120),Z1320,Z1320⟩,⟨Z2198,(R Z5493 u91 91),Z2198,Z2198⟩,⟨Z3052,Z6402,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z500 15),(R Z4297 u120 120),(R (R Z7488 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5106 u86 86),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2432,Z5677,Z2432,Z2432⟩,⟨Z3380,Z6736,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R Z4530 u114 114),(R (R Z7753 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5228,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,(R Z5856 u114 114),Z2672,Z2672⟩,⟨Z3595,(R (R Z6929 u13 13) u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R Z7178 u13 13),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1150 u31 31),(R Z4781 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2038,Z5400,Z2038,Z2038⟩,⟨(R Z2883 u64 64),(R (R Z6232 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4141 u86 86),(R (R (R Z7342 u13 13) u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R Z1367 u31 31),(R Z4888 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2230,Z5525,Z2230,Z2230⟩,⟨(R Z3102 u122 122),(R Z6478 u46 46),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4353 u91 91) u120 120),(R (R Z7556 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),(R Z5137 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5702 u120 120),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3458,Z6781,Z3458,Z3458⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z4619,(R (R Z7817 u64 64) u128 128),(R (R Z915 u86 86) u114 114)⟩,⟨(R u117 Z1907 117),Z5266,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2717 u120 120),Z5954,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3674,Z6986,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R Z7212 u47 47),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z4802 u78 78) u91 91),Z1182,Z1182⟩,⟨Z2078,(R Z5419 u91 91),Z2078,Z2078⟩,⟨(R u121 Z2938 121),(R (R Z6280 u13 13) u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4194 u91 91),(R (R (R (R Z7394 u13 13) u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5057 u86 86),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2261,Z5556,Z2261,Z2261⟩,⟨(R Z3209 u122 122),(R (R Z6566 u64 64) u128 128),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4386,(R (R Z7626 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1777,(R (R (R Z5179 u86 86) u114 114) u120 120),Z1777,Z1777⟩,⟨(R Z2506 u128 128),Z5752,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3527,Z6827,Z3527,Z3527⟩⟩,⟨⟨Z970,(R Z4689 u114 114),(R (R (R Z7851 u46 46) u64 64) u128 128),Z970⟩,⟨Z1957,(R Z5302 u114 114),Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,Z7038,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7087,(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z4723,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,Z5328,Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z6110,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3994 u78 78),(R (R Z7282 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1282 u91 91),(R Z4840 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2169 106),(R Z5461 u91 91),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3011 57),Z6350,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R (R Z7452 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1510,(R (R Z5088 u86 86) u91 91),Z1510,Z1510⟩,⟨Z2287,Z5586,Z2287,Z2287⟩,⟨Z3341,(R (R Z6690 u46 46) u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z762 15),Z4493,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u15 Z762 15)⟩,⟨(R u4 Z1825 4),(R Z5210 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,(R Z5841 u114 114),Z2659,Z2659⟩,⟨Z3577,(R (R Z6900 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R (R Z7136 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z4766 u78 78) u86 86),Z1088,Z1088⟩,⟨Z2021,Z5361,Z2021,Z2021⟩,⟨(R u117 Z2843 117),Z6174,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4037 u78 78),(R (R (R Z7306 u13 13) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1328,(R Z4869 u78 78),Z1328,Z1328⟩,⟨(R Z2214 u47 47),(R (R Z5498 u91 91) u114 114),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3073 u64 64),Z6422,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z517,Z4306,Z7504,Z517⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5111 u86 86) u120 120),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R Z2448 u109 109),Z5688,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3413,(R Z6745 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z864,Z4542,(R (R (R Z7765 u46 46) u64 64) u128 128),Z864⟩,⟨(R u68 Z1862 68),Z5232,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,(R Z5861 u114 114),Z2677,Z2677⟩,⟨Z3632,Z6934,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R Z7183 u13 13),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1155 u31 31),(R Z4785 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2046,(R (R Z5404 u114 114) u120 120),Z2046,Z2046⟩,⟨(R u57 Z2917 57),(R Z6242 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4154 u86 86),(R (R (R Z7352 u13 13) u64 64) u128 128),Z334⟩,⟨Z1403,(R (R Z4892 u78 78) u114 114),Z1403,Z1403⟩,⟨Z2235,Z5529,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6494,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4358 u91 91),(R (R Z7566 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1706,(R Z5158 u86 86),Z1706,Z1706⟩,⟨Z2485,Z5706,Z2485,Z2485⟩,⟨Z3467,(R (R Z6792 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z922,(R Z4658 u120 120),(R (R (R Z7829 u46 46) u64 64) u128 128),Z922⟩,⟨Z1924,Z5282,Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z5970,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,(R Z6998 u47 47),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R Z7224 u47 47),(R u68 Z162 68)⟩,⟨(R Z1204 u32 32),(R (R Z4808 u78 78) u91 91),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2082 u120 120),(R (R Z5425 u91 91) u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2942 121),(R (R (R Z6292 u13 13) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4206,Z7400,(R u68 Z372 68)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),(R Z5064 u86 86),(R (R (R Z1473 u13 13) u31 31) u61 61),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩,⟨(R Z2268 u42 42),(R Z5568 u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z6626 u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4396,(R (R Z7632 u64 64) u128 128),Z663⟩,⟨Z1788,(R Z5184 u86 86),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5800,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R Z6836 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z980 4),(R Z4694 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z5306,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R Z6040 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R (R Z7052 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z7101,(R u65 Z20 65)⟩,⟨(R u53 Z1033 53),(R (R Z4751 u78 78) u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2002 u47 47),(R Z5334 u114 114),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R (R Z2805 u86 86) u114 114) u120 120),Z6122,(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R (R Z2805 u86 86) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4002 u78 78),(R Z7290 u47 47),(R u65 Z213 65)⟩,⟨Z1302,(R (R Z4845 u78 78) u120 120),Z1302,Z1302⟩,⟨(R u106 Z2180 106),(R (R Z5477 u91 91) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3015 57),Z6370,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4266,(R Z7475 u46 46),(R Z462 u42 42)⟩,⟨Z1520,(R (R Z5095 u86 86) u91 91),Z1520,Z1520⟩,⟨(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61),(R Z5659 u120 120),(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3355,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u96 Z803 96),Z4506,(R Z7720 u47 47),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),(R (R Z5216 u91 91) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,(R Z5847 u120 120),Z2663,Z2663⟩,⟨Z3582,(R (R Z6916 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1099,(R Z4770 u78 78),Z1099,Z1099⟩,⟨Z2026,Z5371,Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z6201,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,(R Z4042 u78 78),(R (R Z7317 u13 13) u47 47),Z281⟩,⟨(R Z1338 u122 122),(R Z4873 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2220,(R (R Z5503 u91 91) u120 120),Z2220,Z2220⟩,⟨(R Z3077 u64 64),Z6442,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4314 u91 91),(R (R Z7511 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5127 u86 86),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2452 u79 79),(R Z5693 u114 114),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3420,(R Z6764 u13 13),Z3420,Z3420⟩⟩,⟨⟨Z879,Z4604,Z7797,Z879⟩,⟨Z1871,Z5251,Z1871,Z1871⟩,⟨Z2683,(R Z5865 u120 120),Z2683,Z2683⟩,⟨Z3641,(R (R Z6958 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3862,Z7191,(R u4 Z150 4)⟩,⟨(R u95 Z1160 95),(R Z4792 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2056,Z5409,Z2056,Z2056⟩,⟨(R u57 Z2922 57),(R Z6254 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4169 u86 86),(R (R (R Z7361 u13 13) u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1420 u32 32),(R Z4896 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,Z5535,Z2239,Z2239⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6526,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4366 u91 91),Z7586,(R u68 Z583 68)⟩,⟨(R Z1736 u42 42),(R Z5163 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2493,Z5735,Z2493,Z2493⟩,⟨Z3472,Z6798,Z3472,Z3472⟩⟩,⟨⟨Z938,(R Z4674 u114 114),(R (R Z7836 u64 64) u128 128),Z938⟩,⟨Z1943,Z5293,Z1943,Z1943⟩,⟨(R u53 Z2729 53),Z5986,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3686,(R (R Z7026 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,Z7238,(R u68 Z166 68)⟩,⟨(R u96 Z1216 96),(R (R Z4812 u78 78) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2099 57),(R Z5430 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),Z6306,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4226,Z7417,(R u68 Z379 68)⟩,⟨Z1479,(R Z5070 u86 86),Z1479,Z1479⟩,⟨(R u106 Z2272 106),(R (R Z5573 u114 114) u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u95 Z3257 95),Z6646,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R Z4406 u120 120),Z7641,(R (R Z674 u13 13) u46 46)⟩,⟨Z1797,(R (R Z5189 u86 86) u120 120),Z1797,Z1797⟩,⟨Z2581,Z5808,Z2581,Z2581⟩,⟨Z3540,(R (R Z6847 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z987 4),Z4701,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1967,Z5310,Z1967,Z1967⟩,⟨(R u117 Z2749 117),Z6062,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3735,(R (R Z7064 u13 13) u46 46),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7071,(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z4714 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1972,(R Z5316 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2754 53),(R Z6086 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3981 u78 78),(R Z7269 u47 47),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),(R (R Z4820 u78 78) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5449 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2955 57),Z6330,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4234,Z7434,(R u65 Z418 65)⟩,⟨Z1498,(R Z5077 u86 86),Z1498,Z1498⟩,⟨Z2278,Z5579,Z2278,Z2278⟩,⟨Z3323,Z6666,Z3323,Z3323⟩⟩,⟨⟨(R (R u15 (R Z727 u13 13) 15) u47 47),Z4416,Z7661,(R (R u15 (R Z727 u13 13) 15) u47 47)⟩,⟨Z1813,Z5194,Z1813,Z1813⟩,⟨Z2623,(R Z5813 u120 120),Z2623,Z2623⟩,⟨Z3550,(R (R Z6877 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3791,(R Z7115 u47 47),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R (R Z4757 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2008,Z5339,Z2008,Z2008⟩,⟨(R u53 Z2810 53),Z6150,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,(R Z4023 u78 78),(R Z7295 u13 13),Z228⟩,⟨Z1313,(R Z4852 u78 78),Z1313,Z1313⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z5490 u91 91) u120 120),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z3037 121),(R Z6390 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4290 u114 114),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5101 u86 86) u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2388,(R Z5674 u114 114),Z2388,Z2388⟩,⟨Z3375,(R (R Z6730 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4518,(R (R Z7732 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5223,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z5852,Z2669,Z2669⟩,⟨Z3591,(R Z6925 u13 13),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R Z7173 u13 13),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R (R Z4778 u78 78) u114 114),Z1132,Z1132⟩,⟨Z2032,Z5389,Z2032,Z2032⟩,⟨Z2878,Z6226,Z2878,Z2878⟩⟩,⟨⟨Z317,(R Z4126 u86 86),(R (R (R Z7331 u13 13) u64 64) u128 128),Z317⟩,⟨(R Z1363 u31 31),(R (R Z4885 u78 78) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2225,(R Z5508 u91 91),Z2225,Z2225⟩,⟨(R (R Z3099 u122 122) u128 128),Z6469,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4345 u91 91) u114 114),(R Z7528 u47 47),(R u4 Z555 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5134 u86 86) u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2476 u46 46) u47 47),Z5699,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3452,(R (R Z6775 u13 13) u46 46),Z3452,Z3452⟩⟩,⟨⟨(R Z911 u86 86),Z4615,Z7810,(R Z911 u86 86)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5257,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z5870 u120 120),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3651,Z6976,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R (R Z7201 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u95 Z1169 95),(R Z4798 u78 78),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2067,Z5415,Z2067,Z2067⟩,⟨(R u121 Z2935 121),(R Z6273 u13 13),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4186 u86 86),(R (R (R Z7391 u13 13) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1439 96),(R Z4901 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2250,Z5552,Z2250,Z2250⟩,⟨(R (R Z3206 u122 122) u128 128),Z6546,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4376,Z7612,(R u68 Z592 68)⟩,⟨Z1770,(R Z5176 u86 86),Z1770,Z1770⟩,⟨(R Z2503 u128 128),(R Z5748 u120 120),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3498,Z6812,Z3498,Z3498⟩⟩,⟨⟨(R Z967 u91 91),(R Z4683 u114 114),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z5299 u114 114) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2737 117),(R Z6014 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3718,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R Z7079 u47 47),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R Z4719 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1976,(R Z5324 u91 91),Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z6102,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,(R Z3988 u78 78),(R (R Z7277 u64 64) u128 128),Z175⟩,⟨(R u121 Z1271 121),(R Z4824 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2164 106),(R Z5453 u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3002 57),(R (R Z6345 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R (R Z7443 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1507,(R Z5085 u86 86),Z1507,Z1507⟩,⟨(R u106 Z2282 106),(R Z5583 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3335,(R Z6678 u47 47),Z3335,Z3335⟩⟩,⟨⟨Z758,Z4486,(R (R Z7681 u64 64) u128 128),Z758⟩,⟨Z1817,Z5206,Z1817,Z1817⟩,⟨Z2645,(R Z5838 u114 114),Z2645,Z2645⟩,⟨Z3570,(R (R Z6883 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R (R Z7127 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z4763 u78 78) u86 86),Z1077,Z1077⟩,⟨Z2012,Z5358,Z2012,Z2012⟩,⟨(R u53 Z2820 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R (R Z4027 u78 78) u114 114),(R Z7302 u13 13),Z250⟩,⟨Z1322,(R Z4856 u78 78),Z1322,Z1322⟩,⟨Z2204,(R (R (R Z5495 u91 91) u114 114) u120 120),Z2204,Z2204⟩,⟨Z3066,Z6406,Z3066,Z3066⟩⟩,⟨⟨(R u15 Z505 15),(R Z4298 u120 120),(R (R Z7500 u64 64) u128 128),(R u15 Z505 15)⟩,⟨(R u95 Z1594 95),(R Z5108 u86 86),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2433,Z5678,Z2433,Z2433⟩,⟨Z3382,Z6740,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),Z4534,(R Z7756 u47 47),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R Z5229 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,(R (R Z5858 u114 114) u120 120),Z2673,Z2673⟩,⟨Z3596,(R Z6930 u13 13),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R Z7180 u13 13),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1151 u31 31),(R Z4782 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2040,Z5401,Z2040,Z2040⟩,⟨(R Z2885 u64 64),(R Z6234 u13 13),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z330,(R Z4142 u86 86),(R Z7343 u13 13),Z330⟩,⟨Z1394,(R (R Z4889 u78 78) u114 114),Z1394,Z1394⟩,⟨Z2232,(R Z5526 u114 114),Z2232,Z2232⟩,⟨(R (R Z3104 u122 122) u128 128),Z6486,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4354 u91 91) u120 120),(R (R Z7560 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),(R (R Z5142 u86 86) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,(R Z5703 u120 120),Z2481,Z2481⟩,⟨Z3460,Z6787,Z3460,Z3460⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),(R Z4649 u114 114),(R (R Z7822 u64 64) u128 128),(R (R Z916 u86 86) u114 114)⟩,⟨(R u117 Z1909 117),Z5267,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2718 u114 114) u120 120),Z5958,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3675,(R Z6989 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3879,(R (R Z7214 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1186,(R (R Z4804 u78 78) u91 91),Z1186,Z1186⟩,⟨(R Z2079 u120 120),(R Z5420 u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z6284 u13 13) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4195 u91 91),(R (R Z7395 u13 13) u47 47),(R u68 Z366 68)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R Z5058 u86 86) u91 91),(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩,⟨(R Z2264 u42 42),Z5557,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3211,(R (R Z6568 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4388,(R (R Z7627 u46 46) u47 47),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1779,(R (R Z5181 u86 86) u114 114),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5796 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R (R Z6828 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z973 4),(R Z4690 u114 114),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1959,(R Z5303 u120 120),Z1959,Z1959⟩,⟨(R u117 Z2741 117),Z6030,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,Z7042,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7091 u46 46),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z4726,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u47 47),Z5329,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2762 53),Z6114,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3995 u78 78),(R (R Z7286 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1288,(R Z4842 u78 78),Z1288,Z1288⟩,⟨(R u106 Z2173 106),(R Z5462 u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3012 57),Z6354,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z436,(R Z4254 u91 91),(R (R Z7467 u64 64) u128 128),Z436⟩,⟨Z1517,(R (R Z5090 u86 86) u91 91),Z1517,Z1517⟩,⟨Z2293,Z5654,Z2293,Z2293⟩,⟨Z3351,(R Z6694 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z765 15),(R Z4498 u120 120),(R (R Z7687 u64 64) u128 128),(R u15 Z765 15)⟩,⟨(R u4 Z1827 4),(R Z5211 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z5842 u114 114),Z2660,Z2660⟩,⟨Z3578,(R Z6901 u13 13),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7149 u47 47),Z35⟩,⟨Z1090,(R (R Z4767 u78 78) u86 86),Z1090,Z1090⟩,⟨Z2023,Z5362,Z2023,Z2023⟩,⟨(R u117 Z2844 117),Z6182,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4038 u78 78),(R Z7308 u13 13),(R Z277 u86 86)⟩,⟨Z1331,(R (R Z4870 u78 78) u114 114),Z1331,Z1331⟩,⟨(R Z2215 u47 47),(R (R Z5499 u91 91) u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),Z6425,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4309,Z7506,(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5112 u86 86),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5689 u120 120),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3415,(R (R Z6747 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z866,Z4546,(R Z7766 u47 47),Z866⟩,⟨(R u68 Z1863 68),Z5233,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,(R Z5862 u114 114),Z2678,Z2678⟩,⟨Z3633,Z6940,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R (R Z7184 u13 13) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,(R Z4787 u78 78),Z1156,Z1156⟩,⟨Z2047,(R Z5405 u114 114),Z2047,Z2047⟩,⟨(R u57 Z2918 57),(R Z6246 u13 13),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4162 u86 86),(R Z7357 u13 13),(R u4 Z335 4)⟩,⟨Z1404,(R (R Z4893 u78 78) u114 114),Z1404,Z1404⟩,⟨Z2236,Z5530,Z2236,Z2236⟩,⟨Z3158,Z6506,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),(R Z4361 u91 91),Z7567,(R u68 Z577 68)⟩,⟨Z1712,(R (R Z5159 u86 86) u114 114),Z1712,Z1712⟩,⟨Z2487,Z5707,Z2487,Z2487⟩,⟨Z3469,Z6794,Z3469,Z3469⟩⟩,⟨⟨Z924,Z4666,(R (R (R Z7831 u47 47) u64 64) u128 128),Z924⟩,⟨Z1931,Z5283,Z1931,Z1931⟩,⟨(R u53 Z2725 53),Z5974,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3682,(R (R Z7000 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R (R Z7226 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R (R Z5427 u91 91) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6294,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4210,Z7401,(R u68 Z373 68)⟩,⟨(R u95 Z1474 95),(R Z5066 u86 86),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u106 Z2269 106),Z5569,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z6630,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z664,(R Z4397 u114 114),Z7633,Z664⟩,⟨Z1789,(R Z5186 u86 86),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5801,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,(R (R Z6838 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z982 4),Z4697,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,(R Z5307 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z6042,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3730,(R Z7053 u13 13),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R (R Z7106 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),(R (R Z4752 u78 78) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2003 u47 47),Z5335,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2806,Z6126,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R Z4006 u78 78),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1305,(R Z4846 u78 78),Z1305,Z1305⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5478 u91 91),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3026 121),Z6374,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4270,(R Z7476 u47 47),(R Z464 u42 42)⟩,⟨(R u96 Z1527 96),(R (R (R Z5096 u86 86) u91 91) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61),Z5660,(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61)⟩,⟨Z3357,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z804 96),Z4507,(R (R Z7722 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),(R (R Z5218 u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,(R Z5848 u120 120),Z2665,Z2665⟩,⟨Z3583,(R Z6917 u13 13),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z4772 u78 78),Z1100,Z1100⟩,⟨Z2027,Z5372,Z2027,Z2027⟩,⟨(R u117 Z2848 117),Z6210,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4043 u78 78),(R (R (R Z7319 u13 13) u64 64) u128 128),(R u15 Z289 15)⟩,⟨(R Z1339 u122 122),(R Z4874 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2221,(R (R Z5504 u91 91) u120 120),Z2221,Z2221⟩,⟨Z3086,(R (R Z6446 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z546,(R Z4316 u91 91),Z7512,Z546⟩,⟨(R u96 Z1643 96),(R Z5129 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5694 u114 114) u120 120),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3422,(R Z6765 u13 13),Z3422,Z3422⟩⟩,⟨⟨Z882,(R Z4606 u120 120),(R (R Z7802 u64 64) u128 128),Z882⟩,⟨(R u53 Z1874 53),(R Z5252 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,Z5866,Z2684,Z2684⟩,⟨Z3642,Z6964,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3866,Z7194,(R u4 Z151 4)⟩,⟨Z1161,(R (R Z4793 u78 78) u114 114),Z1161,Z1161⟩,⟨Z2058,Z5411,Z2058,Z2058⟩,⟨(R u57 Z2926 57),(R Z6256 u13 13),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4170 u86 86),(R (R (R Z7376 u13 13) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1431 96),(R Z4897 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2240,Z5537,Z2240,Z2240⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6530 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4367 u91 91),(R (R Z7587 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u106 Z1743 106),(R Z5164 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2495,Z5736,Z2495,Z2495⟩,⟨Z3489,Z6800,Z3489,Z3489⟩⟩,⟨⟨Z940,(R (R Z4677 u114 114) u120 120),(R (R (R Z7839 u46 46) u64 64) u128 128),Z940⟩,⟨(R Z1945 u46 46),(R Z5294 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),Z5990,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3689,(R (R Z7030 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3895 u78 78),Z7243,(R u68 Z167 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4814 u78 78),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5443 u91 91),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2948 57),Z6310,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z384,Z4227,(R (R Z7422 u64 64) u128 128),Z384⟩,⟨Z1481,(R Z5072 u86 86),Z1481,Z1481⟩,⟨Z2273,(R Z5574 u114 114),Z2273,Z2273⟩,⟨(R Z3258 u128 128),(R (R Z6650 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4408 u120 120),(R (R Z7642 u64 64) u128 128),(R (R Z675 u13 13) u46 46)⟩,⟨Z1799,(R Z5190 u86 86),Z1799,Z1799⟩,⟨Z2582,Z5809,Z2582,Z2582⟩,⟨Z3542,(R (R Z6868 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z5311,Z1968,Z1968⟩,⟨(R u117 Z2750 117),Z6074,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3737,(R (R Z7065 u13 13) u47 47),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,Z7072,(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),(R Z4715 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,(R Z5318 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z6094,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3982 u78 78),(R (R Z7271 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u57 Z1250 57),(R Z4821 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),(R (R Z5450 u91 91) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,(R Z6334 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z421 65),(R Z4238 u120 120),Z7438,(R u65 Z421 65)⟩,⟨Z1500,(R Z5079 u86 86),Z1500,Z1500⟩,⟨(R u106 Z2279 106),Z5580,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3325,(R (R Z6670 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),Z4418,(R (R Z7666 u64 64) u128 128),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47)⟩,⟨Z1814,Z5196,Z1814,Z1814⟩,⟨Z2634,Z5814,Z2634,Z2634⟩,⟨Z3563,(R Z6879 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R (R Z7117 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z4759 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2009,Z5354,Z2009,Z2009⟩,⟨(R u53 Z2817 53),(R Z6154 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z243,(R Z4024 u78 78),(R Z7296 u13 13),Z243⟩,⟨Z1315,(R (R Z4853 u78 78) u114 114),Z1315,Z1315⟩,⟨Z2189,(R Z5491 u91 91),Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z6394,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,Z4293,(R Z7486 u47 47),Z493⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5103 u86 86),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u106 Z2391 106),Z5675,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3376,(R Z6732 u13 13),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z4526,(R (R Z7747 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5224,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,(R Z5854 u114 114),Z2670,Z2670⟩,⟨Z3593,(R Z6926 u13 13),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7176 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R Z4779 u78 78),Z1135,Z1135⟩,⟨Z2033,(R Z5397 u114 114),Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R (R Z6229 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z323,(R (R Z4130 u86 86) u91 91),(R Z7333 u13 13),Z323⟩,⟨(R Z1364 u31 31),(R Z4886 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2226,Z5521,Z2226,Z2226⟩,⟨(R (R Z3100 u122 122) u128 128),Z6470,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4346 u91 91) u114 114),(R (R Z7530 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R Z5135 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5700,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3455,(R Z6777 u13 13),Z3455,Z3455⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4617,(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z913 u86 86) u114 114)⟩,⟨(R u117 Z1900 117),Z5261,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z5871 u120 120),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3671,(R (R Z6981 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,Z7204,(R u4 Z156 4)⟩,⟨(R u95 Z1172 95),(R (R Z4799 u78 78) u91 91),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2071,Z5416,Z2071,Z2071⟩,⟨(R u121 Z2936 121),(R Z6274 u13 13),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4190,(R (R (R Z7392 u13 13) u46 46) u47 47),(R u4 Z353 4)⟩,⟨(R Z1444 u91 91),(R Z4902 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2252,Z5554,Z2252,Z2252⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z6554 u46 46),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4378,(R Z7620 u47 47),(R (R Z646 u78 78) u79 79)⟩,⟨Z1771,(R Z5177 u86 86),Z1771,Z1771⟩,⟨(R Z2504 u128 128),(R Z5749 u120 120),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3503,Z6818,Z3503,Z3503⟩⟩,⟨⟨(R Z968 u91 91),(R Z4685 u114 114),(R (R Z7848 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1951,(R Z5300 u114 114),Z1951,Z1951⟩,⟨(R u117 Z2738 117),(R Z6018 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R (R Z7036 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R (R Z7081 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z4721,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R Z5325 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z6106 u13 13),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3990 u78 78) u91 91),(R Z7279 u46 46),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z4825 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),(R (R Z5458 u91 91) u114 114),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3003 57),(R (R Z6346 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R Z7449 u46 46),(R u65 Z428 65)⟩,⟨Z1508,(R Z5086 u86 86),Z1508,Z1508⟩,⟨(R u106 Z2284 106),Z5584,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3337,Z6682,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z759 15),(R Z4489 u114 114),(R Z7683 u46 46),(R u15 Z759 15)⟩,⟨Z1818,Z5207,Z1818,Z1818⟩,⟨Z2649,(R (R Z5839 u114 114) u120 120),Z2649,Z2649⟩,⟨Z3574,(R Z6885 u13 13),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7133 u46 46),(R u65 Z32 65)⟩,⟨Z1084,(R (R (R Z4764 u78 78) u86 86) u120 120),Z1084,Z1084⟩,⟨Z2014,(R Z5359 u120 120),Z2014,Z2014⟩,⟨(R u53 Z2821 53),(R Z6170 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,(R Z4029 u78 78),(R (R Z7303 u13 13) u46 46),Z251⟩,⟨Z1325,(R Z4857 u78 78),Z1325,Z1325⟩,⟨(R Z2210 u47 47),(R (R Z5496 u91 91) u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3068,Z6410,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z506 15),Z4302,Z7501,(R u15 Z506 15)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R (R Z5109 u86 86) u114 114),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2435,Z5679,Z2435,Z2435⟩,⟨Z3384,Z6742,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R Z4538 u120 120),(R (R Z7758 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),Z5230,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2674,(R (R Z5859 u114 114) u120 120),Z2674,Z2674⟩,⟨Z3613,(R (R (R Z6931 u13 13) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,(R Z7181 u13 13),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u31 31),(R Z4783 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2042,Z5402,Z2042,Z2042⟩,⟨(R u57 Z2914 57),(R Z6236 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4143 u86 86),(R Z7348 u13 13),(R Z332 u79 79)⟩,⟨Z1396,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1396,Z1396⟩,⟨Z2233,Z5527,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4355 u91 91) u120 120),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R Z5146 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,(R Z5704 u120 120),Z2482,Z2482⟩,⟨Z3462,(R Z6789 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z917,(R Z4650 u114 114),(R (R Z7826 u64 64) u128 128),Z917⟩,⟨(R u117 Z1913 117),Z5278,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),Z5962,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,Z6990,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,Z7217,(R u68 Z160 68)⟩,⟨Z1189,(R (R Z4806 u78 78) u91 91),Z1189,Z1189⟩,⟨(R Z2080 u120 120),(R Z5422 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2940 121),(R Z6286 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4198,(R (R (R (R Z7396 u13 13) u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),(R Z5059 u86 86),(R (R (R Z1471 u13 13) u31 31) u61 61),(R (R (R Z1471 u13 13) u31 31) u61 61)⟩,⟨(R Z2266 u42 42),(R Z5566 u114 114),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6602,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4393,(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1782,(R (R Z5182 u86 86) u114 114),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5798 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z6831,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z976 4),(R Z4692 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z5304,Z1961,Z1961⟩,⟨(R u117 Z2742 117),Z6033,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,Z7048,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7093,(R u1 Z16 1)⟩,⟨(R u53 Z1030 53),Z4729,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2000,Z5331,Z2000,Z2000⟩,⟨(R u53 Z2763 53),Z6116,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3996 u78 78),(R (R Z7287 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1299,(R (R Z4843 u78 78) u114 114),Z1299,Z1299⟩,⟨(R u106 Z2175 106),(R (R Z5475 u91 91) u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3013 57),Z6358,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,Z4258,(R Z7470 u46 46),Z440⟩,⟨Z1518,(R (R Z5091 u86 86) u91 91),Z1518,Z1518⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5656,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3352,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),Z4502,(R (R Z7696 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u4 Z1828 4),(R Z5213 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R Z5843 u120 120),Z2661,Z2661⟩,⟨Z3579,Z6904,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R (R Z7151 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z4768 u78 78),Z1093,Z1093⟩,⟨Z2024,(R Z5369 u120 120),Z2024,Z2024⟩,⟨(R u117 Z2845 117),Z6190,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4039 u78 78),(R Z7310 u13 13),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1336 u122 122),(R Z4871 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2216,(R Z5500 u91 91),Z2216,Z2216⟩,⟨(R Z3075 u64 64),Z6426,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4310,(R Z7508 u46 46),(R Z543 u91 91)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5113 u86 86),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5690,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3417,Z6749,Z3417,Z3417⟩⟩,⟨⟨Z869,(R Z4597 u114 114),(R (R (R Z7767 u47 47) u64 64) u128 128),Z869⟩,⟨(R u68 Z1864 68),Z5234,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R Z5863 u120 120),Z2679,Z2679⟩,⟨Z3635,(R (R Z6945 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R (R Z7185 u13 13) u47 47),(R u4 Z145 4)⟩,⟨(R u95 Z1157 95),(R Z4788 u78 78),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2052,(R Z5407 u114 114),Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R Z6250 u13 13),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4165 u86 86) u114 114),(R (R Z7358 u13 13) u46 46),(R u4 Z339 4)⟩,⟨(R Z1415 u32 32),(R (R Z4894 u78 78) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2237,Z5531,Z2237,Z2237⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6510,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u91 91),Z7576,(R u68 Z580 68)⟩,⟨(R Z1734 u42 42),(R (R Z5161 u86 86) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2489,Z5723,Z2489,Z2489⟩,⟨Z3470,Z6795,Z3470,Z3470⟩⟩,⟨⟨Z928,Z4670,(R (R Z7832 u64 64) u128 128),Z928⟩,⟨Z1937,Z5284,Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z5978,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3683,Z7010,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R Z7235 u47 47),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),(R (R Z4810 u78 78) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5428 u91 91),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2944 121),Z6298,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4218,(R Z7408 u47 47),(R u68 Z377 68)⟩,⟨(R u95 Z1476 95),(R (R Z5067 u86 86) u114 114),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u106 Z2270 106),Z5570,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z6634,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z666,(R Z4398 u114 114),Z7635,Z666⟩,⟨Z1790,(R (R Z5187 u86 86) u120 120),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5802 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R Z6844 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z984 4),Z4698,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,(R Z5308 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z6050,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R Z7057 u13 13),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7107,(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,(R Z5336 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2807 53),Z6130,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4008 u78 78),(R (R Z7292 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1308,(R Z4847 u78 78),Z1308,Z1308⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5479 u91 91),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z3027 121),Z6378,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4278,(R (R Z7478 u64 64) u128 128),(R Z466 u42 42)⟩,⟨(R u96 Z1530 96),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R u45 (R Z2321 u13 13) 45) u47 47) u61 61),Z5661,(R (R (R u45 (R Z2321 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2321 u13 13) 45) u47 47) u61 61)⟩,⟨Z3359,(R (R Z6710 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4509,(R (R Z7726 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),(R Z5219 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z5849 u120 120),Z2666,Z2666⟩,⟨Z3585,(R Z6920 u13 13),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R Z7170 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z4773 u78 78),Z1101,Z1101⟩,⟨Z2028,(R Z5386 u120 120),Z2028,Z2028⟩,⟨(R Z2857 u120 120),Z6214,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4044 u78 78),(R Z7322 u13 13),(R u15 Z295 15)⟩,⟨(R Z1340 u122 122),(R Z4875 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2222,(R (R Z5505 u91 91) u120 120),Z2222,Z2222⟩,⟨Z3087,Z6450,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z548 4),(R Z4322 u91 91),Z7514,(R u4 Z548 4)⟩,⟨(R u96 Z1644 96),(R Z5131 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,(R Z5695 u114 114),Z2454,Z2454⟩,⟨Z3427,(R Z6768 u13 13),Z3427,Z3427⟩⟩,⟨⟨Z885,Z4610,Z7803,Z885⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5253,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2700,Z5867,Z2700,Z2700⟩,⟨Z3644,Z6965,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,Z7196,(R u4 Z152 4)⟩,⟨(R u95 Z1163 95),(R (R Z4795 u78 78) u120 120),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2060,(R Z5412 u120 120),Z2060,Z2060⟩,⟨(R u57 Z2927 57),(R Z6266 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4174 u86 86) u120 120),(R (R (R Z7382 u13 13) u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1432 96),(R (R Z4898 u78 78) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2241,(R Z5538 u120 120),Z2241,Z2241⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6532 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4368 u91 91),(R Z7594 u47 47),(R u68 Z587 68)⟩,⟨(R u106 Z1749 106),(R (R Z5172 u86 86) u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2498,Z5737,Z2498,Z2498⟩,⟨Z3491,(R Z6802 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z942,(R (R Z4678 u114 114) u120 120),(R (R (R Z7841 u47 47) u64 64) u128 128),Z942⟩,⟨(R Z1946 u46 46),Z5296,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2732 53),Z6002,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,(R (R Z7031 u46 46) u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3963,(R Z7245 u47 47),(R u68 Z168 68)⟩,⟨Z1235,(R Z4815 u78 78),Z1235,Z1235⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5445 u91 91),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2950 57),Z6318,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,(R Z4229 u114 114),Z7428,Z387⟩,⟨(R u95 Z1484 95),(R (R Z5073 u86 86) u91 91),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2274,(R Z5576 u114 114),Z2274,Z2274⟩,⟨Z3317,Z6654,Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4410,(R Z7649 u47 47),(R (R Z676 u13 13) u46 46)⟩,⟨Z1803,(R Z5191 u86 86),Z1803,Z1803⟩,⟨Z2583,Z5810,Z2583,Z2583⟩,⟨Z3543,(R Z6871 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z990 4),Z4705,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,Z5312,Z1969,Z1969⟩,⟨(R u117 Z2751 117),Z6077,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3738,(R Z7066 u13 13),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,Z7077,(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R Z4717 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,(R Z5320 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2756 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3984 u78 78),(R Z7274 u46 46),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R (R Z4822 u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z5451 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),(R Z6338 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4242,Z7439,(R u65 Z422 65)⟩,⟨Z1505,(R Z5081 u86 86),Z1505,Z1505⟩,⟨(R u106 Z2280 106),(R Z5581 u120 120),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3327,(R (R Z6672 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),Z4420,(R (R Z7672 u64 64) u128 128),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47)⟩,⟨Z1815,Z5201,Z1815,Z1815⟩,⟨Z2635,Z5815,Z2635,Z2635⟩,⟨Z3566,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7123,(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z4761 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z5356,Z2010,Z2010⟩,⟨(R u53 Z2818 53),(R Z6158 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R (R Z4025 u78 78) u114 114),(R Z7297 u13 13),Z248⟩,⟨Z1317,(R Z4854 u78 78),Z1317,Z1317⟩,⟨Z2191,(R Z5492 u91 91),Z2191,Z2191⟩,⟨(R Z3050 u91 91),(R (R Z6398 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z499 15),Z4294,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u15 Z499 15)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5104 u86 86),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5676 u120 120),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3378,Z6734,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z4529 u114 114),(R Z7751 u47 47),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z5226,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R Z5855 u114 114),Z2671,Z2671⟩,⟨Z3594,(R (R Z6928 u13 13) u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R Z7177 u13 13),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R (R Z4780 u78 78) u120 120),Z1141,Z1141⟩,⟨Z2035,(R Z5399 u120 120),Z2035,Z2035⟩,⟨(R Z2881 u64 64),(R (R Z6230 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4134 u86 86),(R (R Z7339 u13 13) u46 46),(R Z328 u79 79)⟩,⟨(R Z1366 u31 31),(R Z4887 u78 78),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2228,Z5523,Z2228,Z2228⟩,⟨(R (R Z3101 u122 122) u128 128),Z6474,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4349 u91 91),(R Z7554 u47 47),(R u4 Z560 4)⟩,⟨(R u1 Z1668 1),(R Z5136 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5701,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R (R (R Z6778 u13 13) u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z914 u114 114),Z4618,(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z914 u114 114)⟩,⟨(R u117 Z1903 117),(R Z5264 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2716 u114 114),Z5872,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3672,Z6985,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7205,(R u4 Z157 4)⟩,⟨Z1178,(R (R Z4801 u78 78) u91 91),Z1178,Z1178⟩,⟨(R Z2077 u120 120),Z5417,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z6278 u13 13) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4193 u91 91),(R (R Z7393 u13 13) u46 46),(R u68 Z361 68)⟩,⟨Z1447,(R Z4903 u78 78),Z1447,Z1447⟩,⟨Z2259,(R Z5555 u120 120),Z2259,Z2259⟩,⟨(R Z3208 u128 128),Z6562,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4380,(R (R Z7622 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1773,(R (R Z5178 u86 86) u114 114),Z1773,Z1773⟩,⟨(R Z2505 u128 128),Z5750,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3505,Z6823,Z3505,Z3505⟩⟩,⟨⟨(R Z969 u91 91),(R Z4686 u114 114),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1954,(R Z5301 u114 114),Z1954,Z1954⟩,⟨(R u117 Z2739 117),Z6022,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3721,(R Z7037 u13 13),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7083,(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),Z4722,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,(R Z5326 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R Z6108 u13 13),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3993 u78 78),(R Z7280 u47 47),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R Z4838 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2167 106),(R (R Z5460 u91 91) u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3010 57),(R (R Z6348 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R Z7450 u47 47),(R u65 Z430 65)⟩,⟨Z1509,(R Z5087 u86 86),Z1509,Z1509⟩,⟨Z2285,Z5585,Z2285,Z2285⟩,⟨Z3339,(R (R Z6686 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z760 15),(R Z4490 u114 114),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u15 Z760 15)⟩,⟨(R u4 Z1822 4),(R Z5208 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,(R Z5840 u114 114),Z2658,Z2658⟩,⟨Z3575,Z6895,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R Z7134 u47 47),(R u65 Z33 65)⟩,⟨Z1087,(R (R Z4765 u78 78) u86 86),Z1087,Z1087⟩,⟨Z2018,Z5360,Z2018,Z2018⟩,⟨(R u53 Z2822 53),(R Z6172 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z258,(R (R Z4034 u78 78) u120 120),(R (R Z7304 u13 13) u47 47),Z258⟩,⟨Z1326,(R Z4858 u78 78),Z1326,Z1326⟩,⟨(R Z2212 u47 47),(R (R Z5497 u91 91) u114 114),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,Z6418,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z512 15),Z4303,Z7502,(R u15 Z512 15)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5110 u86 86),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2444,(R Z5687 u114 114),Z2444,Z2444⟩,⟨Z3412,(R Z6744 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z859,(R Z4540 u120 120),(R (R Z7762 u64 64) u128 128),Z859⟩,⟨(R u68 Z1860 68),(R Z5231 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,(R Z5860 u114 114),Z2675,Z2675⟩,⟨Z3620,Z6933,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R Z7182 u13 13),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1154 u31 31),(R (R Z4784 u78 78) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2044,(R Z5403 u114 114),Z2044,Z2044⟩,⟨(R u57 Z2916 57),(R Z6238 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4146 u86 86),(R (R Z7350 u13 13) u47 47),(R Z333 u79 79)⟩,⟨Z1398,(R (R Z4891 u78 78) u114 114),Z1398,Z1398⟩,⟨Z2234,(R Z5528 u120 120),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4356 u91 91) u120 120),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z5147 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z5705,Z2484,Z2484⟩,⟨Z3465,(R Z6790 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z919,(R Z4652 u114 114),(R (R Z7827 u46 46) u47 47),Z919⟩,⟨(R Z1919 u109 109),(R Z5281 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2722 53),(R Z5966 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3679,(R (R Z6991 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,Z7220,(R u68 Z161 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2081 u120 120),(R Z5424 u91 91),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2941 121),(R (R (R Z6290 u13 13) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4200,(R (R (R Z7397 u13 13) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R (R Z1472 u13 13) u61 61),(R Z5061 u86 86),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨Z2267,Z5567,Z2267,Z2267⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6614 u46 46),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4394,(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1787,(R (R Z5183 u86 86) u120 120),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5799,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3533,Z6833,Z3533,Z3533⟩⟩,⟨⟨(R u4 Z978 4),(R Z4693 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,Z5305,Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R Z6038 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R Z7050 u47 47),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R (R Z7094 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),Z4730,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u47 47),Z5333,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2787 117),Z6118,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4001 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1300,(R Z4844 u78 78),Z1300,Z1300⟩,⟨(R u106 Z2177 106),(R Z5476 u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3014 57),Z6362,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z461,Z4265,(R (R Z7473 u64 64) u128 128),Z461⟩,⟨Z1519,(R (R Z5093 u86 86) u91 91),Z1519,Z1519⟩,⟨(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61),(R Z5657 u114 114),(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3353,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z784 u32 32),Z4505,(R (R Z7717 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),(R Z5215 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z5846,Z2662,Z2662⟩,⟨Z3581,(R Z6913 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R Z7160 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R (R Z4769 u78 78) u91 91),Z1098,Z1098⟩,⟨Z2025,Z5370,Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z6194,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4041 u78 78),(R Z7315 u13 13),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1337 u122 122),(R (R Z4872 u78 78) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2219,(R Z5502 u91 91),Z2219,Z2219⟩,⟨Z3076,Z6430,Z3076,Z3076⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4311,Z7510,(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5114 u86 86),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z5692,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3418,(R (R Z6763 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z877,(R Z4598 u114 114),(R (R Z7768 u64 64) u128 128),Z877⟩,⟨Z1865,Z5249,Z1865,Z1865⟩,⟨Z2681,(R Z5864 u120 120),Z2681,Z2681⟩,⟨Z3637,Z6953,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R (R (R Z7187 u13 13) u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1158,(R Z4790 u78 78),Z1158,Z1158⟩,⟨Z2053,(R Z5408 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2921 57),(R Z6253 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4166 u86 86) u114 114),(R (R Z7359 u13 13) u47 47),(R u4 Z340 4)⟩,⟨(R Z1419 u32 32),(R Z4895 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2238,Z5533,Z2238,Z2238⟩,⟨(R (R Z3180 u61 61) u64 64),Z6514,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4365 u91 91),(R (R Z7577 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1735,(R Z5162 u86 86),Z1735,Z1735⟩,⟨Z2491,(R Z5734 u120 120),Z2491,Z2491⟩,⟨Z3471,Z6796,Z3471,Z3471⟩⟩,⟨⟨Z935,(R Z4673 u114 114),Z7835,Z935⟩,⟨Z1940,(R Z5292 u114 114),Z1940,Z1940⟩,⟨(R u53 Z2728 53),Z5982,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,(R (R Z7021 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,(R (R Z7237 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u96 Z1213 96),(R (R Z4811 u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),(R Z5429 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6302,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z378 68),Z4225,(R (R Z7410 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1478,(R (R Z5069 u86 86) u120 120),Z1478,Z1478⟩,⟨(R u106 Z2271 106),Z5571,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u95 Z3256 95),(R Z6642 u47 47),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z669,(R Z4400 u114 114),(R Z7639 u46 46),Z669⟩,⟨Z1796,(R (R Z5188 u86 86) u120 120),Z1796,Z1796⟩,⟨Z2576,(R Z5804 u114 114),Z2576,Z2576⟩,⟨Z3539,(R Z6845 u47 47),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z986 4),Z4699,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,(R Z5309 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6054,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,(R Z7058 u13 13),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7108,(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),(R (R Z4754 u78 78) u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2005,Z5337,Z2005,Z2005⟩,⟨(R u53 Z2808 53),Z6142,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4014 u78 78),(R Z7293 u13 13),(R u65 Z219 65)⟩,⟨Z1310,(R Z4848 u78 78),Z1310,Z1310⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5480 u91 91),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z3028 121),Z6382,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4286,(R (R Z7482 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1533,(R (R Z5099 u86 86) u91 91),Z1533,Z1533⟩,⟨(R u106 Z2385 106),Z5662,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3372,Z6716,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),Z4510,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5220 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z5850,Z2667,Z2667⟩,⟨Z3586,(R Z6921 u13 13),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z4775 u78 78),Z1129,Z1129⟩,⟨Z2029,Z5387,Z2029,Z2029⟩,⟨Z2866,(R Z6218 u46 46),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z301 15),(R Z4046 u78 78),(R Z7327 u13 13),(R u15 Z301 15)⟩,⟨Z1343,(R (R Z4883 u78 78) u114 114),Z1343,Z1343⟩,⟨Z2223,(R Z5506 u91 91),Z2223,Z2223⟩,⟨Z3088,Z6454,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z551 4),(R Z4326 u91 91),(R Z7518 u46 46),(R u4 Z551 4)⟩,⟨(R u96 Z1646 96),(R (R Z5132 u86 86) u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,(R Z5697 u114 114),Z2472,Z2472⟩,⟨Z3428,(R Z6769 u13 13),Z3428,Z3428⟩⟩,⟨⟨Z887,Z4613,Z7806,Z887⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5254 u120 120),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2701,Z5868,Z2701,Z2701⟩,⟨Z3645,(R (R Z6970 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,Z7197,(R u4 Z153 4)⟩,⟨(R u95 Z1164 95),(R Z4796 u78 78),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2061,(R Z5413 u120 120),Z2061,Z2061⟩,⟨(R u57 Z2928 57),(R Z6270 u13 13),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4178 u86 86),(R (R (R Z7387 u13 13) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 Z1433 96),(R (R Z4899 u78 78) u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2242,Z5539,Z2242,Z2242⟩,⟨Z3204,Z6538,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z589 68),Z4373,(R (R Z7596 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1761 u114 114),(R (R Z5174 u86 86) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2501 u128 128),Z5745,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3495,(R Z6803 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R Z964 u91 91),(R Z4681 u114 114),(R (R Z7842 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R Z1948 u46 46),Z5297,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),Z6006,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3967,(R (R Z7247 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R Z4817 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5447 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2951 57),Z6322,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4230 u114 114),(R Z7431 u47 47),(R u1 Z389 1)⟩,⟨(R u95 Z1485 95),(R Z5074 u86 86),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2275,(R Z5577 u120 120),Z2275,Z2275⟩,⟨Z3319,(R Z6658 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),Z4412,Z7650,(R (R Z677 u13 13) u46 46)⟩,⟨Z1805,(R Z5192 u86 86),Z1805,Z1805⟩,⟨Z2585,(R Z5811 u120 120),Z2585,Z2585⟩,⟨Z3546,Z6872,Z3546,Z3546⟩⟩,⟨⟨(R u68 Z999 68),Z4708,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,(R Z5313 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z6078,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3739,(R (R (R Z7067 u13 13) u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36988 ok36988)
